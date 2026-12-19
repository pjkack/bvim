vim9script

# boresticky.vim: sticky scroll for bvim.
# Shows the first lines of the scopes around the cursor that are scrolled out of
# view, in a popup at the top of every window.  Inspired by
# context.vim and the sticky scroll of VS Code.  See the BVIM README.
#
# The header only depends on the cursor line and the top line of the window, not
# on how they got there.  The cursor is kept out from under it with a local 'scrolloff'.
# Last Change:	2026 Dec 19

def SetHighlights()
  highlight default link BoreStickyNormal Normal
  highlight default link BoreStickyLineNr LineNr
  highlight default link BoreStickyBorder Comment
  highlight default link BoreStickyInfo Special
enddef

SetHighlights()

augroup BoreStickyHighlights
  autocmd!
  autocmd ColorScheme * SetHighlights()
augroup END

const default_ignore = ['diff', 'gitcommit', 'help', 'netrw', 'qf', 'text']
const c_like = ['c', 'cpp', 'cs', 'objc', 'objcpp', 'cuda', 'hlsl', 'glsl']
# In these "#" does not start a comment or preprocessor line.
const no_hash = ['css', 'scss', 'less']
# In these words such as "end" close a block.
const end_words = ['vim', 'lua', 'ruby', 'sh', 'bash', 'zsh', 'cmake', 'make',
  'elixir', 'julia', 'matlab', 'fortran', 'eruby', 'crystal']
# In these "word:" is a label and not the start of a block.
const has_labels = c_like + ['java']
const headings = {
  markdown: '^#\{1,%d}\s',
  vimwiki: '^\s*=\{1,%d}[^=].*=\s*$',
}

const control = '^\s*}\=\s*\%(if\|else\|elif\|elseif\|for\|foreach\|while'
  .. '\|switch\|do\|try\|catch\|case\|default\|except\|finally\|with\|using'
  .. '\|lock\|match\|return\)\>'

# window ID -> state, see NewWindow()
var windows: dict<dict<any>> = {}
# buffer number -> cache, see Cache()
var buffers: dict<dict<any>> = {}
# cache of the current buffer, set by Cache()
var cache: dict<any> = {}
var updating = false
var layout: dict<any> = {}

def Opt(name: string, default: any): any
  return get(g:, 'boresticky_' .. name, default)
enddef

# ---------------------------------------------------------------------------
# Cache, per buffer:
#   parent  line number -> line that starts the scope around it, or 0
#   text    line number -> [text, highlights], see LineText()
#   ends    line number -> last line of the scope that starts there
#   cond    #if, #else and #endif lines up to line "condto"
# A change only affects the lines below it, except for "ends".

def Changed(bnr: number, start: number, end: number, added: number, changes: list<dict<number>>)
  if has_key(buffers, bnr)
    var c = buffers[bnr]
    c.changed = c.changed == 0 ? start : min([c.changed, start])
  endif
enddef

def ClearCache(c: dict<any>)
  c.parent = {}
  c.text = {}
  c.ends = {}
  c.cond = []
  c.condto = 0
enddef

# Set "cache" for the current buffer.
def Cache()
  var bnr = bufnr()
  if !has_key(buffers, bnr)
    var new: dict<any> = {tick: b:changedtick, changed: 0, ft: "\n"}
    ClearCache(new)
    new.listener = listener_add(Changed, bnr)
    buffers[bnr] = new
  endif
  cache = buffers[bnr]
  if cache.tick == b:changedtick && cache.ft == &filetype
    return
  endif
  listener_flush(bnr)
  var first = cache.changed
  if first == 0 || cache.ft != &filetype
    ClearCache(cache)
  else
    filter(cache.parent, (k, _) => str2nr(k) < first)
    filter(cache.text, (k, _) => str2nr(k) < first)
    cache.ends = {}
    filter(cache.cond, (_, v) => v.lnum < first)
    cache.condto = min([cache.condto, first - 1])
  endif
  cache.changed = 0
  cache.tick = b:changedtick
  SetFiletype()
enddef

# Set what depends on 'filetype'.
def SetFiletype()
  cache.ft = &filetype
  cache.heading = get(headings, &filetype, '')
  cache.c_like = index(c_like, &filetype) >= 0

  var skip = ['$', '//', '/\*', '\*\%([ */]\|$\)', '[<=>|]\{7}']
  if index(no_hash, &filetype) < 0
    add(skip, '#')
  endif
  var comment = matchstr(&commentstring, '^.\{-}\ze\s*%s')
  if comment != '' && index(['#', '//', '/*'], comment) < 0
    add(skip, escape(comment, '\^$.*[]~'))
  endif
  if index(has_labels, &filetype) >= 0
    add(skip, '\%(case\>\|default\>\)\@!\h[0-9A-Za-z_ ]*::\@!\s*\%(/[/*].*\)\=$')
  endif
  cache.skip = '^\s*\%(' .. join(skip, '\|') .. '\)'

  cache.close = '^\s*[]})]'
  if index(end_words, &filetype) >= 0
    cache.close ..= '\|^\s*\%(end\|end\a\+\|fi\|done\|esac\|augroup END\)\>'
      .. '\%(\s*[=.([]\)\@!'
  endif
enddef

# Forget what is known about buffer "bnr", all buffers when zero.
export def Reset(bnr: number)
  for [k, c] in items(buffers)
    if bnr == 0 || str2nr(k) == bnr
      c.ft = "\n"
    endif
  endfor
  for st in values(windows)
    st.key = []
  endfor
enddef

export def Forget(bnr: number)
  if has_key(buffers, bnr)
    listener_remove(buffers[bnr].listener)
    remove(buffers, bnr)
  endif
enddef

# ---------------------------------------------------------------------------
# Scopes.  These work on the current buffer, in the window it is shown in.

# The syntax knows about multi-line comments and strings.
def InComment(lnum: number, text: string): bool
  if !exists('b:current_syntax')
    return false
  endif
  var col = match(text, '\S') + 1
  var name = synIDattr(synID(lnum, col, 1), 'name')
  return name =~? 'comment'
    || (name =~? 'string\|code' && text[col - 1] !~ '["''`]')
enddef

def Skip(lnum: number, text: string): bool
  return text =~ cache.skip || InComment(lnum, text)
enddef

# The last line above "lnum" with at most "width" columns of indent.
def Above(lnum: number, pat: string): number
  var hi = lnum - 1
  var size = 50
  while hi > 0
    var lo = max([1, hi - size + 1])
    var found = matchbufline('%', pat, lo, hi)
    if !empty(found)
      return found[-1].lnum
    endif
    hi = lo - 1
    size = min([size * 2, 10000])
  endwhile
  return 0
enddef

def Below(lnum: number, pat: string): number
  var lo = lnum + 1
  var size = 50
  var last = line('$')
  while lo <= last
    var hi = min([last, lo + size - 1])
    var found = matchbufline('%', pat, lo, hi)
    if !empty(found)
      return found[0].lnum
    endif
    lo = hi + 1
    size = min([size * 2, 10000])
  endwhile
  return 0
enddef

def IndentPat(width: number): string
  return '^\s*\%<' .. (width + 2) .. 'v\S'
enddef

def Kind(text: string): string
  if text =~ '^\s*}\=\s*\%(else\|elif\|elseif\|elsif\|except\|finally\|catch\|rescue\|ensure\)\>'
    return 'else'
  elseif text =~ '^\s*\%(case\>\|default\s*:\)'
    return 'case'
  elseif text =~ cache.close
    return 'close'
  elseif text =~ '^\s*\%({\|[:,&|?+]\)'
    # An opening brace below its statement, or a continued line.
    return 'open'
  endif
  return ''
enddef

def FindParent(lnum: number): number
  if cache.heading != ''
    var level = len(matchstr(getline(lnum), '^\s*\zs[#=]\+'))
    if getline(lnum) !~ printf(cache.heading, 6)
      level = 7
    endif
    return level <= 1 ? 0 : HeadingAbove(lnum, level - 1)
  endif

  var width = indent(lnum)
  var kind = Kind(getline(lnum))
  # A line that closes or continues a block goes with the line that opened it,
  # which has the same indent.
  var limit = kind == '' ? width - 1 : width
  var l = lnum
  # An opening brace for which the statement it belongs to was not found yet.
  var brace = kind == 'open' && getline(lnum) =~ '^\s*{' ? lnum : 0
  while limit >= 0
    l = Above(l, IndentPat(limit))
    if l == 0
      return 0
    endif
    var text = getline(l)
    if Skip(l, text)
      continue
    endif
    var found = Kind(text)
    var ended = text =~ '[;}]\s*\%(//.*\|/\*.*\)\=$'
    if brace > 0 && found != 'case' && (ended
        || (text =~ '^\s*{' && indent(l) < indent(brace)))
      # The brace comes after a complete statement or another block, or is the
      # first thing in a block: it starts a block of its own.
      if brace != lnum
        return brace
      endif
      # Looking for what is around that block.
      brace = 0
      limit = width - 1
      if indent(l) > limit
        continue
      endif
    endif
    if found == 'close' || found == 'open'
      limit = indent(l)
      if text =~ '^\s*{'
        brace = l
      endif
    elseif indent(l) == width && (kind == found || (kind == 'close' && found == 'case'))
      # Another "case" of the switch or "else" of the if.
      continue
    elseif found == '' && ended
      # A complete statement does not start a scope.
      limit = min([limit, indent(l) - 1])
    else
      return l
    endif
  endwhile
  return 0
enddef

def HeadingAbove(lnum: number, level: number): number
  var l = lnum
  while true
    l = Above(l, printf(cache.heading, level))
    if l == 0 || !InComment(l, getline(l))
      return l
    endif
  endwhile
  return 0
enddef

# Empty lines and comments go with the code below them.
def Base(lnum: number): number
  if cache.heading != ''
    return lnum
  endif
  for l in range(lnum, min([line('$'), lnum + 300]))
    if !Skip(l, getline(l))
      return l
    endif
  endfor
  return lnum
enddef

# Line numbers of the scopes around line "lnum", outermost first.
def Chain(lnum: number): list<number>
  var chain: list<number> = []
  var l = Base(lnum)
  while l > 0
    if !has_key(cache.parent, l)
      cache.parent[l] = FindParent(l)
    endif
    l = cache.parent[l]
    if l > 0 && l < lnum
      insert(chain, l)
    endif
  endwhile
  return chain
enddef

# Last line of the scope that starts in line "start".
def ScopeEnd(start: number): number
  if !has_key(cache.ends, start)
    cache.ends[start] = FindEnd(start)
  endif
  return cache.ends[start]
enddef

def FindEnd(start: number): number
  var l = start
  if cache.heading != ''
    var level = len(matchstr(getline(start), '^\s*\zs[#=]\+'))
    while true
      l = Below(l, printf(cache.heading, level))
      if l == 0
        return line('$')
      elseif !InComment(l, getline(l))
        return l - 1
      endif
    endwhile
  endif
  var pat = IndentPat(indent(start))
  while true
    l = Below(l, pat)
    if l == 0
      return line('$')
    endif
    var text = getline(l)
    var kind = Kind(text)
    if Skip(l, text) || kind == 'open' || text =~ '^\s*[])]'
      continue
    endif
    return kind == 'close' ? l : prevnonblank(l - 1)
  endwhile
  return line('$')
enddef

# The name of the function or type that starts in line "lnum".
def ScopeName(lnum: number): string
  var text = getline(lnum)
  if text =~ control
    return ''
  endif
  var name = matchstr(text, '\C\<\%(class\|struct\|enum\|namespace\|interface\|union\|module\|trait\|impl\|record\)\s\+'
    .. '\%(\%(class\|struct\|\u[A-Z0-9_]*_API\)\s\+\)*\zs[[:alnum:]_:.]*\w')
  if name == '' || text =~ '^[^<{:]*('
    var func = matchstr(text, '\C\<\%(def\|fu\%[nction]\|func\|fn\|sub\)\>!\=\s\+\zs[[:alnum:]_:.#<>]*[[:alnum:]_]')
    if func == ''
      func = matchstr(text, '\C^[^=(]*\<operator\s*[^ (]\+\ze\s*(')->matchstr('\S*\<operator.*')
    endif
    if func == ''
      func = matchstr(text, '\C^[^=(]\{-}\zs[[:alnum:]_:~]*\w\ze\s*(')
    endif
    if func == '' && text =~ '=>\|function'
      func = matchstr(text, '\C\<\%(const\|let\|var\)\s\+\zs\w\+')
    endif
    if func != ''
      name = func
    endif
  endif
  return name
enddef

# ---------------------------------------------------------------------------
# Layout

# The lines shown in the first "count" rows of the current window.
def Rows(top: number, count: number): list<number>
  var rows: list<number> = []
  var l = top
  var last = line('$')
  var view = winsaveview()
  var width = max([1, winwidth(0) - getwininfo(win_getid())[0].textoff])
  while len(rows) < count && l <= last
    var fold_end = foldclosedend(l)
    var height = 1
    if fold_end < 0 && &wrap
      height = max([1, (virtcol([l, '$']) - 2 + width) / width])
      if l == top
        height = max([1, height - view.skipcol / width])
      endif
    endif
    height += l == top ? view.topfill : diff_filler(l)
    rows += repeat([l], min([height, count - len(rows)]))
    l = max([l, fold_end]) + 1
  endwhile
  return rows
enddef

# Keep the outermost and innermost scopes when there are too many.  A zero
# stands for the ones left out, when there is room for it.
def Limit(chain: list<number>, count: number): list<number>
  if len(chain) <= count
    return chain
  endif
  var gap = count >= 3 ? [0] : []
  var keep = count - len(gap)
  var first = keep / 2
  return (first > 0 ? chain[: first - 1] : []) + gap + chain[first - keep :]
enddef

# Find the lines to show in the header: the scopes around the cursor that start
# above the first line that is visible below the header.
def Header(top: number): list<number>
  var border = Opt('border', 1) ? 1 : 0
  var count = min([Opt('max_lines', 5), winheight(0) / 3 - border])
  if count < 1 || top <= 1
    return []
  endif
  var chain = Chain(line('.'))
  if empty(chain) || chain[0] >= top
    return []
  endif
  # The header itself hides lines, a scope may start there.
  var rows = Rows(top, count + border + 1)
  var shown: list<number> = []
  for height in range(1, count)
    var first = get(rows, height + border, rows[-1])
    shown = copy(chain)->filter((_, l) => l < first)->Limit(count)
    if len(shown) <= height
      break
    endif
  endfor
  return shown
enddef

# Text of line "lnum" with the tabs expanded, and its highlighting as a list of
# [column, length, group].
def LineText(lnum: number): list<any>
  if has_key(cache.text, lnum)
    return cache.text[lnum]
  endif
  var line = getline(lnum)->substitute('\s\+$', '', '')
  var text = repeat(' ', indent(lnum))
  var hl: list<list<any>> = []
  var syntax = exists('b:current_syntax')
  var col = match(line, '\S')
  var ts = &tabstop > 0 ? &tabstop : 8
  for char in split(strpart(line, max([0, col]), 400), '\zs')
    var s = char == "\t" ? repeat(' ', ts - strdisplaywidth(text) % ts) : char
    if syntax
      var group = synIDattr(synIDtrans(synID(lnum, col + 1, 1)), 'name')
      if group != ''
        if !empty(hl) && hl[-1][2] == group && hl[-1][0] + hl[-1][1] == len(text) + 1
          hl[-1][1] += len(s)
        else
          add(hl, [len(text) + 1, len(s), group])
        endif
      endif
    endif
    text ..= s
    col += len(char)
  endfor
  cache.text[lnum] = [text, hl]
  return cache.text[lnum]
enddef

def Prop(col: number, length: number, group: string): dict<any>
  var name = 'boresticky_' .. group
  if empty(prop_type_get(name))
    prop_type_add(name, {highlight: group})
  endif
  return {col: col, length: length, type: name}
enddef

# ---------------------------------------------------------------------------
# Info at the end of the border: what cannot be seen in the header or the
# status line.

# The #if conditions around line "lnum".
def Conditions(lnum: number): string
  if !cache.c_like
    return ''
  endif
  if cache.condto < lnum
    cache.cond += matchbufline('%', '\C^\s*#\s*\%(if\|el\|endif\).*', cache.condto + 1, lnum)
    cache.condto = lnum
  endif
  var stack: list<string> = []
  for m in cache.cond
    if m.lnum >= lnum
      break
    endif
    var word = matchstr(m.text, '^\s*#\s*\zs\a\+')
    if word == 'endif'
      if !empty(stack)
        remove(stack, -1)
      endif
      continue
    endif
    var arg = matchstr(m.text, '^\s*#\s*\a\+\s*\zs.*')
      ->substitute('\s*\%(//.*\|/\*.*\|\\\)\=$', '', '')
    if word =~ '^if'
      # An include guard is not interesting.
      var guard = word == 'ifndef'
        && getline(m.lnum + 1) =~ '^\s*#\s*define\s\+' .. arg .. '\>'
      add(stack, guard ? '' : '#' .. word .. ' ' .. arg)
    elseif !empty(stack)
      # For #else show what it is the opposite of.
      stack[-1] = word == 'else'
        ? '#else ' .. substitute(stack[-1], '^#\a\+ ', '', '')
        : '#' .. word .. ' ' .. arg
    endif
  endfor
  return stack->filter((_, v) => v != '')->join(' ')
enddef

# The name of the function the cursor is in, and where in it.
def Position(lnum: number): string
  for l in reverse(Chain(lnum))
    var name = cache.heading != '' ? '' : ScopeName(l)
    if name == '' && cache.heading == ''
      continue
    endif
    var end = ScopeEnd(l)
    # Without a closing brace it is a call that is continued.
    if lnum > end || (cache.c_like && getline(end) !~ '^\s*}')
      continue
    endif
    return trim(printf('%s %d/%d', name, lnum - l + 1, end - l + 1))
  endfor
  return ''
enddef

def Info(lnum: number, room: number): string
  var parts: list<string> = []
  var want = Opt('info', ['condition', 'position'])
  for name in want
    var part = name == 'condition' ? Conditions(lnum)
      : name == 'position' ? Position(lnum) : ''
    if part != ''
      add(parts, part)
    endif
  endfor
  # Drop the first part when it does not fit.
  var text = join(parts, '  ')
  if strdisplaywidth(text) > room && len(parts) > 1
    text = parts[-1]
  endif
  return strdisplaywidth(text) > room ? '' : text
enddef

# ---------------------------------------------------------------------------
# Windows

# Lines for popup_settext() with the header for the current window.
def Render(chain: list<number>): list<dict<any>>
  var lines: list<dict<any>> = []
  var info = getwininfo(win_getid())[0]
  var off = info.textoff
  var cursor = line('.')
  var numwidth = 0
  if &number || &relativenumber
    var highest = &number ? line('$') : winheight(0)
    numwidth = min([off, max([&numberwidth, len(string(highest)) + 1])])
  endif

  for [i, lnum] in items(chain)
    if lnum == 0
      var dots = repeat(&encoding == 'utf-8' ? '·' : '.', 3)
      var before = repeat(' ', off + indent(chain[i - 1]) + shiftwidth())
      add(lines, {text: before .. dots,
        props: [Prop(len(before) + 1, len(dots), 'BoreStickyBorder')]})
      continue
    endif
    var [text, hl] = LineText(lnum)
    var nr = numwidth == 0 ? ''
      : string(&relativenumber ? abs(cursor - lnum) : lnum) .. ' '
    var prefix = printf('%*s', off, nr)
    var props: list<dict<any>> = []
    if off > 0
      add(props, Prop(1, off, 'BoreStickyLineNr'))
    endif
    for [col, length, group] in hl
      add(props, Prop(col + off, length, group))
    endfor
    add(lines, {text: prefix .. text, props: props})
  endfor

  if Opt('border', 1)
    var char = Opt('border_char', &encoding == 'utf-8' ? '━' : '-')
    var prefix = repeat(' ', off - numwidth)
      .. (numwidth > 0 ? repeat(char, numwidth - 1) .. ' ' : '')
    # Start where the text in the innermost scope does.
    var indent = cache.heading != '' ? 0
      : min([indent(chain[-1]) + shiftwidth(), info.width / 2])
    var room = info.width - off - indent
    var tag = Info(cursor, room * 2 / 3)
    var bar = repeat(char, room - (tag == '' ? 0 : strdisplaywidth(tag) + 2))
    var text = prefix .. repeat(' ', indent)
    var props: list<dict<any>> = []
    if prefix != ''
      add(props, Prop(1, len(prefix), 'BoreStickyLineNr'))
    endif
    add(props, Prop(len(text) + 1, len(bar), 'BoreStickyBorder'))
    text ..= bar
    if tag != ''
      text ..= ' '
      add(props, Prop(len(text) + 1, len(tag), 'BoreStickyInfo'))
      text ..= tag .. ' '
    endif
    add(lines, {text: text, props: props})
  endif
  return lines
enddef

# Keep the cursor below a header of "height" rows: set the local 'scrolloff',
# "user" is the value to go back to.
def SetScrolloff(st: dict<any>, height: number)
  if &l:scrolloff != st.so_set
    # changed by the user
    st.so_user = &l:scrolloff
  endif
  var user = st.so_user < 0 ? &g:scrolloff : st.so_user
  var want = height > user ? min([height, (winheight(0) - 1) / 2]) : st.so_user
  if &l:scrolloff != want
    &l:scrolloff = want
  endif
  st.so_set = want
enddef

# Compute the header for the current window, in "layout".
# With "fix" also move the cursor or the text when the header hides the cursor.
export def Compute(id: number, fix: bool)
  var st = windows[id]
  Cache()
  var top = line('w0')
  var chain = Header(top)
  var border = Opt('border', 1) ? 1 : 0
  if fix
    # After scrolling down with the cursor at the top, such as with CTRL-E, the
    # cursor moves.  After anything else, such as "k", the text scrolls.
    var lnum = line('.')
    var move = st.buf == bufnr() && top > st.top && top <= st.bot
      && (lnum > st.cursor || (lnum == st.cursor && top - st.top <= 3))
    for _ in range(10)
      var height = empty(chain) ? 0 : len(chain) + border
      if height > 0 && move && winline() <= height
        var target = Rows(top, height + 1)[-1]
        if target > line('.')
          var want = winsaveview().curswant
          cursor([target, max([1, virtcol2col(0, target, want + 1)]), 0, want + 1])
          # There may be other scopes around the new cursor line.
          chain = Header(top)
          continue
        endif
      endif
      SetScrolloff(st, height)
      # This scrolls when the cursor is too close to the top.
      var newtop = line('w0')
      if newtop == top
        break
      endif
      top = newtop
      chain = Header(top)
    endfor
    st.top = top
    st.bot = line('w$')
    st.cursor = line('.')
    st.buf = bufnr()
  endif
  layout = {chain: chain, lines: empty(chain) ? [] : Render(chain)}
enddef

# State of a window:
#   popup    ID of the popup, or 0
#   chain    the lines shown in it, zero for scopes left out
#   lines    the argument for popup_settext()
#   pos      the position and size of the popup
#   key      what the header was computed for
#   off      disabled for this window
#   so_user  local 'scrolloff' without the header
#   so_set   local 'scrolloff' as set here
#   buf, top, bot, cursor    when last updated as the current window
def NewWindow(id: number)
  var so = getwinvar(id, '&l:scrolloff')
  var user = so
  # A split copies the local value.
  for other in values(windows)
    if other.so_set == so && other.so_set != other.so_user
      user = other.so_user
    endif
  endfor
  windows[id] = {popup: 0, chain: [], lines: [], pos: [], key: [], off: false,
    so_user: user, so_set: so, buf: 0, top: 0, bot: 0, cursor: 0}
enddef

def Hide(st: dict<any>)
  if st.popup > 0
    popup_close(st.popup)
  endif
  st.popup = 0
  st.chain = []
  st.lines = []
  st.key = []
enddef

def Clicked(id: number, popup: number, result: any)
  if !has_key(windows, id) || windows[id].popup != popup
    return
  endif
  var st = windows[id]
  var row = getmousepos().screenrow - popup_getpos(popup).line
  var lnum = get(st.chain, row, 0)
  st.popup = 0
  st.key = []
  if lnum > 0 && type(result) == v:t_number && result == -2
    # Not in the middle of handling the click.
    timer_start(0, (_) => Jump(id, lnum))
  endif
enddef

def Jump(id: number, lnum: number)
  if win_gotoid(id) && lnum <= line('$')
    normal! m'
    cursor(lnum, 1)
    normal! ^zvzt
    Update()
  endif
enddef

def Active(id: number, bnr: number): bool
  return !windows[id].off
    && getbufvar(bnr, '&buftype') == ''
    && !getwinvar(id, '&previewwindow')
    && index(Opt('ignore_filetypes', default_ignore), getbufvar(bnr, '&filetype')) < 0
enddef

def UpdateWindow(id: number, current: bool): bool
  if !has_key(windows, id)
    NewWindow(id)
  endif
  var st = windows[id]
  var info = getwininfo(id)[0]
  if !Opt('enabled', 1) || !Active(id, info.bufnr)
    var shown = st.popup > 0
    Hide(st)
    if current && st.so_set != st.so_user
      SetScrolloff(st, 0)
    endif
    return shown
  endif

  # For the current window "w0" and "w$" are updated, the info is not.
  var key = [info.bufnr, getbufvar(info.bufnr, 'changedtick'), line('w0', id),
    line('w$', id), line('.', id), info.winrow, info.winbar, info.wincol,
    info.width, info.height, info.textoff, getwinvar(id, '&number'),
    getwinvar(id, '&relativenumber'), getwinvar(id, '&wrap'),
    getwinvar(id, '&scrolloff'), getbufvar(info.bufnr, '&filetype')]
  if current
    for l in range(key[2], min([key[3], key[2] + 10]))
      add(key, foldclosedend(l))
    endfor
  endif
  if key == st.key && (st.popup == 0 || !empty(popup_getpos(st.popup)))
    return false
  endif

  # Not in the command line: there the view is only temporary.
  var fix = current && mode() !~ '^[cr!]'
  if current
    Compute(id, fix)
  else
    win_execute(id, 'call boresticky#Compute(' .. id .. ', v:false)')
  endif
  if fix
    key[2 : 4] = [st.top, st.bot, st.cursor]
    key[14] = &scrolloff
  endif

  if empty(layout.lines)
    var shown = st.popup > 0
    Hide(st)
    st.key = key
    return shown
  endif

  var pos = [info.winrow + info.winbar, info.wincol, info.width, len(layout.lines)]
  var changed = false
  if st.popup > 0 && empty(popup_getpos(st.popup))
    st.popup = 0
  endif
  if st.popup == 0
    st.popup = popup_create(layout.lines, {
      line: pos[0], col: pos[1],
      minwidth: pos[2], maxwidth: pos[2], minheight: pos[3], maxheight: pos[3],
      fixed: true, wrap: false, scrollbar: false,
      # Below all other popups.  The mouse wheel goes to the window, see
      # bore_find_scroll_win().
      zindex: 10,
      highlight: 'BoreStickyNormal',
      close: 'click',
      callback: (popup, result) => Clicked(id, popup, result),
    })
    changed = true
  else
    if pos != st.pos
      popup_move(st.popup, {line: pos[0], col: pos[1],
        minwidth: pos[2], maxwidth: pos[2], minheight: pos[3], maxheight: pos[3]})
      changed = true
    endif
    if layout.lines != st.lines
      popup_settext(st.popup, layout.lines)
      changed = true
    endif
  endif
  st.pos = pos
  st.chain = layout.chain
  st.lines = layout.lines
  st.key = key
  return changed
enddef

# Update the headers of all windows in the current tab page.  This is cheap
# when nothing changed.
export def Update()
  if updating || getcmdwintype() != '' || pumvisible()
    return
  endif
  updating = true
  try
    for id in keys(windows)
      if win_id2tabwin(str2nr(id)) == [0, 0]
        Hide(windows[id])
        remove(windows, id)
      endif
    endfor
    var changed = false
    var curwin = win_getid()
    for id in gettabinfo(tabpagenr())[0].windows
      if UpdateWindow(id, id == curwin)
        changed = true
      endif
    endfor
    # Unlike the main loop the command line does not redraw.
    if changed && mode() =~ '^c'
      redraw
    endif
  catch
    # Do not repeat the error for every key.
    g:boresticky_enabled = 0
    for st in values(windows)
      Hide(st)
    endfor
    echohl ErrorMsg
    echomsg 'BoreSticky disabled: ' .. v:exception .. ' at ' .. v:throwpoint
    echohl None
  finally
    updating = false
  endtry
enddef

# ---------------------------------------------------------------------------
# :BoreSticky

export def Complete(arg: string, line: string, pos: number): list<string>
  return ['on', 'off', 'toggle']->filter((_, v) => v =~ '^' .. arg)
enddef

# With "window" only for the current window.
export def Command(arg: string, window: bool)
  if index(['', 'on', 'off', 'toggle'], arg) < 0
    echohl ErrorMsg
    echomsg 'BoreSticky: expected on, off or toggle'
    echohl None
    return
  endif
  var id = win_getid()
  if !has_key(windows, id)
    NewWindow(id)
  endif
  var on = arg == 'on' || (arg != 'off'
    && (window ? windows[id].off : !Opt('enabled', 1)))
  if window
    windows[id].off = !on
  else
    g:boresticky_enabled = on ? 1 : 0
  endif
  if on
    # Undo :BoreSticky! off, and enable for :BoreSticky! on.
    windows[id].off = false
    g:boresticky_enabled = 1
  endif
  Update()
enddef
