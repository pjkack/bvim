vim9script

# borepick.vim: substring filter popups for bvim.
# The filtering is done natively by bore_filter(), bore_filterlist(),
# bore_listfiles() and bore_tags(); this script handles the sources and the
# popup.  See :BorePick in plugin/borepick.vim and the BVIM README.
# Last Change:	2026 Dec 19

def SetHighlights()
  # matches and the typed text: subtle, readable on the selected line too
  highlight default BorePickMatch term=bold,underline cterm=bold,underline gui=bold,underline
  highlight default BorePickQuery term=bold cterm=bold gui=bold
  highlight default link BorePickPrompt Question
  highlight default link BorePickMarker Special
  highlight default BorePickPromptCursor term=reverse cterm=reverse gui=reverse
  highlight default link BorePickInfo Comment
  highlight default link BorePickPreviewLine CursorLine
  SetSelectedHighlight()
  highlight default link BorePickKind Type
  # like the file name of a C #include (cIncluded -> cString -> String)
  highlight default link BorePickFile String
  highlight default link BorePickLineNr LineNr
  # the popups use the normal background instead of Pmenu
  highlight default link BorePickNormal Normal
  highlight default link BorePickBorder Normal
enddef

# The selected row is drawn with CursorLine mapped to BorePickSelected by
# 'winhighlight', so BorePickSelected cannot link to CursorLine (that would
# map to itself).  Copy the attributes of CursorLine instead, unless the user
# defined the group.
var selected_copy: list<dict<any>> = []
def SetSelectedHighlight()
  var cur = hlget('BorePickSelected')
  if !empty(cur) && !get(cur[0], 'cleared', false) && cur != selected_copy
    return
  endif
  var d = hlget('CursorLine', true)->get(0, {})->copy()
  for k in ['id', 'linksto', 'cleared', 'default']
    if d->has_key(k)
      d->remove(k)
    endif
  endfor
  d.name = 'BorePickSelected'
  hlset([{name: 'BorePickSelected', cleared: true}, d])
  selected_copy = hlget('BorePickSelected')
enddef

SetHighlights()

augroup BorePickHighlights
  autocmd!
  autocmd ColorScheme * SetHighlights()
augroup END

const default_cycle = ['bore', 'mru', 'files', 'buffers', 'lines', 'buftags',
  'tags', 'quickfix']
const all_sources = default_cycle + ['tjump', 'rtp', 'cmd']
const default_ignore = ['.git', '.svn', '.hg', '.vs', 'node_modules',
  '__pycache__', 'Intermediate', 'Binaries', 'DerivedDataCache', 'Saved']
const ft_by_ext = {
  c: 'c', h: 'cpp', hh: 'cpp', hpp: 'cpp', hxx: 'cpp', inl: 'cpp', cpp: 'cpp',
  cc: 'cpp', cxx: 'cpp', ipp: 'cpp', cs: 'cs', py: 'python', vim: 'vim',
  lua: 'lua', js: 'javascript', ts: 'typescript', json: 'json',
  md: 'markdown', xml: 'xml', ini: 'dosini', bat: 'dosbatch', cmd: 'dosbatch',
  ps1: 'ps1', sh: 'sh', java: 'java', go: 'go', rs: 'rust', txt: 'text',
  usf: 'hlsl', ush: 'hlsl', hlsl: 'hlsl', glsl: 'glsl', cmake: 'cmake',
  yaml: 'yaml', yml: 'yaml', toml: 'toml', html: 'html', css: 'css',
}

var state: dict<any> = {}
var last: dict<any> = {source: '', arg: '', query: ''}
var files_cache: dict<list<string>> = {}
var mru_saved: list<string> = []
var mru_loaded = false

def Opt(name: string, default: any): any
  return get(g:, 'borepick_' .. name, default)
enddef

# ---------------------------------------------------------------------------
# MRU

def MruFile(): string
  var tmp = exists('$TMP') ? $TMP : exists('$TEMP') ? $TEMP : expand('~')
  return Opt('cache_dir', tmp .. '/borepick') .. '/mru.txt'
enddef

def MruMerge(a: list<string>, b: list<string>): list<string>
  var seen: dict<bool> = {}
  var out: list<string> = []
  var max = Opt('mru_max', 1000)
  for f in a + b
    var k = tolower(f)
    if f == '' || has_key(seen, k)
      continue
    endif
    seen[k] = true
    add(out, f)
    if len(out) >= max
      break
    endif
  endfor
  return out
enddef

def MruLoad()
  if mru_loaded
    return
  endif
  mru_loaded = true
  var f = MruFile()
  if filereadable(f)
    mru_saved = readfile(f)
    return
  endif
  # first use: start from v:oldfiles
  mru_saved = copy(v:oldfiles)
enddef

export def Mru(): list<string>
  MruLoad()
  return MruMerge(get(g:, 'borepick_mru_session', []), mru_saved)
enddef

export def MruSave()
  var session: list<string> = get(g:, 'borepick_mru_session', [])
  if empty(session)
    return
  endif
  MruLoad()
  var f = MruFile()
  var dir = fnamemodify(f, ':h')
  if !isdirectory(dir)
    mkdir(dir, 'p')
  endif
  # merge with what other instances saved in the meantime
  var saved = filereadable(f) ? readfile(f) : mru_saved
  writefile(MruMerge(session, saved), f)
enddef

# ---------------------------------------------------------------------------
# Sources
#
# InitSource() sets in "state":
#   title    popup title
#   native   function(query, limit) returning the matches (kept in "items"),
#            for sources that filter natively; otherwise:
#   lines    list of strings to filter with bore_filterlist()
#   rank     'path' (rank as paths), 'text' or 'none' (keep the order)
#   Make     function(index) returning the entry for items[index] or
#            lines[index], called by Entry() for matches when they are shown
#   Layout   optional function(count), called before Make() is used for the
#            first "count" entries
#   message  text to show when there are no entries
# An entry is a dict with "text" and the location: "file", "bufnr", "lnum",
# "pattern" (tag search command), "tag" (tag name) or "qfnr".

def TagFiles(): list<string>
  return tagfiles()->mapnew((_, f) => fnamemodify(f, ':p'))
enddef

def Rel(path: string): string
  return fnamemodify(path, ':~:.')
enddef

# taglist() gives "line" as a string and the scope as e.g. "class": "Foo".
def TagLine(t: dict<any>): number
  var l = get(t, 'line', 0)
  return type(l) == v:t_number ? l : str2nr(l)
enddef

def TagScope(t: dict<any>): string
  if has_key(t, 'scope')
    return substitute(t.scope, '^\w\+:', '', '')
  endif
  for k in ['class', 'struct', 'namespace', 'enum', 'union', 'interface']
    if has_key(t, k)
      return t[k]
    endif
  endfor
  return ''
enddef

# Tag display, see FormatTags():  kind  display name  file:line

const kind_names = {
  c: 'class', d: 'macro', e: 'enumerator', f: 'function', g: 'enum',
  h: 'header', l: 'local', m: 'member', n: 'namespace', p: 'declaration',
  s: 'struct', t: 'typedef', u: 'union', v: 'variable', x: 'extern',
  z: 'parameter', L: 'label', D: 'macroparam', F: 'file', a: 'function',
}
const cs_kind_names = {E: 'event', i: 'interface', p: 'property', P: 'property'}

def IsCs(t: dict<any>): bool
  return t.filename =~? '\.cs$'
enddef

def KindLabel(t: dict<any>): string
  var kind = get(t, 'kind', '')
  if strlen(kind) != 1 || !Opt('kind_names', true)
    return kind
  endif
  if IsCs(t) && has_key(cs_kind_names, kind)
    return cs_kind_names[kind]
  endif
  return get(kind_names, kind, kind)
enddef

# The source line of the tag, from its search command.
def ShortCmd(t: dict<any>): string
  return substitute(get(t, 'cmd', ''), '\v^(/\^|\?\^|/|\?)?\s*(.{-})\s*(\$/|\$\?|/|\?)?$', '\2', '')
enddef

def CleanType(s: string): string
  # "int * &" -> "int*&", "TArray<int >" -> "TArray<int>"
  return s->substitute('\s*\([&*]\)', '\1', 'g')->substitute(' >', '>', 'g')
enddef

# "ReturnType Scope::Name(Type a, Type b)", or the source line for a type.
def DisplayName(t: dict<any>): string
  var kind = get(t, 'kind', '')
  if index(['c', 's', 'u', 'g', 'class', 'struct', 'union', 'enum'], kind) >= 0
      && get(t, 'cmd', '') !~ '^\d\+$'
    var src = ShortCmd(t)
    if src != ''
      return substitute(src, '\s\+', ' ', 'g')
    endif
  endif
  var result = t.name
  var scope = TagScope(t)->substitute('__anon\x\+', '<anon>', 'g')
  var seps: list<string> = Opt('scope_separators', ['::', '.'])
  # not when the name is qualified already, e.g. "Scope::Name"
  if scope != '' && scope != '<anon>'
      && seps->indexof((_, s) => stridx(result, scope .. s) == 0) < 0
    var sep = IsCs(t) ? '.' : seps[0]
    for s in seps
      if stridx(scope, s) >= 0 || stridx(result, s) >= 0
        sep = s
        break
      endif
    endfor
    result = scope .. sep .. result
  endif
  if has_key(t, 'typeref')
    result = CleanType(substitute(t.typeref, '^\w\+:', '', '')) .. ' ' .. result
  endif
  if has_key(t, 'signature')
    result ..= CleanType(substitute(t.signature, ',\ze\S', ', ', 'g'))
  endif
  return result
enddef

# Shorten a function by collapsing the last parameters to ", .." and then
# "(..)", finally cut the end.
def TruncateParams(str: string, width: number): string
  var line = str
  while strlen(line) > width
    var stripped = substitute(line, ',\s*\.\.[^)]*\ze)[^(]*$', '', '')
    var shortened = substitute(stripped, ',\s*[^,)]*\ze)[^(]*$', ', ..', '')
    if shortened ==# line
      break
    endif
    line = shortened
  endwhile
  if strlen(line) > width
    line = substitute(line, '([^)]*)', '(..)', '')
  endif
  if strlen(line) > width
    line = strpart(line, 0, width - 2) .. '..'
  endif
  return line
enddef

# Shorten a path keeping the start and, most of all, the file name.
def TruncatePath(str: string, width: number): string
  var len = strlen(str)
  if len <= width
    return str
  endif
  var head = (width - 2) / 4
  return strpart(str, 0, head) .. '..' .. strpart(str, len - (width - 2 - head))
enddef

def Pad(s: string, width: number): string
  return s .. repeat(' ', width - strdisplaywidth(s))
enddef

# Column width for "strs": the longest, but a few very long ones (10%) are
# shortened when that makes the column much narrower.
def Wide(strs: list<string>): number
  var lens = strs->mapnew((_, s) => strlen(s))->sort('n')
  if empty(lens)
    return 1
  endif
  var longest = lens[-1]
  var most = lens[len(lens) * 9 / 10]
  return longest > most + 20 ? max([most, 20]) : max([longest, 1])
enddef

# The shown columns of a tag: the kind, the line number (without the file),
# the name and the file (with the file).
def TagParts(t: dict<any>, with_file: bool): list<string>
  var lnum = TagLine(t) > 0 ? string(TagLine(t)) : ''
  return [KindLabel(t), with_file ? '' : lnum, DisplayName(t),
    with_file ? Rel(t.filename) .. (lnum == '' ? '' : ':' .. lnum) : '']
enddef

# The column widths for the TagParts() of tags, for a popup line of "width"
# characters.  Sets state.cols for the column highlighting.
def TagWidths(parts: list<list<string>>, with_file: bool, width: number): dict<number>
  var kw = max(parts->mapnew((_, p) => strlen(p[0])) + [1])
  var lw = with_file ? 0 : max(parts->mapnew((_, p) => strlen(p[1])) + [1])
  var nmax = max(parts->mapnew((_, p) => strlen(p[2])) + [1])
  var fmax = with_file ? max(parts->mapnew((_, p) => strlen(p[3])) + [1]) : 0

  # gutter, kind, two spaces, [line number, two spaces,] name, two spaces, file
  var avail = max([40, width - 1 - kw - 2 - (with_file ? 2 : lw + 2)])
  var nw = nmax
  var fw = fmax
  if !with_file
    nw = min([nmax, avail])
  elseif nmax + fmax > avail
    # the file gets what the names leave, ignoring a few very long names,
    # but at least a third
    fw = min([fmax, max([avail - Wide(parts->mapnew((_, p) => p[2])), avail / 3])])
    nw = min([nmax, avail - fw])
  endif

  state.cols = {kind: [2, 2 + kw], file: with_file ? 2 + kw + 2 + nw + 2 : 0,
    lnum: with_file ? [] : [2 + kw + 2, 2 + kw + 2 + lw]}
  return {kind: kw, lnum: lw, name: nw, file: fw}
enddef

# Format the TagParts() of a tag in columns with the TagWidths().
def FormatTag(p: list<string>, w: dict<number>): string
  var name = strlen(p[2]) > w.name ? TruncateParams(p[2], w.name) : p[2]
  var line = Pad(p[0], w.kind) .. '  '
  if w.file > 0
    return line .. Pad(name, w.name) .. '  ' .. TruncatePath(p[3], w.file)
  endif
  return line .. repeat(' ', w.lnum - strlen(p[1])) .. p[1] .. '  ' .. name
enddef

# Format tags in aligned columns for a popup line of "width" characters.
def FormatTags(tags: list<dict<any>>, with_file: bool, width: number): list<string>
  var parts = tags->mapnew((_, t) => TagParts(t, with_file))
  var widths = TagWidths(parts, with_file, width)
  return parts->mapnew((_, p) => FormatTag(p, widths))
enddef

# The text to filter a tag on: all the shown columns, not shortened.
def TagFilterText(t: dict<any>, with_file: bool): string
  return join(TagParts(t, with_file), '  ')
enddef

def TagEntry(t: dict<any>, text: string): dict<any>
  return {
    text: text,
    file: fnamemodify(t.filename, ':p'),
    lnum: TagLine(t),
    pattern: get(t, 'cmd', ''),
    tag: t.name,
  }
enddef

# Put definitions before declarations (C/C++ prototypes and externs).
def PreferDefinitions(tags: list<dict<any>>): list<dict<any>>
  if !Opt('prefer_definitions', true)
    return tags
  endif
  return tags->sort((a, b) => IsDecl(a) - IsDecl(b))
enddef

def IsDecl(t: dict<any>): number
  var kind = get(t, 'kind', '')
  return (kind == 'p' || kind == 'x' || kind == 'prototype') && !IsCs(t) ? 1 : 0
enddef

def SetList(lines: list<string>, rank: string, Make: func(number): dict<any>)
  state.lines = lines
  state.rank = rank
  state.Make = Make
enddef

def InitBore(arg: string): bool
  var root = bore_filter('', 1).root
  state.title = 'Bore ' .. root
  state.native = (q: string, limit: number): list<any> => {
    var r = bore_filter(q, limit)
    state.total = r.total
    return r.items
  }
  state.Make = (i) => ({text: state.items[i], file: root .. state.items[i]})
  if root == ''
    state.message = 'No solution loaded, use :boresln'
  endif
  return true
enddef

def InitMru(arg: string): bool
  var cur = tolower(expand('#' .. state.origin_buf .. ':p'))
  var files = Mru()->filter((_, f) => tolower(f) != cur)
  var lines = files->mapnew((_, f) => Rel(f))
  state.title = 'MRU'
  SetList(lines, 'none', (i) => ({text: lines[i], file: files[i]}))
  return true
enddef

# Directory "dir" as a full path with one trailing backslash.
def DirPath(dir: string): string
  return substitute(tr(fnamemodify(dir, ':p'), '/', '\'), '\\*$', '\\', '')
enddef

# The files below directory "dir" (a DirPath()), relative to it, cached
# until <F5>.
def ListDir(dir: string): list<string>
  if !has_key(files_cache, dir)
    echo 'BorePick: listing ' .. dir .. ' ...'
    redraw
    files_cache[dir] = bore_listfiles(dir, {
      ignore: Opt('ignore_dirs', default_ignore),
      hidden: Opt('hidden', false),
      max: Opt('max_files', 1000000),
    })
    echo ''
  endif
  return files_cache[dir]
enddef

def InitFiles(arg: string): bool
  var dir = DirPath(arg == '' ? getcwd() : arg =~ '^[%#<~$]' ? expand(arg) : arg)
  if !isdirectory(dir)
    echohl ErrorMsg | echo 'BorePick: not a directory: ' .. dir | echohl None
    return false
  endif
  var lines = ListDir(dir)
  state.title = 'Files ' .. fnamemodify(dir, ':~')
  state.arg = dir
  state.dirs = [dir]
  SetList(lines, 'path', (i) => ({text: lines[i], file: dir .. lines[i]}))
  return true
enddef

# The files in the 'runtimepath' directories, a directory inside another
# one (e.g. "after") is listed only once.
def InitRtp(arg: string): bool
  var dirs = split(&runtimepath, ',')->map((_, d) => DirPath(expand(d)))
    ->filter((_, d) => isdirectory(d))
  dirs = dirs->copy()->filter((i, d) => index(dirs, d) == i
    && dirs->indexof((_, o) => o != d && stridx(d, o) == 0) < 0)
  var files: list<string> = []
  for d in dirs
    var prefix = fnamemodify(d, ':~')
    files += ListDir(d)->mapnew((_, f) => prefix .. f)
  endfor
  state.title = 'Runtimepath'
  state.dirs = dirs
  SetList(files, 'path', (i) => ({text: files[i], file: expand(files[i])}))
  return true
enddef

# The list of borepick#Pick().
var pick: dict<any> = {}

# A list of files given by a script, see borepick#Pick(), or the output of a
# shell command for ":BorePick cmd {command}".
def InitList(arg: string): bool
  var p = state.source == 'cmd' ? {cmd: arg} : pick
  if !has_key(p, 'lines') && get(p, 'cmd', '') == ''
    echohl ErrorMsg | echo 'BorePick: nothing to pick' | echohl None
    return false
  endif
  var lines: list<string> = has_key(p, 'lines') ? p.lines
    : systemlist(p.cmd)->map((_, l) => trim(l, "\r", 2))->filter((_, l) => l != '')
  var root = DirPath(get(p, 'root', getcwd()))
  state.title = get(p, 'title', has_key(p, 'cmd') ? p.cmd : 'List')
  state.message = get(p, 'message', 'No matches')
  SetList(lines, get(p, 'rank', 'path'), (i) => ({text: lines[i],
    file: lines[i] =~ '^\a:[\\/]\|^[\\/]\{2}' ? lines[i] : root .. lines[i]}))
  return true
enddef

# Pick from a list of files, "opts" has:
#   lines    the file names, relative to "root" or full paths
#   cmd      a shell command whose output lines are used instead
#   root     the directory of relative names, default the current directory
#   title    the popup title
#   message  text to show when there are no entries
#   rank     'path' (default, file name matches first) or 'none' (keep the
#            order of the list)
# <F5> runs "cmd" again.
export def Pick(opts: dict<any>)
  pick = copy(opts)
  Open('list')
enddef

def InitBuffers(arg: string): bool
  var infos = getbufinfo({buflisted: 1})
    ->filter((_, b) => b.bufnr != state.origin_buf)
    ->sort((a, b) => b.lastused - a.lastused)
  var lines = infos->mapnew((_, b) => printf('%3d %s %s', b.bufnr,
    b.changed ? '+' : ' ', b.name == '' ? '[No Name]' : Rel(b.name)))
  state.title = 'Buffers'
  SetList(lines, 'none', (i) => ({text: lines[i], bufnr: infos[i].bufnr,
    file: infos[i].name}))
  return true
enddef

# Tabs as spaces, so the indent does not depend on where the text is shown.
def ExpandTabs(l: string, ts: number): string
  if stridx(l, "\t") < 0 || ts <= 0
    return l
  endif
  var parts = split(l, "\t", true)
  var out = parts[0]
  var col = strdisplaywidth(out)
  for p in parts[1 :]
    var pad = ts - col % ts
    out ..= repeat(' ', pad) .. p
    col += pad + strdisplaywidth(p)
  endfor
  return out
enddef

def InitLines(arg: string): bool
  var buf = state.origin_buf
  var content = getbufline(buf, 1, '$')
  var w = len(string(len(content)))
  var ts = getbufvar(buf, '&tabstop')
  var lines = content->mapnew((i, l) => printf('%*d  %s', w, i + 1, ExpandTabs(l, ts)))
  var file = expand('#' .. buf .. ':p')
  state.title = 'Lines ' .. expand('#' .. buf .. ':t')
  state.topdown = true
  state.in_buffer = true
  SetList(lines, 'none', (i) => ({text: lines[i], bufnr: buf, lnum: i + 1,
    file: file}))
  return true
enddef

# Tags of buffer "buf" from ctags, so that they match the current text.  A
# modified buffer is written to a temp file with the same extension.  The
# tags are written to a temp tags file and read with bore_tags().
def CtagsBuffer(buf: number): list<dict<any>>
  var file = expand('#' .. buf .. ':p')
  if !executable('ctags') || file == ''
    return []
  endif
  var src = file
  var tmp = ''
  if getbufvar(buf, '&modified') || !filereadable(file)
    tmp = tempname() .. '.' .. fnamemodify(file, ':e')
    writefile(getbufline(buf, 1, '$'), tmp)
    src = tmp
  endif
  var tags_file = tempname()
  # Universal Ctags on Windows silently skips a file given with backslashes
  system('ctags -f ' .. shellescape(tr(tags_file, '\', '/'))
    .. ' --sort=no --fields=+nS --extras=-anonymous '
    .. Opt('buftags_ctags_options', '') .. ' ' .. shellescape(tr(src, '\', '/')))
  var tags: list<dict<any>> = v:shell_error != 0 || !filereadable(tags_file) ? []
    : bore_tags('', {files: [tags_file], limit: 1000000, cache: false}).items
  delete(tags_file)
  if tmp != ''
    delete(tmp)
  endif
  return tags->map((_, t) => extend(t, {filename: file}))
enddef

def InitBufTags(arg: string): bool
  var buf = state.origin_buf
  var file = expand('#' .. buf .. ':p')
  var tags = Opt('buftags_ctags', true) ? CtagsBuffer(buf) : []
  if empty(tags)
    # no ctags: the tags of this file in the tags files
    var tf = TagFiles()
    tags = empty(tf) ? [] : bore_tags('', {files: tf, file: file, limit: 100000}).items
  endif
  # top to bottom, like the file
  tags = tags->sort((a, b) => TagLine(a) - TagLine(b))
  # filter on the whole columns, show them formatted
  var shown = FormatTags(tags, false, state.width)
  state.title = 'Tags ' .. fnamemodify(file, ':t')
  state.topdown = true
  state.in_buffer = true
  state.message = 'No tags for this file'
  SetList(tags->mapnew((_, t) => TagFilterText(t, false)), 'none',
    (i) => TagEntry(tags[i], shown[i]))
  return true
enddef

def InitTags(arg: string): bool
  var tf = TagFiles()
  state.title = 'Tags'
  if empty(tf)
    state.message = "No tags file, see 'tags'"
    SetList([], 'none', (i) => ({}))
    return true
  endif
  echo 'BorePick: reading tags ...'
  redraw
  var names = Opt('kind_names', true)
  var opts = {files: tf, kinds: names ? kind_names : {}, cs_kinds: names ? cs_kind_names : {}}
  state.native = (q: string, limit: number): list<any> => {
    var r = bore_tags(substitute(q, '::', ' ', 'g'), extend({limit: limit}, opts))
    state.total = r.total
    return r.items
  }
  # Formatting all listed tags takes much longer than finding them: format
  # only the tags that were shown, the columns fit those.
  state.Layout = (n: number) => {
    var done = len(state.parts)
    if n > done
      state.parts += state.items[done : n - 1]->mapnew((_, t) => TagParts(t, true))
      state.widths = TagWidths(state.parts, true, state.width)
    endif
  }
  state.Make = (i) => TagEntry(state.items[i], FormatTag(state.parts[i], state.widths))
  return true
enddef

# Tags matching "arg" or the word under the cursor.  "/pattern" is a regular
# expression, like for :tag.
def InitTjump(arg: string): bool
  var word = arg == '' ? expand('<cword>') : arg
  if word == ''
    return false
  endif
  var expr = word =~ '^/' ? strpart(word, 1) : '^' .. escape(word, '\.*[]~$^') .. '$'
  # with the buffer name the order is like :tselect, current file first
  var tags = PreferDefinitions(taglist(expr, expand('#' .. state.origin_buf .. ':p')))
  # ctags keeps CR characters in multi-line signatures of CR-LF files,
  # bore_tags() removes them, taglist() does not
  for t in tags
    for k in ['cmd', 'signature', 'typeref']
      if has_key(t, k) && stridx(t[k], "\r") >= 0
        t[k] = substitute(t[k], '\r', '', 'g')
      endif
    endfor
  endfor
  if empty(tags)
    echohl ErrorMsg | echo 'BorePick: tag not found: ' .. word | echohl None
    return false
  endif
  if len(tags) == 1 && Opt('tjump_only_silent', true)
    Jump(TagEntry(tags[0], ''), 'edit')
    return false
  endif
  # filter on the whole columns, show them formatted
  var shown = FormatTags(tags, true, state.width)
  state.title = 'Tjump ' .. word
  SetList(tags->mapnew((_, t) => TagFilterText(t, true)), 'none',
    (i) => TagEntry(tags[i], shown[i]))
  return true
enddef

# Shorten "text" to "width" characters, keeping the character at index "col"
# (the match) visible.
def TruncateAround(text: string, col: number, width: number): string
  var len = strchars(text)
  if len <= width
    return text
  endif
  if col < width - 4
    return strcharpart(text, 0, width - 2) .. '..'
  endif
  # show the match about a third from the left
  var start = min([col - width / 3, len - (width - 2)])
  var tail = start + width - 2 < len
  return '..' .. strcharpart(text, start, width - (tail ? 4 : 2)) .. (tail ? '..' : '')
enddef

# Format quickfix items like the tags: the text, with the match kept visible,
# and "file:line" on the right, shortened in the middle.
def FormatQuickfix(items: list<dict<any>>, width: number): list<string>
  var texts: list<string> = []
  var cols: list<number> = []
  for it in items
    var text = substitute(it.text, '\t', ' ', 'g')
    var lead = strchars(matchstr(text, '^\s*'))
    var col = it.col > 0 ? charidx(text, min([it.col - 1, strlen(text) - 1])) : 0
    add(texts, trim(text, ' ', 1))
    add(cols, max([0, col - lead]))
  endfor
  var files = items->mapnew((_, it) => (it.bufnr > 0 ? Rel(fnamemodify(bufname(it.bufnr), ':p')) : '')
    .. (it.lnum > 0 ? ':' .. it.lnum : ''))

  # gutter, text, two spaces, file
  var avail = max([40, width - 1 - 2])
  var tmax = max(texts->mapnew((_, s) => strchars(s)) + [1])
  var fmax = max(files->mapnew((_, s) => strlen(s)) + [1])
  var tw = tmax
  var fw = fmax
  if tmax + fmax > avail
    # the file gets what the texts leave, but at least a third
    fw = min([fmax, max([avail - Wide(texts), avail / 3])])
    tw = min([tmax, avail - fw])
  endif
  state.cols = {file: 2 + tw + 2}
  return range(len(items))->mapnew((_, i) =>
    Pad(TruncateAround(texts[i], cols[i], tw), tw) .. '  ' .. TruncatePath(files[i], fw))
enddef

def InitQuickfix(arg: string): bool
  var items = getqflist()
  # filter on the whole text and file name, show it formatted
  var lines = items->mapnew((_, it) => trim(substitute(it.text, '\t', ' ', 'g')) .. '  '
    .. (it.bufnr > 0 ? Rel(fnamemodify(bufname(it.bufnr), ':p')) : '')
    .. (it.lnum > 0 ? ':' .. it.lnum : ''))
  var shown = FormatQuickfix(items, state.width)
  state.title = 'Quickfix ' .. getqflist({title: 0}).title
  state.message = 'The quickfix list is empty'
  SetList(lines, 'none', (i) => ({text: shown[i], qfnr: i + 1,
    file: items[i].bufnr > 0 ? fnamemodify(bufname(items[i].bufnr), ':p') : '',
    lnum: items[i].lnum}))
  return true
enddef

var inits: dict<func(string): bool> = {}

def InitSource(name: string, arg: string): bool
  state.source = name
  state.arg = arg
  state.message = 'No matches'
  state.lines = []
  state.idx = []
  state.items = []
  state.rank = 'none'
  state.cols = {}
  state.topdown = false
  # the current buffer shows the entries, no preview
  state.in_buffer = false
  state.dirs = []
  state.total = 0
  state.parts = []
  for k in ['native', 'Layout']
    if has_key(state, k)
      remove(state, k)
    endif
  endfor
  return inits[name](arg)
enddef

# The most matches listed by bore_filterlist() when it keeps the order: all.
const all_matches = 0x7fffffff
# The most entries for <C-q> and <C-a> when nothing is marked.
const all_max = 100000

# Filter the source with "query".  Ranked results are limited to the best
# 'limit', otherwise all matches are listed, e.g. all lines of a buffer.
# Only the indexes are kept, Entry() makes an entry when it is shown.
def Filter(query: string)
  if has_key(state, 'native')
    state.items = state.native(query, Opt('limit', 500))
    state.parts = []
    return
  endif
  if AllListed()
    state.idx = []
    state.total = len(state.lines)
    return
  endif
  var sorted = state.rank != 'none'
  var r = bore_filterlist(state.lines, query, {
    limit: sorted ? Opt('limit', 500) : all_matches,
    path: state.rank == 'path', sort: sorted})
  state.idx = r.idx
  state.total = r.total
enddef

# The number of listed entries.
def Count(): number
  return has_key(state, 'native') ? len(state.items)
    : AllListed() ? state.total : len(state.idx)
enddef

# Listed entry "k", made when it is needed.
def Entry(k: number): dict<any>
  var i = has_key(state, 'native') || AllListed() ? k : state.idx[k]
  if has_key(state, 'Layout')
    LayoutRows(k + 1)
  endif
  return state.Make(i)
enddef

# Call Layout() for the first "count" entries, rounded up to whole pages: the
# columns do not move for every line when scrolling.
def LayoutRows(count: number)
  var rows = max([1, state.height - 1])
  state.Layout(min([(count + rows - 1) / rows * rows, len(state.items)]))
enddef

# Without a query an unranked source lists everything in order, then there
# are no indexes.
def AllListed(): bool
  return state.query == '' && state.rank == 'none'
enddef

# All entries matching the query, not only the listed best ones.
def AllEntries(): list<dict<any>>
  var n = min([state.total, all_max])
  if n > Count()
    if has_key(state, 'native')
      # Make() uses the members of "state", put the listed ones back after it
      var saved = copy(state)
      state.items = state.native(state.query, n)
      state.parts = []
      if has_key(state, 'Layout')
        state.Layout(n)
      endif
      var all = range(len(state.items))->mapnew((_, i) => state.Make(i))
      state = saved
      return all
    endif
    return bore_filterlist(state.lines, state.query, {limit: n,
      path: state.rank == 'path', sort: true}).idx
      ->mapnew((_, i) => state.Make(i))
  endif
  if has_key(state, 'Layout')
    LayoutRows(Count())
  endif
  return range(Count())->mapnew((_, k) => Entry(k))
enddef

# ---------------------------------------------------------------------------
# Jumping

def FindBuf(file: string): number
  if file == ''
    return -1
  endif
  var nr = bufnr(file)
  if nr > 0 && fnamemodify(bufname(nr), ':p') ==? file
    return nr
  endif
  for b in getbufinfo()
    if b.name ==? file
      return b.bufnr
    endif
  endfor
  return -1
enddef

# Position the cursor with a tags search command, like :tag does.
def TagSearch(cmd: string, lnum: number, name: string)
  if cmd =~ '^\d\+$'
    cursor(str2nr(cmd), 1)
  else
    var m = matchlist(cmd, '^\([/?]\)\(.*\)\1$')
    if empty(m)
      m = matchlist(cmd, '^\([/?]\)\(.*\)$')
    endif
    var found = 0
    if !empty(m)
      var pat = m[2]
      var start = pat[0] == '^'
      if start
        pat = pat[1 :]
      endif
      var endanchor = pat =~ '\$$' && pat !~ '\\\$$'
      if endanchor
        pat = pat[: -2]
      endif
      pat = substitute(pat, '\\\([\\/?]\)', '\1', 'g')
      var vpat = '\V' .. (start ? '\^' : '') .. escape(pat, '\') .. (endanchor ? '\$' : '')
      if lnum > 0 && lnum <= line('$') && getline(lnum) =~ vpat
        found = lnum
      else
        cursor(1, 1)
        found = search(vpat, 'cW')
      endif
    endif
    if found == 0
      found = lnum > 0 ? lnum : line('.')
    endif
    cursor(found, 1)
  endif
  var col = stridx(getline('.'), name)
  if name != '' && col >= 0
    cursor(line('.'), col + 1)
  endif
enddef

def Jump(e: dict<any>, cmd: string)
  if empty(e)
    return
  endif
  if has_key(e, 'qfnr')
    if cmd != 'edit'
      execute {split: 'split', vsplit: 'vsplit', tabedit: 'tab split'}[cmd]
    endif
    execute 'cc' e.qfnr
    execute 'normal! ' .. Opt('after_jump', 'zvzz')
    return
  endif

  var from = getpos('.')
  from[0] = bufnr()
  var file = get(e, 'file', '')
  var nr = get(e, 'bufnr', 0)
  if nr <= 0
    nr = FindBuf(file)
  endif
  normal! m'
  if cmd == 'edit'
    if nr > 0 && nr != bufnr()
      var wins = win_findbuf(nr)
      if !empty(wins) && Opt('switch_window', true)
        win_gotoid(wins[0])
      else
        execute 'buffer' nr
      endif
    elseif nr <= 0
      execute 'edit' fnameescape(file)
    endif
  elseif nr > 0
    execute {split: 'sbuffer', vsplit: 'vertical sbuffer', tabedit: 'tab sbuffer'}[cmd] nr
  else
    execute cmd fnameescape(file)
  endif

  var lnum = get(e, 'lnum', 0)
  if has_key(e, 'tag')
    TagSearch(get(e, 'pattern', ''), lnum, e.tag)
    # make CTRL-T go back
    settagstack(win_getid(), {items: [{bufnr: from[0], from: from,
      tagname: e.tag}]}, 't')
  elseif lnum > 0
    cursor(lnum, 1)
    var term = get(split(get(state, 'query', last.query)), 0, '')
    if term != '' && has_key(e, 'bufnr') && get(e, 'file', '') ==? expand('%:p')
      var case = term =~# '\u' ? '\C' : '\c'
      search(case .. '\V' .. escape(term, '\'), 'cW', lnum)
    endif
  endif
  execute 'normal! ' .. Opt('after_jump', 'zvzz')
enddef

# ---------------------------------------------------------------------------
# Popup

# The cursor stays in the current window while the popup filters the keys.
# In the GUI make it invisible: a thin bar in the background color that does
# not blink.
def HideCursor()
  if !has('gui_running') || !Opt('hide_cursor', true)
    return
  endif
  var bg = synIDattr(synIDtrans(hlID('Normal')), 'bg#', 'gui')
  if bg == ''
    bg = &background == 'dark' ? 'black' : 'white'
  endif
  execute 'highlight BorePickCursor guifg=' .. bg .. ' guibg=' .. bg
  state.guicursor = &guicursor
  set guicursor=a:ver1-BorePickCursor-blinkon0
enddef

def RestoreCursor()
  if has_key(state, 'guicursor')
    &guicursor = state.guicursor
    remove(state, 'guicursor')
  endif
enddef

# The look of both the list and the preview popup.
const popup_style = {
  border: [],
  borderchars: ['─', '│', '─', '│', '╭', '╮', '╯', '╰'],
  wrap: false,
  scrollbar: false,
  highlight: 'BorePickNormal',
  borderhighlight: ['BorePickBorder'],
}

def PopupOptions(): dict<any>
  var height = min([Opt('height', 15), &lines - 4])
  # the whole screen width: the text, one column padding and the border
  var width = &columns - 3
  var opts: dict<any> = extend({
    pos: 'botleft',
    line: &lines - &cmdheight,
    col: 1,
    minwidth: width,
    maxwidth: width,
    minheight: height,
    maxheight: height,
    padding: [0, 1, 0, 0],
    zindex: 200,
  }, popup_style)
  extend(opts, Opt('popup', {}))
  if exists('g:BorePickPopup')
    var user = call(g:BorePickPopup, [])
    if type(user) == v:t_dict
      extend(opts, user)
    endif
  endif
  # required for the popup to work
  extend(opts, {
    cursorline: false,
    mapping: false,
    filtermode: 'a',
    filter: KeyFilter,
    callback: Closed,
  })
  return opts
enddef

export def Open(args: string = '')
  if get(state, 'winid', 0) != 0 && !empty(popup_getpos(state.winid))
    return
  endif
  if !exists('*bore_filterlist')
    echoerr 'BorePick: this Vim was not built with bore support'
    return
  endif

  var name = matchstr(args, '^\S*')
  var arg = trim(args[len(name) :])
  var query = ''
  if name == ''
    # resume the previous picker
    name = last.source == '' ? 'bore' : last.source
    arg = last.arg
    query = last.query
  endif
  if index(all_sources + ['list'], name) < 0
    echohl ErrorMsg | echo 'BorePick: unknown source: ' .. name | echohl None
    return
  endif

  state = {
    query: query,
    sel: 0,
    offset: 0,
    marked: {},
    mark_order: [],
    winid: 0,
    pwinid: 0,
    ptimer: 0,
    pft: '',
    pkey: '',
    preview: Opt('preview', true),
    reverse: Opt('reverse', true),
    marker: Marker(),
    origin_win: win_getid(),
    origin_buf: bufnr(),
    origin_lnum: line('.'),
  }
  # again when e.g. ":hi clear" cleared them without a ColorScheme event
  SetHighlights()
  var opts = PopupOptions()
  state.width = get(opts, 'minwidth', &columns - 3)
  if !InitSource(name, arg)
    state = {}
    return
  endif

  state.height = max([2, get(opts, 'maxheight', 15)])
  state.winid = popup_create([], opts)
  # the selected row: the normal 'cursorline' of the popup window (toggled in
  # Render()), drawn with BorePickSelected instead of CursorLine; the popup
  # 'cursorline' option would use PmenuSel
  win_execute(state.winid, 'setlocal cursorlineopt=line'
    .. ' winhighlight=Normal:BorePickNormal,CursorLine:BorePickSelected')
  state.width = popup_getpos(state.winid).core_width
  HideCursor()
  Refresh()
enddef

def Refresh()
  Filter(state.query)
  state.sel = 0
  state.offset = 0
  if state.topdown && state.query == ''
    # start at the cursor line, e.g. the tag of the current function; the
    # entries are in line order
    var lnum = get(state, 'origin_lnum', 0)
    var lo = 0
    var hi = Count()
    while lo < hi
      var mid = (lo + hi) / 2
      if get(Entry(mid), 'lnum', 0) > lnum
        hi = mid
      else
        lo = mid + 1
      endif
    endwhile
    state.sel = max([0, lo - 1])
    state.offset = max([0, state.sel - (state.height - 1) / 2])
  endif
  Render()
  SchedulePreview()
enddef

# The marker of marked entries, one cell wide.  "▶" needs a font with it or
# font fallback, e.g. 'renderoptions' with DirectX.
def Marker(): string
  # not every build has 'renderoptions'
  var directx = exists('+renderoptions') && eval('&renderoptions') =~ 'directx'
  var m: string = Opt('marker', directx ? '▶' : '*')
  return strdisplaywidth(m) == 1 ? m : '*'
enddef

# The identity of an entry for marking: its location, not the text, which
# depends on the column widths of the listed entries, e.g. for tags.
def Key(e: dict<any>): string
  return printf("%s\t%d\t%d\t%s\t%s\t%d", get(e, 'file', ''), get(e, 'bufnr', 0),
    get(e, 'lnum', 0), get(e, 'tag', ''), get(e, 'pattern', ''), get(e, 'qfnr', 0))
enddef

def Render()
  var winid = state.winid
  var rows = state.height - 1
  var n = Count()
  if state.sel < state.offset
    state.offset = state.sel
  elseif state.sel >= state.offset + rows
    state.offset = state.sel - rows + 1
  endif

  var end = min([state.offset + rows, n])
  if end > 0 && has_key(state, 'Layout')
    LayoutRows(end)
  endif
  var lines = range(state.offset, end - 1)
    ->mapnew((_, k) => Entry(k))
    ->mapnew((_, e) => (has_key(state.marked, Key(e)) ? state.marker : ' ') .. e.text)
  if n == 0
    lines = [' ' .. state.message]
  endif

  var prompt = '>' .. state.query .. ' '
  var info = printf('%d/%d', n, state.total)
  if !empty(state.marked)
    info ..= printf(' (%d marked)', len(state.marked))
  endif
  var gap = max([1, state.width - strdisplaywidth(prompt) - strdisplaywidth(info)])
  var prompt_line = prompt .. repeat(' ', gap) .. info

  var selrow: number
  var promptrow: number
  if state.reverse && state.topdown
    # prompt at the bottom, but the list in its natural order, e.g. lines
    var pad = rows - len(lines)
    lines = repeat([''], pad) + lines + [prompt_line]
    promptrow = rows + 1
    selrow = pad + state.sel - state.offset + 1
  elseif state.reverse
    lines = repeat([''], rows - len(lines)) + reverse(lines) + [prompt_line]
    promptrow = rows + 1
    selrow = rows - (state.sel - state.offset)
  else
    lines = [prompt_line] + lines
    promptrow = 1
    selrow = 2 + state.sel - state.offset
  endif

  popup_settext(winid, lines)
  popup_setoptions(winid, {title: ' ' .. state.title .. ' '})
  win_execute(winid, ':' .. (n > 0 ? selrow : promptrow))
  win_execute(winid, 'setlocal ' .. (n > 0 ? '' : 'no') .. 'cursorline')

  clearmatches(winid)
  matchaddpos('BorePickPrompt', [[promptrow, 1, 1]], 10, -1, {window: winid})
  if state.query != ''
    matchaddpos('BorePickQuery', [[promptrow, 2, strlen(state.query)]], 10, -1,
      {window: winid})
  endif
  matchaddpos('BorePickInfo', [[promptrow, strlen(prompt) + gap + 1, strlen(info)]],
    10, -1, {window: winid})
  # the cursor after the typed text
  matchaddpos('BorePickPromptCursor', [[promptrow, 2 + strlen(state.query), 1]], 10, -1,
    {window: winid})
  # the list rows, not the prompt line
  var rowpat = state.reverse ? '\%<' .. promptrow .. 'l' : '\%>1l'
  matchadd('BorePickMarker', rowpat .. '\_^\V' .. escape(state.marker, '\'), 10,
    -1, {window: winid})
  if n > 0 && !empty(state.cols)
    # the kind, line number and file columns
    if !empty(get(state.cols, 'kind', []))
      matchadd('BorePickKind', rowpat .. '\%>' .. (state.cols.kind[0] - 1) .. 'v\%<'
        .. state.cols.kind[1] .. 'v.', 10, -1, {window: winid})
    endif
    if !empty(get(state.cols, 'lnum', []))
      matchadd('BorePickLineNr', rowpat .. '\%>' .. (state.cols.lnum[0] - 1) .. 'v\%<'
        .. state.cols.lnum[1] .. 'v.', 10, -1, {window: winid})
    endif
    if state.cols.file > 0
      matchadd('BorePickFile', rowpat .. '\%>' .. (state.cols.file - 1) .. 'v.*', 10, -1,
        {window: winid})
    endif
  endif
  var case = state.query =~# '\u' ? '\C' : '\c'
  for term in split(state.query)
    matchadd('BorePickMatch', rowpat .. case .. '\V' .. escape(term, '\'), 11, -1,
      {window: winid})
  endfor
enddef

def Current(): dict<any>
  return Count() == 0 ? {} : Entry(state.sel)
enddef

def Move(delta: number)
  var n = Count()
  if n == 0
    return
  endif
  state.sel = max([0, min([n - 1, state.sel + delta])])
  Render()
  SchedulePreview()
enddef

def ToggleMark()
  var e = Current()
  if empty(e)
    return
  endif
  var k = Key(e)
  if has_key(state.marked, k)
    remove(state.marked, k)
    filter(state.mark_order, (_, m) => m != k)
  else
    state.marked[k] = e
    add(state.mark_order, k)
  endif
enddef

def Targets(): list<dict<any>>
  if empty(state.marked)
    var e = Current()
    return empty(e) ? [] : [e]
  endif
  return state.mark_order->mapnew((_, k) => state.marked[k])
enddef

def Accept(cmd: string)
  var targets = Targets()
  if empty(targets)
    return
  endif
  state.accept = {cmd: cmd, targets: targets}
  popup_close(state.winid, 1)
enddef

def ToQuickfix()
  var targets = empty(state.marked) ? AllEntries() : Targets()
  if empty(targets)
    return
  endif
  var items: list<dict<any>>
  if state.source == 'quickfix'
    var all = getqflist()
    items = targets->mapnew((_, e) => all[e.qfnr - 1])
  else
    items = targets->mapnew((_, e) => ({
      filename: get(e, 'file', ''),
      bufnr: get(e, 'bufnr', 0),
      lnum: get(e, 'lnum', 0),
      pattern: has_key(e, 'tag') && get(e, 'lnum', 0) == 0 ? get(e, 'pattern', '') : '',
      text: e.text,
    }))
  endif
  state.accept = {quickfix: items, title: printf('BorePick %s: %s', state.source, state.query)}
  popup_close(state.winid, 1)
enddef

def Cycle(dir: number)
  var list: list<string> = Opt('cycle', default_cycle)
  var i = index(list, state.source)
  var name = list[(i + dir + len(list)) % len(list)]
  state.marked = {}
  state.mark_order = []
  # InitSource() replaces the members, it does not change them in place
  var saved = copy(state)
  if !InitSource(name, '')
    state = saved
  endif
  Refresh()
enddef

def Reload()
  for d in state.dirs
    if has_key(files_cache, d)
      remove(files_cache, d)
    endif
  endfor
  InitSource(state.source, state.arg)
  Refresh()
enddef

def Closed(winid: number, result: number)
  RestoreCursor()
  ClosePreview()
  timer_stop(state.ptimer)
  last = {source: state.source, arg: state.arg, query: state.query}
  var acc = get(state, 'accept', {})
  if result <= 0 || empty(acc)
    return
  endif
  win_gotoid(state.origin_win)
  if has_key(acc, 'quickfix')
    setqflist([], ' ', {title: acc.title, items: acc.quickfix})
    copen
    return
  endif
  var first = true
  for e in acc.targets
    if first || acc.cmd != 'edit'
      Jump(e, acc.cmd)
    elseif get(e, 'file', '') != ''
      execute 'badd' fnameescape(e.file)
    endif
    first = false
  endfor
enddef

def KeyFilter(winid: number, key: string): bool
  # the index change for moving up on the screen
  var up = state.reverse && !state.topdown ? 1 : -1
  var page = state.height - 1
  var query = state.query
  if key == "\<Esc>" || key == "\<C-c>" || key == "\<C-g>"
    popup_close(winid, -1)
  elseif key == "\<CR>"
    Accept('edit')
  elseif key == "\<C-v>"
    Accept('vsplit')
  elseif key == "\<C-x>" || key == "\<C-s>"
    Accept('split')
  elseif key == "\<C-t>"
    Accept('tabedit')
  elseif key == "\<C-q>"
    ToQuickfix()
  elseif key == "\<Up>" || key == "\<C-k>" || key == "\<C-p>"
    Move(up)
  elseif key == "\<Down>" || key == "\<C-j>" || key == "\<C-n>"
    Move(-up)
  elseif key == "\<PageUp>" || key == "\<C-b>"
    Move(up * page)
  elseif key == "\<PageDown>" || key == "\<C-f>"
    Move(-up * page)
  elseif key == "\<Tab>"
    # mark and go to the next item, like fzf
    ToggleMark()
    Move(1)
  elseif key == "\<S-Tab>"
    ToggleMark()
    Move(-1)
  elseif key == "\<C-z>"
    # mark and stay, like ctrlp
    ToggleMark()
    Render()
  elseif key == "\<C-a>"
    for e in AllEntries()
      var k = Key(e)
      if !has_key(state.marked, k)
        state.marked[k] = e
        add(state.mark_order, k)
      endif
    endfor
    Render()
  elseif key == "\<C-d>"
    state.marked = {}
    state.mark_order = []
    Render()
  elseif key == "\<C-Right>"
    Cycle(1)
  elseif key == "\<C-Left>"
    Cycle(-1)
  elseif key == "\<F5>"
    Reload()
  elseif key == "\<C-_>" || key == "\<C-o>"
    state.preview = !state.preview
    SchedulePreview()
  elseif key == "\<C-r>"
    query ..= expand('<cword>')
  elseif key == "\<S-Insert>"
    query ..= substitute(getreg('*'), '\n.*', '', '')
  elseif key == "\<BS>" || key == "\<C-h>"
    query = strcharpart(query, 0, strchars(query) - 1)
  elseif key == "\<C-u>"
    query = ''
  elseif key == "\<C-w>"
    query = substitute(query, '\S*\s*$', '', '')
  elseif strchars(key) == 1 && key =~ '\p'
    query ..= key
  endif
  if !empty(state) && query !=# state.query
    state.query = query
    Refresh()
  endif
  # the popup is modal, consume every key
  return true
enddef

# ---------------------------------------------------------------------------
# Preview

def ClosePreview()
  if get(state, 'pwinid', 0) != 0
    popup_close(state.pwinid)
    state.pwinid = 0
    state.pft = ''
  endif
enddef

def SchedulePreview()
  timer_stop(state.ptimer)
  if !state.preview || state.in_buffer
    ClosePreview()
    return
  endif
  state.ptimer = timer_start(Opt('preview_delay', 20), (_) => UpdatePreview())
enddef

def DetectFt(file: string, nr: number): string
  if nr > 0 && getbufvar(nr, '&filetype') != ''
    return getbufvar(nr, '&filetype')
  endif
  return get(ft_by_ext, tolower(fnamemodify(file, ':e')), '')
enddef

def UpdatePreview()
  if empty(state) || state.winid == 0 || empty(popup_getpos(state.winid))
    return
  endif
  var e = Current()
  var file = get(e, 'file', '')
  var buf = get(e, 'bufnr', 0)
  if empty(e) || (file == '' && buf <= 0)
    ClosePreview()
    return
  endif

  # place it above the main popup, or below when there is no room
  var pos = popup_getpos(state.winid)
  var above = pos.line - 1
  var below = &lines - &cmdheight - (pos.line + pos.height - 1)
  var height: number
  var opts: dict<any> = {}
  # a third of the screen, with the border
  var max_height = Opt('preview_height', max([1, &lines / 3 - 2]))
  if above >= 6
    height = min([above - 2, max_height])
    opts = {pos: 'botleft', line: pos.line - 1}
  elseif below >= 6
    height = min([below - 2, max_height])
    opts = {pos: 'topleft', line: pos.line + pos.height}
  else
    ClosePreview()
    return
  endif
  # as wide as the main popup, border included
  extend(opts, {col: pos.col, minwidth: pos.width - 2, maxwidth: pos.width - 2,
    minheight: height, maxheight: height})

  # nothing to do when typing keeps the same entry selected
  var pkey = string([file, buf, get(e, 'lnum', 0), opts])
  if pkey == state.pkey && state.pwinid != 0 && !empty(popup_getpos(state.pwinid))
    return
  endif
  state.pkey = pkey

  var lnum = get(e, 'lnum', 0)
  var start = max([1, lnum - height / 3])
  var nr = buf > 0 ? buf : FindBuf(file)
  var lines: list<string>
  if nr > 0 && bufloaded(nr)
    lines = getbufline(nr, start, start + height - 1)
  elseif filereadable(file)
    lines = readfile(file, '', start + height - 1)[start - 1 :]
  else
    lines = ['  (not readable)']
  endif

  var title = ' ' .. (file != '' ? Rel(file) : bufname(nr)) .. (lnum > 0 ? ':' .. lnum : '') .. ' '
  if state.pwinid == 0 || empty(popup_getpos(state.pwinid))
    state.pwinid = popup_create(lines, extend({zindex: 199, title: title},
      popup_style)->extend(opts))
    state.pft = ''
  else
    popup_settext(state.pwinid, lines)
    popup_setoptions(state.pwinid, extend({title: title}, opts))
  endif

  var ft = DetectFt(file, nr)
  if ft != state.pft
    setbufvar(winbufnr(state.pwinid), '&syntax', ft)
    state.pft = ft
  endif
  clearmatches(state.pwinid)
  # only the target line, the typed text is not highlighted in the preview
  if lnum > 0
    matchaddpos('BorePickPreviewLine', [lnum - start + 1], 10, -1,
      {window: state.pwinid})
  endif
enddef

# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# :BoreTags  build a tags file for the solution files with parallel ctags jobs
# and merge the results natively with bore_mergetags().

const default_ctags_options = ['--languages=C,C++,C#,Python,Vim',
  '--c++-kinds=+p', '--extras=-anonymous', '--fields=+nS', '--tag-relative=yes']
const default_ctags_extensions = ['c', 'cc', 'cpp', 'cxx', 'h', 'hh', 'hpp',
  'hxx', 'inl', 'ipp', 'cs', 'py', 'vim']

var build: dict<any> = {}

def BuildCleanup()
  for f in get(build, 'tagfiles', [])
    delete(f)
  endfor
  if has_key(build, 'tmpdir')
    delete(build.tmpdir, 'rf')
  endif
  build = {}
enddef

def BuildMsg(msg: string, hl: string = 'None')
  execute 'echohl' hl
  echomsg 'BoreTags: ' .. msg
  echohl None
enddef

def BuildChunkDone(i: number, status: number)
  if empty(build)
    return
  endif
  build.done += 1
  if status != 0
    add(build.failed, i)
  endif
  echo printf('BoreTags: %d/%d ctags jobs done, %.1f s', build.done,
    len(build.jobs), reltimefloat(reltime(build.start)))
  if build.done == len(build.jobs)
    timer_start(0, (_) => BuildFinish())
  endif
enddef

def BuildFinish()
  if empty(build)
    return
  endif
  if !empty(build.failed)
    BuildMsg(printf('%d ctags jobs failed, the tags file is not changed: %s',
      len(build.failed), join(build.errors[: 4], ' | ')), 'ErrorMsg')
    BuildCleanup()
    return
  endif
  echo printf('BoreTags: merging %d files ...', len(build.tagfiles))
  redraw
  var count = bore_mergetags(build.tagfiles, build.output)
  var secs = reltimefloat(reltime(build.start))
  var output = build.output
  BuildCleanup()
  if count < 0
    BuildMsg('merging failed, the tags file is not changed', 'ErrorMsg')
    return
  endif
  var found = TagFiles()->filter((_, f) => f ==? output)
  if empty(found) && Opt('tags_add', true)
    execute 'set tags^=' .. fnameescape(output)
  endif
  BuildMsg(printf('%d tags written to %s in %.1f s', count, output, secs))
enddef

export def BuildTags(stop: bool = false)
  if !empty(build)
    if stop
      for j in build.jobs
        job_stop(j)
      endfor
      BuildCleanup()
      BuildMsg('stopped')
    else
      BuildMsg('already running, :BoreTags! stops it', 'WarningMsg')
    endif
    return
  elseif stop
    return
  endif

  var ctags = Opt('ctags_command', 'ctags')
  if !executable(ctags)
    BuildMsg(ctags .. ' not found', 'ErrorMsg')
    return
  endif
  var all = bore_filter('', 100000000)
  if all.root == ''
    BuildMsg('no solution loaded, use :boresln', 'ErrorMsg')
    return
  endif
  var root = all.root
  var exts: dict<bool> = {}
  for e in Opt('ctags_extensions', default_ctags_extensions)
    exts[tolower(e)] = true
  endfor
  var files = empty(exts) ? all.items
    : all.items->copy()->filter((_, f) => has_key(exts, tolower(fnamemodify(f, ':e'))))
  if empty(files)
    BuildMsg('no source files in the solution', 'WarningMsg')
    return
  endif

  var cpus = exists('$NUMBER_OF_PROCESSORS') ? str2nr($NUMBER_OF_PROCESSORS) : 8
  var n = min([len(files), Opt('ctags_jobs', min([32, max([1, cpus])]))])
  var options: list<string> = Opt('ctags_options', default_ctags_options)->copy()
  if filereadable(root .. '.ctags')
    add(options, '--options=' .. root .. '.ctags')
  endif

  # spread the files round robin, so that big directories are shared
  var chunks: list<list<string>> = range(n)->mapnew((_, _) => [])
  for i in range(len(files))
    add(chunks[i % n], files[i])
  endfor

  build = {
    output: Opt('tags_file', root .. 'tags'),
    tmpdir: tempname(),
    start: reltime(),
    jobs: [],
    tagfiles: [],
    done: 0,
    failed: [],
    errors: [],
  }
  mkdir(build.tmpdir, 'p')
  for i in range(n)
    var listfile = printf('%s\files_%d.txt', build.tmpdir, i)
    # next to the output, ctags makes the paths relative to the tags file
    var tagfile = printf('%s.part%d', build.output, i)
    writefile(chunks[i], listfile)
    add(build.tagfiles, tagfile)
    var job = job_start([ctags] + options + ['-L', listfile, '-f', tagfile], {
      cwd: root,
      in_io: 'null',
      out_io: 'null',
      err_cb: (_, msg) => {
        if !empty(build) && len(build.errors) < 20
          add(build.errors, msg)
        endif
      },
      exit_cb: (_, status) => BuildChunkDone(i, status),
    })
    if job_status(job) == 'fail'
      for j in build.jobs
        job_stop(j)
      endfor
      BuildCleanup()
      BuildMsg('could not start ' .. ctags, 'ErrorMsg')
      return
    endif
    add(build.jobs, job)
  endfor
  BuildMsg(printf('%d files, %d ctags jobs started', len(files), n))
enddef

export def Complete(arglead: string, cmdline: string, cursorpos: number): list<string>
  var args = split(cmdline[: cursorpos - 1], '\s\+', true)
  if len(args) <= 2
    return all_sources->copy()->filter((_, s) => s =~ '^' .. arglead)
  endif
  if args[1] == 'cmd'
    return getcompletion(arglead, len(args) == 3 ? 'shellcmd' : 'file')
  endif
  if args[1] == 'files'
    return getcompletion(arglead, 'dir')
  endif
  return []
enddef

# At the end, all functions are defined now.
inits = {
  bore: InitBore,
  mru: InitMru,
  files: InitFiles,
  buffers: InitBuffers,
  lines: InitLines,
  buftags: InitBufTags,
  tags: InitTags,
  tjump: InitTjump,
  quickfix: InitQuickfix,
  rtp: InitRtp,
  cmd: InitList,
  list: InitList,
}
