vim9script

# borepick.vim: substring filter popups for bvim, see autoload/borepick.vim.
# Last Change:	2026 Dec 06

if !has('bore') || exists('g:loaded_borepick')
  finish
endif
g:loaded_borepick = 1

import autoload 'borepick.vim'

command -nargs=* -complete=customlist,borepick#Complete BorePick borepick.Open(<q-args>)
# Not when the user defined a :BoreTags command already.
if !exists(':BoreTags')
  command -bang BoreTags borepick.BuildTags(<bang>false)
endif

# Keep track of the most recently used files.  This is done here, so that the
# autoload script is only loaded when a picker is used.
g:borepick_mru_session = get(g:, 'borepick_mru_session', [])

def Track()
  if &buftype != ''
    return
  endif
  var name = expand('<afile>:p')
  if name == '' || name =~ '^\a\a\+:'
    return
  endif
  var l: list<string> = g:borepick_mru_session
  var i = index(l, name, 0, true)
  if i == 0
    return
  endif
  if i > 0
    remove(l, i)
  endif
  insert(l, name)
  if len(l) > 1000
    remove(l, 1000, -1)
  endif
enddef

def SaveMru()
  if !empty(g:borepick_mru_session)
    borepick.MruSave()
  endif
enddef

augroup BorePickMru
  autocmd!
  autocmd BufEnter,BufWritePost * Track()
  autocmd VimLeavePre * SaveMru()
augroup END
