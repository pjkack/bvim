vim9script

# boresticky.vim: sticky scroll for bvim, see autoload/boresticky.vim.
# Last Change:	2026 Dec 19

if !has('bore') || exists('g:loaded_boresticky')
  finish
endif
g:loaded_boresticky = 1

import autoload 'boresticky.vim'

command -bang -nargs=? -complete=customlist,boresticky#Complete BoreSticky boresticky.Command(<q-args>, <bang>false)

g:boresticky_enabled = get(g:, 'boresticky_enabled', 1)

# Two headers on top of each other are no use: context.vim, when installed,
# starts disabled.  Packages are loaded after this script.
if g:boresticky_enabled && !exists('g:context_enabled')
  g:context_enabled = 0
endif

augroup BoreSticky
  autocmd!
  # SafeState is triggered before redrawing whenever Vim is about to wait for a
  # key.  It catches everything without an event of its own, such as opening
  # and closing folds.  The others are for when Vim is not idle, e.g. while
  # scrolling with a key held down, and for windows that are not current.
  autocmd SafeState * boresticky.Update()
  autocmd WinScrolled,WinResized,VimResized * boresticky.Update()
  autocmd CursorMoved,CursorMovedI,TextChanged,TextChangedI * boresticky.Update()
  autocmd BufWinEnter,WinEnter,TabEnter * boresticky.Update()
  autocmd Syntax,FileType * boresticky.Reset(str2nr(expand('<abuf>')))
  autocmd OptionSet tabstop,vartabstop,commentstring boresticky.Reset(0)
  autocmd BufUnload * boresticky.Forget(str2nr(expand('<abuf>')))
augroup END
