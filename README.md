`README.md` for version 9.2 of BVIM: Bore Vi IMproved.

BVIM: gVim 9.2 with Visual Studio extensions
=======================================================

BVIM is a version of gVim which adds a few features which helps working on large Visual Studio projects. The goal is to make all common programming actions take less than 500 ms on a fast machine. It is supported on Windows 7 and above, it builds with Visual Studio 2017 using src/bvim.sln, and it is developed and maintained by Jonas Kjellström and Per-Jonny Käck.

boresln <.sln file | directory>
------------------------------------------------------
Open a solution and build a list of all files that are included in the projects. This must be the first thing done in order to use the other commands. Alternatively a directory can be specified. This will include all files in all sub directories. Opening a git directory will only include files that are already added in the repository, this requires `git` to exist in path.

boreopen
-------------------------------------------------------
Open a help-like window listing all files in the solution. Use `/` to search for the wanted file and press `enter` to open it.
boreopen

boretoggle
-------------------------------------------------------
Cycle between related files in the solution. The order is hardcoded to: cpp cxx c inl hpp hxx h pro asm s ddf

borefind [-i] [-p] [-e ext1,ext2,...,ext9] <string>
-------------------------------------------------------
Do an exact string search through all files in the solution for <string>. At most 100 hits per file is reported and the total hits is capped to 1000. The search is case sensitive by default. Optionally the search can be case insensitive `-i`, restricted to the project of the current buffer `-p`, or limited to a set of file extensions `-e`. The search runs in the background: the progress is shown in the message line and the result is put in the quickfix list when it is done, a new `borefind` cancels a running one. `bore_findpoll()` returns the state of a running search.

boreconfig[!] [configuration|platform]
------------------------------------------------------
Show or set the currently active solution configuration and platform. Used when executing any of the borebuild commands. `boreconfig!` shows a list with all available configurations. Setting the configuration and project uses a string prefix match, so switching between release and debug is as simple as `:borec r` and `:borec d`.

borebuild<sln|proj|projonly|file|info>[!] [project_name | file]
------------------------------------------------------
Build the whole solution `:borebuildsln`, or specified project `:borebuildproj` with or without references `:borebuildprojonly`, or file `:borebuildfile`, using the currently active configuration. Bang `!` will force a rebuild. `:borebuildinfo` will show the status of the current or last build. Requires `msbuild` to exist in path.

boreproj[!] [project_name | file]
------------------------------------------------------
Show or set the currently active project. Only used to set the `g:bore_proj_path` variable, useful for scripting or commands. `boreproj!` shows a list of all available projects. Setting the project uses a string prefix match to save some typing.

ctoggle, ltoggle
------------------------------------------------------
Toggle (as in show or hide) the quickfix list or location list window easily without any complicated vim scripts. This command is easy to use in a key binding like `
nnoremap <silent><F4> :ctoggle<CR>`.

CTRL-W CTRL-m
------------------------------------------------------
Window command to move cursor between the two largest windows.

BorePick [source [arg]]
------------------------------------------------------
A popup that filters a list while typing, with the filtering done in c code. Space separated words must all be substrings, case is ignored unless an upper case character is typed. `:BorePick` without arguments resumes the last picker with its query. Sources:

| source | lists | ranking |
|---|---|---|
| `bore` | files in the loaded solution | file name matches first |
| `mru` | most recently used files, kept in `g:borepick_cache_dir` (default `$TMP/borepick`), started from `v:oldfiles` | MRU order |
| `files [dir]` | files in `dir` (default the current directory) and its subdirectories, listed natively with threads and cached, `<F5>` refreshes | file name matches first |
| `buffers` | listed buffers | last used first |
| `lines` | lines in the current buffer, top to bottom, starting at the cursor line | line order |
| `buftags` | tags in the current buffer with their line number, from `ctags` on its current text (also unsaved changes), else from the tags files; terms also match the kind and line number, e.g. `function Foo` | line order, top to bottom, starting at the cursor |
| `tags` | all tags in the tags files, indexed in memory once (the 2.2M tags of UE5 are indexed with threads in 0.9 s, then a key takes 5-15 ms; terms also match the scope, the kind and the file, `AActor::Begin` and `class AActor` work) | exact name, name prefix, shorter name, then types, definitions, declarations |
| `tjump [name]` | tags matching `name` (default the word under the cursor, `/pattern` for a regexp), jumps directly with one match; terms also match the kind and `file:line` | current file first, definitions before declarations |
| `quickfix` | the quickfix list: the text, shortened around the match column, and `file:line` | list order |
| `rtp` | files in the `'runtimepath'` directories, listed like `files` | file name matches first |
| `cmd {command}` | the file names output by a shell command, e.g. `:BorePick cmd rg --files`, `<F5>` runs it again | file name matches first |

Scripts can pick from their own list of files with `borepick#Pick({'lines': [...]})` (names relative to `'root'`, default the current directory, or full paths) or `borepick#Pick({'cmd': 'shell command'})`, with an optional `'title'`, `'message'` (shown without entries) and `'rank'` (`'path'`, the default, or `'none'` to keep the order). For example ripgrep into the quickfix list and pick from there, and Everything file search:
`command! -nargs=+ Rg execute 'silent grep! '.shellescape(<q-args>, 1).' .' | BorePick quickfix` (with `grepprg=rg\ --vimgrep`; `execute` because `:grep` passes a `|` to the shell, and the `.` because rg reads stdin without a path when it is not a terminal)
`command! -nargs=? Es call borepick#Pick({'title': 'Everything', 'lines': systemlist('es -n 10000 '.<q-args>)})`

The layout: at the bottom of the screen with the prompt on the last line and the best match above it, a preview of the selected file above (not for `lines` and `buftags`, the current buffer shows them). Keys:

| key | action |
|---|---|
| `<CR>`, `<C-v>`, `<C-x>`/`<C-s>`, `<C-t>` | open in the current window (jumps to a window showing it), a vertical split, a split, a tab |
| `<C-k>`/`<C-p>`/`<Up>`, `<C-j>`/`<C-n>`/`<Down>` | move the selection up, down |
| `<C-b>`/`<PageUp>`, `<C-f>`/`<PageDown>` | move a page |
| `<Tab>`, `<S-Tab>`, `<C-z>` | mark and move to the next, the previous item, mark and stay; `<CR>` opens all marked |
| `<C-a>`, `<C-d>` | mark all listed, unmark all |
| `<C-q>` | marked (or all listed) items to the quickfix list |
| `<C-Right>`, `<C-Left>` | next, previous source (`g:borepick_cycle`) |
| `<C-_>` or `<C-o>` | toggle the preview |
| `<C-r>`, `<S-Insert>` | insert the word under the cursor, the clipboard |
| `<BS>`, `<C-w>`, `<C-u>` | delete a character, a word, everything |
| `<F5>` | refresh (list the directory again) |
| `<Esc>`, `<C-c>` | close |

Tags are shown in aligned columns: kind (e.g. `function`, `class`), `ReturnType Scope::Name(Type a, Type b)` or the source line of a type, and `file:line`. Long names are shortened by collapsing the last parameters to `, ..` and long paths keep the file name. Kind, line number and file are highlighted with `BorePickKind`, `BorePickLineNr` and `BorePickFile`.

Tag jumps can be undone with `CTRL-T`. Options: `g:borepick_height` (15), `g:borepick_limit` (500, listed items for ranked sources, the others list all matches), `g:borepick_marker` (`▶` with DirectX `'renderoptions'`, else `*`), `g:borepick_reverse` (1: the prompt at the bottom with the best match above it; 0: the prompt and the best match at the top, all lists top to bottom), `g:borepick_preview` (1), `g:borepick_preview_height` (a third of the screen with the border), `g:borepick_ignore_dirs` (directory names skipped by `files`), `g:borepick_hidden` (0), `g:borepick_mru_max` (1000), `g:borepick_after_jump` (`'zvzz'`), `g:borepick_tjump_only_silent` (1), `g:borepick_prefer_definitions` (1), `g:borepick_kind_names` (1, `function` instead of `f`), `g:borepick_scope_separators` (`['::', '.']`), `g:borepick_buftags_ctags` (1), `g:borepick_buftags_ctags_options`, `g:borepick_hide_cursor` (1), `g:borepick_popup` (a dict of `popup_create()` options) and `g:BorePickPopup` (a function returning one). Highlight groups: `BorePickNormal` and `BorePickBorder` (the popups, default `Normal`), `BorePickSelected` (the selected row, default: the colors of `CursorLine`), `BorePickMatch`, `BorePickPrompt`, `BorePickMarker` (the marker of marked items), `BorePickPromptCursor` (the cursor after the typed text), `BorePickQuery` (the typed text), `BorePickInfo`, `BorePickPreviewLine`, `BorePickKind`, `BorePickLineNr`, `BorePickFile`. Matches are bold and underlined and the file names use the color of C `#include` file names (`String`), they are not highlighted in the preview. Example mappings:
```vim
nnoremap <silent>go    :BorePick bore<CR>
nnoremap <silent><A-h> :BorePick mru<CR>
nnoremap <silent><A-l> :BorePick files<CR>
nnoremap <silent><A-p> :BorePick files %:h<CR>
nnoremap <silent><A-P> :BorePick files %:h:h<CR>
nnoremap <silent><A-b> :BorePick buffers<CR>
nnoremap <silent><A-M> :BorePick lines<CR>
nnoremap <silent><A-m> :BorePick buftags<CR>
nnoremap <silent><A-t> :BorePick tjump<CR>
nnoremap <silent><A-T> :BorePick tags<CR>
nnoremap <silent><A-q> :cclose<CR>:BorePick quickfix<CR>
nnoremap <silent><A-r> :BorePick<CR>
```

BoreTags[!]
------------------------------------------------------
Build a tags file for the source files in the loaded solution, with parallel `ctags` jobs in the background (about one per cpu) whose sorted output is merged natively by `bore_mergetags()`. The tags file is replaced only when all jobs succeed, and added to `tags` when it is not in it. `:BoreTags!` stops a running build. A `.ctags` file in the solution directory is passed with `--options`. Options: `g:borepick_tags_file` (`g:bore_base_dir` + `tags`), `g:borepick_ctags_command` (`ctags`), `g:borepick_ctags_options` (`['--languages=C,C++,C#,Python,Vim', '--c++-kinds=+p', '--extras=-anonymous', '--fields=+nS', '--tag-relative=yes']`), `g:borepick_ctags_extensions` (the extensions of the files passed to ctags, empty for all), `g:borepick_ctags_jobs` and `g:borepick_tags_add` (1).

BoreSticky[!] [on|off|toggle]
------------------------------------------------------
Sticky scroll: the first lines of the namespace, class, function, `if`, `case` etc. around the cursor stay visible in a header when they are scrolled out of view. Scopes that the cursor is not in are not shown, so the header grows and shrinks as the cursor moves. Enabled by default in all windows, `:BoreSticky` toggles it and `:BoreSticky!` only for the current window. Click on a line in the header to jump to it, `CTRL-O` goes back. The mouse wheel over the header scrolls the window.

Scopes are found by indent, with special handling of braces, `else`, `case`, labels such as `public:`, preprocessor lines, comments and functions that span lines. A block that does not belong to a statement is shown as its `{`. Markdown and vimwiki use the headings. The cursor is kept out from under the header with a local `'scrolloff'`, so `zt`, `H` and `k` work as usual.

The right end of the border shows what is not visible elsewhere: the `#if` conditions around the cursor, and the function the cursor is in with the position in it and its length, e.g. `#if WITH_EDITOR  FFoo::Tick 12/33`.

Options: `g:boresticky_enabled` (1), `g:boresticky_max_lines` (5, also limited to a third of the window; when there are more scopes a `···` line replaces the ones in the middle), `g:boresticky_border` (1), `g:boresticky_border_char` (`━`), `g:boresticky_info` (`['condition', 'position']`, `[]` for a plain border) and `g:boresticky_ignore_filetypes` (`['diff', 'gitcommit', 'help', 'netrw', 'qf', 'text']`). Highlight groups: `BoreStickyNormal`, `BoreStickyLineNr`, `BoreStickyBorder` and `BoreStickyInfo`. When context.vim is installed it starts disabled, unless `g:context_enabled` is set.

bore_filter(pattern [, limit]), bore_filterlist(list, pattern [, opts]), bore_listfiles(dir [, opts]), bore_tags(pattern, opts), bore_mergetags(files, output)
------------------------------------------------------
The c functions used by `:BorePick`, see the comments in `src/if_bore.c` and `src/if_bore_pick.c`. `bore_filter()` filters the solution files, `bore_filterlist()` any list of strings (returns indexes), `bore_listfiles()` lists a directory tree with a thread pool and `bore_tags()` filters an in-memory index of tags files, optionally only the tags of one file or without keeping the index (`cache: false`, used for the buffer tags from ctags), and `bore_mergetags()` merges sorted tags files like `sort -m -u`.

bore_statusline(int flags)
------------------------------------------------------
Use in `statusline` or `titlestring` to display any combination of project `0x04` of current buffer, or active configuration `0x02` and platform `0x01`. Example usage:
```vim
if has('bore')
	set statusline+=%{bore_statusline(4)}
	set titlestring=%{v:servername}%{bore_statusline(3)}\ -\ %f%{bore_statusline(4)}
endif
```

g:bore_base_dir
-------------------------------------------------------
The base directory of the solution file. It is either the directory of the solution file itself, or its parent directory. All bore file paths are relative to this directory. Useful for e.g. writing a single tags file from all solution files.

g:bore_sln_config
-------------------------------------------------------
The currently active solution configuration, i.e. `configuration|platform`.

g:bore_filelist_file
-------------------------------------------------------
The filename of the file which contains a list of relative paths for all files included in the solution. Useful for e.g. building a tags file from all solution files.

g:bore_proj_path
-------------------------------------------------------
The path to the project set by `boreproj`, useful for scripting.

g:bore_search_thread_count
-------------------------------------------------------
The number of threads used by `borefind` (at most 32). Defaults to the number of processors.
