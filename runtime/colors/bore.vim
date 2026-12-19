" Name:         bore
" Note:         GUI and terminal, with 24 bit or 256 colors.
"
" Vim has no alpha, blend diff colors over #1F1F1F here:
"   added   #56B4E9 (sky blue)  19% -> #293B45, selected 40% -> #355A6F
"   deleted #E69F00 (orange)    19% -> #443719, selected 40% -> #6E5213
"   changed #CC79A7 (pink)      19% -> #403039, selected 40% -> #644355
"   changed text, 44% over the changed line  -> #7E5069

set background=dark
hi clear
if exists('syntax_on')
  syntax reset
endif
let g:colors_name = 'bore'

" Editor 
hi Normal         guifg=#CCCCCC guibg=#1F1F1F gui=NONE      ctermfg=252  ctermbg=234  cterm=NONE
hi Cursor         guifg=#1F1F1F guibg=#AEAFAD gui=NONE      ctermfg=234  ctermbg=145  cterm=NONE
hi lCursor        guifg=#1F1F1F guibg=#56B4E9 gui=NONE      ctermfg=234  ctermbg=74   cterm=NONE
hi CursorLine     guifg=NONE    guibg=#313131 gui=NONE      ctermfg=NONE ctermbg=236  cterm=NONE
hi CursorColumn   guifg=NONE    guibg=#313131 gui=NONE      ctermfg=NONE ctermbg=236  cterm=NONE
hi ColorColumn    guifg=NONE    guibg=#2B2B2B gui=NONE      ctermfg=NONE ctermbg=236  cterm=NONE
hi LineNr         guifg=#6E7681 guibg=#1F1F1F gui=NONE      ctermfg=243  ctermbg=234  cterm=NONE
hi CursorLineNr   guifg=#CCCCCC guibg=#1F1F1F gui=NONE      ctermfg=252  ctermbg=234  cterm=NONE
hi SignColumn     guifg=#6E7681 guibg=#1F1F1F gui=NONE      ctermfg=243  ctermbg=234  cterm=NONE
hi FoldColumn     guifg=#6E7681 guibg=#1F1F1F gui=NONE      ctermfg=243  ctermbg=234  cterm=NONE
hi Folded         guifg=#8C8C8C guibg=#181818 gui=NONE      ctermfg=245  ctermbg=233  cterm=NONE
hi VertSplit      guifg=#45454B guibg=#45454B gui=NONE      ctermfg=238  ctermbg=238  cterm=NONE
hi EndOfBuffer    guifg=#4D4D4D guibg=NONE    gui=NONE      ctermfg=239  ctermbg=NONE cterm=NONE
hi NonText        guifg=#5C5D5C guibg=NONE    gui=NONE      ctermfg=59   ctermbg=NONE cterm=NONE
hi SpecialKey     guifg=#5C5D5C guibg=NONE    gui=NONE      ctermfg=59   ctermbg=NONE cterm=NONE
hi Conceal        guifg=#8C8C8C guibg=NONE    gui=NONE      ctermfg=245  ctermbg=NONE cterm=NONE

" Selection and matches 
hi Visual         guifg=NONE    guibg=#264F78 gui=NONE      ctermfg=NONE ctermbg=24   cterm=NONE
hi VisualNOS      guifg=NONE    guibg=#3A3D41 gui=NONE      ctermfg=NONE ctermbg=237  cterm=NONE
hi Search         guifg=NONE    guibg=#633315 gui=NONE      ctermfg=NONE ctermbg=94   cterm=NONE
hi IncSearch      guifg=#FFFFFF guibg=#9E6A03 gui=NONE      ctermfg=231  ctermbg=130  cterm=NONE
hi CurSearch      guifg=#FFFFFF guibg=#9E6A03 gui=NONE      ctermfg=231  ctermbg=130  cterm=NONE
hi MatchParen     guifg=NONE    guibg=#135240 gui=bold      ctermfg=NONE ctermbg=23   cterm=bold
hi QuickFixLine   guifg=NONE    guibg=#04395E gui=NONE      ctermfg=NONE ctermbg=24   cterm=NONE

" Window chrome 
hi StatusLine     guifg=#FFFFFF guibg=#707070 gui=NONE      ctermfg=231  ctermbg=242  cterm=NONE
hi StatusLineNC   guifg=#CCCCCC guibg=#45454B gui=NONE      ctermfg=252  ctermbg=238  cterm=NONE
hi! link StatusLineTerm   StatusLine
hi! link StatusLineTermNC StatusLineNC
hi TabLine        guifg=#8C8C8C guibg=#2B2B2B gui=NONE      ctermfg=245  ctermbg=236  cterm=NONE
hi TabLineFill    guifg=#8C8C8C guibg=#2B2B2B gui=NONE      ctermfg=245  ctermbg=236  cterm=NONE
hi TabLineSel     guifg=#FFFFFF guibg=#1F1F1F gui=NONE      ctermfg=231  ctermbg=234  cterm=NONE
hi ToolbarLine    guifg=NONE    guibg=#2B2B2B gui=NONE      ctermfg=NONE ctermbg=236  cterm=NONE
hi ToolbarButton  guifg=#CCCCCC guibg=#313131 gui=NONE      ctermfg=252  ctermbg=236  cterm=NONE
hi WildMenu       guifg=#FFFFFF guibg=#04395E gui=NONE      ctermfg=231  ctermbg=24   cterm=NONE

" Popup menu 
hi Pmenu          guifg=#CCCCCC guibg=#202020 gui=NONE      ctermfg=252  ctermbg=234  cterm=NONE
hi PmenuSel       guifg=#FFFFFF guibg=#04395E gui=NONE      ctermfg=231  ctermbg=24   cterm=NONE
hi PmenuSbar      guifg=NONE    guibg=#202020 gui=NONE      ctermfg=NONE ctermbg=234  cterm=NONE
hi PmenuThumb     guifg=NONE    guibg=#797979 gui=NONE      ctermfg=NONE ctermbg=243  cterm=NONE
hi PmenuMatch     guifg=#2AAAFF guibg=#202020 gui=NONE      ctermfg=39   ctermbg=234  cterm=NONE
hi PmenuMatchSel  guifg=#2AAAFF guibg=#04395E gui=NONE      ctermfg=39   ctermbg=24   cterm=NONE
hi PmenuKind      guifg=#8C8C8C guibg=#202020 gui=NONE      ctermfg=245  ctermbg=234  cterm=NONE
hi PmenuKindSel   guifg=#CCCCCC guibg=#04395E gui=NONE      ctermfg=252  ctermbg=24   cterm=NONE
hi PmenuExtra     guifg=#8C8C8C guibg=#202020 gui=NONE      ctermfg=245  ctermbg=234  cterm=NONE
hi PmenuExtraSel  guifg=#CCCCCC guibg=#04395E gui=NONE      ctermfg=252  ctermbg=24   cterm=NONE

" Messages 
hi ErrorMsg       guifg=#F48771 guibg=NONE    gui=NONE      ctermfg=209  ctermbg=NONE cterm=NONE
hi WarningMsg     guifg=#E69F00 guibg=NONE    gui=NONE      ctermfg=178  ctermbg=NONE cterm=NONE
hi ModeMsg        guifg=#CCCCCC guibg=NONE    gui=bold      ctermfg=252  ctermbg=NONE cterm=bold
hi MoreMsg        guifg=#56B4E9 guibg=NONE    gui=NONE      ctermfg=74   ctermbg=NONE cterm=NONE
hi Question       guifg=#56B4E9 guibg=NONE    gui=NONE      ctermfg=74   ctermbg=NONE cterm=NONE
hi Title          guifg=#56B4E9 guibg=NONE    gui=bold      ctermfg=74   ctermbg=NONE cterm=bold
hi Directory      guifg=#3794FF guibg=NONE    gui=NONE      ctermfg=69   ctermbg=NONE cterm=NONE

" Diff: the Color Vision Friendly preset 
hi DiffAdd        guifg=NONE    guibg=#293B45 gui=NONE      ctermfg=NONE ctermbg=23   cterm=NONE
hi DiffDelete     guifg=#8A6A1A guibg=#443719 gui=NONE      ctermfg=136  ctermbg=236  cterm=NONE
hi DiffChange     guifg=NONE    guibg=#403039 gui=NONE      ctermfg=NONE ctermbg=238  cterm=NONE
hi DiffText       guifg=NONE    guibg=#7E5069 gui=NONE      ctermfg=NONE ctermbg=96   cterm=NONE
hi! link DiffTextAdd DiffText
" The borders, for signs and diff/patch filetypes.
hi Added          guifg=#56B4E9 guibg=NONE    gui=NONE      ctermfg=74   ctermbg=NONE cterm=NONE
hi Removed        guifg=#E69F00 guibg=NONE    gui=NONE      ctermfg=178  ctermbg=NONE cterm=NONE
hi Changed        guifg=#CC79A7 guibg=NONE    gui=NONE      ctermfg=175  ctermbg=NONE cterm=NONE
hi! link diffAdded   Added
hi! link diffRemoved Removed
hi! link diffChanged Changed
hi diffFile       guifg=#CCCCCC guibg=NONE    gui=bold      ctermfg=252  ctermbg=NONE cterm=bold
hi diffLine       guifg=#009E73 guibg=NONE    gui=NONE      ctermfg=35   ctermbg=NONE cterm=NONE

" Spelling 
hi SpellBad       guifg=NONE    guibg=NONE    gui=undercurl ctermfg=NONE ctermbg=NONE cterm=undercurl guisp=#F48771 ctermul=209
hi SpellCap       guifg=NONE    guibg=NONE    gui=undercurl ctermfg=NONE ctermbg=NONE cterm=undercurl guisp=#56B4E9 ctermul=74
hi SpellRare      guifg=NONE    guibg=NONE    gui=undercurl ctermfg=NONE ctermbg=NONE cterm=undercurl guisp=#CC79A7 ctermul=175
hi SpellLocal     guifg=NONE    guibg=NONE    gui=undercurl ctermfg=NONE ctermbg=NONE cterm=undercurl guisp=#009E73 ctermul=35

" Syntax: defaults (Dark+) 
hi Comment        guifg=#6A9955 guibg=NONE    gui=NONE      ctermfg=65   ctermbg=NONE cterm=NONE
hi Constant       guifg=#4FC1FF guibg=NONE    gui=NONE      ctermfg=75   ctermbg=NONE cterm=NONE
hi String         guifg=#CE9178 guibg=NONE    gui=NONE      ctermfg=174  ctermbg=NONE cterm=NONE
hi Character      guifg=#CE9178 guibg=NONE    gui=NONE      ctermfg=174  ctermbg=NONE cterm=NONE
hi Number         guifg=#B5CEA8 guibg=NONE    gui=NONE      ctermfg=151  ctermbg=NONE cterm=NONE
hi Float          guifg=#B5CEA8 guibg=NONE    gui=NONE      ctermfg=151  ctermbg=NONE cterm=NONE
hi Boolean        guifg=#569CD6 guibg=NONE    gui=NONE      ctermfg=74   ctermbg=NONE cterm=NONE
hi Identifier     guifg=#9CDCFE guibg=NONE    gui=NONE      ctermfg=153  ctermbg=NONE cterm=NONE
hi Function       guifg=#DCDCAA guibg=NONE    gui=NONE      ctermfg=187  ctermbg=NONE cterm=NONE
hi Statement      guifg=#569CD6 guibg=NONE    gui=NONE      ctermfg=74   ctermbg=NONE cterm=NONE
hi Conditional    guifg=#C586C0 guibg=NONE    gui=NONE      ctermfg=175  ctermbg=NONE cterm=NONE
hi Repeat         guifg=#C586C0 guibg=NONE    gui=NONE      ctermfg=175  ctermbg=NONE cterm=NONE
hi Label          guifg=#C586C0 guibg=NONE    gui=NONE      ctermfg=175  ctermbg=NONE cterm=NONE
hi Exception      guifg=#C586C0 guibg=NONE    gui=NONE      ctermfg=175  ctermbg=NONE cterm=NONE
hi Operator       guifg=#D4D4D4 guibg=NONE    gui=NONE      ctermfg=188  ctermbg=NONE cterm=NONE
hi Keyword        guifg=#569CD6 guibg=NONE    gui=NONE      ctermfg=74   ctermbg=NONE cterm=NONE
hi PreProc        guifg=#C586C0 guibg=NONE    gui=NONE      ctermfg=175  ctermbg=NONE cterm=NONE
hi Macro          guifg=#569CD6 guibg=NONE    gui=NONE      ctermfg=74   ctermbg=NONE cterm=NONE
hi Type           guifg=#569CD6 guibg=NONE    gui=NONE      ctermfg=74   ctermbg=NONE cterm=NONE
hi StorageClass   guifg=#569CD6 guibg=NONE    gui=NONE      ctermfg=74   ctermbg=NONE cterm=NONE
hi Structure      guifg=#569CD6 guibg=NONE    gui=NONE      ctermfg=74   ctermbg=NONE cterm=NONE
hi Typedef        guifg=#4EC9B0 guibg=NONE    gui=NONE      ctermfg=79   ctermbg=NONE cterm=NONE
hi Special        guifg=#D7BA7D guibg=NONE    gui=NONE      ctermfg=180  ctermbg=NONE cterm=NONE
hi Delimiter      guifg=#CCCCCC guibg=NONE    gui=NONE      ctermfg=252  ctermbg=NONE cterm=NONE
hi SpecialComment guifg=#6A9955 guibg=NONE    gui=NONE      ctermfg=65   ctermbg=NONE cterm=NONE
hi Tag            guifg=#569CD6 guibg=NONE    gui=NONE      ctermfg=74   ctermbg=NONE cterm=NONE
hi Underlined     guifg=#3794FF guibg=NONE    gui=underline ctermfg=69   ctermbg=NONE cterm=underline
hi Ignore         guifg=#8C8C8C guibg=NONE    gui=NONE      ctermfg=245  ctermbg=NONE cterm=NONE
hi Error          guifg=#F48771 guibg=NONE    gui=NONE      ctermfg=209  ctermbg=NONE cterm=NONE
hi Todo           guifg=#E2C08D guibg=NONE    gui=bold      ctermfg=180  ctermbg=NONE cterm=bold

" vim: et ts=2 sw=2 fdm=marker
