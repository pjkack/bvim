" Tests for sticky scroll, runtime/autoload/boresticky.vim

CheckFeature bore
CheckFeature popupwin

let s:cpp =<< trim END
  #ifndef A_H
  #define A_H
  namespace Game
  {
      class Foo
      {
      public:
          void Run(int a,
                   int b)
          {
              if (a)
              {
                  a1();
                  a2();
              }
              else
              {
                  b1();
                  b2();
                  b3();
                  b4();
                  b5();
                  b6();
              }
          }
      };
  }
  #ifdef EDITOR
  void Other()
  {
      switch (x)
      {
      case 1:
          c1();
          break;
      case 2:
          d1();
          /* text
  in a comment
          */
          d2();
          d3();
          d4();
          d5();
          d6();
          d7();
      }
  }
  #endif
  #endif
END

func s:Setup()
  new
  only!
  call setline(1, s:cpp + repeat([''], 60))
  setlocal nomodified nowrap ts=8 sw=4
  syntax on
  set ft=cpp scrolloff=0 nonumber norelativenumber
  redraw
  let g:boresticky_enabled = 1
endfunc

func s:Cleanup()
  let g:boresticky_enabled = 0
  call boresticky#Update()
  tabonly!
  only!
  syntax off
  set scrolloff& number& relativenumber&
  bwipe!
endfunc

" The lines of the header with the cursor in line "lnum" and "top" the first
" line of the window.
func s:Header(top, lnum)
  call winrestview(#{topline: a:top, lnum: a:lnum, col: 0})
  call boresticky#Update()
  return s:Shown()
endfunc

func s:Shown()
  let popups = popup_list()
  return empty(popups) ? [] : getbufline(winbufnr(popups[0]), 1, '$')
endfunc

func Test_boresticky_scopes()
  call s:Setup()

  call assert_equal([], s:Header(1, 12))

  " Labels are skipped, a function may span lines, "else" comes with its "if".
  let lines = s:Header(16, 22)
  call assert_equal(['namespace Game', '    class Foo',
        \ '        void Run(int a,', '            if (a)',
        \ '            else'], lines[:-2])
  call assert_match('^ \{16}━\+ Run 15/18 $', lines[-1])

  " Only the matching "case", not the ones before it.  Text in a comment does
  " not end a scope.  The include guard is not shown.
  let lines = s:Header(39, 46)
  call assert_equal(['void Other()', '    switch (x)', '    case 2:'], lines[:-2])
  call assert_match('━ #ifdef EDITOR  Other 18/20 $', lines[-1])

  " Only the scopes around the cursor, not those around the top line.
  call assert_equal(['namespace Game', '    class Foo'], s:Header(20, 25)[:-2][:1])
  call assert_equal(['namespace Game'], s:Header(20, 27)[:-2])
  call assert_equal([], s:Header(20, 29))
  call assert_equal([], s:Header(52, 60))

  " A change is noticed.
  call s:Header(39, 46)
  call setline(29, 'void Renamed()')
  call boresticky#Update()
  call assert_equal('void Renamed()', s:Shown()[0])

  call s:Cleanup()
endfunc

" A block that does not belong to a statement is shown as the opening brace.
func Test_boresticky_bare_block()
  call s:Setup()
  let body = repeat(['x();'], 30)->map({_, v -> repeat(' ', 12) .. v})

  " after a statement
  %d _
  call setline(1, ['void Link()', '{', '    Terminate(); // done', '', '#if X', '    {',
        \ '        for (;;)', '        {'] + body
        \ + ['        }', '    }', '    y();', '}'])
  call assert_equal(['void Link()', '    {', '        for (;;)'], s:Header(20, 30)[:-2])
  " on the closing braces, and after the block
  call assert_equal(['void Link()', '    {', '        for (;;)'], s:Header(20, 39)[:-2])
  call assert_equal(['void Link()', '    {'], s:Header(20, 40)[:-2])
  call assert_equal(['void Link()'], s:Header(20, 41)[:-2])
  call assert_equal(['void Link()'], s:Header(20, 42)[:-2])

  " after another block, and as the first thing in a block
  %d _
  call setline(1, ['void Link()', '{', '    if (a)', '    {', '        b();',
        \ '    }', '    {', '        {'] + body
        \ + ['        }', '    }', '}'])
  call assert_equal(['void Link()', '    {', '        {'], s:Header(20, 30)[:-2])
  " with the cursor on the opening brace
  call assert_equal(['void Link()'], s:Header(5, 7)[:-2])
  call assert_equal(['void Link()', '    {'], s:Header(7, 12)[:1])

  " but not in a list, where the brace says nothing
  %d _
  call setline(1, ['T list[] = {', '    {', '        1,', '    },', '    {'] + body
        \ + ['    },', '};'])
  call assert_equal(['T list[] = {'], s:Header(20, 30)[:-2])

  " the brace of a statement is not shown
  %d _
  call setline(1, ['Foo::Foo(int a,', '         int b)', ': x(a)', ', y(b)', '{'] + body
        \ + ['}'])
  call assert_equal(['Foo::Foo(int a,'], s:Header(20, 30)[:-2])
  call s:Cleanup()
endfunc

func Test_boresticky_limit()
  call s:Setup()
  resize 20
  let g:boresticky_max_lines = 2
  let g:boresticky_border = 0
  call assert_equal(['namespace Game', '            else'], s:Header(19, 24))
  " with room for it there is a line for what is left out
  let g:boresticky_max_lines = 4
  call assert_equal(['namespace Game', '    ···', '            if (a)',
        \ '            else'], s:Header(19, 22))
  unlet g:boresticky_max_lines

  " five lines by default
  %d _
  call setline(1, range(8)->map({_, v -> repeat(' ', v * 4) .. 'if (' .. v .. ')'})
        \ + repeat([repeat(' ', 32) .. 'x();'], 50))
  call assert_equal(['if (0)', '    if (1)', '        ···',
        \ '                        if (6)', '                            if (7)'],
        \ s:Header(20, 40))
  unlet g:boresticky_border
  call s:Cleanup()
endfunc

func Test_boresticky_cursor()
  call s:Setup()

  " CTRL-E moves the cursor, "k" scrolls the text, never below the header.
  call s:Header(12, 20)
  for i in range(10)
    let top = line('w0')
    exe "normal! \<C-E>"
    call boresticky#Update()
    call assert_equal(top + 1, line('w0'))
    call assert_inrange(len(s:Shown()) + 1, winheight(0), winline())
  endfor
  for i in range(line('.') - 1)
    let lnum = line('.')
    normal! k
    call boresticky#Update()
    call assert_equal(lnum - 1, line('.'))
    call assert_inrange(len(s:Shown()) + 1, winheight(0), winline())
  endfor

  " "zt" puts the line below the header.
  call cursor(22, 1)
  call boresticky#Update()
  normal! zt
  call boresticky#Update()
  call assert_equal(22, line('.'))
  call assert_equal(len(s:Shown()) + 1, winline())

  " The local value of 'scrolloff' is restored, also in a split.
  call assert_notequal(-1, &l:scrolloff)
  split
  call boresticky#Update()
  let g:boresticky_enabled = 0
  call boresticky#Update()
  call assert_equal(-1, &l:scrolloff)
  wincmd w
  call boresticky#Update()
  call assert_equal(-1, &l:scrolloff)

  call s:Cleanup()
endfunc

" Windows that are not current have a header too.
func Test_boresticky_windows()
  call s:Setup()
  call s:Header(40, 46)
  vsplit
  wincmd w
  wincmd w
  let other = win_getid(winnr('#'))
  call win_execute(other, "normal! 20Gzt")
  call boresticky#Update()
  call assert_equal(2, len(popup_list()))
  close
  call boresticky#Update()
  call assert_equal(1, len(popup_list()))
  call s:Cleanup()
endfunc

func Test_boresticky_mouse()
  call s:Setup()
  set mouse=a

  " The mouse wheel scrolls the window below the header.
  call s:Header(40, 46)
  let row = win_screenpos(0)[0]
  call test_setmouse(row, 5)
  call feedkeys("\<ScrollWheelDown>", 'xt')
  call assert_equal(43, line('w0'))
  call feedkeys("\<ScrollWheelUp>", 'xt')
  call assert_equal(40, line('w0'))
  call feedkeys("i\<ScrollWheelDown>\<Esc>", 'xt')
  call assert_equal(43, line('w0'))

  " But not for popups in general.
  let id = popup_create(['one two three', 'four'], #{line: row, col: 1})
  call feedkeys("\<ScrollWheelDown>", 'xt')
  call assert_equal(43, line('w0'))
  call popup_close(id)

  " Clicking on a line of the header jumps to it.
  call s:Header(40, 46)
  call test_setmouse(row + 1, 5)
  call feedkeys("\<LeftMouse>\<LeftRelease>", 'xt')
  call WaitForAssert({-> assert_equal(31, line('.'))})
  call assert_inrange(len(s:Shown()) + 1, winheight(0), winline())
  " and CTRL-O goes back
  exe "normal! \<C-O>"
  call assert_equal(46, line('.'))

  set mouse&
  call s:Cleanup()
endfunc

func Test_boresticky_headings()
  call s:Setup()
  %d _
  call setline(1, ['# One', 'text', '## Two', 'text', '## Three'] + repeat(['text'], 50))
  set ft=markdown
  let lines = s:Header(10, 20)
  call assert_equal(['# One', '## Three'], lines[:-2])
  call assert_match(' 16/51 $', lines[-1])
  call s:Cleanup()
endfunc

" vim: shiftwidth=2 sts=2 expandtab
