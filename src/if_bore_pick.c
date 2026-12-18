/* vi:set ts=8 sts=4 sw=4 et:
 *
 * VIM - Vi IMproved    by Bram Moolenaar
 *
 * Bore by Jonas Kjellström & Per-Jonny Käck
 *
 * Do ":help uganda"  in Vim to read copying and usage conditions.
 * Do ":help credits" in Vim to see a list of people who contributed.
 * See README.txt for an overview of the Vim source code.
 */

/*
 * Native helpers for the borepick popup (runtime/autoload/borepick.vim):
 *   bore_filterlist()  substring filter and ranking of a list of strings
 *   bore_listfiles()   recursive directory listing
 *   bore_tags()        substring filter over an in-memory index of tags files
 */

#include "vim.h"

#if defined(FEAT_BORE)

#include "if_bore.h"

/*
 * Split "pattern" into space separated terms.  Matching ignores case unless
 * "pattern" contains an upper case character.
 */
    void
bore_pick_query_init(bore_pick_query_T* q, const char* pattern)
{
    char* s;
    int i;

    q->term_count = 0;
    q->ic = TRUE;
    vim_strncpy((char_u*)q->buf, (char_u*)pattern, sizeof(q->buf) - 1);

    for (i = 0; q->buf[i]; ++i)
    {
        if (q->buf[i] >= 'A' && q->buf[i] <= 'Z')
        {
            q->ic = FALSE;
            break;
        }
    }

    s = q->buf;
    while (*s && q->term_count < BORE_PICK_MAX_TERMS)
    {
        while (*s == ' ')
            ++s;
        if (!*s)
            break;
        q->terms[q->term_count] = s;
        while (*s && *s != ' ')
        {
            if (q->ic)
                *s = TOLOWER_ASC((u8)*s);
            ++s;
        }
        q->term_len[q->term_count] = (int)(s - q->terms[q->term_count]);
        ++q->term_count;
        if (*s)
            *s++ = NUL;
    }
}

/*
 * Find "needle" (length "len") in "hay".  When "ic" is set "needle" must be
 * lower case and "hay" is compared case-insensitively (ASCII only).
 */
    static const char*
bore_pick_find(const char* hay, const char* needle, int len, int ic)
{
    const u8 first = (u8)needle[0];

    if (!ic)
        return strstr(hay, needle);

    for (; *hay; ++hay)
    {
        if (TOLOWER_ASC((u8)*hay) == first)
        {
            int i = 1;
            while (i < len && TOLOWER_ASC((u8)hay[i]) == (u8)needle[i])
                ++i;
            if (i == len)
                return hay;
        }
    }
    return NULL;
}

    static const char*
bore_pick_basename(const char* path)
{
    const char* base = path;

    for (; *path; ++path)
    {
        if (*path == '\\' || *path == '/')
            base = path + 1;
    }
    return base;
}

/*
 * The score of path "s" that contains all terms of "q", see bore_pick_match().
 * "len" is its length, "base" the offset of the file name.  "lowered" is set
 * when "s" is in lower case already, then "q" with "ic" is matched like case
 * sensitive, which is faster.
 */
    int
bore_pick_rank_path(const bore_pick_query_T* q, const char* s, int len,
        int base_off, int lowered)
{
    const char* base = s + base_off;
    const char* last;
    int ic = q->ic && !lowered;
    int in_base = 0;
    int tier;
    int t;

    for (t = 0; t < q->term_count; ++t)
    {
        if (bore_pick_find(base, q->terms[t], q->term_len[t], ic))
            ++in_base;
    }
    last = bore_pick_find(base, q->terms[q->term_count - 1],
            q->term_len[q->term_count - 1], ic);

    if (in_base == q->term_count)
        tier = 0;
    else if (last != NULL)
        tier = 1;
    else
        tier = 2;
    return ((tier * 2 + (last == base ? 0 : 1)) << 16) + MIN(len, 0xffff);
}

/*
 * Like bore_pick_match() for a path with "len" and "base_off" known, see
 * bore_pick_rank_path().
 */
    int
bore_pick_match_path(const bore_pick_query_T* q, const char* s, int len,
        int base_off, int lowered)
{
    int ic = q->ic && !lowered;
    int t;

    if (q->term_count == 0)
        return 0;
    for (t = 0; t < q->term_count; ++t)
    {
        if (!bore_pick_find(s, q->terms[t], q->term_len[t], ic))
            return -1;
    }
    return bore_pick_rank_path(q, s, len, base_off, lowered);
}

/*
 * Return -1 when "s" does not contain all terms of "q", otherwise a score
 * where lower is better.
 * For a path ("is_path" set) the matches where all terms are in the file name
 * come first, then where the last term is in the file name, with a bonus for
 * a file name prefix match, and then shorter paths.
 * For other text a match of the first term near the start is better.
 */
    int
bore_pick_match(const bore_pick_query_T* q, const char* s, int is_path)
{
    int len;
    int t;

    if (q->term_count == 0)
        return 0;

    for (t = 0; t < q->term_count; ++t)
    {
        if (!bore_pick_find(s, q->terms[t], q->term_len[t], q->ic))
            return -1;
    }

    len = (int)MIN(STRLEN(s), 0xffff);

    if (is_path)
        return bore_pick_rank_path(q, s, len, (int)(bore_pick_basename(s) - s), FALSE);
    else
    {
        const char* p = s;
        const char* first;

        while (*p == ' ' || *p == '\t')
            ++p;
        first = bore_pick_find(p, q->terms[0], q->term_len[0], q->ic);
        if (first == NULL)
            first = p + 0x7fff;
        return ((int)MIN(first - p, 0x7fff) << 16) + len;
    }
}

    static int
bore_pick_match_worse(const bore_pick_match_T* a, const bore_pick_match_T* b)
{
    if (a->score != b->score)
        return a->score > b->score;
    if (a->src != b->src)
        return a->src > b->src;
    return a->idx > b->idx;
}

    static int
bore_pick_match_cmp(const void* va, const void* vb)
{
    const bore_pick_match_T* a = (const bore_pick_match_T*)va;
    const bore_pick_match_T* b = (const bore_pick_match_T*)vb;

    if (bore_pick_match_worse(a, b))
        return 1;
    if (bore_pick_match_worse(b, a))
        return -1;
    return 0;
}

    int
bore_pick_topk_init(bore_pick_topk_T* k, int cap)
{
    k->size = 0;
    k->cap = cap > 0 ? cap : 1;
    k->heap = ALLOC_MULT(bore_pick_match_T, k->cap);
    return k->heap != NULL ? OK : FAIL;
}

/*
 * Add a match, keeping only the "cap" best ones.  The heap root is the worst
 * kept match.
 */
    void
bore_pick_topk_push(bore_pick_topk_T* k, int score, int src, int idx)
{
    bore_pick_match_T m;
    bore_pick_match_T* h = k->heap;
    int i;

    m.score = score;
    m.src = src;
    m.idx = idx;

    if (k->size < k->cap)
    {
        // sift up
        i = k->size++;
        while (i > 0)
        {
            int parent = (i - 1) / 2;
            if (!bore_pick_match_worse(&m, &h[parent]))
                break;
            h[i] = h[parent];
            i = parent;
        }
        h[i] = m;
        return;
    }

    if (!bore_pick_match_worse(&h[0], &m))
        return;

    // replace the root and sift down
    i = 0;
    for (;;)
    {
        int child = 2 * i + 1;
        if (child >= k->size)
            break;
        if (child + 1 < k->size && bore_pick_match_worse(&h[child + 1], &h[child]))
            ++child;
        if (!bore_pick_match_worse(&h[child], &m))
            break;
        h[i] = h[child];
        i = child;
    }
    h[i] = m;
}

    void
bore_pick_topk_sort(bore_pick_topk_T* k)
{
    qsort(k->heap, k->size, sizeof(bore_pick_match_T), bore_pick_match_cmp);
}

    void
bore_pick_topk_free(bore_pick_topk_T* k)
{
    VIM_CLEAR(k->heap);
    k->size = 0;
}

#if defined(FEAT_EVAL)

/*
 * "bore_filterlist({list}, {pattern} [, {opts}])" function
 *
 * Filter a list of strings.  Every space separated part of {pattern} must be
 * a substring.  {opts} keys:
 *   limit  the maximum number of returned indexes (default 100)
 *   path   rank the strings as paths, see bore_pick_match() (default false)
 *   sort   rank the matches, otherwise keep the list order (default true)
 * Returns a dict with "idx", the list of indexes of the best matches, best
 * first, and "total", the number of matches.
 */
    void
f_bore_filterlist(typval_T* argvars, typval_T* rettv)
{
    bore_pick_query_T q;
    bore_pick_topk_T topk;
    list_T* l;
    list_T* idx;
    listitem_T* li;
    int limit = 100;
    int is_path = FALSE;
    int sort = TRUE;
    int total = 0;
    int i;

    if (rettv_dict_alloc(rettv) == FAIL)
        return;
    idx = list_alloc();
    if (idx == NULL)
        return;
    if (dict_add_list(rettv->vval.v_dict, "idx", idx) == FAIL)
    {
        list_free(idx);
        return;
    }

    if (check_for_list_arg(argvars, 0) == FAIL
            || check_for_string_arg(argvars, 1) == FAIL
            || check_for_opt_dict_arg(argvars, 2) == FAIL)
        goto done;

    if (argvars[2].v_type == VAR_DICT && argvars[2].vval.v_dict != NULL)
    {
        dict_T* d = argvars[2].vval.v_dict;
        limit = (int)dict_get_number_def(d, "limit", 100);
        is_path = dict_get_bool(d, "path", FALSE);
        sort = dict_get_bool(d, "sort", TRUE);
    }
    if (limit <= 0)
        limit = 100;

    l = argvars[0].vval.v_list;
    if (l == NULL)
        goto done;
    CHECK_LIST_MATERIALIZE(l);

    bore_pick_query_init(&q, (char*)tv_get_string(&argvars[1]));

    if (q.term_count == 0 || !sort)
    {
        for (li = l->lv_first, i = 0; li != NULL; li = li->li_next, ++i)
        {
            if (li->li_tv.v_type != VAR_STRING || li->li_tv.vval.v_string == NULL)
                continue;
            if (bore_pick_match(&q, (char*)li->li_tv.vval.v_string, FALSE) < 0)
                continue;
            if (total < limit)
                list_append_number(idx, i);
            ++total;
        }
        goto done;
    }

    if (bore_pick_topk_init(&topk, limit) == FAIL)
        goto done;
    for (li = l->lv_first, i = 0; li != NULL; li = li->li_next, ++i)
    {
        int score;

        if (li->li_tv.v_type != VAR_STRING || li->li_tv.vval.v_string == NULL)
            continue;
        score = bore_pick_match(&q, (char*)li->li_tv.vval.v_string, is_path);
        if (score < 0)
            continue;
        bore_pick_topk_push(&topk, score, 0, i);
        ++total;
    }
    bore_pick_topk_sort(&topk);
    for (i = 0; i < topk.size; ++i)
        list_append_number(idx, topk.heap[i].idx);
    bore_pick_topk_free(&topk);

done:
    dict_add_number(rettv->vval.v_dict, "total", total);
}

#define BORE_PICK_MAX_THREADS 8
#define BORE_PICK_MIN_PER_THREAD 50000

/*
 * The number of threads to use for "work" items.
 */
    static int
bore_pick_thread_count(int work)
{
    int n = MIN(bore_cpu_count(), BORE_PICK_MAX_THREADS);

    n = MIN(n, work / BORE_PICK_MIN_PER_THREAD);
    return MAX(n, 1);
}

/*
 * Directory listing with a pool of threads.  The worker threads take
 * directories from a shared queue, add the subdirectories to it and collect
 * the file names per directory in a chunk.  The worker threads use malloc()
 * and free() directly, alloc() may give a message on failure.
 */

#define BORE_LISTFILES_MAX_IGNORE 64

typedef struct bore_lf_chunk_T
{
    char* dir;          // directory relative to the root, with a trailing
                        // backslash, empty for the root
    char* names;        // NUL separated file names
    int count;
} bore_lf_chunk_T;

typedef struct bore_listfiles_T
{
    CRITICAL_SECTION cs;
    CONDITION_VARIABLE cv;
    WCHAR** queue;      // directories to list, full paths with a trailing
                        // backslash
    int queue_len;
    int queue_cap;
    int active;         // number of directories being listed
    bore_lf_chunk_T* chunks;
    int chunk_count;
    int chunk_cap;
    volatile LONG count;
    int max;
    int hidden;
    int rel_start;
    int ignore_count;
    WCHAR* ignore[BORE_LISTFILES_MAX_IGNORE];
} bore_listfiles_T;

    static int
bore_listfiles_ignored(bore_listfiles_T* ctx, const WCHAR* name)
{
    int i;

    for (i = 0; i < ctx->ignore_count; ++i)
    {
        if (_wcsicmp(name, ctx->ignore[i]) == 0)
            return TRUE;
    }
    return FALSE;
}

/*
 * Add directory "dir" to the queue, takes ownership.  Must hold ctx->cs.
 */
    static void
bore_listfiles_push(bore_listfiles_T* ctx, WCHAR* dir)
{
    if (ctx->queue_len >= ctx->queue_cap)
    {
        int cap = ctx->queue_cap == 0 ? 256 : ctx->queue_cap * 2;
        WCHAR** q = (WCHAR**)realloc(ctx->queue, sizeof(WCHAR*) * cap);
        if (q == NULL)
        {
            free(dir);
            return;
        }
        ctx->queue = q;
        ctx->queue_cap = cap;
    }
    ctx->queue[ctx->queue_len++] = dir;
}

/*
 * List directory "dir": queue its subdirectories and add a chunk with its
 * files.
 */
    static void
bore_listfiles_dir(bore_listfiles_T* ctx, const WCHAR* dir)
{
    WIN32_FIND_DATAW fd;
    WCHAR wpath[BORE_MAX_PATH];
    HANDLE h;
    WCHAR* subdirs[256];
    int subdir_count = 0;
    char* names = NULL;
    int names_len = 0;
    int names_cap = 0;
    int count = 0;
    int dlen = (int)wcslen(dir);
    int i;

    if (dlen + 2 >= BORE_MAX_PATH)
        return;
    mch_memmove(wpath, dir, dlen * sizeof(WCHAR));
    wpath[dlen] = L'*';
    wpath[dlen + 1] = 0;
    h = FindFirstFileExW(wpath, FindExInfoBasic, &fd, FindExSearchNameMatch,
            NULL, FIND_FIRST_EX_LARGE_FETCH);
    if (h == INVALID_HANDLE_VALUE)
        return;

    do
    {
        const WCHAR* name = fd.cFileName;
        int namelen;

        if (name[0] == L'.' && (name[1] == 0 || (name[1] == L'.' && name[2] == 0)))
            continue;
        if (!ctx->hidden && (name[0] == L'.'
                    || (fd.dwFileAttributes & FILE_ATTRIBUTE_HIDDEN)))
            continue;
        namelen = (int)wcslen(name);
        if (dlen + namelen + 2 >= BORE_MAX_PATH)
            continue;

        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY)
        {
            WCHAR* sub;

            // do not follow junctions and symlinks, they may loop
            if (fd.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT)
                continue;
            if (bore_listfiles_ignored(ctx, name))
                continue;
            sub = (WCHAR*)malloc((dlen + namelen + 2) * sizeof(WCHAR));
            if (sub == NULL)
                continue;
            mch_memmove(sub, dir, dlen * sizeof(WCHAR));
            mch_memmove(sub + dlen, name, namelen * sizeof(WCHAR));
            sub[dlen + namelen] = L'\\';
            sub[dlen + namelen + 1] = 0;
            if (subdir_count == (int)ARRAY_LENGTH(subdirs))
            {
                EnterCriticalSection(&ctx->cs);
                for (i = 0; i < subdir_count; ++i)
                    bore_listfiles_push(ctx, subdirs[i]);
                LeaveCriticalSection(&ctx->cs);
                WakeAllConditionVariable(&ctx->cv);
                subdir_count = 0;
            }
            subdirs[subdir_count++] = sub;
        }
        else
        {
            int len;

            if (InterlockedIncrement(&ctx->count) > ctx->max)
                break;
            if (names_len + namelen * 3 + 1 > names_cap)
            {
                int cap = MAX(names_cap * 2, names_len + namelen * 3 + 1024);
                char* n = (char*)realloc(names, cap);
                if (n == NULL)
                    break;
                names = n;
                names_cap = cap;
            }
            len = WideCharToMultiByte(CP_UTF8, 0, name, namelen,
                    names + names_len, names_cap - names_len - 1, NULL, NULL);
            if (len <= 0)
                continue;
            names_len += len;
            names[names_len++] = NUL;
            ++count;
        }
    } while (FindNextFileW(h, &fd));
    FindClose(h);

    EnterCriticalSection(&ctx->cs);
    for (i = 0; i < subdir_count; ++i)
        bore_listfiles_push(ctx, subdirs[i]);
    if (count > 0)
    {
        char* rel = NULL;
        int rlen = WideCharToMultiByte(CP_UTF8, 0, dir + ctx->rel_start, -1,
                NULL, 0, NULL, NULL);

        if (rlen > 0)
            rel = (char*)malloc(rlen);
        if (rel != NULL)
            WideCharToMultiByte(CP_UTF8, 0, dir + ctx->rel_start, -1,
                    rel, rlen, NULL, NULL);
        if (rel != NULL && ctx->chunk_count >= ctx->chunk_cap)
        {
            int cap = ctx->chunk_cap == 0 ? 1024 : ctx->chunk_cap * 2;
            bore_lf_chunk_T* c = (bore_lf_chunk_T*)realloc(ctx->chunks,
                    sizeof(bore_lf_chunk_T) * cap);
            if (c == NULL)
            {
                free(rel);
                rel = NULL;
            }
            else
            {
                ctx->chunks = c;
                ctx->chunk_cap = cap;
            }
        }
        if (rel != NULL)
        {
            bore_lf_chunk_T* c = &ctx->chunks[ctx->chunk_count++];
            c->dir = rel;
            c->names = names;
            c->count = count;
            names = NULL;
        }
    }
    LeaveCriticalSection(&ctx->cs);
    if (subdir_count > 0)
        WakeAllConditionVariable(&ctx->cv);
    free(names);
}

    static void
bore_listfiles_worker(void* arg, int part UNUSED)
{
    bore_listfiles_T* ctx = (bore_listfiles_T*)arg;

    for (;;)
    {
        WCHAR* dir;

        EnterCriticalSection(&ctx->cs);
        while (ctx->queue_len == 0 && ctx->active > 0)
            SleepConditionVariableCS(&ctx->cv, &ctx->cs, INFINITE);
        if (ctx->queue_len == 0)
        {
            // nothing queued and nothing being listed: done
            LeaveCriticalSection(&ctx->cs);
            WakeAllConditionVariable(&ctx->cv);
            return;
        }
        dir = ctx->queue[--ctx->queue_len];
        ++ctx->active;
        LeaveCriticalSection(&ctx->cs);

        if (ctx->count < ctx->max)
            bore_listfiles_dir(ctx, dir);
        free(dir);

        EnterCriticalSection(&ctx->cs);
        --ctx->active;
        LeaveCriticalSection(&ctx->cs);
        WakeAllConditionVariable(&ctx->cv);
    }
}

    static int
bore_lf_chunk_cmp(const void* va, const void* vb)
{
    const bore_lf_chunk_T* a = (const bore_lf_chunk_T*)va;
    const bore_lf_chunk_T* b = (const bore_lf_chunk_T*)vb;

    return _stricmp(a->dir, b->dir);
}

/*
 * "bore_listfiles({dir} [, {opts}])" function
 *
 * Return the files in {dir} and its subdirectories, relative to {dir},
 * ordered by directory.  Junctions and symbolic links to directories are not
 * followed.  {opts} keys:
 *   ignore  list of directory names to skip (case is ignored)
 *   hidden  include hidden files and names starting with a dot (default
 *           false)
 *   max     the maximum number of files (default 1000000)
 */
    void
f_bore_listfiles(typval_T* argvars, typval_T* rettv)
{
    bore_listfiles_T ctx;
    WCHAR wtmp[BORE_MAX_PATH];
    WCHAR wpath[BORE_MAX_PATH];
    WCHAR* root;
    char buf[BORE_MAX_PATH * 3];
    int wlen;
    int i;

    if (rettv_list_alloc(rettv) == FAIL)
        return;
    if (check_for_string_arg(argvars, 0) == FAIL
            || check_for_opt_dict_arg(argvars, 1) == FAIL)
        return;

    vim_memset(&ctx, 0, sizeof(ctx));
    ctx.max = 1000000;

    if (argvars[1].v_type == VAR_DICT && argvars[1].vval.v_dict != NULL)
    {
        dict_T* d = argvars[1].vval.v_dict;
        dictitem_T* di;

        ctx.max = (int)dict_get_number_def(d, "max", ctx.max);
        ctx.hidden = dict_get_bool(d, "hidden", FALSE);
        di = dict_find(d, (char_u*)"ignore", -1);
        if (di != NULL && di->di_tv.v_type == VAR_LIST && di->di_tv.vval.v_list != NULL)
        {
            listitem_T* li;

            CHECK_LIST_MATERIALIZE(di->di_tv.vval.v_list);
            FOR_ALL_LIST_ITEMS(di->di_tv.vval.v_list, li)
            {
                char_u* s;
                int n;

                if (ctx.ignore_count >= BORE_LISTFILES_MAX_IGNORE)
                    break;
                if (li->li_tv.v_type != VAR_STRING || li->li_tv.vval.v_string == NULL)
                    continue;
                s = li->li_tv.vval.v_string;
                n = MultiByteToWideChar(CP_UTF8, 0, (char*)s, -1, NULL, 0);
                if (n <= 0)
                    continue;
                ctx.ignore[ctx.ignore_count] = ALLOC_MULT(WCHAR, n);
                if (ctx.ignore[ctx.ignore_count] == NULL)
                    break;
                MultiByteToWideChar(CP_UTF8, 0, (char*)s, -1,
                        ctx.ignore[ctx.ignore_count], n);
                ++ctx.ignore_count;
            }
        }
    }

    if (MultiByteToWideChar(CP_UTF8, 0, (char*)tv_get_string(&argvars[0]), -1,
                wtmp, BORE_MAX_PATH) <= 0)
        goto done;
    wlen = (int)GetFullPathNameW(wtmp, BORE_MAX_PATH, wpath, NULL);
    if (wlen <= 0 || wlen >= BORE_MAX_PATH - 2)
        goto done;
    if (wpath[wlen - 1] != L'\\' && wpath[wlen - 1] != L'/')
        wpath[wlen++] = L'\\';
    wpath[wlen] = 0;
    root = (WCHAR*)malloc((wlen + 1) * sizeof(WCHAR));
    if (root == NULL)
        goto done;
    mch_memmove(root, wpath, (wlen + 1) * sizeof(WCHAR));
    ctx.rel_start = wlen;

    InitializeCriticalSection(&ctx.cs);
    InitializeConditionVariable(&ctx.cv);
    bore_listfiles_push(&ctx, root);

    // every worker takes directories from the queue until it is empty
    i = MIN(bore_cpu_count(), BORE_PICK_MAX_THREADS);
    bore_parallel_for(i, i, bore_listfiles_worker, &ctx);
    DeleteCriticalSection(&ctx.cs);

    // the directories in a stable order, the files as listed
    qsort(ctx.chunks, ctx.chunk_count, sizeof(bore_lf_chunk_T), bore_lf_chunk_cmp);
    for (i = 0; i < ctx.chunk_count; ++i)
    {
        bore_lf_chunk_T* c = &ctx.chunks[i];
        size_t dlen = strlen(c->dir);
        const char* n = c->names;
        int j;

        if (dlen < sizeof(buf))
            mch_memmove(buf, c->dir, dlen);
        for (j = 0; j < c->count; ++j)
        {
            size_t nlen = strlen(n);
            if (dlen + nlen < sizeof(buf))
            {
                mch_memmove(buf + dlen, n, nlen);
                list_append_string(rettv->vval.v_list, (char_u*)buf, (int)(dlen + nlen));
            }
            n += nlen + 1;
        }
        free(c->dir);
        free(c->names);
    }
    free(ctx.chunks);
    for (i = 0; i < ctx.queue_len; ++i)
        free(ctx.queue[i]);
    free(ctx.queue);

done:
    for (i = 0; i < ctx.ignore_count; ++i)
        vim_free(ctx.ignore[i]);
}

/*
 * Tags index.  A tags file is mapped into memory and indexed once: the tag
 * names are copied into one block for a fast scan and the file names are
 * deduplicated.  The index is rebuilt when the tags file changes.
 */

#define BORE_TAGIDX_CACHE 8

typedef struct bore_tagidx_T
{
    char_u* fname;      // full path of the tags file
    char_u* dir;        // its directory, with a trailing backslash
    size_t dir_len;
    FILETIME mtime;
    ULONGLONG size;
    bore_mapfile_T map; // the tags file
    int count;          // number of tags
    u32* line_off;      // offset of each tag line in "map.data"
    u32* name_off;      // offset of each tag name in "names"
    u32* file_id;       // file of each tag, index in "file_off"
    char* names;        // NUL separated tag names
    char* names_lc;     // "names" in lower case
    int file_count;
    u32* file_off;      // offset of each file name in "files"
    char* files;        // NUL separated file names, as in the tags file
    char* files_lc;     // "files" in lower case
    u32* scope_id;      // scope of each tag, index in "scope_off", 0 for none
    u8* kind_pri;       // ranking of the kind of each tag, see bore_kind_pri()
    int scope_count;
    u32* scope_off;     // offset of each scope in "scopes"
    char* scopes;       // NUL separated scopes, e.g. "AActor"
    char* scopes_lc;    // "scopes" in lower case
    // the previous query, to narrow the scan while typing
    char* last_query;
    int last_file;
    int* last_idx;
    int last_count;
} bore_tagidx_T;

static bore_tagidx_T* g_tagidx[BORE_TAGIDX_CACHE];

    static void
bore_tagidx_free(bore_tagidx_T* t)
{
    if (t == NULL)
        return;
    bore_mapfile_close(&t->map);
    vim_free(t->fname);
    vim_free(t->dir);
    vim_free(t->line_off);
    vim_free(t->name_off);
    vim_free(t->file_id);
    vim_free(t->names);
    vim_free(t->names_lc);
    vim_free(t->file_off);
    vim_free(t->files);
    vim_free(t->files_lc);
    vim_free(t->scope_id);
    vim_free(t->kind_pri);
    vim_free(t->scope_off);
    vim_free(t->scopes);
    vim_free(t->scopes_lc);
    vim_free(t->last_query);
    vim_free(t->last_idx);
    vim_free(t);
}

    static u32
bore_hash_n(const char* s, size_t n)
{
    u32 h = 2166136261u;
    size_t i;

    for (i = 0; i < n; ++i)
        h = (h ^ (u8)s[i]) * 16777619u;
    return h;
}

    static int
bore_file_stat(const char_u* fname, FILETIME* mtime, ULONGLONG* size)
{
    WIN32_FILE_ATTRIBUTE_DATA fad;
    WCHAR wname[BORE_MAX_PATH];

    if (MultiByteToWideChar(CP_UTF8, 0, (char*)fname, -1, wname, BORE_MAX_PATH) <= 0)
        return FAIL;
    if (!GetFileAttributesExW(wname, GetFileExInfoStandard, &fad))
        return FAIL;
    *mtime = fad.ftLastWriteTime;
    *size = ((ULONGLONG)fad.nFileSizeHigh << 32) | fad.nFileSizeLow;
    return OK;
}

/*
 * A table of unique strings, used for the file names and scopes of tags.
 * Uses malloc() and friends, it is used in worker threads.
 */
typedef struct bore_strtab_T
{
    char* buf;          // NUL separated strings
    size_t len;
    size_t cap;
    u32* off;           // offset of each string in "buf"
    u32* hash;          // hash of each string
    int count;
    int cap_count;
    u32* table;         // open addressing, string index + 1
    u32 mask;
} bore_strtab_T;

    static int
bore_strtab_init(bore_strtab_T* st)
{
    memset(st, 0, sizeof(*st));
    st->mask = (1 << 12) - 1;
    st->table = (u32*)calloc(st->mask + 1, sizeof(u32));
    return st->table == NULL ? FAIL : OK;
}

    static void
bore_strtab_clear(bore_strtab_T* st)
{
    free(st->buf);
    free(st->off);
    free(st->hash);
    free(st->table);
    memset(st, 0, sizeof(*st));
}

/*
 * Add string "s" of length "len", return its index or -1 when out of memory.
 */
    static int
bore_strtab_add(bore_strtab_T* st, const char* s, size_t len)
{
    u32 h = bore_hash_n(s, len);
    u32 slot = h & st->mask;
    int id;

    while (st->table[slot] != 0)
    {
        int cand = (int)st->table[slot] - 1;
        const char* cs = st->buf + st->off[cand];
        if (st->hash[cand] == h && memcmp(cs, s, len) == 0 && cs[len] == NUL)
            return cand;
        slot = (slot + 1) & st->mask;
    }

    if (st->count >= st->cap_count)
    {
        int new_cap = st->cap_count == 0 ? 1024 : st->cap_count * 2;
        u32* o = (u32*)realloc(st->off, sizeof(u32) * new_cap);
        u32* hh;

        if (o == NULL)
            return -1;
        st->off = o;
        hh = (u32*)realloc(st->hash, sizeof(u32) * new_cap);
        if (hh == NULL)
            return -1;
        st->hash = hh;
        st->cap_count = new_cap;
    }
    if (st->len + len + 1 > st->cap)
    {
        size_t new_cap = MAX(st->cap * 2, st->len + len + 1 + 65536);
        char* nb = (char*)realloc(st->buf, new_cap);

        if (nb == NULL)
            return -1;
        st->buf = nb;
        st->cap = new_cap;
    }
    id = st->count++;
    st->off[id] = (u32)st->len;
    st->hash[id] = h;
    memcpy(st->buf + st->len, s, len);
    st->len += len;
    st->buf[st->len++] = NUL;
    st->table[slot] = id + 1;

    // grow the hash table when it is half full
    if ((u32)st->count * 2 > st->mask)
    {
        u32 new_mask = st->mask * 2 + 1;
        u32* nt = (u32*)calloc(new_mask + 1, sizeof(u32));
        int j;

        if (nt == NULL)
            return -1;
        for (j = 0; j < st->count; ++j)
        {
            u32 sl = st->hash[j] & new_mask;
            while (nt[sl] != 0)
                sl = (sl + 1) & new_mask;
            nt[sl] = j + 1;
        }
        free(st->table);
        st->table = nt;
        st->mask = new_mask;
    }
    return id;
}

/*
 * Move the strings of "st" to "*strs" and "*offs" with a lower case copy in
 * "*strs_lc", and free the rest.
 */
    static int
bore_strtab_take(bore_strtab_T* st, char** strs, char** strs_lc, u32** offs)
{
    size_t j;

    *strs = st->buf != NULL ? st->buf : (char*)calloc(1, 1);
    *offs = st->off;
    st->buf = NULL;
    st->off = NULL;
    *strs_lc = (char*)malloc(st->len + 1);
    if (*strs == NULL || *strs_lc == NULL)
        return FAIL;
    for (j = 0; j < st->len; ++j)
        (*strs_lc)[j] = (char)TOLOWER_ASC((u8)(*strs)[j]);
    (*strs_lc)[st->len] = NUL;
    bore_strtab_clear(st);
    return OK;
}

/*
 * Ranking of a tag kind when the names are equal: types first, then
 * definitions, then declarations.
 */
    static u8
bore_kind_pri(int kind)
{
    switch (kind)
    {
        case 'c': case 's': case 'u': case 'g': case 'i': case 't':
            return 0;
        case 'p': case 'x':
            return 2;
        default:
            return 1;
    }
}

/*
 * Length of a line without the line break.
 */
    static size_t
bore_line_len(const char* pos, const char* eol)
{
    size_t len = eol - pos;

    if (len > 0 && pos[len - 1] == '\n')
        --len;
    if (len > 0 && pos[len - 1] == '\r')
        --len;
    return len;
}

/*
 * Return TRUE when the extension field name "x" of "klen" bytes is a scope,
 * e.g. "class" in "class:Foo".  Also used in worker threads.
 */
    static int
bore_is_scope_key(const char* x, size_t klen)
{
    return (klen == 5 && (STRNCMP(x, "class", 5) == 0
                                        || STRNCMP(x, "union", 5) == 0))
        || (klen == 6 && STRNCMP(x, "struct", 6) == 0)
        || (klen == 4 && STRNCMP(x, "enum", 4) == 0)
        || (klen == 9 && (STRNCMP(x, "namespace", 9) == 0
                                        || STRNCMP(x, "interface", 9) == 0));
}

/*
 * The parts of a tags file line, pointing into the line.
 */
typedef struct bore_tag_T
{
    const char* name;
    size_t name_len;
    const char* file;
    size_t file_len;
    const char* cmd;        // the ex command, without the ;"
    size_t cmd_len;
    const char* kind;       // "f" or "function", NULL when there is none
    size_t kind_len;
    const char* scope;      // the field, e.g. "class:Foo", NULL when none
    size_t scope_len;
    size_t scope_key_len;   // e.g. 5 for "class"
    const char* signature;
    size_t signature_len;
    const char* typeref;
    size_t typeref_len;
    int line;
    int is_static;
} bore_tag_T;

/*
 * Parse the tags file line from "s" to "e" (without the line break).  The
 * extension fields are parsed backwards from the end of the line, which
 * avoids scanning the often long ex command, until the field after ;" (the
 * end of the ex command).  Without ;" there are no fields.  Returns FAIL for
 * a line that is not a tag.  Also used in worker threads.
 */
    static int
bore_tag_parse(const char* s, const char* e, bore_tag_T* tg)
{
    bore_tag_T f;
    const char* fe;
    const char* fend;

    vim_memset(tg, 0, sizeof(*tg));
    tg->name = s;
    tg->file = memchr(s, '\t', e - s);
    if (tg->file == NULL || tg->file == s)
        return FAIL;
    tg->name_len = tg->file - s;
    ++tg->file;
    fe = memchr(tg->file, '\t', e - tg->file);
    if (fe == NULL || fe == tg->file)
        return FAIL;
    tg->file_len = fe - tg->file;
    tg->cmd = fe + 1;
    tg->cmd_len = e - tg->cmd;
    if (tg->cmd_len >= 2 && e[-2] == ';' && e[-1] == '"')
    {
        tg->cmd_len -= 2;   // ;" without fields
        return OK;
    }

    // collect the fields in a copy, use it when ;" is found
    f = *tg;
    for (fend = e; ; )
    {
        const char* x = fend;
        const char* colon;
        size_t len;

        while (x > fe && x[-1] != '\t')
            --x;
        if (x <= fe + 1)
            return OK;  // reached the file name: no ;" found
        len = fend - x;
        colon = memchr(x, ':', len);
        if (colon == NULL)
        {
            if (len == 4 && STRNCMP(x, "file", 4) == 0)
                f.is_static = TRUE;
            else
            {
                // the first bare field is the kind
                f.kind = x;
                f.kind_len = len;
            }
        }
        else
        {
            size_t klen = colon - x;
            const char* v = colon + 1;
            size_t vlen = fend - v;

            if (klen == 4 && STRNCMP(x, "kind", 4) == 0)
            {
                if (f.kind == NULL)
                {
                    f.kind = v;
                    f.kind_len = vlen;
                }
            }
            else if (klen == 4 && STRNCMP(x, "line", 4) == 0)
                f.line = atoi(v);
            else if (klen == 4 && STRNCMP(x, "file", 4) == 0)
                f.is_static = TRUE;
            else if (klen == 9 && STRNCMP(x, "signature", 9) == 0)
            {
                f.signature = v;
                f.signature_len = vlen;
            }
            else if (klen == 7 && STRNCMP(x, "typeref", 7) == 0)
            {
                f.typeref = v;
                f.typeref_len = vlen;
            }
            else if (bore_is_scope_key(x, klen))
            {
                f.scope = x;
                f.scope_len = len;
                f.scope_key_len = klen;
            }
        }
        if (x - fe >= 4 && x[-2] == '"' && x[-3] == ';')
        {
            // "x" is the first extension field
            f.cmd_len = x - 3 - f.cmd;
            break;
        }
        fend = x - 1;
    }
    *tg = f;
    return OK;
}

/*
 * Indexing a part of a tags file, run by a thread.
 */
typedef struct bore_tagbuild_T
{
    const char* data;   // the whole file
    const char* begin;  // the part: from the start of a line
    const char* end;
    int count;
    u32* line_off;
    u32* name_off;      // offset in "names"
    u32* file_id;       // index in "files"
    u32* scope_id;      // index in "scopes"
    u8* kind_pri;
    char* names;
    size_t names_len;
    bore_strtab_T files;
    bore_strtab_T scopes;
    int ok;
} bore_tagbuild_T;

    static void
bore_tagbuild_free(bore_tagbuild_T* b)
{
    free(b->line_off);
    free(b->name_off);
    free(b->file_id);
    free(b->scope_id);
    free(b->kind_pri);
    free(b->names);
    bore_strtab_clear(&b->files);
    bore_strtab_clear(&b->scopes);
    memset(b, 0, sizeof(*b));
}

    static void
bore_tagbuild_run(void* arg, int part)
{
    bore_tagbuild_T* b = &((bore_tagbuild_T*)arg)[part];
    const char* p;
    size_t lines = 1;

    for (p = b->begin; p < b->end; ++p)
    {
        p = memchr(p, '\n', b->end - p);
        if (p == NULL)
            break;
        ++lines;
    }
    b->line_off = (u32*)malloc(lines * sizeof(u32));
    b->name_off = (u32*)malloc(lines * sizeof(u32));
    b->file_id = (u32*)malloc(lines * sizeof(u32));
    b->scope_id = (u32*)malloc(lines * sizeof(u32));
    b->kind_pri = (u8*)malloc(lines);
    // the names are shorter than the lines
    b->names = (char*)malloc(b->end - b->begin + 1);
    if (b->line_off == NULL || b->name_off == NULL || b->file_id == NULL
            || b->scope_id == NULL || b->kind_pri == NULL || b->names == NULL
            || bore_strtab_init(&b->files) == FAIL
            || bore_strtab_init(&b->scopes) == FAIL
            || bore_strtab_add(&b->scopes, "", 0) != 0)  // no scope
        return;

    for (p = b->begin; p < b->end; )
    {
        const char* nl = memchr(p, '\n', b->end - p);
        const char* eol = nl == NULL ? b->end : nl + 1;
        bore_tag_T tg;
        int id;

        if ((p[0] == '!' && eol - p > 6 && STRNCMP(p, "!_TAG_", 6) == 0)
                || bore_tag_parse(p, p + bore_line_len(p, eol), &tg) == FAIL)
            goto next;

        b->line_off[b->count] = (u32)(p - b->data);
        b->name_off[b->count] = (u32)b->names_len;
        memcpy(b->names + b->names_len, tg.name, tg.name_len);
        b->names_len += tg.name_len;
        b->names[b->names_len++] = NUL;

        id = bore_strtab_add(&b->files, tg.file, tg.file_len);
        if (id < 0)
            return;
        b->file_id[b->count] = id;
        // the scope name, without "class:"
        id = tg.scope == NULL ? 0 : bore_strtab_add(&b->scopes,
                tg.scope + tg.scope_key_len + 1,
                tg.scope_len - tg.scope_key_len - 1);
        if (id < 0)
            return;
        b->scope_id[b->count] = id;
        b->kind_pri[b->count] = bore_kind_pri(tg.kind == NULL ? 0 : (u8)tg.kind[0]);
        ++b->count;

next:
        p = eol;
    }
    b->ok = TRUE;
}

/*
 * Map the strings of "part" to indexes in "all", in "*map".
 */
    static int
bore_strtab_merge(bore_strtab_T* all, bore_strtab_T* part, u32** map)
{
    int j;

    *map = (u32*)malloc(sizeof(u32) * (part->count + 1));
    if (*map == NULL)
        return FAIL;
    for (j = 0; j < part->count; ++j)
    {
        const char* s = part->buf + part->off[j];
        int id = bore_strtab_add(all, s, strlen(s));

        if (id < 0)
            return FAIL;
        (*map)[j] = id;
    }
    return OK;
}

    static bore_tagidx_T*
bore_tagidx_build(const char_u* fname)
{
    bore_tagidx_T* t;
    bore_tagbuild_T parts[BORE_PICK_MAX_THREADS];
    int nparts;
    bore_strtab_T files_st;
    bore_strtab_T scopes_st;
    size_t names_len = 0;
    int n;
    char_u* tail;

    memset(parts, 0, sizeof(parts));
    memset(&files_st, 0, sizeof(files_st));
    memset(&scopes_st, 0, sizeof(scopes_st));

    t = ALLOC_CLEAR_ONE(bore_tagidx_T);
    if (t == NULL)
        return NULL;
    t->last_file = -2;
    t->fname = vim_strsave((char_u*)fname);
    if (t->fname == NULL)
        goto fail;
    tail = gettail(t->fname);
    t->dir = vim_strnsave(t->fname, tail - t->fname);
    if (t->dir == NULL)
        goto fail;
    t->dir_len = STRLEN(t->dir);

    // the size and time of the file that is mapped, for the cache
    if (bore_mapfile_open(&t->map, (char*)fname) == FAIL || t->map.data == NULL
            || t->map.len >= 0xffffffffull
            || !GetFileTime(t->map.hfile, NULL, NULL, &t->mtime))
        goto fail;
    t->size = t->map.len;

    // index parts of the file, split at line breaks, in threads
    nparts = bore_pick_thread_count((int)MIN(t->map.len / 100, INT_MAX));
    for (n = 0; n < nparts; ++n)
    {
        const char* b = t->map.data + t->map.len * n / nparts;
        const char* e = t->map.data + t->map.len * (n + 1) / nparts;

        if (n > 0)
        {
            const char* nl = memchr(b, '\n', t->map.data + t->map.len - b);
            b = nl == NULL ? t->map.data + t->map.len : nl + 1;
        }
        if (n + 1 < nparts)
        {
            const char* nl = memchr(e, '\n', t->map.data + t->map.len - e);
            e = nl == NULL ? t->map.data + t->map.len : nl + 1;
        }
        parts[n].data = t->map.data;
        parts[n].begin = b;
        parts[n].end = MAX(b, e);
    }
    bore_parallel_for(nparts, nparts, bore_tagbuild_run, parts);

    // merge the parts
    for (n = 0; n < nparts; ++n)
    {
        if (!parts[n].ok)
            goto fail;
        t->count += parts[n].count;
        names_len += parts[n].names_len;
    }
    t->line_off = ALLOC_MULT(u32, t->count + 1);
    t->name_off = ALLOC_MULT(u32, t->count + 1);
    t->file_id = ALLOC_MULT(u32, t->count + 1);
    t->scope_id = ALLOC_MULT(u32, t->count + 1);
    t->kind_pri = ALLOC_MULT(u8, t->count + 1);
    t->names = (char*)alloc(names_len + 1);
    t->names_lc = (char*)alloc(names_len + 1);
    if (t->line_off == NULL || t->name_off == NULL || t->file_id == NULL
            || t->scope_id == NULL || t->kind_pri == NULL
            || t->names == NULL || t->names_lc == NULL
            || bore_strtab_init(&files_st) == FAIL
            || bore_strtab_init(&scopes_st) == FAIL)
        goto fail;
    {
        int pos = 0;
        size_t name_pos = 0;
        size_t j;

        for (n = 0; n < nparts; ++n)
        {
            bore_tagbuild_T* b = &parts[n];
            u32* fmap = NULL;
            u32* smap = NULL;
            int i;

            if (bore_strtab_merge(&files_st, &b->files, &fmap) == FAIL
                    || bore_strtab_merge(&scopes_st, &b->scopes, &smap) == FAIL)
            {
                free(fmap);
                free(smap);
                goto fail;
            }
            for (i = 0; i < b->count; ++i)
            {
                t->line_off[pos + i] = b->line_off[i];
                t->name_off[pos + i] = (u32)(b->name_off[i] + name_pos);
                t->file_id[pos + i] = fmap[b->file_id[i]];
                t->scope_id[pos + i] = smap[b->scope_id[i]];
            }
            mch_memmove(t->kind_pri + pos, b->kind_pri, b->count);
            mch_memmove(t->names + name_pos, b->names, b->names_len);
            free(fmap);
            free(smap);
            pos += b->count;
            name_pos += b->names_len;
            bore_tagbuild_free(b);
        }
        t->names[names_len] = NUL;
        for (j = 0; j <= names_len; ++j)
            t->names_lc[j] = (char)TOLOWER_ASC((u8)t->names[j]);
    }

    t->file_count = files_st.count;
    t->scope_count = scopes_st.count;
    if (bore_strtab_take(&files_st, &t->files, &t->files_lc, &t->file_off) == FAIL
            || bore_strtab_take(&scopes_st, &t->scopes, &t->scopes_lc, &t->scope_off) == FAIL)
        goto fail;
    return t;

fail:
    for (n = 0; n < BORE_PICK_MAX_THREADS; ++n)
        bore_tagbuild_free(&parts[n]);
    bore_strtab_clear(&files_st);
    bore_strtab_clear(&scopes_st);
    bore_tagidx_free(t);
    return NULL;
}

/*
 * Free the cached index of tags file "fname", if there is one.
 */
    static void
bore_tagidx_drop(const char_u* fname)
{
    int i;

    for (i = 0; i < BORE_TAGIDX_CACHE; ++i)
    {
        if (g_tagidx[i] != NULL && STRICMP(g_tagidx[i]->fname, fname) == 0)
        {
            bore_tagidx_free(g_tagidx[i]);
            g_tagidx[i] = NULL;
        }
    }
}

/*
 * Get the index of tags file "fname", building it when it is not cached or
 * the file changed.
 */
    static bore_tagidx_T*
bore_tagidx_get(const char_u* fname)
{
    FILETIME mtime;
    ULONGLONG size;
    int i;
    int have_stat;

    have_stat = bore_file_stat(fname, &mtime, &size) == OK;

    for (i = 0; i < BORE_TAGIDX_CACHE; ++i)
    {
        bore_tagidx_T* t = g_tagidx[i];
        if (t != NULL && STRICMP(t->fname, fname) == 0 && have_stat
                && size == t->size && CompareFileTime(&mtime, &t->mtime) == 0)
            return t;
    }
    bore_tagidx_drop(fname);
    if (!have_stat)
        return NULL;

    // use a free slot, or drop the first one
    for (i = 0; i < BORE_TAGIDX_CACHE; ++i)
    {
        if (g_tagidx[i] == NULL)
            break;
    }
    if (i == BORE_TAGIDX_CACHE)
    {
        bore_tagidx_free(g_tagidx[0]);
        mch_memmove(g_tagidx, g_tagidx + 1,
                sizeof(bore_tagidx_T*) * (BORE_TAGIDX_CACHE - 1));
        i = BORE_TAGIDX_CACHE - 1;
        g_tagidx[i] = NULL;
    }
    g_tagidx[i] = bore_tagidx_build(fname);
    return g_tagidx[i];
}

/*
 * Compare two paths ignoring case and the kind of slash.
 */
    static int
bore_path_equal(const char* a, const char* b)
{
    for (; *a && *b; ++a, ++b)
    {
        int ca = *a == '/' ? '\\' : TOLOWER_ASC((u8)*a);
        int cb = *b == '/' ? '\\' : TOLOWER_ASC((u8)*b);
        if (ca != cb)
            return FALSE;
    }
    return *a == NUL && *b == NUL;
}

/*
 * Find the file id of "path" (a full path) in the index, -1 if none.
 */
    static int
bore_tagidx_find_file(bore_tagidx_T* t, const char* path)
{
    const char* rel = NULL;
    int i;

    if (STRNICMP(path, t->dir, t->dir_len) == 0)
        rel = path + t->dir_len;
    for (i = 0; i < t->file_count; ++i)
    {
        const char* f = t->files + t->file_off[i];
        if ((rel != NULL && bore_path_equal(f, rel)) || bore_path_equal(f, path))
            return i;
    }
    return -1;
}

/*
 * Get the end of tag line "i", without the line break.
 */
    static const char*
bore_tagidx_line_end(bore_tagidx_T* t, int i, const char** start)
{
    const char* s = t->map.data + t->line_off[i];
    const char* end = t->map.data + t->map.len;
    const char* nl = memchr(s, '\n', end - s);

    *start = s;
    return s + bore_line_len(s, nl == NULL ? end : nl + 1);
}

/*
 * Get the value of the "line:" field of tag "i", 0 when there is none.
 */
    static int
bore_tagidx_lnum(bore_tagidx_T* t, int i)
{
    const char* s;
    const char* e = bore_tagidx_line_end(t, i, &s);
    bore_tag_T tg;

    return bore_tag_parse(s, e, &tg) == OK ? tg.line : 0;
}

/*
 * One part of a scan of a tags index, run by a thread.
 */
typedef struct bore_tagscan_T
{
    bore_tagidx_T* t;
    const bore_pick_query_T* q;
    const char* names;      // "names" or "names_lc"
    const u32* file_mask;   // per file, bit k set when term k is in its name
    const u32* scope_mask;  // per scope, bit k set when term k is in it
    int file_id;            // only the tags of this file, or -1
    const int* cand;        // candidate tags, NULL for all
    int begin;
    int end;
    int src;
    int* found;             // matching tags
    int found_count;
    bore_pick_topk_T topk;
} bore_tagscan_T;

/*
 * Score tag "i", -1 when it does not match.  Every term must be in the tag
 * name, its scope or the file name.  For the first term that is in the name:
 * the tags where it is the whole name come first, then a name prefix, then
 * anywhere in the name, then tags where no term is in the name.  Then
 * shorter names, then types before definitions before declarations.
 */
    static int
bore_tagscan_score(const bore_tagscan_T* s, int i)
{
    const bore_pick_query_T* q = s->q;
    const char* name = s->names + s->t->name_off[i];
    const char* first = NULL;
    int first_k = 0;
    u32 mask;
    int name_len;
    int cls;
    int k;

    if (q->term_count == 0)
        return 0;
    mask = s->file_mask[s->t->file_id[i]] | s->scope_mask[s->t->scope_id[i]];
    for (k = 0; k < q->term_count; ++k)
    {
        const char* p = strstr(name, q->terms[k]);
        if (p == NULL && !(mask & (1u << k)))
            return -1;
        if (p != NULL && first == NULL)
        {
            first = p;
            first_k = k;
        }
    }
    name_len = (int)STRLEN(name);
    if (first == NULL)
        cls = 3;
    else if (first != name)
        cls = 2;
    else if (name_len == q->term_len[first_k])
        cls = 0;
    else
        cls = 1;
    return (cls << 24) | (MIN(name_len, 0xff) << 16) | (s->t->kind_pri[i] << 8);
}

    static void
bore_tagscan_run(void* arg, int part)
{
    bore_tagscan_T* s = &((bore_tagscan_T*)arg)[part];
    int n;

    for (n = s->begin; n < s->end; ++n)
    {
        int i = s->cand != NULL ? s->cand[n] : n;
        int score;

        if (s->file_id >= 0 && (int)s->t->file_id[i] != s->file_id)
            continue;
        score = bore_tagscan_score(s, i);
        if (score < 0)
            continue;
        if (s->file_id >= 0)
            score = bore_tagidx_lnum(s->t, i);
        if (s->found != NULL)
            s->found[s->found_count] = i;
        ++s->found_count;
        bore_pick_topk_push(&s->topk, score, s->src, i);
    }
}

/*
 * For each of the "count" strings at "strs" + "off"[n], bit k set when term
 * k of "q" is in it.  Returns NULL when out of memory.
 */
    static u32*
bore_term_masks(const bore_pick_query_T* q, const char* strs, const u32* off,
        int count)
{
    u32* mask = ALLOC_CLEAR_MULT(u32, count + 1);
    int n;
    int k;

    if (mask == NULL)
        return NULL;
    for (n = 0; n < count; ++n)
    {
        for (k = 0; k < q->term_count; ++k)
        {
            if (strstr(strs + off[n], q->terms[k]) != NULL)
                mask[n] |= 1u << k;
        }
    }
    return mask;
}

/*
 * Scan the index for "query".  With "file_id" >= 0 only the tags of that
 * file are considered and they are ranked by line number.  When "query"
 * extends the previous query only the previous matches are scanned.
 */
    static void
bore_tagidx_query(bore_tagidx_T* t, int src, const char* query,
        const bore_pick_query_T* q, int file_id, int limit,
        bore_pick_topk_T* topk, int* total)
{
    bore_tagscan_T scan[BORE_PICK_MAX_THREADS];
    const int* cand = NULL;
    int cand_count;
    u32* file_mask;
    u32* scope_mask;
    int* found = NULL;
    int found_count = 0;
    int keep_found = q->term_count > 0;
    int nparts;
    int n;
    int k;

    if (t->last_query != NULL && t->last_idx != NULL && t->last_file == file_id
            && STRNCMP(query, t->last_query, STRLEN(t->last_query)) == 0)
    {
        cand = t->last_idx;
        cand_count = t->last_count;
    }
    else
        cand_count = t->count;

    // which terms are in each file name and in each scope
    file_mask = bore_term_masks(q, q->ic ? t->files_lc : t->files, t->file_off,
            t->file_count);
    scope_mask = bore_term_masks(q, q->ic ? t->scopes_lc : t->scopes,
            t->scope_off, t->scope_count);
    if (file_mask == NULL || scope_mask == NULL)
    {
        vim_free(file_mask);
        vim_free(scope_mask);
        return;
    }

    nparts = bore_pick_thread_count(cand_count);
    vim_memset(scan, 0, sizeof(scan));
    for (n = 0; n < nparts; ++n)
    {
        bore_tagscan_T* s = &scan[n];

        s->t = t;
        s->q = q;
        s->names = q->ic ? t->names_lc : t->names;
        s->file_mask = file_mask;
        s->scope_mask = scope_mask;
        s->file_id = file_id;
        s->cand = cand;
        s->begin = (int)((long long)cand_count * n / nparts);
        s->end = (int)((long long)cand_count * (n + 1) / nparts);
        s->src = src;
        // without terms all tags match, there is nothing to narrow
        s->found = keep_found ? ALLOC_MULT(int, s->end - s->begin + 1) : NULL;
        if ((keep_found && s->found == NULL)
                || bore_pick_topk_init(&s->topk, limit) == FAIL)
        {
            nparts = n + 1;
            goto cleanup;
        }
    }

    bore_parallel_for(nparts, nparts, bore_tagscan_run, scan);

    // merge, keeping the order of the matches for narrowing
    for (n = 0; n < nparts; ++n)
        found_count += scan[n].found_count;
    if (keep_found)
        found = ALLOC_MULT(int, found_count + 1);
    if (found != NULL)
    {
        int pos = 0;

        for (n = 0; n < nparts; ++n)
        {
            mch_memmove(found + pos, scan[n].found, sizeof(int) * scan[n].found_count);
            pos += scan[n].found_count;
        }
    }
    for (n = 0; n < nparts; ++n)
    {
        for (k = 0; k < scan[n].topk.size; ++k)
            bore_pick_topk_push(topk, scan[n].topk.heap[k].score,
                    scan[n].topk.heap[k].src, scan[n].topk.heap[k].idx);
        *total += scan[n].found_count;
    }

    vim_free(t->last_idx);
    VIM_CLEAR(t->last_query);
    t->last_idx = found;
    t->last_count = found_count;
    if (found != NULL)
        t->last_query = (char*)vim_strsave((char_u*)query);
    t->last_file = file_id;

cleanup:
    for (n = 0; n < nparts; ++n)
    {
        vim_free(scan[n].found);
        bore_pick_topk_free(&scan[n].topk);
    }
    vim_free(file_mask);
    vim_free(scope_mask);
}

/*
 * Add string "s" of "len" bytes to dict "d" without CR characters, which
 * ctags keeps in multi-line signatures of a file with CR-LF line breaks.
 */
    static void
bore_dict_add_nocr(dict_T* d, char* key, const char* s, size_t len)
{
    char_u* str;
    size_t n = 0;
    size_t j;

    if (memchr(s, '\r', len) == NULL)
    {
        dict_add_string_len(d, key, (char_u*)s, (int)len);
        return;
    }
    str = alloc(len + 1);
    if (str == NULL)
        return;
    for (j = 0; j < len; ++j)
    {
        if (s[j] != '\r')
            str[n++] = s[j];
    }
    str[n] = NUL;
    dict_add_string_len(d, key, str, (int)n);
    vim_free(str);
}

/*
 * Add a dict with the fields of tag "i" to list "l".
 */
    static void
bore_tagidx_add_item(bore_tagidx_T* t, int i, list_T* l)
{
    const char* s;
    const char* e = bore_tagidx_line_end(t, i, &s);
    bore_tag_T tg;
    char_u path[BORE_MAX_PATH];
    dict_T* d;

    if (bore_tag_parse(s, e, &tg) == FAIL)
        return;
    d = dict_alloc();
    if (d == NULL)
        return;
    if (list_append_dict(l, d) == FAIL)
    {
        dict_unref(d);
        return;
    }

    dict_add_string_len(d, "name", (char_u*)tg.name, (int)tg.name_len);

    // full path of the file
    vim_strncpy(path, (char_u*)tg.file, MIN(tg.file_len, sizeof(path) - 1));
    if (!mch_isFullName(path))
    {
        vim_strncpy(path, t->dir, sizeof(path) - 1);
        STRNCAT(path, tg.file, MIN(tg.file_len, sizeof(path) - 1 - STRLEN(path)));
    }
    slash_adjust(path);
    dict_add_string(d, "filename", path);
    bore_dict_add_nocr(d, "cmd", tg.cmd, tg.cmd_len);
    if (tg.kind != NULL)
        dict_add_string_len(d, "kind", (char_u*)tg.kind, (int)tg.kind_len);
    if (tg.scope != NULL)
        dict_add_string_len(d, "scope", (char_u*)tg.scope, (int)tg.scope_len);
    if (tg.signature != NULL)
        bore_dict_add_nocr(d, "signature", tg.signature, tg.signature_len);
    if (tg.typeref != NULL)
        bore_dict_add_nocr(d, "typeref", tg.typeref, tg.typeref_len);
    dict_add_number(d, "line", tg.line);
    dict_add_number(d, "static", tg.is_static);
}

/*
 * "bore_tags({pattern}, {opts})" function
 *
 * Filter the tags in the tags files of {opts}.files, see bore_tagscan_score().
 * The first call for a tags file builds an index that is kept until the file
 * changes.  {opts} keys:
 *   files  list of tags files, full paths
 *   limit  the maximum number of returned tags (default 100)
 *   file   only the tags in this file (full path), ordered by line number
 *   cache  when false the index is not kept, e.g. for a temporary file
 *          (default true)
 * Returns a dict with "items", a list of dicts with the keys "name",
 * "filename", "cmd", "kind", "line", "static", "scope", "signature" and
 * "typeref" (when present),
 * best first, and "total", the number of matches.
 */
    void
f_bore_tags(typval_T* argvars, typval_T* rettv)
{
    bore_pick_query_T q;
    bore_pick_topk_T topk;
    bore_tagidx_T* idx[BORE_TAGIDX_CACHE];
    int idx_count = 0;
    list_T* items;
    list_T* files = NULL;
    char_u* file_filter = NULL;
    char_u* query;
    int limit = 100;
    int cache = TRUE;
    int total = 0;
    int i;

    if (rettv_dict_alloc(rettv) == FAIL)
        return;
    items = list_alloc();
    if (items == NULL)
        return;
    if (dict_add_list(rettv->vval.v_dict, "items", items) == FAIL)
    {
        list_free(items);
        return;
    }

    if (check_for_string_arg(argvars, 0) == FAIL
            || check_for_dict_arg(argvars, 1) == FAIL)
        goto done;

    {
        dict_T* d = argvars[1].vval.v_dict;
        dictitem_T* di;

        if (d != NULL)
        {
            limit = (int)dict_get_number_def(d, "limit", 100);
            di = dict_find(d, (char_u*)"files", -1);
            if (di != NULL && di->di_tv.v_type == VAR_LIST)
                files = di->di_tv.vval.v_list;
            di = dict_find(d, (char_u*)"file", -1);
            if (di != NULL && di->di_tv.v_type == VAR_STRING
                    && di->di_tv.vval.v_string != NULL
                    && *di->di_tv.vval.v_string != NUL)
                file_filter = di->di_tv.vval.v_string;
            cache = dict_get_bool(d, "cache", TRUE);
        }
    }
    if (limit <= 0)
        limit = 100;
    if (files == NULL)
        goto done;

    CHECK_LIST_MATERIALIZE(files);
    {
        listitem_T* li;

        FOR_ALL_LIST_ITEMS(files, li)
        {
            bore_tagidx_T* t;

            if (idx_count >= BORE_TAGIDX_CACHE)
                break;
            if (li->li_tv.v_type != VAR_STRING || li->li_tv.vval.v_string == NULL)
                continue;
            t = cache ? bore_tagidx_get(li->li_tv.vval.v_string)
                      : bore_tagidx_build(li->li_tv.vval.v_string);
            if (t != NULL)
                idx[idx_count++] = t;
        }
    }

    // no bigger heaps than there are tags, e.g. for "all of them"
    {
        int count = 0;

        for (i = 0; i < idx_count; ++i)
            count += idx[i]->count;
        limit = MIN(limit, MAX(count, 1));
    }

    query = tv_get_string(&argvars[0]);
    bore_pick_query_init(&q, (char*)query);
    if (bore_pick_topk_init(&topk, limit) == FAIL)
        goto done;

    for (i = 0; i < idx_count; ++i)
    {
        int file_id = -1;

        if (file_filter != NULL)
        {
            file_id = bore_tagidx_find_file(idx[i], (char*)file_filter);
            if (file_id < 0)
                continue;
        }
        bore_tagidx_query(idx[i], i, (char*)query, &q, file_id, limit, &topk, &total);
    }

    bore_pick_topk_sort(&topk);
    for (i = 0; i < topk.size; ++i)
        bore_tagidx_add_item(idx[topk.heap[i].src], topk.heap[i].idx, items);
    bore_pick_topk_free(&topk);

done:
    if (!cache)
    {
        for (i = 0; i < idx_count; ++i)
            bore_tagidx_free(idx[i]);
    }
    dict_add_number(rettv->vval.v_dict, "total", total);
}

/*
 * Merging sorted tags files.
 */

#define BORE_MERGE_MAX_INPUTS 64

typedef struct bore_merge_in_T
{
    bore_mapfile_T map;
    const char* end;
    const char* pos;    // start of the current line
    const char* eol;    // just after the current line
} bore_merge_in_T;

    static void
bore_merge_next(bore_merge_in_T* in)
{
    in->pos = in->eol;
    if (in->pos < in->end)
    {
        const char* nl = memchr(in->pos, '\n', in->end - in->pos);
        in->eol = nl != NULL ? nl + 1 : in->end;
    }
}

    static int
bore_merge_open(bore_merge_in_T* in, const char_u* fname)
{
    vim_memset(in, 0, sizeof(*in));
    if (bore_mapfile_open(&in->map, (char*)fname) == FAIL)
        return FAIL;
    if (in->map.data == NULL)
        return OK;  // empty, nothing to merge
    in->end = in->map.data + in->map.len;
    in->eol = in->map.data;
    bore_merge_next(in);
    return OK;
}

    static void
bore_merge_close(bore_merge_in_T* in)
{
    bore_mapfile_close(&in->map);
    in->end = in->pos = in->eol = NULL;
}

    static int
bore_merge_cmp(const char* a, size_t alen, const char* b, size_t blen)
{
    int r = memcmp(a, b, MIN(alen, blen));

    if (r != 0)
        return r;
    return alen < blen ? -1 : alen > blen ? 1 : 0;
}

/*
 * "bore_mergetags({files}, {output})" function
 *
 * Merge sorted tags files, e.g. made by parallel ctags jobs, into {output},
 * like "sort -m -u".  The "!_TAG_" header lines are taken from the first
 * file.  The result is written to "{output}.tmp" and then replaces {output},
 * a cached bore_tags() index of {output} is dropped.  Returns the number of
 * tag lines written, -1 on failure.
 */
    void
f_bore_mergetags(typval_T* argvars, typval_T* rettv)
{
    bore_merge_in_T in[BORE_MERGE_MAX_INPUTS];
    int in_count = 0;
    char_u* output;
    char_u* tmp = NULL;
    FILE* fd = NULL;
    const char* prev = NULL;
    size_t prev_len = 0;
    varnumber_T count = 0;
    int ok = FALSE;
    int i;

    rettv->v_type = VAR_NUMBER;
    rettv->vval.v_number = -1;
    if (check_for_list_arg(argvars, 0) == FAIL
            || check_for_string_arg(argvars, 1) == FAIL
            || argvars[0].vval.v_list == NULL)
        return;
    output = tv_get_string(&argvars[1]);

    {
        listitem_T* li;

        CHECK_LIST_MATERIALIZE(argvars[0].vval.v_list);
        FOR_ALL_LIST_ITEMS(argvars[0].vval.v_list, li)
        {
            if (in_count >= BORE_MERGE_MAX_INPUTS)
            {
                emsg(_(e_invalid_argument));
                goto theend;
            }
            if (bore_merge_open(&in[in_count], tv_get_string(&li->li_tv)) == FAIL)
            {
                bore_merge_close(&in[in_count]);
                semsg(_(e_cant_open_file_str), tv_get_string(&li->li_tv));
                goto theend;
            }
            ++in_count;
        }
    }

    tmp = concat_str(output, (char_u*)".tmp");
    if (tmp == NULL)
        goto theend;
    fd = mch_fopen((char*)tmp, "wb");
    if (fd == NULL)
    {
        semsg(_(e_cant_open_file_str), tmp);
        goto theend;
    }
    setvbuf(fd, NULL, _IOFBF, 1 << 20);

    // the header of the first file, skip the header of all files
    for (i = 0; i < in_count; ++i)
    {
        while (in[i].pos < in[i].end && in[i].end - in[i].pos >= 6
                && STRNCMP(in[i].pos, "!_TAG_", 6) == 0)
        {
            if (i == 0)
            {
                fwrite(in[i].pos, 1, bore_line_len(in[i].pos, in[i].eol), fd);
                fputc('\n', fd);
            }
            bore_merge_next(&in[i]);
        }
    }

    // merge the sorted lines, skipping duplicates
    for (;;)
    {
        int best = -1;
        size_t best_len = 0;
        size_t len;

        for (i = 0; i < in_count; ++i)
        {
            if (in[i].pos >= in[i].end)
                continue;
            len = bore_line_len(in[i].pos, in[i].eol);
            if (best < 0 || bore_merge_cmp(in[i].pos, len, in[best].pos, best_len) < 0)
            {
                best = i;
                best_len = len;
            }
        }
        if (best < 0)
            break;
        if (best_len > 0 && (prev == NULL
                    || bore_merge_cmp(prev, prev_len, in[best].pos, best_len) != 0))
        {
            fwrite(in[best].pos, 1, best_len, fd);
            fputc('\n', fd);
            prev = in[best].pos;
            prev_len = best_len;
            ++count;
        }
        bore_merge_next(&in[best]);
    }

    ok = !ferror(fd);
    if (fclose(fd) != 0)
        ok = FALSE;
    fd = NULL;
    if (!ok)
    {
        emsg(_(e_error_while_writing));
        goto theend;
    }

    // drop the index of the old file, it is mapped and cannot be replaced
    bore_tagidx_drop(output);

    {
        WCHAR wtmp[BORE_MAX_PATH];
        WCHAR wout[BORE_MAX_PATH];

        if (MultiByteToWideChar(CP_UTF8, 0, (char*)tmp, -1, wtmp, BORE_MAX_PATH) <= 0
                || MultiByteToWideChar(CP_UTF8, 0, (char*)output, -1, wout, BORE_MAX_PATH) <= 0
                || !MoveFileExW(wtmp, wout, MOVEFILE_REPLACE_EXISTING))
        {
            emsg(_(e_error_while_writing));
            goto theend;
        }
    }
    rettv->vval.v_number = count;

theend:
    if (fd != NULL)
        fclose(fd);
    for (i = 0; i < in_count; ++i)
        bore_merge_close(&in[i]);
    if (tmp != NULL && rettv->vval.v_number < 0)
        mch_remove(tmp);
    vim_free(tmp);
}

#endif // FEAT_EVAL

#endif // FEAT_BORE
