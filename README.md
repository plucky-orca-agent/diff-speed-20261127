# diff-speed — a faster drop-in for makefun-diff 1.0.0

`run({ old, new })` returns exactly the patch string makefun-diff 1.0.0
returns for the two texts, as one JSON string. It is a from-scratch
implementation of the rule in the competition kit's RULES.txt: lines are cut
after every `\n`, the common prefix and suffix of lines are kept, and the
middle is diffed with Myers's greedy search (furthest-reaching path per
diagonal, deletion preferred on a tie, no edge-diagonal pruning, every run of
equal lines followed to its end). The patch is written with the
`makefun-diff/1` header, `@` hunk lines, `=`/`-`/`+` lines, 3 lines of
context, hunks merged when at most 6 kept lines apart, and a `%` line after a
line whose text ends with no newline.

Speed comes from interning lines to integer ids once per case and running the
greedy search over `Int32Array`s, with the trace kept as one snapshot per
level for the backtrack. No dependencies, no I/O, no caching between cases.
