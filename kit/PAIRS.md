# Joining the histories to the payment questions

From the Simulator folder, run this offline command with Python 3.12. It uses only the standard library and reads `pairs.csv`, `counts.csv` and `lean/Data.lean`.

    python3 -IBS reader.py

## Which histories disappear when only changed verdicts are reviewed?

Join the two CSVs on **archive, task, trial**. The row number in `counts.csv` is not a pair ID. Pairs run from 0 through 97 in file order and then stored simulation order after selection. In `Replay.archive` each tuple gives the pair, side (0 replay, 1 reference) and target codes in request order. A side can have zero, one or several successful requests.

The reader checks the 98 keys and 156 ordered baskets. In these baskets all target prices within a request differ. Under the original last-target rule each nonfinal position contributes one bad line. The reader checks both sides' counts for every history. The 42 changes (1001) miss 48 of 112 bad replay line occurrences across 22 histories. Task 20 alone accounts for 29 of the 48.

## What would those missing questions cost?

Keep **all 156 original payment constraints**. Change only the available questions. Use §5.8's conditional pricing rule, trusted baseline and exact signed amounts. The six observable outside offsets are free and the other four outside offsets are zero. The reader solves the ternary equations directly and checks all 19,683 feasible assignments. Repeated questions with identical eligible targets impose the same equation.

| Questions permitted | Indexed choices | Assignments giving only zero answers, including zero |
| --- | ---: | ---: |
| All selected histories | 412 | 1 |
| Omit only replay 12 with target 3 last | 411 | 3 |
| Only the 42 histories with changed verdicts, both sides | 212 | 81 |

Pair 12 is archive 0, task 72, trial 1. It fails all four O/A comparisons (0000). Its replay targets are [3, 24] and its reference target is [3]. Moving 3 last is the only question that sees 24. The 42-history restriction leaves 106 choices on each side and exposes only 15 and 21 among the six outside targets. Targets 16, 20, 22 and 24 can each take three values independently, giving 81 indistinguishable assignments. This is a derived consequence of the coded menu. It does not measure agent behavior.

## Optional check against the pinned records

Use an existing local copy of [Sierra Research τ²-bench at 9daa383](https://github.com/sierra-research/tau2-bench/tree/9daa383b5fe51615248e320759c86a9e100ba5fa). The six JSON paths in `reader.py` must be present as files with their pinned SHA-256 digests. No simulator installation or Git command is needed.

    python3 -IBS reader.py --source "/path/to/tau2-bench"

The reader selects attempts or checkout references with more than one source item, including failed attempts. It recomputes the key in memory, binds replay calls to replies and checks first-unused original positions, target codes, price and options. It numbers the 15 nonfinal product/variant pairs in lexicographic order, then the ten remaining pairs in the same way. It checks 70 signed replay receipts to the cent, computes 86 reference adjustments from catalog prices, and compares the original archived database bit and the 42 successful request matches.

The default check relies on the supplied tables. Digests check consistency with this edition. Neither command executes the simulator, establishes reference success independently or recomputes the mixed and repaired verdicts. The check reads the literal Lean table without rebuilding the proofs. The [Sierra notice](Sierra-LICENSE.txt) applies to the underlying source.
