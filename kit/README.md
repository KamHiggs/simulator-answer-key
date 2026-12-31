# When the Simulator and Its Answer Key Share a Bug

[Kamden Higgs](https://orcid.org/0009-0008-4644-6274) · Higgs AI · 30 December 2026 · Preprint · v1

[Read the paper](Manuscript.pdf) · [Plain text with tables](Manuscript.md) · [Check the files](SHA256SUMS)

## Start here

Extract the ZIP and open a terminal in this folder. Use Python 3.12 with assertions enabled. The first command checks the supplied files. The second also rebuilds the selected proofs from source in an empty temporary directory. It requires a local Lean 4.24.0 on PATH. Both work offline.

    python3 -IBS check.py --files
    python3 -IBS check.py

The [build order](order.txt) includes dependencies that contain results beyond this paper. The Lean sources use the standard library. File checks establish consistency with this edition. The proofs start from stated assumptions. This focused edition excludes the historical review archive, all raw datasets and the full experimental runtime.

## What changed when the answer key changed?

A one-sided repair changes 42 of 98 database comparisons. Both repaired together give the original 49 matches. The seven histories matching in all comparisons contain no successful multi-item changes. A changed verdict identifies sensitivity. Determining which record is right requires a separate check.

Both commands recount [Table 3](counts.csv) with [lines.py](lines.py). The four positions compare original/original, original/repaired, repaired/original and repaired/repaired in that order, replay side first. Count replay discrepancies within the group with four zeros. You should recover **48 of 112** occurrences. Records can repeat the same task. Those 48 are lines, not additional tasks.

The CSV selects ten columns from the frozen per-history table, preserving order and every row. Archive and trial are indices. The multi columns count successful multi-item changes and the after columns count remaining discrepancies. The numeric baskets in [Data.lean](lean/Data.lean) encode ordered target labels. These extracts let a reader audit the arithmetic. The separate pinned input check tests extraction from the archived calls.

## Why keeping failures matters

Both commands run [the keyed join](PAIRS.md), compare the 42 IDs to [Filter.lean](lean/Filter.lean), and recompute the full partition in [partition.py](partition.py). With all 156 original payment constraints and all six observable outside offsets free, every possible complete answer list under the 42-history restriction leaves 81 assignments. Shorter lists can leave more. Lean checks this result on the supplied rows and identifiers. [Unknown.py](Unknown.py) separately checks the hidden-suspect calculations.

For the independent [seven-write replay](replay/README.md) and [source join](PAIRS.md), supply the pinned local copy of τ²-bench. The first command below reads six materialized JSON files. The second requires the corresponding Git objects. Neither contacts the network.

    python3 -IBS reader.py --source "/path/to/tau2-bench"
    python3 -IBS replay/verify.py "/path/to/tau2-bench"

## Which reading can an auditor afford to lose?

- [Full](lean/Full.lean) checks the named-suspect recovery bound and its lower bound. See §§5.8–5.10 for the conditional billing rule and exact measurement model.
- [SingleChoice](lean/SingleChoice.lean) keeps all but one of the 412 choices. Its five declarations check the indexed menu, compare a one-cent change at target 24 with zero, extend indistinguishability to adaptive plans and rule out universal zero certification and exact recovery with those 411 choices when 24 is free.

The coded baskets derive from [Sierra Research’s τ²-bench](https://github.com/sierra-research/tau2-bench/tree/9daa383b5fe51615248e320759c86a9e100ba5fa). See the [source notice](Sierra-LICENSE.txt). The original simulator, full field supplements, native intervention logs and raw transactions are outside this edition. The emulator reconstructs Tables 1–4 under its own representation. It cannot certify the native evaluator, language outcomes or commercial losses.


## Attribution and scope

[Reuse and credit](LICENSES.md) · [Pinned inputs](INPUTS.txt). AI-assisted research. The authorship and scope statements in the paper describe the internal checks. The supplied evidence supports a focused reproduction. Recounting the source archive requires the external inputs below.
