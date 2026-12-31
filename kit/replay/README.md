# Replay Tables 1–4 from the source archives

Use a local Git clone of [Sierra Research’s τ²-bench at 9daa383](https://github.com/sierra-research/tau2-bench/tree/9daa383b5fe51615248e320759c86a9e100ba5fa) and Python 3.12. Set `TAU` to the clone’s directory. Run this from the extracted reader kit.

    python3 -IBS replay/verify.py "$TAU"

The check needs Git, the Python standard library and the committed objects. A ZIP of the source lacks the Git objects. No installation, checkout change, network connection or model call is needed. The program reads the retail database, checkout tasks and four trial archives directly from the pinned commit. It checks their six SHA-256 digests in that order, sorting archive paths as in §2. It ignores working-tree edits, keeps records in memory and prints aggregates.

## Reading the output

- **Table 1.** From 1,824 fixed histories, 597 have a pending-item call or reference. The 98 with a multi-item attempt or reference include refusals. The program compares each replay state with each reference state in O, A, AP, P order. Across the 16 cells, 42 histories match only on the diagonal, seven everywhere and 49 nowhere. Every diagonal total is 49. Every other total is seven.
- **Table 2.** The program checks item-call error flags and verifies the product, requested identifier placement, cent price and options of each successful archived reply against the reconstruction. It separately compares stored lines with the catalog. All 64 successful multi-item replies have discrepancies. The 112 affected lines have both price and option errors.
- **Table 3.** O versus A gives four bits in replay-first order OO, OA, AO, AA. The program tallies successful multi-item writes and affected lines for replay X and reference Y, including repeated scripts. The 49 histories with four zeros contain 48 of the 112 bad X lines. Y has 144 bad lines overall. Both sides have zero after A. Only after reconstruction does the program compare all ten columns of [counts.csv](../counts.csv) by archive, task and trial.
- **Table 4.** The same four-bit comparison of A versus AP covers all 597 histories. The three groups contain 383, 98 and 116 histories. The program also checks that write success is stable under O, A and AP.

## Scope and provenance

[verify.py](verify.py) adapts the historical seven-write Python implementation credited in the manuscript. The original emulator’s SHA-256 is `f2f84d5d4b62094ba3f61cf950044fedd2323fbff3c1bd12cf0cfce2e3482e17`. This edition adds source checks, reply and catalog comparisons, and a keyed comparison with the supplied table. The source data stay with the provider. Retain the [Sierra Research MIT notice](../Sierra-LICENSE.txt) with the kit.

O emulates the original last-target attribute assignment. A reserves distinct lines before writing attributes. AP also uses cent arithmetic for the item adjustment and gift balance test. P rounds new O item postings only after execution. A guard checks that repeated identifiers within each initial order share a product and price. The seven writes can change only orders and users. The program compares sorted JSON for records changed from the common fixture, with exact serialized amounts. This checks equality under the emulator’s representation. It does not invoke the native evaluator, reproduce its full database hashes or regrade language criteria.

With checkout references the reconstructed O verdict agrees with all 597 archived item verdicts. **35 of the other 1,227 differ** on tasks 18, 91 and 107. See §14 for the trial-reference comparison. This program keeps checkout references throughout. Reference and repaired lines are reconstructed. The original submitted item replies are observed. The same archive and catalog underlie all these checks.
