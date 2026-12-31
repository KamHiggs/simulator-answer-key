# When the Simulator and Its Answer Key Share a Bug

**Kamden Higgs · Higgs AI · AI-assisted preprint** · [ORCID](https://orcid.org/0009-0008-4644-6274)

In a τ²-bench replay, a bottle and a keyboard showed the price of the shoes. The recorded payment adjustment was still correct. We checked what a comparison of final records could miss.

[Read the paper](kit/Manuscript.pdf) · [Markdown version](kit/Manuscript.md) · [Reproduce a result](kit/README.md) · [Download the kit](https://github.com/KamHiggs/simulator-answer-key/releases/download/paper-v1/Simulator.zip)

![“When the Simulator and Its Answer Key Share a Bug,” an AI-assisted preprint by Kamden Higgs, Higgs AI. A known τ²-bench bug at revision 9daa383 puts the shoe price of 158.67 on three lines. The catalog lists the bottle at 54.85 and keyboard at 272.33. The reply shows a subtotal of 476.01 instead of 485.85. The payment adjustment of +49.63 is correct.](assets/Simulator.png)

## What the comparison shows

A line-item audit confined to changed verdicts would skip 48 of 112 incorrect replay lines. All 48 occurred in 22 of the 49 histories whose final databases mismatched in all four comparisons. The mismatches were visible.

We selected 98 of 1,824 archived runs at commit 9daa383. A one-sided repair changed 42 matches across five repeated reference scripts. Fixing both sides restored the same 49 matches. These are repeated line occurrences in a benchmark. The separate payment model uses constructed cent offsets.

## What this adds

Earlier reports identified the defect, shared evaluation, five scripts and repairs. We compare repairs on each side and show what information disappears when test selection follows verdict changes. See references 2–4. Start at Table 3a, then try removing a single measurement in Appendix A.

## Run the checks

From this repository root, use Python 3.12 with assertions enabled. The first command checks the files and calculations. The second also rebuilds the selected proofs with Lean 4.24.0 on your path. Use a clean copy. Both run offline with these tools installed.

~~~sh
python3 -IBS kit/check.py --files
python3 -IBS kit/check.py
~~~

The internal recount returns 48 of 112 using the shipped projection. The source check joins the 98 keys and verifies six input digests. The separate seven-write emulator can then replay the comparison. The native runtime remains outside this edition. The [input digest list](kit/INPUTS.txt) and [reader guide](kit/README.md) identify the separately supplied data. The paper sets out the limits of what has been checked.

| Version 1 release file | SHA-256 |
| --- | --- |
| Simulator.pdf | `41236d51a296fd12fde36f4992b650f0adfcc023d89ea2865a8cac57df99ce28` |
| Simulator.zip | `948204e18d3b13feefb6d3c9ce9e9d7b64cea6873ba3f7335066569782a030fd` |

## Attribution

The manuscript discloses AI assistance. The author takes responsibility for the work. Independent reproduction and references to related results are welcome.

[Original code and Lean under MIT](LICENSE) · [Original text and figures under CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Scope and third-party notices](LICENSES.md)
