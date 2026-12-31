# When the Simulator and Its Answer Key Share a Bug

_How a shared error survives evaluation and what payments can reveal in τ²-bench_

**Kamden Higgs** · Higgs AI · [ORCID 0009-0008-4644-6274](https://orcid.org/0009-0008-4644-6274)

### Abstract

A retail agent and its answer key use the same simulator. If it writes the wrong prices on both sides, the databases can match. Among 1,824 archived runs we select 98 with a multi-item request or reference and reproduce a known defect. Fixing item attributes on either side alone reduces the number of matches from 49 to seven. Fixing both restores exactly the original 49. The 42 sensitive histories repeat five reference scripts.

**Reviewing only changed verdicts would miss 48 of 112 discrepant replay lines.** Those 48 come from 22 persistent failures. Rounding only new postings gives the same match pattern as the attribute repair. Database equality alone cannot distinguish the causes.

In a separate constructed billing model for 15 variants, 70 recorded adjustments admit 27 assignments of −1, 0 or 1 cent under a conditional pricing rule and 63 under an every-replacement rule. Adding 86 computed reference adjustments leaves these sets unchanged. Under the conditional rule, allow a known subset of q of six observable outside targets to vary too. Fix all other outside offsets at zero. With fresh starts, a trusted baseline and exact signed readings before authorization, the optimal worst-case cost of recovery or zero certification is **3 + q** tests on a menu of 412 indexed reorderings. When all six are free, restricting tests to the 42 changed histories makes both tasks impossible. Each complete answer list then admits 81 assignments.

## 1. What does a match certify?

A shopper replaces two items. The tool records both requested identifiers but gives both lines the second item’s price and options. The evaluator runs the same tool to build the answer key. The two databases agree. A maintainer fixes the tool on both sides, runs the comparison again and sees the same database-match verdict. One persistent failure, pair 12, supplies the only test of a particular price (§5.8 and Appendix A).

Earlier reports [2–4] identify the defect, the shared evaluator, the five reference scripts and two repair strategies. We compare the same histories across interventions, check individual fields even when a verdict never changes, and ask how many additional observations distinguish price assignments consistent with the payments. Section 5.6 follows one such test from a receipt to a one-cent discrepancy.

---

## 2. Histories and comparison rule

We use Sierra Research’s τ²-bench [1] at commit

`9daa383b5fe51615248e320759c86a9e100ba5fa`

Four English retail files each contain 114 tasks with four trials per task. The agent configurations in file order are Claude 3.7 Sonnet, GPT-4.1, GPT-4.1 mini and o4-mini. We verify the files against Git and key each history by file index, task and trial. Pair numbers start at zero among the selected histories, following file order and then the stored sequence of simulations in each file. Sorting by task changes these numbers. Join pairs.csv to counts.csv by archive, task and trial. In Data.lean, 0 denotes replay and 1 reference in the side field. An earlier study of locks and empty requests [7] used the same archive. Prior inspection informed the selections here. We retain repeats and make no model ranking.

### Selection

We examine changes to pending orders via `modify_pending_order_items`. A multi-item attempt supplies more than one source identifier, including calls that return an error. A history qualifies if it contains such an attempt or its reference specifies a multi-item change. Five reference scripts supply 80 histories. Attempts alone add 18. Section 6 places these 98 within the 597 histories with any item attempt or reference.

### Four states on each side

For a fixed history, X denotes the final replay database and Y the final reference database. We keep the arguments and order of calls fixed. Each execution starts from a fresh copy of the retail fixture. We distinguish four conditions.

**O · Original.** Run the pinned tool unchanged.

**A · Attribute repair.** Reserve a distinct original line for each requested replacement before mutation, following the approach in [4]. Write that line’s target attributes. Retain the original arithmetic. Section 7 examines a second repair.

**AP · Attribute repair and cent arithmetic.** In A, calculate the signed adjustment and compare gift balances using integer cents. Convert the adjustment for posting. The resulting database still stores floating-point amounts.

**P · Posted amounts only.** After O finishes, round only the new payment amounts from successful pending-item changes to cents on a copy. Leave the decisions, item attributes, transaction directions and balances untouched. This is a comparison of final states. P never executes a purchase.

For any two conditions i and j we report four bits in order. Compare X under i to Y under i and j, then X under j to Y under i and j. A 1 means equality. Thus 1001 means the two like-version comparisons match and both mixed comparisons fail.

---

## 3. The 42 matches that disappear and return

We compare all four final states on the replay side with all four on the reference side. Each entry in Table 1 sums a separate equality test over the same 98 histories. We compare SHA-256 digests of serialized retail databases without numerical tolerance. Section 6 checks the native evaluator separately for the three executable conditions.

| Replay / reference | O | A | AP | P |
| --- | --- | --- | --- | --- |
| O · Original | 49 | 7 | 7 | 7 |
| A · Attributes | 7 | 49 | 7 | 7 |
| AP · Attributes and cents | 7 | 7 | 49 | 7 |
| P · Posted amounts only | 7 | 7 | 7 | 49 |

_Table 1. Database matches out of 98. Rows vary the replay, columns vary the reference. P rounds new item postings only after execution._

### Why retaining the pairing matters

A total of 49 on each diagonal cell could hide gains offset by losses. We therefore compare the four states within each history. For **42 histories** each side has four distinct states. Each replay state matches its corresponding reference and none of the other three. **Seven histories** match in all 16 cells. The other **49** match in none. These three patterns account for the entire table.

For each of the 42, changing just the attributes on one side (O versus A) breaks the match. So does rounding only that side’s postings (O versus P). Even with both sets of postings normalized, the attribute comparison (P versus AP) gives 1001. Checking these contrasts on the same histories removes a possible explanation based on different samples.

### What equality alone cannot identify

Suppose the observation consists only of the bits reporting whether each replay state equals each reference state. Apply any one-to-one relabeling to the set of states on both sides. A pair is equal after relabeling exactly when it was equal before. Thus the whole observation is unchanged. In particular, on a history with four distinct corresponding states, one can exchange the states assigned to A and P on both sides without changing a single bit.

The observation therefore cannot identify which pair differs in price and options and which differs only in the payment record. The intervention definitions and field checks provide information that the equality bits discard. This elementary ambiguity applies even with a perfect equality test.

---

## 4. Replicating the shared item error

The pinned tool looks up each target variant while computing a price difference. A second loop writes the requested identifiers but reuses the final variant’s price and options [2]. To check a recorded response, queue the original line positions by source identifier. For each requested pair, take the first unused original position and look up its target under that line’s product. Separately compare each stored price and option set to the catalog for its stored product and variant. Round monetary comparisons to cents, half up, leaving benchmark arithmetic unchanged.

| Request | Attempts | Errors | Successes | Flagged responses | Bad lines |
| --- | --- | --- | --- | --- | --- |
| Single | 534 | 41 | 493 | 0 | 0 |
| Multiple | 115 | 51 | 64 | 64 | 112 |

_Table 2. Calls across 1,824 histories. No call had an empty source list. A flagged response contains at least one incorrect line._

All 2,978 initial lines agree with the catalog. All 64 successful multi-item calls put the requested identifiers in the expected positions. Both price and options are wrong on each of the 112 affected lines. In all 64 responses the signed adjustment agrees with the requested catalog change. In none does it agree with the change in displayed totals.

### Where the bad lines occur

| O versus A | Histories | Replay writes¹ | Reference writes¹ | Bad X lines | Bad Y lines |
| --- | --- | --- | --- | --- | --- |
| 1001 | 42 | 42 | 42 | 64 | 64 |
| 1111 | 7 | 0 | 0 | 0 | 0 |
| 0000 | 49 | 22 | 38 | 48 | 80 |
| Total | 98 | 64 | 80 | 112 | 144 |

_Table 3. Original line discrepancies in replay X and reference Y. ¹ Successful multi-item changes. The 49 persistent failures contain 48 of the 112 discrepant replay line occurrences (42.9%). A review limited to the 42 one-sided verdict changes skips those 48. Line occurrences can repeat across histories. A leaves zero flagged lines on either side._

Among 81 histories with a successful multi-item change, 63 have such changes on both sides, 17 only on the reference side and one only on replay. All 42 original matches among those 81 come from the 63. The seven invariant matches come from the 17 histories with no such change on either side.

Tasks 20, 21, 36, 37 and 100 contribute 1, 14, 7, 13 and 7 of the 42 histories. Each execution of the corresponding reference gives 3, 1, 2, 2 and 1 incorrect lines respectively. Sixteen repetitions per script account for all 144 reference line occurrences. These are clustered observations.

---

## 5. Which fields explain the match?

### Reading the original requests

We inspected the archived JSON and the paired tables without invoking the simulator. Every requested source in the successful multi-item calls and the five references has an unambiguous original position. The final target’s attributes predict the stored price and options on every changed line in all 64 successful responses.

All 42 histories with pattern 1001 use exactly the reference arguments for the item change. Each has identical incorrect positions and failure flags on the two original sides. File counts are 13, 8, 9 and 12. Of the 42, 34 come from tasks with language assertions we did not regrade.

Among the 49 histories that never match, 17 also share nonempty error positions and flags. Comparing the two item requests, ten differ only in targets, three only in payment method and two in both. In the two remaining cases the item requests coincide, but the replay omits a separate return specified in task 100. Five more successful multi-item replays have different error maps. The other 27 histories lack such a successful replay.

For example, in file 0 on task 20, trials 0 and 1 both put the fourth target’s attributes on lines 1 to 3. Trial 1 requests the same four targets as the reference and gives 1001. Trial 0 differs on target four and gives 0000. Fixing the attributes leaves the differing identifier intact.

### Can correcting only flagged fields reproduce the repair?

Normalizing every price to the catalog could conceal a second change that agrees to the cent. We marked failing fields on O alone. We then copied catalog values into just those fields on 112 replay and 144 reference lines. With sorted keys and no further rounding, the reconstructed databases matched all 196 repaired databases exactly, for lookup and reserve with the original arithmetic. This retains identifiers, positions and payment records.

On each of the 42 sensitive matches, replacing just the prices or just the options with their repaired values on one side breaks the original match. Neither change alone restores agreement with the fully repaired side. Every flagged line fails both checks, so the archive supplies no examples of an isolated single-field defect.

The separate request check matters. Two different wrong prices can normalize to the same value. Conversely, swapping two target identifiers with identical prices and options can preserve the unordered basket and pass a catalog check. The original-position check detects the swap. These are synthetic controls.

---

## 5.1. A one-cent error as a control

Can more detailed comparisons identify the right repair without checking the catalog? We constructed a second rule that is wrong on every price it changes and compared the two rules on the same histories.

### Separate switches for three fields

After the original executions, independently switch the stored prices to their requested catalog prices, switch options to their catalog values, and round newly posted item-adjustment amounts to cents. Use all eight subsets on each side. Leave balances and transaction direction untouched. These are edited final states. They need not be feasible intermediate trajectories. Across all 98 pairs the edits to both attributes reproduce A exactly. Adding the amount change reproduces AP.

In the resulting eight-by-eight table each diagonal has 49 matches and every other cell has seven. The same 42 histories each give eight distinct states per side. Each side contributes 64 changed prices, 64 changed option records and 42 changed amounts on these histories. Nineteen of the 49 histories that never match also have eight distinct states on each side.

### What ignoring a field reveals

Mask a block by ignoring that field on both sides at the union of the affected positions, keeping the rest of the serialized state. Missing entries stay missing. Check every subset of the three blocks. On each sensitive history, equality is equivalent to agreement on just the visible switches. Ignoring zero, one, two or three blocks gives respectively 8, 16, 32 or 64 matches among the 64 pairs. Each hidden switch frees one binary choice on the second side. The seven invariant and 49 never-matching histories retain their classifications throughout.

### A one-cent falsification

At each price that would actually change, substitute the catalog price plus one cent. With the price switch on, all 112 affected replay prices and 144 reference prices now differ from the catalog. Each also differs from its original erroneous value. Applying the false rule to both sides preserves every comparison, including the masks.

Of 50,176 comparison bits, 28,672 are fixed by absent edits or by differences outside the masks. The other 21,504 come from just five repeated scripts.

These are repeated deterministic checks on 98 histories. Applying the false rule to just one side, in either direction, takes the four unmasked price-on diagonals from 49 matches to seven. All other cells stay fixed. The catalog distinguishes the rules. So does comparing line totals with postings. The next question is whether an error can survive both agreement and reconciliation.

---

## 5.2. What additional evidence can resolve agreement?

**Proposition.** Suppose each field can be relabeled by its own one-to-one function, used on both sides. Comparing any two records on any chosen subset of fields gives the same equality answer before and after relabeling. Thus even a procedure that chooses its next subset after seeing earlier answers cannot distinguish these two worlds from agreement tests alone.

For each visible field, injectivity preserves inequality and applying the same function preserves equality. Take the conjunction over the visible fields. An adaptive procedure receives the same first answer and, by induction, the same transcript. This states a sufficient condition for indistinguishability. We directly tested the price control in section 5.1 on the observed collection. We do not assume that adding a cent to selected positions is globally injective on every possible database.

### The cost of independent checks in a restricted model

Consider m binary fields with freely chosen orientations. A hidden bit h for each field specifies whether the field keeps or flips its labels. An auditor may request any number of masked comparisons of arbitrary inputs under the same hidden orientations. A trusted check of one field reveals its orientation. The goal is to recover the entire orientation vector exactly for every possible assignment.

Exactly m distinct trusted checks are necessary and sufficient, even with adaptive testing. A shared flip preserves equality, so comparison replies can be generated from the inputs and the mask alone. If an auditor skips a field on some run, reverse only its hidden bit. Every answer on that run stays fixed. The auditor follows the same path and gives the same answer, which cannot be correct in both worlds. Checking each field once attains the bound.

The Agreement module in S4 proves invariance under fieldwise injections, invariance for hidden flips, the need to visit every field and recovery by visiting all fields. S5 Transcript.lean adds comparison nodes explicitly and eliminates them while preserving both answers and charged visits. The result assumes exact deterministic recovery and individual trusted checks. A catalog lookup may constrain several fields at once. If comparing different coordinates with each other were free, relative flips and one reference bit would suffice for a nonempty vector. The proposition gives no lower bound on the number of catalog calls in this benchmark.

### Two ways to break the one-cent control

For a price of 100 cents, suppose the replay has 103 while the reference already has 100. The right repair yields 100 on both sides. The false repair gives 101 and 100. Even with errors on both sides, a starting price of 101 would collide with the false correction. In the archive the affected positions align on all 42 sensitive histories and every starting error exceeds one cent. These are conditions of this result.

---

## 5.3. When the price errors balance

A check against recorded payments can expose uniform inflation. A harder question is whether positive and negative errors can cancel consistently across different baskets. We require one offset per affected product and variant pair, shared across histories, with possible values of minus one, zero or plus one cent. Apply it only at positions where the price switch would change a price. It affects the correction rule. The underlying catalog stays fixed.

### What the comparison can see

There are 15 such variants among 112 replay and 144 reference positions. For the 42 sensitive histories, the two sides have identical sites, original prices and intended targets. Each candidate price differs from the original. Equal switch settings therefore still agree on price and unequal settings still differ, unless the mask hides price. The seven invariant pairs have no edits. Each of the remaining 49 pairs differs outside the masked blocks. It follows that all 14,348,907 assignments give identical agreement bits.

We checked the restrictions of this family to each history pair. This takes 1,754 local assignments including repeats, since only the variants present in that pair can affect its result. The argument concerns comparisons within a history under the eight switches and eight masks. It does not include value inspection or comparing two different histories.

### What the payments can see

Subtract the line total before a successful modification from the corrected total. In cents the difference equals the signed adjustment, positive for a payment and negative for a refund. We matched 70 such amounts to recorded replay replies rounded to cents. We computed 86 others from reference actions and catalog prices, then checked the postings in the repaired simulator. Omitting those 86 leaves the same distinct equations under both rules. Of all 156 rows, twelve have no affected price. The rest give 13 distinct nonempty sets of affected variants, with no repeat inside a set.

To preserve every posting, each set must have offset sum zero. Number the variants 0 through 14 in the order given in S5. The rows have rank 12. Path measurements likewise constrain sums of link costs [15]. Here the rows describe postings and the unknowns are integer offsets. Over integer cents the complete solution, with all unlisted coordinates zero, is

> x(0) = x(1) = −x(11),   x(4) = −x(7),   x(12) = x(13) = −x(14).

There are three independent choices and 27 solutions. Restrict offsets to nonnegative values and only zero remains. The Balance module in S5 proves the solution of the transcribed equations. We checked the rows separately against the archive.

---

## 5.4. A repair that charges its own prices

We now require the repair to bill the prices it stores. In a separate execution of the reserve-and-cent method, start with the requested variant price. If it differs from the last requested variant’s price, add the assigned offset. Compute the bill with those prices before checking funds. Use that bill for the posting and any gift-card debit. The control makes no changes to the source checkout.

To check our instrumentation we ran all 27 assignments on each of the 196 sides. Across the 5,292 executions, flags, reserved positions and posting locations matched the unshifted implementation. After restoring only the predicted prices on a disposable copy, the full serialized database always matched it too. The 27 vectors of observed changes were distinct. Thus 26 incorrect assignments survive this test. This is a controlled variation of the item tool, separate from the native grading check in section 6.

### Does changing the request order expose the error?

Our first rule depends on which target is last. To illustrate the second rule, we added one cent for variants 0, 1 and 4, and subtracted one for 7 and 11 on every replacement involving them, including final positions. The offsets sum to zero on each observed replacement basket. Section 5.5 treats every assignment under this rule. This construction exploits the baskets present here. A different basket may expose it.

We reversed the paired source and target lists in each item request, leaving the order of calls fixed. Across 196 sides and four combinations of order and rule, the original and reversed requests gave identical serialized states within each rule. The wrong rule changed 164 stored prices on 82 sides in the original ordering, with all other fields unchanged. The control uses integer cents. The floating-point cases in section 8 test a different source of order dependence.

### How much checking suffices?

We return to the 27 assignments under the first rule, which applies offsets only where the price differs from the last target price. Suppose the auditor can inspect one variant’s signed offset per trusted lookup. With payment constraints in force, inspecting variants 0, 4 and 12 determines all offsets. On the all-correct path a deterministic auditor that skips any of the three disjoint groups cannot rule out an error confined to that group. Three are necessary even to certify the zero vector. Without the payment constraints all 15 individual offsets are free.

Alternatively, let a single inspection reveal all affected offsets on both sides of one archived pair. Without payment constraints the minimum is seven. Pairs 12, 19, 23, 41, 56, 71 and 87 cover all 15. No pair contains two members of the set 2, 3, 6, 9, 10, 12, 13. With payment constraints, pairs 41 and 71 cover the three free choices. No single pair does. Pair numbers are zero-based in S5. These are costs in specified inspection models. They say nothing about an unrestricted catalog interface.

---

## 5.5. What if every replacement carries the error?

Keep the 15 variants in §5.3 and charge the assigned offset on **every** replacement involving one of them, even when the target already has the final target’s price. Offsets elsewhere are zero. The bill uses these prices before authorization. The 156 postings now give ten empty rows and twelve distinct nonempty rows of rank eleven. These rows replace the earlier system. Variant 2 appears alone in §5.3. Here it appears only alongside 5 or 6.

### Counting the alternatives

Write a, t, p and q for offsets 0, 2, 4 and 7. Solving the zero-sum equations gives the following vector in index order, from 0 through 14.

> (a, a, t, 0, p, −t, −t, q, 0, 0, 0, −a, −p−q, −p−q, 0)

Let r be a positive integer and allow integer offsets from −r to r cents. The first rule has (2r + 1)³ solutions. Here a and t vary freely. Given p, exactly 2r + 1 − |p| choices of q keep both q and p + q in range. Summing over p gives 3r² + 3r + 1 choices of the pair. Hence there are **(2r + 1)²(3r² + 3r + 1)** solutions. Requiring both systems at once forces t = 0 and p + q = 0. At one cent these counts are 27, 63 and 9. For larger radii the formulas count solutions of fixed equations. We have not tested whether the corresponding requests would succeed.

Four individual checks suffice by the displayed vector. On the all-zero path, a correct tester must inspect a coordinate depending on a and another depending on t. One further check can reveal at most one of p, q or p + q up to sign. Each can vanish while the pair is nonzero, even at one cent. Four are necessary even adaptively.

### Executing all 63 assignments at one cent

As a consistency check, for each assignment we ran the integer-cent repair (AP) on 196 sides in both orders defined in §5.4. The 24,696 side executions contain 19,656 repeated postings. For each side and assignment the serialized results agreed across orders. Flags, reserved slots and posting positions matched the unshifted run. Every predicted offset was present. Restoring those prices recovered the baseline database. The 63 price signatures across the archive were distinct. Distinct signatures follow from coverage of all 15 indices. The execution check compares each result with its prediction. As a negative control, raising only variant 2 by one cent increased the signed posting on replay pair 5 (targets 5 and 2) by one cent. Variant 2 is last, so the same intervention under §5.3 had no effect. Raising 5 alone increased the posting by one cent under either rule. All four contrasts held on replay and reference. We make no claim about all field masks for this rule.

S5 gives the rows. For each of the 63 vectors, S6 skips the 69 outside positions and hashes the 343 in-scope offsets in original order, one byte each after adding one. Reruns of the same histories count only once.

---

## 5.6. Three requests under the correction rule

Assume the correction rule of §5.3 and its 15 variants. Each question starts from a fresh copy of the same state. The auditor chooses one of the 156 successful recorded or reference requests and moves one matched source and target to the end, preserving the other pairs’ order. Leaving the last pair in place is allowed. The answer is the signed adjustment in cents less the trusted adjustment for the original request under AP with zero offsets. The model supplies this amount before authorization and reveals no other fields or failure signals. The auditor knows the baskets and price comparisons. The baseline and tables are trusted. Repaired line prices are hidden.

### A test that uses only the 15 variants

Let a, b and c be the offsets at 0, 4 and 12. Consider these replay requests. Pair and target indices start at zero. In file 3, task 20, trial 2, pair 88 has a successful three-item replay request and a four-item reference. The databases disagree under all four comparisons (0000). The question uses only the successful replay request.

| Replay pair | Target moved last | Eligible indices | Signed difference |
| --- | --- | --- | --- |
| 88 | 11 | 0, 9 | a |
| 3 | 4 | 7, 12 | c − b |
| 3 | 7 | 4, 12 | c + b |

_Pair 88 contains 11, 0 and 9. Pair 3 contains 4, 7 and 12. The last target sets the exempt price. An eligible index can have offset zero._

The first answer gives a because x(9) = 0. Among baskets containing only these 15 variants, pair 88 alone isolates a up to sign. Half the sum of the last two answers gives c. Half their difference (third minus second) gives b. Section 5.3 then determines every offset.

### How an outside price can confound a test

Replay pair 1 ends in an outside target after 11, 0 and 8. That same product and variant ends replays 26, 40, 50 and 54. Assign it offset z wherever eligible. All other outside prices stay correct, including the different final target in pair 1’s reference. Move 11 last. The answer becomes a + z. With b = c = 0, setting a = 1 and z = −1 gives the same three answers as zero if pair 1 replaces pair 88.

We varied a, b, c and z independently over −1, 0 and 1. The trio starting with pair 1 gave only 45 distinct answer triples for 81 assignments. Moving 8 last in pair 1 gives z. Adding this fourth answer distinguished all 81. Section 5.8 proves necessity. The trio starting with pair 88 distinguished all 27 in-scope vectors regardless of z, leaving z unknown.

The five questions cover 39 distinct combinations of question and offsets on its own targets (9 + 9 + 9 + 9 + 3). Across all 405 executions, including repeats, the differences matched predictions and flags, slots and posting locations stayed fixed. The 81 executions in S6 cover 21 such combinations for the pair 1 trio at z = 0. They overlap this comparison. The proof addendum supplies this experiment.

---

### A bottle, a keyboard and a pair of shoes

Replay 88 shows why an auditor might want to change the order of a request. The simulator records a payment of 49.63. Yet the prices shown in the reply rise by only 39.79. The numbers below are in the benchmark’s currency units.

| Replacement | Before | Catalog target | Original reply | Controlled repair |
| --- | --- | --- | --- | --- |
| Water bottle (11) | 54.04 | 54.85 | 158.67 | 54.84 |
| Keyboard (0) | 235.13 | 272.33 | 158.67 | 272.34 |
| Running shoes (9) | 147.05 | 158.67 | 158.67 | 158.67 |
| Three-line total | 436.22 | 485.85 | 476.01 | 485.85 |

_Table 3a. The first three numerical columns come from the pinned order, catalog and recorded reply. The last is a controlled one-cent intervention. An unchanged fourth item is omitted._

### Two different failures

The original tool puts the shoe price on all three lines. The bottle is overstated by 103.82 and the keyboard understated by 113.66. The displayed total falls short by 9.84. The payment agrees with the catalog. A check comparing the payment with the change in the displayed total detects this error.

Now apply the conditional repair with a = 1 cent and b = c = 0. The last column shows the result for these three lines. This time the two errors cancel exactly. Both the payment and the displayed increase are 49.63. The same assignment preserves all 156 original adjustments because it satisfies the equations of §5.3.

### One change to the request

Move the bottle last, together with its source item. The rule now exempts its price, so the bottle returns to 54.85. The keyboard still carries the extra cent. The corrected catalog baseline stays at 49.63 and the controlled bill rises to **49.64**. The one-cent difference reveals a.

The choice of request matters. On replay 1, the same move with a = 1 and z = −1 leaves the bill at 69.56. Moving target 8 last instead gives 69.55, revealing the missing cent. Replay 88 excludes that outside price altogether.

Pair 88 lies outside the 42 sensitive histories. The recorded price discrepancy is simulated. The offset examples are interventions. None measures customer loss.

---

## 5.7. What two answers can establish

We return to the 15-variant model, with every outside offset zero. For each successful basket we tried each possible final price group. Only that group determines which targets are exempt. The resulting 33 distinct sets of eligible indices reduce under §5.3 to nine answer forms. The model excludes the remaining fields of a full tool response.

> 0,   a,   −a,   b,   −b,   c,   −c,   c − b,   c + b

Excluding every basket that contains an outside target, even an exempt one, leaves 12 sets and just five forms, 0, ±a, c − b and c + b. These include all three tests in §5.6.

**Identification.** For integer radius r ≥ 1 write n = 2r + 1 and m = 4r + 1. A constant zero or a signed coordinate as the first question has at most n replies. Each branch admits at most m second replies. If the first question asks for c − b or c + b, it has m replies. Once that reply is fixed, b determines c. Every second answer then depends on at most one of a and b and has at most n values. This holds even if the second question depends on the first answer.

Asking for a and c + b attains nm distinct transcripts. Since n² − m = 4r², two questions cannot distinguish n³ assignments. At one cent the exact maximum is **15 transcripts for 27 assignments**. A transcript can describe several assignments. Higher radii refer to the equations alone. Authorizations can change outside this experiment.

### Can two zero answers certify correct prices?

Consider just five nonzero triples (a, b, c).

> (1, 0, 0),   (0, 1, 0),   (0, 0, 1),   (0, 1, 1),   (0, 1, −1)

For each pair of the nine forms, at least one of these triples gives two zeros. This includes the second form chosen after a first zero. All five satisfy the payment constraints at any radius of at least one cent. Thus even certifying zero costs three questions in the worst case.

### When the rule is unknown

Under §5.5, every permutation of each recorded basket has the same sum. For example, raise 2 by one cent and lower 5 and 6 by one cent each. Each occurrence of 2 is paired with exactly one of 5 and 6, and they occur only in these pairs. This changes 62 of 343 in-scope positions, counting repeats. Every reordered adjustment still agrees. A trusted inspection at 2 exposes this example. Restricting the second rule to the same 15 variants makes the two families comparable. We impose no error on any other variant.

If the three tests give zero, the first rule allows only zero and the second allows all 63 vectors. Four individual inspections still suffice and can be necessary to identify the vector. Even inspecting every offset cannot identify the rule if all offsets vanish. The permutation claim follows from addition. We executed the 63 assignments in two orders.

---

## 5.8. The cost of one more unknown price

An outside target can occur many times without ever contributing to an original equation. In these baskets each outside target is last, so the conditional rule exempts it. The 69 outside positions represent ten distinct product and variant pairs. We number them 15 to 24 in lexicographic order of their identifier pairs. A repeated pair has one shared offset.

**Theorem for the recorded baskets.** Keep the conditional rule of §5.3 and the questions of §5.6. Let a known subset of q targets from 15, 16, 20, 21, 22 and 24 have independent integer offsets in cents from −1 to 1. Keep the other outside offsets zero. Among assignments preserving the original payments, exactly **3 + q** questions are necessary and sufficient in the worst case for exact recovery, or just to decide whether all offsets vanish. The lower bound allows deterministic adaptive tests. The menu has 412 choices, including 182 replay choices. If 24 is free, the single reading on replay 12 with target 3 last is essential.

### Why fewer questions fail

All targets within each request have distinct prices before correction. Moving a pair last therefore exempts just its target. Substituting §5.3 into all 412 choices leaves at most two nonzero coefficients per reading, each 1 or −1. Replay alone suffices. Reference requests alone expose only 15 and 21 among the six outside targets.

The key property of this menu is its reduction to singletons and signed pairs. The lower bound then follows by an elementary argument. Sparse proves the same obstruction by elimination. Follow the branch with only zero answers. If the tester stops after fewer than 3 + q questions, the homogeneous system on a, b, c and the q extra offsets has a nonzero rational solution. Replace each coordinate by its sign. A one-term equation requires zero. A two-term equation requires equality or opposite signs with equal magnitude. Taking signs preserves both conditions. We now have a nonzero one-cent assignment giving the same answers as zero, so the tester cannot distinguish them. Rank alone would not suffice. For instance, x + 2y = 0 has only the zero solution in the one-cent box.

### A list fixed in advance

Recover a, b and c with the three replay questions in §5.6. For each additional target, ask its question below. Write z(i) for its offset. In the second column the first number is the replay pair and the second is the target moved last.

| Outside target | Pair, target | Answer | Outside target | Pair, target | Answer |
| --- | --- | --- | --- | --- | --- |
| 15 | 0, 8 | z(15) | 21 | 7, 8 | z(21) |
| 16 | 23, 4 | z(16) − b | 22 | 1, 8 | z(22) |
| 20 | 58, 9 | z(20) | 24 | 12, 3 | z(24) |

_Table 3b. The second row on the left needs the recovered b. Every other answer gives the indicated offset directly._

Pair 88 is essential only for isolating a with no outside target present. Its replay can be removed from the menu while keeping all original payments. Pair 1 with 11 last returns a + z(22). Subtract the answer for 22 in Table 3b if free, or zero otherwise. A price known to be correct may enter the sum. The four other targets, 17, 18, 19 and 23, occur only in single-item requests. A free offset on any one makes even zero certification impossible.

---

## 5.9. Where the guarantee ends

The bound counts answers to a specified question. It gives a different answer if the auditor can construct new baskets or inspect individual fields. We tested two restrictions directly.

### Does the simulator supply the predicted amounts?

For the single extra offset z(22), we ran every final-position choice under each of the 81 assignments of a, b, c and z. We used the repaired integer-cent implementation, starting each history side afresh. We captured the bill immediately before the funds check and compared it with the original zero-offset amount plus the predicted change. We also compared the signed posting and checked whether any action outcome, reserved position or posting location changed.

In this check of our instrumentation, all 14,742 replay and 18,630 reference executions agreed with the predicted bills and postings. No tested action changed its outcome, reserved position or posting location. The selected calls included 14,580 gift-card comparisons. The 33,372 executions include repeated inputs and unchanged final positions. Counting distinct combinations of row, final position and the assigned offsets on that row’s targets gives 2,098. These are controlled computations on the same archive.

The 412 choices reduce to 38 distinct combinations of eligible in-scope indices and eligibility of target 22. The replay choices alone retain all 38. They give twelve different linear forms, each involving only (a, z) or only (b, c). Across the 81 assignments, a fixed list of three questions gives at most 45 distinct answer sequences. Adaptive choices raise this maximum to 55. At most 32 assignments can each have a unique sequence under one adaptive strategy of depth three. A count of sequences is a different quantity from a count of uniquely identified assignments.

### What if the auditor can ask a different question?

Suppose a new basket could also return a + b + c. Ask for a + z, c − b and a + b + c. Three zeros imply c = b, a = −2b and z = 2b. The one-cent restriction forces all four coordinates to vanish. This new question would defeat the lower bound for zero certification. It is unavailable in the specified baskets.

### Equations and execution

For all 64 subsets of the six observable outside targets, a separate enumeration checked that the fixed lists distinguish every assignment and that no shorter zero branch suffices. The largest set has 19,683 assignments. Lean checks both bounds on the coded baskets. The proof uses the original price comparisons. Python checks the extraction of identities and prices from the benchmark. The 33,372 executions here vary only target 22 outside the original 15. Section 5.10 extends the execution check.

---

## 5.10. From the coded equations to the tool

The proof of §5.8 counts independent coordinates. An audit starts with prices. Two checks connect them.

### Can a feasible price vector fall outside the parameterization?

Take any vector that preserves the 156 coded adjustments under the conditional rule. Keep its outside entries and replace entries 0 through 14 by the expansion of its own coordinates 0, 4 and 12. The payment equations imply that this operation leaves the vector unchanged. Thus a list that recovers the free coordinates also recovers every feasible price. On a short all-zero branch the alternative vector constructed in §5.8 is itself feasible. Only questions on that branch need to be legal for this obstruction.

The Lean module Full proves normalization, equality of the two ways of running a tree, recovery and the shorter-branch obstruction. A separate check matches ordered product and variant identifiers, group sizes and catalog amounts to the pinned source. The latter check matters because changing identifiers need not change an equation.

Dropping zero forms, removing duplicates and identifying opposite signs gives 174,428 sets of exactly one fewer question than required, summed across the 64 free subsets. Enumerating **all** smaller sizes as well gives 391,981 sets, including the empty set once per subset. Each admits a nonzero one-cent witness. This count concerns sets of forms on the zero branch.

### Varying all six observable outside prices

A second execution test varies all nine independent coordinates. For each of the 412 choices, inspect every item call on that side, including unsuccessful calls. Retain all parameters that can feed a destination lookup in any such call. Reordering preserves these identifiers. A remaining parameter cannot affect a lookup, so setting it to zero leaves the execution unchanged for the fixed actions and implementation.

| Parameters read or reachable | Choices | Runs per choice | Executions |
| --- | --- | --- | --- |
| 0 | 72 | 1 | 72 |
| 1 | 67 | 3 | 201 |
| 2 | 263 | 9 | 2,367 |
| 3 | 10 | 27 | 270 |

_Table 3c. The reduction enumerates distinct local inputs. The full parameter space contains 19,683 assignments per choice._

Using the same instrumentation, all 1,336 replay and 1,574 reference executions agreed with the predicted bills and postings. Action outcomes, reserved positions and posting indices were unchanged. The implementation argument justifies the reduction. Lean does not verify the simulator or the reduction of its execution space.

The Lean module Without checks recovery and the lower bound after removing replay 88. Replay 12 is different. Compare zero with a one-cent offset at target 24 alone under the conditional rule. All original payments agree. Witness12.unique identifies the only sensitive choice among 412, replay 12 with target 3 last. Witness12.indistinguishable removes both choices on that replay. The companion proof SingleChoice removes only the sensitive choice. The other 411, including replay 12 with target 24 last, all read zero in both worlds. By induction a deterministic adaptive test follows the same path. Neither exact recovery nor certification of zero is possible when target 24 is free. Even with the sensitive choice available, its possible deviations of −1, 0 and 1 cent can all appear as zero if each reading may err by one cent on every repetition.

---

### What if the suspect identities are hidden?

Keep the payment equations, conditional rule and menu of §5.8, with or without replay 88. Leave a, b and c free. Of the six observable outside offsets, allow at most one or at most two to be nonzero, without naming them. Keep the four invisible offsets at zero. This gives 27 × 13 = 351 worlds or 27 × 73 = 1,971 worlds.

**Proposition.** With one possible outside error, both zero certification and recovery cost eight questions in the worst case. With two possible errors, certification still costs eight and recovery costs nine. The bounds allow deterministic adaptive choices.

**Eight necessary.** Drop identically zero answers and reverse signs as needed. The 412 choices reduce to three disjoint groups. Two questions must read z(15) and z(24) individually. Six forms read sums or differences of two of b, c and z(16). Any two such questions leave a nonzero ternary solution giving two zero answers. Either a variable is untouched or the equations propagate a choice of sign along a path. This group needs three questions. Finally each of z(20), z(21) and z(22) appears alone or with a. No question touches two of them. Leaving one untouched would hide a single error. This costs three more. All requirements hold on the same zero path because the competing explanations need vary only one group at a time.

**Eight sufficient for one error.** Read the two singleton offsets and b + z(16), b − z(16), b + c. These determine five coordinates. Then read

> a + z(20),   a + z(21),   a + z(22).

Their median gives a. Subtraction recovers the remaining offsets. With two errors, three zeros still force a = 0 since at least one of the three outside offsets vanishes. The eight readings therefore still certify zero. One additional reading of z(20) recovers a in every case. All nine questions are available on replay without pair 88.

The distinction concerns prior information. If the single suspect is named from among the six observable targets, §5.8 needs just four questions for its 81 worlds. A promise on the number of errors leaves open which price must be tested.

---

### Why an adaptive eighth answer can still leave two worlds

Suppose the tester has eight questions and may face two outside errors. Answer zero on the singleton group and the group containing b and c. In the group containing a, choose a base world at the first question. For a mixed question a + sz(j), with s equal to 1 or −1, set z(j) = s, so the answer is one. For a pure question use the zero world. In both cases a and every other coordinate start at zero. Continue consistently with this world.

This choice spends at most one outside error. The tester must still devote five questions to the other groups. Otherwise an alternative there can use one more error and preserve all answers. That leaves at most three questions in the group containing a.

An untouched outside coordinate can vary. Otherwise each of the three outside coordinates occurs exactly once. In particular the first question cannot be a alone. Change a to one and set the first outside coordinate to zero. This keeps a first mixed answer at one and a first singleton answer at zero. For each other coordinate take the value that cancels a in a mixed question or zero for a singleton. At most two outside coordinates are now nonzero. Every answer is unchanged, so the same adaptive path ends in ambiguity.

### Separating the finite check from the execution

The supplemental program Unknown checks all forms, all 1,110 ordered prefixes of lengths one through three in the group containing a, and the two lists of questions. The displayed eight give 351 distinct transcripts on 351 worlds and 1,863 on 1,971 worlds. The ninth separates all 1,971. The adversary supplies the lower bound for arbitrary strategies. A second program builds answer partitions from the cent ledger. Even the best of the 31,824 sets of seven partitions leaves at least three worlds on the zero path with one possible error. For two, a search over adaptive questions confirms the eight-step obstruction.

### What if three or more outside errors are allowed?

Both costs become nine. The other two groups still require five questions on the zero path. In the group containing a, three questions must each touch a different outside coordinate or leave one free. Set a to one. Set each queried outside coordinate to zero for a pure outside question and to the sign that cancels a for a mixed question. This uses at most three outside errors and preserves every zero answer. Conversely the nine readings separate all 19,683 worlds. Among all 43,758 choices of eight nonconstant answer partitions, none isolates zero even at a budget of three. These hidden-identity results use written proofs and finite checks. The Lean results in §5.8 assume known suspects.

The reproduction supplement starts from the six pinned source objects and extracts the signed adjustments, line prices and ordered targets. Its compact ledger also records targets addressed on each side, including unsuccessful calls. An arithmetic replay reconstructs both response matrices from this ledger. The native replay checks the tools, authorization outcomes and posting positions. An agreement of matrix fingerprints alone cannot establish that the source calls were selected correctly.

---

## 5.11. How much can one total reveal?

The lower bound in §5.8 depends on the available coefficients. Suppose we could ask for a + 3z. On the one-cent box it would identify both offsets at once. Together with c − b and c + b, three answers would then recover four unknowns. The recorded requests cannot supply that weighted reading.

Let m and r be positive integers and b a nonnegative integer. Consider a separate order with one unit of A and m copies of B. All copies of a product share a unit-price change. Let x and y be those changes in the integers from −r to r. Freight and quantities stay fixed. The signed change relative to an exact starting total is x + my. Repeating a product can make a single observation surprisingly informative.

| Question | Necessary and sufficient | Smallest m if r = 1 |
| --- | --- | --- |
| Does zero imply x = y = 0? | m > r | 2 |
| Does every feasible total identify (x, y)? | m > 2r | 3 |
| With additional error bounded by b, does every reading identify y? | m > 2(r + b) | 5 if b = 1 |

_Table 3d. The first two rows assume an exact reference. The last permits a different integer error e in [−b, b] in each explanation, with b ≥ 0._

### Certifying zero and recovering a pair

A nonzero y contributes at least m in magnitude. If m ≤ r, the pair (−m, 1) gives zero. For two explanations, the difference in x can reach 2r. Thus distinct y values cannot collide if m > 2r. Otherwise (−r, 1) and (m − r, 0) coincide. At r = 1, two copies let us certify zero yet a rise of one could mean either (+1, 0) or (−1, +1).

For m ≥ 2 this is a two-digit signed representation in radix m with digit bound r. Unique zero appears explicitly in Schneider and Willenbücher [16, Theorem 2], who discuss the redundancy boundary before Lemma 2. Avižienis [17] discussed redundancy and the representation of zero in signed digits. Consolidating bounded integer equations [18, Lemma 10] gives another route to sufficiency. The witnesses above also cover m = 1.

### A reference that may be wrong

Write R = r + b. At fixed y, every integer in [my − R, my + R] is possible. For a residual s in [−R, R], choose the nearest allowed x to s and put e = s − x. Consecutive intervals are disjoint exactly when m > 2R. At equality y = 0 and y = 1 both allow the reading R. With r = b = 1, four copies therefore fail at a reading of two.

---

## 5.12. What delivered orders can test

The interval criterion is a single-use zero-error condition [19]. In Wei and Schwartz [20, Definition 10 and Proposition 11], take one coordinate, one possible error, symmetric magnitude R and codewords my. The required separation is 2R + 1. Equivalently, widening the clean digit bound to R gives the same threshold. Enlarging the range of y does not change it because 0 and 1 already witness failure. We use these established results to specify an audit.

Above the threshold, rounding the reading divided by m to the nearest integer returns y. Subtract my to obtain s = x + e. For r ≥ 1 and b ≥ 1, **x is unique exactly at s = ±R** for a feasible reading. At an endpoint both terms are forced. At any interior residual, one can move a unit from one term to the other. The Lean proofs in Bridge, Decoder and Endpoints formalize this argument and the decoder. Below or at the threshold there is no uniform guarantee for y. Extreme readings can still be decisive.

Solving m > 2(r + b) for the integer error budget gives b ≤ floor((m − 1)/2) − r. Here b bounds the reference error e alone. If e can be any integer from −floor(m/2) to floor(m/2), no m guarantees recovery of y for r ≥ 1. For b = floor(m/3), y is recoverable uniformly exactly when m = 6r − 1 or m > 6r. At m = 6r the budget jumps by one. Scaling and Third derive these bounds from the packing condition. A second Lean proof, Independent.gap_test, works directly with two explanations for one reading. For a collision it chooses repeated offsets 0 and 1. Independent.third and Independent.fiveSix recover the exact boundary and the five versus six example. An empirical envelope alone cannot establish which residuals can occur.

### What do the recorded balances permit?

The Olist public tables [21] give order lines, freight and payments. They do not label true price errors. Order-level reconciliation of these tables has public precedents [22]. We aggregate lines and payments separately by order in integer centavos. Require delivered status, a delivery date, both sides, positive prices, nonnegative freight and nonnegative payments with a positive sum. Define g as payments minus prices and freight. Of 96,469 orders, 95,900 balance exactly. Absolute gaps of one, two through five and above five occur in 270, 43 and 256 orders.

Restrict to one payment row, two products and a single seller and price within each product. A occurs once. For a balanced basket, assign x and y independently from {−1, 0, 1}. Count assignments that no other pair can imitate.

| B copies | Eligible | Exact | Off by one | Unique pairs out of 9 |
| --- | --- | --- | --- | --- |
| 1 | 2,388 | 2,380 | 0 | 2 |
| 2 | 197 | 95 | 102 | 5 |
| 3 | 34 | 12 | 22 | 9 |
| 4 | 13 | 2 | 7 | — |
| 5 | 4 | 0 | 2 | — |

_Table 3e. The first three rows use templates in the local plan. The last two are exploratory coverage checks. Exact means zero recorded gap. It does not certify either price._

Only four orders meet the five-copy shape. Two exceed the one-centavo bound. With no independent record of true price changes, the data cannot validate the noisy decoder in use.

---

## 5.13. When a change makes an order balance

The specified edits start from balanced orders. We report recording the plan after screening and before scoring. The local hashes establish its contents. They cannot establish this order. There was no public preregistration. None of the eight nonzero shared edits with two or three copies preserves balance. We then asked an exploratory question on all eligible orders. Can a change cancel an existing gap? The edited excess is x + my − g. At g = 1, (1, 0) and (−1, 1) close the gap for two copies. Only (1, 0) works for three. Negate both coordinates for g = −1.

Of eight edits per order, **204 of 1,576** at two copies and **22 of 272** at three close a gap. All occur on the 124 unbalanced orders. These fractions count hypothetical edits. All 231 orders satisfy 2|g| ≤ m.

### What exactly gets rounded?

Take the payment, subtract the single line including its freight and divide by m. Call the result u. All copies have the same recorded merchandise price p and freight f in centavos. By construction u = p + f + g/m. Rounding u to the nearest centavo predicts the combined amount p + f except, possibly, at a tie. Among 102 two-copy ties, rounding half up disagrees 42 times, half down 60 times and half to even 21 times.

Now subtract the merchandise price before rounding. At a half tie, rounding u − p to even returns f exactly when f is even. Rounding u directly instead tests the parity of p + f. For example, an inferred freight of 10.5 rounds to 10. Adding a merchandise price of 101 first gives 111.5, which rounds to 112. The two procedures differ by one centavo.

We checked all 253 eligible orders with two through six copies, including five with six. Freight is constant within each repeated product and 2|g| ≤ m throughout. All 106 ties have even recorded freight. Of these, 21 two-copy and one four-copy tie have odd merchandise prices. **Rounding freight alone to even agrees in all 253 orders.** Rounding the combined amount disagrees in 22. Moving one centavo from freight to price flips the freight parity test at every tie while preserving every total. The Lean module Comparisons proves the parity criterion.

We selected this comparison after seeing the gaps. Away from ties, the half-unit bound already guarantees agreement. The 106 ties distinguish the two rules on these records. The payment contributes to the inferred freight, so the match cannot identify the platform’s allocation procedure or establish the underlying price.

If instead each line changes independently, the unchanged total misses 6 of 26 and 18 of 80 nonzero edit vectors on balanced two- and three-copy orders. Here even identical products can carry opposite changes. That assumption removes the shared coefficient on which Table 3d relies.

---

### Do discrepancies cancel in a procurement log?

In BPI Challenge 2019 [23], compare the logged cumulative net worth at creation, goods receipt and invoice receipt. Use the largest minus the smallest value on each line and again on the three document sums. A hidden document passes the sum test while some line exceeds the same tolerance.

We reproduce Botti’s count [26]. The field is constant throughout 247,102 of 251,734 item histories. Adaloudis et al. [27] remove selected duplicates. We keep repetitions visible and vary their interpretation.

Of 76,349 observed documents, 10,686 with 57,987 lines pass whole-document filters for multiple standard items, three-way matching, activity counts, exclusions, positive values and timing. We require one creation, one receipt of each kind and one clearing per line. The field supplement gives all rules. Results below hold at tolerances 0, 1 and 5 in anonymized units. These values are not independent payment records.

| Reading of receipts | Documents | Discrepant documents | Hidden |
| --- | --- | --- | --- |
| Strict, one of each | 10,686 | 24 | 0 |
| Repeats allowed, sum | 12,024 | 1,335 | 0 |
| Repeats allowed, last | 12,024 | 54 | 0 |

_Table 3f. Thirty strict lines disagree in 24 documents. Only four have multiple differing lines. No strict document has effects of opposite sign for any pair of stages. Adding snapshots can count a value twice._

Among balanced strict documents, filter invoice amounts above six, then take the first two eligible lines in numeric item order. Adding six to one and subtracting six from the other preserves positivity and all totals in 10,631 controls. Line tests catch every edit. The original cutoff above five gave 10,637 controls but nine zero amounts. The field supplement retains the original calculation in procurement.py. The corrected control is in documents.py. The constructed cancellations have no observed counterpart here.

---

## 6. Isolating the arithmetic effect

Hold the attribute repair fixed and compare A to AP. We include every history with a pending-item attempt or reference action. Count the 114 reference scripts once per version, separately from the 597 archived histories. The histories contain 1,239 write attempts. The scripts specify 550 actions, including 39 item changes on 35 tasks. All 39 succeed. The same 557 of 649 archived item calls succeed and the other 92 fail under O, A and AP. No recorded write or reference action changes error status.

| Disjoint selection | Histories | 1001 | 1111 | 0000 |
| --- | --- | --- | --- | --- |
| One single-item change each | 383 | 284 | 0 | 99 |
| Multi-item selection | 98 | 42 | 7 | 49 |
| Remaining histories | 116 | 41 | 12 | 63 |
| Total | 597 | 367 | 19 | 211 |

_Table 4. Every row compares A with AP. The first group has one successful replay change and one reference change, both single-item, and excludes the multi-item selection. S4 records this row directly in the single group of Independent/parity.json._

All 386 matches under A persist when both sides switch to AP. Switching either side alone leaves 19, all without a successful replay item change or a reference item change. The other 367 have changes on both sides. Among the remaining 116 histories, all 41 sensitive matches have two successful replay changes and two reference changes.

### A selective normalization check

Of 557 successful responses, all 493 single-item and 62 of 64 multi-item postings differ from their cent representations. All agree to the cent. The 493 single changes span just 40 directed price pairs. Only 149 are increases. Rounding only the newly posted item amounts after A reproduces the AP serialization on all 597 replays and all 114 scripts, including unchanged states. In the 383 single-change histories, P and AP coincide on each side. All 284 sensitive matches across 26 tasks become invariant under this normalization. The 99 nonmatches persist.

### Strict replay check

For O, A and AP separately, direct execution and the strict native evaluator agree on both final states for all 597 histories, checking database and user hashes and serialized data. O uses archived replies. The alternatives regenerate write replies. Regenerating O in the 98-history subset preserves all 180 parsed write replies and error flags, and all 98 database pairs. None of the 13,870 raw tool replies across all 1,824 histories records an execution status. The 98 histories contain 979 of these replies. Selection admits failed attempts. The reordering theorem uses successful requests only. A synthetic rejected write exercises the skip rule. These checks concern the database component alone.

---

## 7. When do the two item repairs differ?

Repeat the variant lookup at each write, as proposed in [2, 3]. This **lookup** repair can reuse a line it just changed [4]. By contrast **reserve** (A) implements the first-unused-original-position rule by construction. The pinned tool pairs sources and targets by their request indices. We stipulate the additional rule for assigning duplicate original occurrences. It may matter if positions carry distinct metadata.

| Start | Sources → targets | Original | Lookup | Reserve |
| --- | --- | --- | --- | --- |
| A B | AB → CD | C D | C D | C D |
| A B | BA → DC | C D | C D | C D |
| A B | AB → BC | C B | C B | B C |
| A B | BA → CB | B C | B C | B C |
| A B | AB → BA | A B | A B | B A |
| A A | AA → BC | B C | B C | B C |
| A A | AA → CB | C B | C B | C B |
| A A B | AAB → BCD | D C B | D C B | B C D |
| A B | AA → BC | Error | Error | Error |
| A B | AB → C | Error | Error | Error |
| A B | AB → CB | Error | Error | Error |
| A B | ABB → BCD | Error | Error | Error |

_Table 5. Each letter names an available variant of one product. Read across corresponding character positions in the request. Entries show identifiers only. For AB → BC and AB → BA, O has no catalog flags despite missing the stipulated positions._

All four rejections preserve the database. The last checks whether creating B can supply a missing B. The tool checks multiplicity before mutation. In the archive, successful multi-item calls have neither repeated sources nor overlapping source and target sets. The two repairs yield identical database pairs on all 98 histories. Reversing request pairs changes all five isolated original reference results and neither repair, replicating [3]. This tests databases. A separate action check can depend on list order.

### Exhaustive check on a small alphabet

We labeled slots with inert names and enumerated all orders of one to three lines over A, B and C. For every nonempty feasible source sequence and every target sequence changing each source, an independent check enumerated injections into the original positions and chose the lexicographically first. We counted identical source sequences once per order.

Of 1,326 requests, 918 had overlap and 552 repeated a source. Lookup differed from the specified positions on 456 requests, all with overlap and 192 with a repeated source. Reserve differed on zero. Both preserved the expected basket and catalog attributes throughout. A basket-only policy cannot distinguish them here.

---

## 8. When a balance comparison fails

### One item is enough

An earlier report identifies a subcent payment residue [8]. We test whether a residue can affect a purchase decision. For each of 1,540 price increases between available variants of one product at a time, we set a simulated gift balance equal to the increase in cents. Floating subtraction exceeds the balance in 701 cases. The original tool and the lookup and reserve repairs with original arithmetic reject exactly those cases. The cent control accepts all 1,540. Changing 137.17 to 164.46 costs 27.29. The tool computes 27.29000000000002. All three reject a gift card holding 27.29 and accept at 27.30. Comparing integer cents accepts at 27.29.

### A discrepancy in the last decimal places

We searched for catalog price differences whose floating-point sum changes under reversal. On a synthetic credit-card order, changes from 137.17 to 164.46, 98.25 to 109.27 and 2,875.61 to 2,714.51 yield a refund of 122.79 to the cent. Under both repairs, the stored amounts differ and the database hashes disagree. Rounding just the final adjustment on disposable copies restores agreement.

With a simulated gift card initially holding 50.00, both directions leave 172.79. The simulator rounds the remaining balance. The transaction still differs until the same rounding check on the copies.

### A purchase at the available balance

A second search chose three distinct products. Fix the order lines and reverse only the sequence of source and target pairs. The changes are 655.59 to 622.12, 903.95 to 1,054.43 and 102.02 to 94.68. Summing the price changes in cents gives exactly 10,967 cents.

> −33.47 + 150.48 − 7.34 = 109.67

The tool adds each floating-point difference sequentially in request order before comparing the charge to the balance. In the order above the result compares equal to 109.67. In reverse it is 109.67000000000002. All three implementations take different branches under reversal. Other summation routines can give different results.

| Initial balance | Listed order | Reverse order | Reserve in cents |
| --- | --- | --- | --- |
| 109.66 | Reject | Reject | Reject both |
| 109.67 | Accept | Reject | Accept both |
| 109.68 | Accept | Accept | Accept both |

_Table 6. The middle columns hold for O, lookup and A. The last column uses a separate in-memory control on reserve. It sums integer cents and converts once before the comparison._

At equality, acceptance changes the order, adds a payment and leaves zero. Rejection leaves the entire database unchanged. Rounding a posted amount cannot reverse an earlier rejection. These are constructed inputs.

### Six orderings of the same request

Of all six permutations, four pass at 109.67 and two fail under each floating-point implementation. With 109.68 available, all six pass, yet each repair produces two different payment histories. A second control compares the charge and balance as integer cents and converts only for posting. It gives one database per balance under reserve. We checked that all selected catalog amounts were exact cents in their decimal representation. These interventions are diagnostic. The simulator still posts a floating amount.

---

## 9. What if no money is due?

A separate search outside the selection below found three products with cancelling price changes. We start every ordering from the same database and compare the serialized databases after each call.

> (153.25 − 164.46) + (3,105.60 − 2,742.67) + (2,714.51 − 3,066.23) = 0

Number the pairs 1, 2 and 3 as written. The simulator classifies a positive difference as a payment and everything else as a refund. A zero amount therefore still creates a transaction.

| Order of pairs | Floating sum | Gift card at zero | Credit entry |
| --- | --- | --- | --- |
| 123, 132, 213, 312 | 0 | Accept | Refund |
| 231, 321 | 2.84e−14 | Reject | Payment |
| All six, cents | 0 | Accept | Refund |

_Table 7. The first two rows apply to the original and both repairs. The last row uses reserve with an integer-cent comparison. Gift and credit are separate trials. The residual is shown to three significant digits._

Rounding just the new credit amount to cents leaves **two different databases** under each repair. The transaction types still differ. With the cent comparison, all six orderings produce the same database within each instrument. The simulator’s zero-refund policy remains a separate design choice.

### How often does request order change acceptance?

Take the first two available variants by identifier for each of 50 products, directed from first to second. Of all three-product combinations, 8,967 yield an exact charge above zero and below 500. Acceptance depends on order in 30 of these triples (0.33%). At that exact balance the original and each repair accept all six permutations for 3,481 triples, none for 5,456, two for 24 and four for six. The cent control accepts all 53,802 calls. Across these and the 1,540 single changes, every version rejects every call one cent short and accepts every call one cent over.

All 30 order-sensitive positive triples cost more than 100, the largest initial gift balance. Among 7,169 positive triples within the starting range, none varies by order. These frequencies depend on this specific choice of catalog pairs. Neither zero total in this selection varies by ordering. One fails all six gift trials at zero balance and records six credit payments. The other passes all six and records six refunds.

### Can more accurate addition fix the decision?

Applying `math.fsum` to the floating differences accepts all six orderings at 109.67 in section 8. It rejects all six at zero here. The differences have already been rounded during subtraction. Their accurate sum retains the positive residual. Across the 8,967 triples this method removes order dependence but still rejects 5,480 charges at the exact balance, including 24 of the 30 previously order-sensitive cases. The arithmetic test uses the same prices and synthetic balances. It estimates no customer failure rate.

---

## 10. One pattern, two outcomes

Use the 27.29 example in section 8 as the sole reference action. The replay requests the same change. We run the pinned environment evaluator with strict replay. Check completion separately by inspecting the resulting order and transaction. Compare O with AP.

| Balance | O completes | AP completes | Both request | Replay omitted |
| --- | --- | --- | --- | --- |
| 27.28 | No | No | 1111 | 1111 |
| 27.29 | No | Yes | 1001 | 1010 |
| 27.30 | Yes | Yes | 1001 | 0000 |

_Table 8. The last columns give the four bits of section 2 for O versus AP, replay first. Completion columns describe an attempted change under that version. Omitting the replay call leaves the reference unchanged._

At 27.29 the original reference raises an error. The evaluator catches it and compares unchanged databases. At 27.30 both versions complete the change. Their posted amounts differ below one cent. The identical pattern 1001 therefore covers two different outcomes.

When the replay makes no call at all, the unchanged database still matches a failing original reference at 27.29. The same omission fails against a successful reference. Requesting a nonexistent variant instead of omitting the call gives exactly the same three patterns as omission. A different available, cheaper target succeeds and gives 0000 at all three balances. These tests isolate database agreement.

### Which inputs support this comparison?

All 591 catalog prices and 234 starting gift balances represent whole cents. Among 2,425 combinations of a pending line, a higher-priced available target and a gift card belonging to that user, none costs exactly the initial balance. The arithmetic screen finds no decision discrepancy there. The exact-balance tests deliberately construct this boundary.

The distinction between a possible balance and an actual pairing matters. Of the 1,540 increases, 1,418 fall within the starting range of 0 to 100. In 641 the floating comparison rejects at equality. Only 16 of the increases equal any starting gift balance, ignoring which user owns it. One of these 16 would fail at equality. These are arithmetic comparisons independent of any conversation.

A balance of 27.285 passes the simulator’s input schema. Rounding it half up authorizes 27.29 and leaves −0.0, a half-cent discrepancy. Replacing this balance with +0.0 preserves numerical equality but changes both the serialized database and the benchmark hash. A guard requiring whole-cent inputs rejects 27.285 before posting and accepts 27.29. The diagnostic comparison assumes exact-cent inputs. A complete payment policy must specify how to handle other values.

---

## 11. When reference calls fail

### What happens in the recorded archive?

The reference run in section 6 encounters 18 exceptions across 15 scripts. These exceptions were reported previously [9]. Sixteen occur in lookups or queries. The other two occur in **delivered-item exchanges**, a different operation from the pending-item changes studied above. Both failed calls leave the reference database unchanged. Task 64 also has a successful pending-item change, as the correction to [9] explains. On task 105, the failed exchange is the only write.

We compare original archived replays with each script under the native strict evaluator. We then delete only the failed exchange from a copy of the reference, leaving the replay untouched. Earlier reports already discuss dropped writes and unchanged targets [9, 10]. We measure how many archived histories agree with those targets.

| Script | Histories | Matches | Both unchanged¹ | Match, no replay write |
| --- | --- | --- | --- | --- |
| 64 | 16 | 11 | 0 | 0 |
| 105 | 16 | 10 | 10 | 3 |
| Total | 32 | 21 | 10 | 3 |

_Table 9. Native database matches with the original reference. ¹ Both databases equal their initial state. The 16 histories on task 64 also occur in the 597-history selection._

Both serialized states and the verdict survive deletion on all 32 histories. Among the 21 matches, 12 have no replay exchange attempt and nine have an attempt. None of the 21 has a successful exchange reply. In three histories a replay with no write at all receives a database match.

### What follows from a state-neutral error?

If a reference call leaves its state unchanged and later operations are fixed, deleting that call can leave the final database unchanged as well. The count of matching replays still depends on what the agents actually did. For task 64 a test that classified the entire script as ineffective because one write failed would miss the effect of its other write.

The audit establishes neither the feasibility of each user request nor whether a correct agent should have attempted an exchange. A database match, a successful reply and a justified decision answer different questions. The next two sections examine the distinction between a configured reward and evidence of a particular action.

---

## 12. What a recorded transfer establishes

Tasks 10, 12, 26 and 50 specify a human transfer. Prior reports [5, 11] describe absent transfers and the empty list of arguments to compare. Sections 12 and 13 use the checkout instructions for all 64 histories. They are disjoint from the 98 multi-item histories.

**Full** uses the configured reward. For these tasks it combines database agreement with an empty set of language assertions. None of the 114 retail tasks weights Action in Full. The [transfer tool](https://github.com/sierra-research/tau2-bench/blob/9daa383b5fe51615248e320759c86a9e100ba5fa/src/tau2/domains/retail/tools.py#L777-L790) returns fixed text and leaves the database unchanged.

**Action** requires a matching recorded call for each reference action. Here the [matcher](https://github.com/sierra-research/tau2-bench/blob/9daa383b5fe51615248e320759c86a9e100ba5fa/src/tau2/data_model/tasks.py#L178-L195) accepts a transfer by name alone. Other actions can require specific arguments. Ignoring the summary gives no evidence about its content. A post hoc check holds this matcher fixed. The checkout yields 38 Action passes. Adding only the trial return on task 12 leaves 31. Using all trial instructions, which also compare the submitted transfer arguments, leaves none. This comparison concerns Action alone.

**Reply** requires a unique call and matching later reply, assistant requestors, exact success text, no error and parsed execution status. Ambiguous bindings disqualify a history. All 42 recorded transfers have unique, immediate replies. The parser supplies the default executed status. The raw replies record none.

| Task | Histories | Full | With reply | Full + reply | Full stripped |
| --- | --- | --- | --- | --- | --- |
| 10 | 16 | 14 | 16 | 14 | 16 |
| 12 | 16 | 13 | 15 | 13 | 16 |
| 26 | 16 | 16 | 0 | 0 | 0 |
| 50 | 16 | 16 | 11 | 11 | 16 |
| Total | 64 | 59 | 42 | 38 | 48 |

_Table 10. The first three outcome columns use the 64 unedited histories and checkout references. On these histories the separate Action check passes 38 with checkout instructions and none with trial instructions. Full stripped removes all tool calls, tool replies and assistant turns left without text. Other text and the termination reason stay fixed._

Of the 22 histories without a transfer, 21 pass Full. All 16 task 26 histories pass unedited but fail after stripping because the script also specifies a return. On the other three tasks all 48 pass after stripping, including five former failures. Thus the net decline of 11 hides changes in both directions. With no messages and the original run metadata the same 48 pass. Both edits give zero Action passes.

Among the 67 tasks without a transfer reference, language assertions or communication requirements, 66 supplied a passing history without a transfer. In the first eligible history on each such task we inserted a transfer and fixed reply before the first assistant turn. All 66 still passed Full.

---

## 13. What can a transcript certify?

### Holding the recorded reply fixed

Of the 64 histories, 38 pass Action. A different 38 pass Full and Reply together. Their intersection has 34 histories. In each of those 34 we replaced the transfer summary with an unrelated request for a replacement lunar ferry ticket. All 34 still pass Full, Action and Reply. A separate implementation using an unrelated astronomy question reproduces the result for database agreement, Action and Reply.

As a positive control, 23 of the 34 require a user-details lookup. Changing only the compared identifier in that lookup makes all 23 fail Action. This edit tests Action alone. In a synthetic task with two transfer requirements, a single call satisfies both when the matcher ignores the arguments. Comparing two different required summaries rejects a call matching only one. Requiring the same matching summary twice lets the single call satisfy both again. Issue 557 reports an empty list of transfer arguments to compare. Issue 658 describes call reuse in banking [11]. Here we test reuse on a synthetic transfer.

### Deleting the transfer instead

A separate 38 histories contain one successful transfer in a single-call text-free turn. The other 26 have no transfer or fail this edit rule. Tasks 10, 12 and 50 supply 15, 13 and 10 edits respectively. Task 26 supplies none. Remove that turn and its reply, holding all other messages and the user stop fixed. Run both evaluators under strict replay.

| Evaluation | Pass before | Pass after | Changed |
| --- | --- | --- | --- |
| Full | 35 / 38 | 35 / 38 | 0 |
| Action only | 34 / 38 | 0 / 38 | 34 |

_Table 11. The 38 histories eligible for deletion are scored against checkout references. Before deletion 31 pass both checks, four pass Full alone and three pass Action alone. No individual Full score changes. The 34 Action passes here are a different set from the 34 joint passes above._

### Deleting a database write can change the result

No successful last write permits the same isolated edit in these 38 histories. Three histories have successful writes with accompanying text. Removing all five successful returns and their replies, keeping the text and transfer, turns all three failures into Full passes. The reference orders remain delivered.

In the separate 98-history sample, exclude 49 histories with nonempty additional requirements, four with no write attempt and eleven without a qualifying final write. Removing the last successful isolated write and reply turns all 12 passes into failures. The other 22 remain failures. The edit rules and samples differ. Neither comparison determines whether a person received useful help.

---

## 14. What maintainers can verify

### Start with a field-level prediction

For an item change, reconstruct the target lines from the original order, the request and the catalog. State whether positions matter. Predict the signed adjustment from those lines, then check eligibility against a specified balance rule. On success compare the requested variants, payment amount, direction and closing balance. On refusal record the reason and compare the resulting database with the starting one.

Retain the two mixed-version comparisons alongside the matched versions. A lost match says that equality is sensitive to a unilateral change. It misses the 48 bad replay lines among histories that never match. It also cannot distinguish an attribute correction from a posting difference on the 42 sensitive histories. Selectively changing the implicated fields, with everything else held fixed, gives that distinction empirical content.

### What prior work already established

The simulator defect, its masking, the five tasks and repair strategies were already disclosed [2–4]. Subcent residue and sensitivity to representation also have precedents [8]. Earlier studies flag reference failures, omitted actions and argument checks [5, 9–11]. We treat those mechanisms as replication targets. Our contribution is to compare interventions on matched histories, characterize the ambiguity after payment checks and derive the cost of resolving it by trusted inspections or controlled requests.

Cuadron et al. [12] correct tasks in τ-Bench. Gao and Zhou [13a] report runs in τ³-bench retail that passed without a required transfer. Vaghasiya et al. [13b] describe a transfer in place of a requested return in τ²-Bench. Im [6] compares evaluators and write checks. Chen [14a] and Liu [14b] separately study other interactions between grading, reference execution and recorded behavior. Our earlier work [7] varied lock and empty-request rules on this same archive. These studies differ in versions, selections or interventions. Kansal [28] studies variability across repeated agent runs. Here, even a deterministic replay can mask a shared defect. We hold histories fixed and vary the simulator on each side.

### Limits

A second implementation in the same environment can uncover coding errors. It shares the archive, fixture, schema and many tools. It cannot establish that the catalog or the reference policy is right. The constructed balances test specified boundaries. They supply no estimate of how often users reach those boundaries. Edited conversations need not be natural. A required transfer may itself be unnecessary in context.

A separate implementation of seven write tools reproduces Tables 1, 3 and 4. With checkout references all 597 original database verdicts involving a pending item call or reference agree with the archive. Of the other 1,227 histories, 35 disagree.

Using the archived exchange targets for tasks 18, 91 and 107 resolves all 35. Trial instructions give agreement on all 1,824 verdicts but add two failed returns. Sections 11–13 use checkout references. The native comparison checks projected final records and write outcomes. It stops if authorization changes. Full independent replication remains open.

The simulator findings concern a pinned benchmark and repeated scripts. They do not estimate live performance, financial harm or behavior in other releases. We did not regrade language criteria, rank agents or evaluate human receipt.

In a separate control on 19 submitted histories, we altered one earlier address write at a time and held later requests fixed. All 21 injected changes appeared in the immediate state and reply. None persisted in the final database. All 20 altered final writes remained visible. One target had three writes, hence two earlier positions. The unmodified comparison found no such discrepancy. See the Verification supplement. The companion study tests different questions on incident logs [24, 25].

---

## 15. What to retain in an audit

For the shopper in §1, the total alone cannot say which price belongs on which line. A reproducible audit retains the requested identifiers, the intended line attributes, the signed adjustment and enough information to reconstruct the balance decision. It also keeps histories that fail under every version. Their line errors disappear from a count of lost matches.

Once payments agree, the next observation depends on how errors enter the bill. Reordering isolates an error when the last item changes which prices are eligible. If every replacement carries its own error, reordering leaves the sum unchanged. A trusted comparison with an individual price then supplies information that another total cannot. The 3 + q guarantee applies to the full 412 choices under §5.8, with q named targets among 15, 16, 20, 21, 22 and 24 and all remaining outside offsets fixed at zero. Outside that set, a free offset on target 17 alone defeats recovery.

### Data and code

The reader kit includes a keyed join, the coded baskets, an emulator of seven writes and selected proofs. Appendix A lists the checks and their limits. S1 and S3–S6, the full proof addendum, native runtime, field and replication archives and internal verification runs are retained research records outside this edition. References to them document our methods. Treat results beyond the reader checks as author-reported.

### Scope of the proofs

S6 verifies the second parameterization, intersection condition, sufficiency of four individual checks, three-answer recovery with outside offsets fixed at zero and a counting inequality. The separate proof addendum includes the 156-row table, the pair 88 experiment and the negative control. The reproduction guide also gives the paired controls in §5.5. In Lean, ExtraTarget verifies both decoders, ZeroPath checks the five witnesses and the obstruction to two tests, and Scope.blind checks the example that balances every basket under the second system.

The Basket module reduces the 33 supplied sets to the nine forms. It proves that two tests cannot certify zero on these sets and that four responses recover the offsets under the payment equations with one extra offset. Python extracts the sets, executes the simulator and checks the fingerprints. The sharp two-question transcript count and the necessity of four individual inspections in §5.5 are arguments in the text.

The companion proof links the replay rows to both equation systems. For §5.8, Sparse proves the obstruction for signed equations. Several checks the reduction, the adaptive lower bound and a fixed recovery list on the coded baskets. Full extends the proof to feasible prices. The counts in §§5.9–5.10 come from enumeration and execution. The field supplement gives filters and controls. The replication supplement contains separate implementations and the pricing proofs. We claim no priority for the separation criteria [16, 20].

### Use of AI

OpenAI Codex assisted with analysis, code, proofs and writing. Two ChatGPT sessions, Claude and Gemini implemented a common field protocol on six shared inputs. For this paper that comparison covers the original field analyses in §§5.12–5.13. The freight tie check and the exact one-third budget calculation came later. All four matched four data projections and 210 related values in 47 comparisons. One ChatGPT session had prior context. Its archived results come from local execution of its code. The supplied Gemini script changes a default path, as documented in the supplement. We cannot certify blinding. Claude supplied the separate seven-tool implementation. External human replication remains open. For this revision, Codex assistants checked the controls and formalized the single-choice result. ChatGPT, Gemini, DeepSeek and Claude Code assisted with internal review. The author is responsible for the claims.

---

## Which histories were compared?

Start with archived runs. A failed attempt can put a history in the study. A successful write can still set the wrong price. The last two rows below use different selection rules on the same 81 histories.

| Selection | Histories | What qualifies |
| --- | --- | --- |
| Archived | 1,824 | All retail runs |
| Item activity | 597 | Attempt or reference |
| Multi-item activity | 98 | At least two source IDs |
| Multi-item success on either side | 81 | 63 both, 17 key only, 1 replay only |
| Multi-item success on replay | 64 | All 112 discrepant lines |
| Changed match verdict | 42 | Five reference scripts |

Of the 64, a screen confined to the 42 changes misses 48 lines across the other 22 histories. Task 20 supplies 29 of those lines. With trusted catalog fields one can check all 112 directly. Appendix A asks what a reviewer could instead learn about hidden prices by varying the order of requests.

A separate set of 64 histories in §12 comes from 16 trials each on tasks 10, 12, 26 and 50. These histories are disjoint from the 98. The 42 recorded transfers there have no connection to the 42 changed verdicts here.

### Why the timing of a check matters

In a fictional control the balance rises from 20 to 27 and returns to 20 by the final check. Stopping after the first write reveals it. We also restarted the archived runs for each nonempty prefix of writes, with 2,920 submitted, 176 checkout-reference and 178 trial-reference stops. P rounds a disposable copy at the endpoint of each prefix. Rounded values never feed later decisions.

Across O, A, AP and P the two implementations agreed on projected records and write outcomes in 13,096 comparisons at 3,274 correlated stops. Five fictional omissions triggered the five expected failures. A shared mistake could still pass. These native and omission checks are author-reported. The reader kit checks the key, baskets and menus. With pinned inputs it also checks original replies and reconstructs Tables 1–4 by emulation.

---

## Appendix A. What disappears with the failures?

Keep every original payment constraint. Change only which follow-up questions we may ask. Use §5.8 with all six observable outside offsets free. The three internal coordinates and six outside coordinates each take three values. That gives 19,683 feasible assignments. Each of 156 requests contributes one indexed choice per possible last item, including its original last item. The menu therefore contains 182 replay and 230 reference choices. Distinct choices can give identical readings.

| Available tests | Choices | Assignments matching zero |
| --- | --- | --- |
| All selected histories | 412 | 1 |
| Remove only replay 12 with 3 last | 411 | 3 |
| Keep only the 42 changed histories | 212 | 81 |

_The counts include zero and assume exact responses on every available test. These are feasible alternatives in a constructed model. They are neither observed errors nor probabilities._

### One line that changes what can be learned

Pair 12, file 0, task 72, trial 1, fails all four comparisons. The replay requests targets 3 and 24. The reference requests only 3. Moving 3 last on replay exposes 24. Every other question misses it. Even a choice rule using earlier answers cannot recover information absent from every remaining question.

### What all the answers determine

The 3 + q guarantee in §5.8 applies to the full 412 choices. With all six outside targets free, keeping only the 42 changed histories leaves 106 choices per side. **Neither exact recovery nor zero certification is possible on this restricted menu.**

The retained readings include a + z(21), b + c, c − b, z(15) and z(21). Subtract to find a. The sum and difference determine b and c. Together with the original equations, this fixes everything except 16, 20, 22 and 24. These four offsets affect no retained answer. Each can independently take three values. Hence every attainable complete answer list has exactly 81 assignments and there are 19,683 / 81 = 243 lists. A shorter path may leave more.

Keep the distinction between evidence and questions. If we discard the other payment equations as well, target 1 alone could change by one cent without affecting the retained answers. That change violates the original payment on replay 58.

Filter.lean proves the equivalence and count on coded baskets. The keyed join in filter_ids.py and the enumeration in partition.py check the inputs and partition separately. This comparison arose during review.

---

### References

[1] V. Barres, H. Dong, S. Ray, X. Si and K. Narasimhan. [τ²-Bench: Evaluating Conversational Agents in a Dual-Control Environment](https://arxiv.org/abs/2506.07982). arXiv 2506.07982, 2025. [Sierra Research, τ²-bench source and retail fixtures](https://github.com/sierra-research/tau2-bench/tree/9daa383b5fe51615248e320759c86a9e100ba5fa), commit 9daa383.

[2] gss10282023. Sierra Research, τ²-bench. [Issue 317, task 21](https://github.com/sierra-research/tau2-bench/issues/317), [issue 318, task 36](https://github.com/sierra-research/tau2-bench/issues/318) and [issue 325, task 100](https://github.com/sierra-research/tau2-bench/issues/325). Variant reuse, masking and order sensitivity, 2026. SamuelZ12. [All five tasks and reversal test](https://github.com/sierra-research/tau2-bench/issues/317#issuecomment-6324363958).

[3] OnlyYu1996. [PR 322](https://github.com/sierra-research/tau2-bench/pull/322). sureshveernala. [PR 862](https://github.com/sierra-research/tau2-bench/pull/862). Per-line lookup and reference reversals.

[4] xx205. [PR 923](https://github.com/sierra-research/tau2-bench/pull/923) and [issue 926](https://github.com/sierra-research/tau2-bench/issues/926). Original occurrences and overlapping replacements.

[5] gss10282023. [Issues 305](https://github.com/sierra-research/tau2-bench/issues/305) and [320](https://github.com/sierra-research/tau2-bench/issues/320). anirudhvenu. [Issue 384](https://github.com/sierra-research/tau2-bench/issues/384). viftode4. [Transfer replay comment](https://github.com/sierra-research/tau2-bench/issues/384#issuecomment-7593932059).

[6] S. Im. [When Evaluators of AI Agents Disagree: An Empirical Study of Native Scoring, LLM Judges, and Commit-Boundary Checks on tau2-bench](https://arxiv.org/abs/2611.14581). arXiv 2611.14581, 2026.

[7] K. Higgs. [After the Yes](https://github.com/KamHiggs/right-to-act/tree/dd69ba1ca73124cd5a8831e737f76ecb0807642a/studies/after-the-yes). Higgs AI, KamHiggs/right-to-act, commit dd69ba1, 2026.

[8] tanukansalgit. [Retail posting, issue 807](https://github.com/sierra-research/tau2-bench/issues/807). damienen. [Earlier τ-bench issue 97](https://github.com/sierra-research/tau-bench/issues/97). benshi34. [Banking PR 397](https://github.com/sierra-research/tau2-bench/pull/397).

[9] brayans7. [Reference errors, issue 499](https://github.com/sierra-research/tau2-bench/issues/499). justavibedev. [Correction on task 64](https://github.com/sierra-research/tau2-bench/issues/499#issuecomment-5789803194). vamsi8374. [Task 105, issue 769](https://github.com/sierra-research/tau2-bench/issues/769).

[10] davidcelekli. [Dropped writes and other controls, issue 842](https://github.com/sierra-research/tau2-bench/issues/842). astrogilda. [Errors and writes, issue 608](https://github.com/sierra-research/tau2-bench/issues/608).

[11] hagverdiyevr. [Transfer correction, issue 557](https://github.com/sierra-research/tau2-bench/issues/557). SamuelZ12. [Call reuse in banking, issue 658](https://github.com/sierra-research/tau2-bench/issues/658).

[12] A. Cuadron, P. Yu, Y. Liu and A. Gupta. [SABER: Small Actions, Big Errors — Safeguarding Mutating Steps in LLM Agents](https://arxiv.org/pdf/2512.07850). §5, arXiv 2512.07850, 2025.

[13a] S. Gao and L. Zhou. [Can Agent Benchmarks Support Their Scores? Evidence-Supported Bounds for Interactive-Agent Evaluation](https://arxiv.org/pdf/2605.10448#page=13). Apps. B–C, pp. 13–14, arXiv 2605.10448, 2026.

[13b] J. Vaghasiya, V. Bhat, M. A. Mohsin and A. Aali. [Benchmarking the Benchmarks: A Validity Audit of Tool-Calling Evaluation](https://arxiv.org/pdf/2607.02577v1#page=8). §4.3, arXiv 2607.02577v1, 2026. Author order follows the PDF.

[14a] J. Chen. [When Agent Evaluation Becomes Unreliable: An Empirical Study of Oracle Failures and Configuration-Dependent Measurement in an LLM Agent Benchmark](https://arxiv.org/pdf/2610.16067#page=16). §4.1, arXiv 2610.16067, 2026.

[14b] Y. Liu. [Silent Instrument Errors Reorder Agent Leaderboards](https://arxiv.org/pdf/2611.04399#page=3). arXiv 2611.04399, 2026.

[15] L. Ma, T. He, K. K. Leung, A. Swami and D. Towsley. [Topological Constraints on Identifying Additive Link Metrics via End-to-end Paths Measurements](https://www.commsp.ee.ic.ac.uk/~wiser/publications/Liang/NetworkTomography-ACITA12.pdf). ACITA, 2012. L. Ma, T. He, K. K. Leung, D. Towsley and A. Swami. [Additive Link Metrics Identification: Proof of Selected Lemmas and Propositions](https://arxiv.org/abs/2101.01081).

---

### Further references

[16] K. Schneider and A. Willenbücher. [A New Algorithm for Carry-Free Addition of Binary Signed-Digit Numbers](https://es.cs.rptu.de/publications/datarsg/ScWi14.pdf#page=2). IEEE FCCM, 2014, §II-A, Theorem 2 and discussion preceding Lemma 2.

[17] A. Avižienis. [Arithmetic Microsystems for the Synthesis of Function Generators](https://www.ece.ucdavis.edu/~vojin/CLASSES/EPFL/Papers/2-Avizienis-Arith-uSystems.pdf#page=2). Proceedings of the IEEE 54, 1966, §II, p. 1911.

[18] A. Alasmari and I. Aliev. [On unique recovery of finite-valued integer signals and admissible lattices of sparse hypercubes](https://link.springer.com/article/10.1007/s11590-022-01927-0). Optimization Letters 17, 2023, Lemma 10.

[19] C. E. Shannon. [The Zero Error Capacity of a Noisy Channel](https://homepages.cwi.nl/~schaffne/courses/infcom/2015/Shannon_zeroerror.pdf#page=2). IRE Transactions on Information Theory 2, 1956, pp. 8–19.

[20] H. Wei and M. Schwartz. [Sequence Reconstruction for Limited-Magnitude Errors](https://www.ece.mcmaster.ca/~schwam10/publications/MSjrnl61.pdf#page=5). IEEE Transactions on Information Theory 68, 2022, p. 4426, Definition 10 and Proposition 11.

[21] Olist. [Brazilian E-Commerce Public Dataset by Olist](https://www.kaggle.com/datasets/olistbr/brazilian-ecommerce). Orders, order items and order payments, distributed through Kaggle.

[22] j-grasso. [Billing vs payment reconciliation on the Olist e-commerce dataset](https://github.com/j-grasso/revenue-leakage-audit/blob/38163fa2ed3f1cef7967b8f9a553f73ad2712ebe/README.md). Mrubin19. [Olist reconciliation pipeline](https://github.com/Mrubin19/olist-reconciliation-pipeline/blob/9cafdaff6c8c3ec4b08f96aef39843194fcbf281/README.md). Software examples with different tolerances and filters. Snapshots checked 30 December 2026 UTC.

[23] B. van Dongen. [BPI Challenge 2019](https://research.tue.nl/p/en/datasets/bpi-challenge-2019). 4TU.ResearchData, 2019. DOI 10.4121/uuid:d06aff4b-79f0-45e6-8ec8-e19730c248f1.

[24] C. Amaral, M. Fantinato and S. Peres. [Incident management process enriched event log](https://archive.ics.uci.edu/dataset/498/incident%2Bmanagement%2Bprocess%2Benriched%2Bevent%2Blog). UCI Machine Learning Repository, 2018. DOI 10.24432/C57S4H, CC BY 4.0. We group updates and derive labels.

[25] W. Steeman. [BPI Challenge 2013, incidents](https://doi.org/10.4121/uuid:500573e6-accc-4b0c-9576-aa5468b10cee). 4TU.ResearchData, 2013.

[26] L. Botti. [Business Process Intelligence Challenge 2019 – a contribute](https://icpmconference.org/2019/wp-content/uploads/sites/6/2019/07/BPI-Challenge-Submission-1.pdf#page=5). BPI Challenge, 2019, p. 5.

[27] M. Adaloudis, V. Cucorova, K. van der Leij and K. Minartz. [Hierarchical process deviation analysis using evolutionary model discovery](https://icpmconference.org/2019/wp-content/uploads/sites/6/2019/07/BPI-Challenge-Student-Submission-6.pdf#page=18). BPI Challenge, 2019, p. 18.

[28] T. Kansal. [Did My Change Break the Agent? How Often Single-Run Testing Gets It Wrong](https://arxiv.org/abs/2612.45641). arXiv:2612.45641, 2026.
