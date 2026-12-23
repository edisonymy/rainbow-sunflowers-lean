# Lean check of "Rainbow sunflowers with exponential bounds"

**Edison Yi, 23 December 2026. The reduction is verified in Lean. OpenAI's theorem, which it rests on, is an assumption here.**

This is a Lean 4 proof that OpenAI's planar price theorem implies Conjectures 5.1 and 5.2 of Alweiss, Lovett, Wu and Zhang, [Improved bounds for the sunflower lemma](https://arxiv.org/abs/1908.08483). The written proof is in [rainbow-sunflowers](https://github.com/edisonymy/rainbow-sunflowers).

The planar price theorem enters as an explicit hypothesis with the type of `OAI.Combinatorics.Sunflower.exists_planar_point` in [openai/math](https://github.com/openai/math). Code adapted from that library is under the Apache License 2.0.

The Lean code is written by AI: first drafts by GPT-6.3 Astra in OpenAI's Codex, then checked, corrected and finished by Claude in Claude Code.

## Verification status

The [build](https://github.com/edisonymy/rainbow-sunflowers-lean/actions) compiles these three theorems in [Main](Rainbow/Main.lean), with no `sorry` and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. It fails if any other axiom appears.

- `Rainbow.rainbow`: the planar price theorem implies the probability bound of the written proof.
- `Rainbow.conjecture51`: it implies Conjecture 5.1.
- `Rainbow.conjecture52`: it implies Conjecture 5.2.

**What is still assumed.** Each theorem takes `PlanarPrice` as a hypothesis. It has the same type as OpenAI's `exists_planar_point`. OpenAI's library contains a Lean proof of that theorem, but this repository neither imports nor rebuilds it. So the two conjectures are proved here conditionally on it, not from first principles.

**What to read.** [Statements](Rainbow/Statements.lean) holds the hypothesis and the three conclusions. They were compared with page 15 of arXiv 1908.08483v3 and with `PlanarInput.lean`. "High probability" is made precise as failure probability at most 2^(-w).

The Lean proof differs from the written one in two places. The path runs along a line through the bottom sites, and the last step keeps an equal number of failing projections for each member instead of a weighted sum. The exponent is smaller than in the written proof, which does not affect the conjectures.

CI checks out openai/math at `3344da59991ed94f9ba711217b29c1d760badfa6`
under `upstream/`. Lake uses its Lean sources as a library with the same
Mathlib pin, bypassing unrelated dependencies of the full research repository.
The build target is `lake build +Rainbow`.
