# Lean check of "Rainbow sunflowers with exponential bounds"

**Edison Yi, 23 to 24 December 2026. Verified in Lean with nothing assumed: our reduction together with OpenAI's full proof of the planar price theorem.**

This is a Lean 4 proof of Conjectures 5.1 and 5.2 of Alweiss, Lovett, Wu and Zhang, [Improved bounds for the sunflower lemma](https://arxiv.org/abs/1908.08483). The written proof is in [rainbow-sunflowers](https://github.com/edisonymy/rainbow-sunflowers). It uses OpenAI's planar price theorem, `OAI.Combinatorics.Sunflower.exists_planar_point` in [openai/math](https://github.com/openai/math), and this repository builds OpenAI's Lean proof of that theorem as well.

Code adapted from openai/math is under the Apache License 2.0.

The Lean code is written by AI: first drafts by GPT-6.3 Astra in OpenAI's Codex, then checked, corrected and finished by Claude in Claude Code.

## Verification status

**Unconditional.** The [full proof](https://github.com/edisonymy/rainbow-sunflowers-lean/actions/workflows/full.yml) workflow compiles every OpenAI file the planar price theorem depends on (about 7,200 files) and then [Unconditional](full/Unconditional.lean), which proves `PlanarPrice` from OpenAI's `exists_planar_point` and applies the three theorems below to it. Run 51414449021, finished 24 December 2026, reports for `Rainbow.Unconditional.rainbow`, `Rainbow.Unconditional.conjecture51` and `Rainbow.Unconditional.conjecture52` that each depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`. The check fails if any other axiom appears. Mathlib's compiled files come from Mathlib's own cache, as usual; everything else was compiled in this repository's runs.

The full proof is too big for one free GitHub machine, so the workflow splits it over up to 12 machines per round and passes compiled files on through the Actions cache. One OpenAI file needs more memory than a free machine has; [KitaKen1/erdos535-equal-pairwise-gcds](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds) (Kenta Kitamura, Apache 2.0) splits it into smaller files with the same content, which Lean checks like every other file. OpenAI's compatibility patches for two dependencies are applied as in their own build.

**The reduction alone.** The quicker [build](https://github.com/edisonymy/rainbow-sunflowers-lean/actions/workflows/build.yml) compiles these three theorems in [Main](Rainbow/Main.lean), each taking `PlanarPrice` as a hypothesis with the same type as OpenAI's `exists_planar_point`:

- `Rainbow.rainbow`: the planar price theorem implies the probability bound of the written proof.
- `Rainbow.conjecture51`: it implies Conjecture 5.1.
- `Rainbow.conjecture52`: it implies Conjecture 5.2.

**What to read.** [Statements](Rainbow/Statements.lean) holds the hypothesis and the three conclusions. They were compared with page 15 of arXiv 1908.08483v3 and with `PlanarInput.lean`. "High probability" is made precise as failure probability at most 2^(-w).

The Lean proof differs from the written one in two places. The path runs along a line through the bottom sites, and the last step keeps an equal number of failing projections for each member instead of a weighted sum. The exponent is smaller than in the written proof, which does not affect the conjectures.

CI checks out openai/math at `3344da59991ed94f9ba711217b29c1d760badfa6`
under `upstream/`. Lake uses its Lean sources as a library with the same
Mathlib pin, bypassing unrelated dependencies of the full research repository.
The build targets are `lake build +Rainbow` for the reduction and `lake build +Unconditional` in `full/` for the whole proof.
