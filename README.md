# Lean check of "Rainbow sunflowers with exponential bounds"

**Edison Yi. Work in progress, started 23 December 2026. Nothing here is finished or verified yet.**

The aim is a Lean 4 proof that OpenAI's planar price theorem implies Conjectures 5.1 and 5.2 of Alweiss, Lovett, Wu and Zhang, [Improved bounds for the sunflower lemma](https://arxiv.org/abs/1908.08483). The written proof is in [rainbow-sunflowers](https://github.com/edisonymy/rainbow-sunflowers).

The planar price theorem enters as an explicit hypothesis with the type of `OAI.Combinatorics.Sunflower.exists_planar_point` in [openai/math](https://github.com/openai/math). Code adapted from that library is under the Apache License 2.0.

The Lean code is written by AI: first drafts by GPT-6.3 Astra in OpenAI's Codex, then checked, corrected and finished by Claude in Claude Code.

## Verification status

The three targets are defined in [Statements](Rainbow/Statements.lean). The path device, its use on colorings, the geometry and the deductions of the two conjectures from the probability estimate compile. The projection count, the transversal comparison and the final estimate do not all compile yet. **None of the three target theorems is verified yet.**

CI checks out openai/math at `3344da59991ed94f9ba711217b29c1d760badfa6`
under `upstream/`. Lake uses its Lean sources as a library with the same
Mathlib pin, bypassing unrelated dependencies of the full research repository.
The build target is `lake build +Rainbow`.
