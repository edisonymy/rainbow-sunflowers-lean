# Lean check of "Rainbow sunflowers with exponential bounds"

**Edison Yi. Work in progress, started 23 December 2026. Nothing here is finished or verified yet.**

The aim is a Lean 4 proof that OpenAI's planar price theorem implies Conjectures 5.1 and 5.2 of Alweiss, Lovett, Wu and Zhang, [Improved bounds for the sunflower lemma](https://arxiv.org/abs/1908.08483). The written proof is in [rainbow-sunflowers](https://github.com/edisonymy/rainbow-sunflowers).

The planar price theorem enters as an explicit hypothesis with the type of `OAI.Combinatorics.Sunflower.exists_planar_point` in [openai/math](https://github.com/openai/math). Code adapted from that library is under the Apache License 2.0.

The Lean code is written by AI (GPT-6.3 Astra in OpenAI's Codex).
