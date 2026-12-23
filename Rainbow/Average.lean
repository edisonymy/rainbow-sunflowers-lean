import Rainbow.Estimates

noncomputable section
open scoped Classical
open Finset
namespace Rainbow

variable {X : Type} [Fintype X] [DecidableEq X] {q : ℕ} [NeZero q]

private theorem failure_le_one (P : (X → Fin q) → Prop) : failure P ≤ 1 := by
  have hp : (0 : ℝ) < Fintype.card (X → Fin q) := by exact_mod_cast Fintype.card_pos
  apply (div_le_one hp).mpr
  exact_mod_cast (show (univ.filter fun c => ¬ P c).card ≤ Fintype.card (X → Fin q)
    by simpa using card_filter_le univ (fun c => ¬ P c))

private theorem layer_count (w : ℕ) : (w : ℝ) + 1 ≤ 2 ^ w := by
  induction w with
  | zero => norm_num
  | succ w ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) w]

/-- Pass from an exceptional-set estimate on each layer to the mean.
The case w=0 uses only that failure has probability at most one. -/
theorem average (w : ℕ) (F : Finset (Finset X)) (hn : F.Nonempty)
    (hw : ∀ A ∈ F, A.card ≤ w) (P : Finset X → (X → Fin q) → Prop)
    (A t : ℝ) (hA : 1 ≤ A) (ht : 0 < t)
    (hz : w = 0 → 1 ≤ t)
    (h : ∀ k : ℕ, ∀ E ⊆ F, (∀ U ∈ E, U.card = k) →
      (∀ U ∈ E, t ≤ failure (P U)) → (E.card : ℝ) ≤ A ^ k * (F.card * t)) :
    joint F P ≤ (4*A) ^ w * t := by
  have hM : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  have hAp : 0 < A := by linarith
  apply (div_le_iff₀ hM).mpr
  rcases Nat.eq_zero_or_pos w with rfl | hpos
  · calc
      _ ≤ ∑ _U ∈ F, t := sum_le_sum fun U _ => (failure_le_one (P U)).trans (hz rfl)
      _ = _ := by simp [mul_comm]
  let E := F.filter fun U => t ≤ failure (P U)
  let L (k : ℕ) := E.filter fun U => U.card = k
  have hsub : E ⊆ (range (w+1)).biUnion L := by
    intro U hU
    exact mem_biUnion.mpr ⟨U.card,mem_range.mpr (Nat.lt_succ_of_le (hw U
      (mem_filter.mp hU).1)),mem_filter.mpr ⟨hU,rfl⟩⟩
  have hL (k : ℕ) (hk : k ∈ range (w+1)) : ((L k).card : ℝ) ≤ A ^ w * (F.card * t) := by
    refine (h k (L k) (Subset.trans (filter_subset _ _) (filter_subset _ _))
      (fun U hU => (mem_filter.mp hU).2)
      (fun U hU => (mem_filter.mp (mem_filter.mp hU).1).2)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA
      (Nat.le_of_lt_succ (mem_range.mp hk))) (by positivity)
  have hE : (E.card : ℝ) ≤ (2*A) ^ w * (F.card * t) := by
    have hh : E.card ≤ ∑ k ∈ range (w+1), (L k).card :=
      (card_le_card hsub).trans card_biUnion_le
    calc
      _ ≤ ∑ k ∈ range (w+1), ((L k).card : ℝ) := by exact_mod_cast hh
      _ ≤ ∑ _k ∈ range (w+1), A ^ w * (F.card * t) := sum_le_sum hL
      _ = ((w:ℝ)+1) * (A ^ w * (F.card * t)) := by simp
      _ ≤ 2 ^ w * (A ^ w * (F.card * t)) :=
        mul_le_mul_of_nonneg_right (layer_count w) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hsum : (∑ U ∈ F, failure (P U)) ≤ F.card * t + E.card := by
    calc
      _ ≤ ∑ U ∈ F, (t + if t ≤ failure (P U) then (1:ℝ) else 0) := by
        refine sum_le_sum fun U _ => ?_
        split
        · linarith [failure_le_one (P U)]
        · linarith
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [E]
  have h1 : 1 ≤ (2*A) ^ w := one_le_pow₀ (by linarith)
  have h2 : (2:ℝ) ≤ 2 ^ w := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hpos
  have he : 1 + (2*A) ^ w ≤ (4*A) ^ w := by
    have h3 : (4*A) ^ w = 2 ^ w * (2*A) ^ w := by
      rw [← mul_pow]
      congr 1
      ring
    rw [h3]
    linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (2*A)^w)]
  calc
    _ ≤ F.card * t + (2*A)^w * (F.card * t) := hsum.trans (by gcongr)
    _ = (1 + (2*A)^w) * (F.card * t) := by ring
    _ ≤ (4*A)^w * (F.card * t) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

end Rainbow
