import Rainbow.Statements
import OAI.Combinatorics.Sunflower.Rounding
import OAI.Combinatorics.Sunflower.ColorCount

/-! Threshold estimates. We use the upper bound one on the endpoint price,
so the final exponent may be smaller than in the weighted argument. -/
noncomputable section
open scoped Classical
open OAI.Combinatorics.Sunflower
open Finset
namespace Rainbow

private theorem log_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Real.logb 2 x := by
  simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) zero_lt_one hx

/-- N is the number of transversal members, H the number of colorings,
and R the common number of retained endpoint rows. -/
theorem estimate {d α q : ℝ} (hd : 0 < d) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hq : 1 ≤ q) (C : ℝ) :
    ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧
      ∀ M : ℝ, 1 ≤ M → 1 ≤ M * M ^ (-δ) ∧
        ∀ (k : ℕ) (N H R : ℝ), 0 < N → 0 < H →
          M ^ (-δ) * H / q ^ k ≤ R →
          d * Real.logb 2 N ≤ k * C + α * (Real.logb 2 H - Real.logb 2 R) →
          N ≤ B ^ k * (M * M ^ (-δ)) := by
  let δ := d / (d+1)
  let b := max 0 ((C + Real.logb 2 q) / d)
  have hb : 0 ≤ b := le_max_left _ _
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < 1 := (div_lt_one (by positivity : 0 < d+1)).mpr (by linarith)
  have hdδ : d * (1 - δ) = δ := by
    unfold δ
    field_simp
    ring
  have hdb : C + Real.logb 2 q ≤ d * b := by
    rw [mul_comm, ← div_le_iff₀ hd]
    exact le_max_right _ _
  have hb2 : 1 ≤ (2 : ℝ) ^ b := Real.one_le_rpow (by norm_num) hb
  refine ⟨2 ^ b,δ,hb2,hδ,?_⟩
  intro M hM
  have hMp : 0 < M := by linarith
  have hq' : 0 < q := by linarith
  have ht : 0 < M ^ (-δ) := Real.rpow_pos_of_pos hMp _
  constructor
  · have he : M * M ^ (-δ) = M ^ (1 + -δ) := by
      rw [Real.rpow_add hMp, Real.rpow_one]
    rw [he]
    exact Real.one_le_rpow hM (by linarith)
  intro k N H R hN hH hr hi
  have h0 : 0 < M ^ (-δ) * H / q ^ k := by positivity
  have hR := h0.trans_le hr
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h0 hr
  rw [Real.logb_div (mul_pos ht hH).ne' (pow_pos hq' k).ne',
    Real.logb_mul ht.ne' hH.ne', Real.logb_pow,
    Real.logb_rpow_eq_mul_logb_of_pos hMp] at hlog
  have cap : α * (Real.logb 2 H - Real.logb 2 R) ≤
      k * Real.logb 2 q + δ * Real.logb 2 M := by
    have hn := add_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (log_nonneg hq))
      (mul_nonneg hδ.le (log_nonneg hM))
    exact (mul_le_mul_of_nonneg_left (by linarith :
      Real.logb 2 H - Real.logb 2 R ≤ k * Real.logb 2 q + δ * Real.logb 2 M) ha).trans
        (mul_le_of_le_one_left hn ha')
  apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hN (by positivity)).mp
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_rpow (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1),
    Real.logb_mul hMp.ne' ht.ne', Real.logb_rpow_eq_mul_logb_of_pos hMp]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hi, cap, mul_le_mul_of_nonneg_left hdb (Nat.cast_nonneg (α := ℝ) k),
    congrArg (· * Real.logb 2 M) hdδ]

variable {X : Type} [Fintype X] [DecidableEq X] {q : ℕ}

/-- Recover a full size layer at the cost of at most 3^k. -/
theorem layer_bound (k : ℕ) (E : Finset (Finset X)) (hk : ∀ A ∈ E, A.card = k)
    (B T : ℝ) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (bound : ∀ G ⊆ E, G.Nonempty → ∀ c : X → Fin k,
      (∀ A ∈ G, Function.Bijective (fun x : A => c x)) → (G.card : ℝ) ≤ B ^ k * T) :
    (E.card : ℝ) ≤ (3*B)^k * T := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have hsub : E ⊆ {∅} := fun A hA => mem_singleton.mpr (card_eq_zero.mp (hk A hA))
    have hh : E.card ≤ 1 := by simpa using card_le_card hsub
    simpa using (show (E.card : ℝ) ≤ T from le_trans (by exact_mod_cast hh) hT)
  obtain ⟨c,G,hG,hc,hcount⟩ := exists_rainbow_subfamily hpos E hk
  have hh : E.card ≤ G.card * 3 ^ k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
    rw [mul_assoc]
    exact hcount.trans (Nat.mul_le_mul_left _ (pow_self_le_three_pow_mul_factorial k))
  have hgp : (G.card : ℝ) ≤ B ^ k * T := by
    rcases G.eq_empty_or_nonempty with he | hn
    · rw [he,card_empty,Nat.cast_zero]
      have : 0 < B := by linarith
      have : 0 < T := by linarith
      positivity
    · exact bound G hG hn c hc
  calc
    _ ≤ (G.card : ℝ) * 3 ^ k := by exact_mod_cast hh
    _ ≤ (B ^ k * T) * 3 ^ k := mul_le_mul_of_nonneg_right hgp (by positivity)
    _ = _ := by rw [mul_pow]; ring

end Rainbow
