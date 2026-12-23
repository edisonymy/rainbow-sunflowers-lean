import Rainbow.Statements

/-! From the common probability estimate to ALWZ §5. -/
noncomputable section
open scoped Classical
open Finset
namespace Rainbow

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X]

private theorem threshold (h : RainbowBound) (hq : 2 ≤ q) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X] (w : ℕ) (F : Finset (Finset X)),
        (∀ A ∈ F, A.card ≤ w) → D ^ w ≤ F.card →
        F.Nonempty ∧ joint F (Good (q := q) F) ≤ (1/2 : ℝ) ^ w := by
  obtain ⟨C,ρ,hC,hρ,hb⟩ := h q hq
  let D := (2*C) ^ (1/ρ)
  have hp : 0 < C := by linarith
  have hd : 1 ≤ D := Real.one_le_rpow (by linarith : 1 ≤ 2*C) (by positivity)
  have hd' : 0 < D := by linarith
  refine ⟨D,hd,?_⟩
  intro X _ _ w F hw hF
  have hM : 0 < (F.card : ℝ) := (pow_pos hd' w).trans_le hF
  have hn : F.Nonempty := card_pos.mp (by exact_mod_cast hM)
  refine ⟨hn,(hb X w F hn hw).trans ?_⟩
  have hpow : (2*C)^w ≤ (F.card : ℝ)^ρ := by
    have he : D ^ ρ = 2*C := by
      unfold D
      rw [← Real.rpow_mul (by positivity : 0 ≤ 2*C),
        one_div, inv_mul_cancel₀ hρ.ne', Real.rpow_one]
    rw [← he, ← Real.rpow_mul_natCast hd'.le, mul_comm,
      Real.rpow_natCast_mul hd'.le]
    exact Real.rpow_le_rpow (by positivity) hF hρ.le
  rw [Real.rpow_neg hM.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hM ρ)]
  calc
    _ = (1 / 2 : ℝ) ^ w * (2*C)^w := by rw [← mul_pow]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem compare_events {F : Finset (Finset X)}
    {P Q : Finset X → (X → Fin q) → Prop} (h : ∀ A c, P A c → Q A c) :
    joint F Q ≤ joint F P := by
  unfold joint
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun A _ => ?_
  unfold failure
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,fun hp => (mem_filter.mp hc).2 (h A c hp)⟩

private theorem drop_sample {F : Finset (Finset X)} (hn : F.Nonempty)
    (P : (X → Fin q) → Prop) (h : ∀ A c, Good F A c → P c) :
    failure P ≤ joint F (Good (q := q) F) := by
  have hM : (F.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
  calc
    _ = joint F (fun _ => P) := by
      simp only [joint,sum_const,nsmul_eq_mul]
      field_simp
    _ ≤ _ := compare_events h

theorem alwz51_of_bound (h : RainbowBound) : Conjecture51 := by
  obtain ⟨D,hD,hb⟩ := threshold h (by decide : 2 ≤ 3)
  refine ⟨D,hD,?_⟩
  intro X _ _ w F hw hF
  obtain ⟨hn,hp⟩ := hb X w F hw hF
  refine le_trans (drop_sample hn _ ?_) hp
  rintro A c ⟨B,I,_,hi,hm,hI,hc⟩
  refine ⟨B 1,(hm 1).1,B 2,(hm 2).1,B 3,(hm 3).1,
    hi.ne (by decide),hi.ne (by decide),hi.ne (by decide),?_⟩
  have he : B 1 ∩ B 2 ∩ B 3 = I := by
    rw [hI 1 2 (by decide)]
    exact inter_eq_left.mpr (by rw [← hI 1 3 (by decide)]; exact inter_subset_right)
  dsimp only
  rw [he]
  exact ⟨hc 0,hc 1,hc 2⟩

theorem alwz52_of_bound (h : RainbowBound) : Conjecture52 := by
  obtain ⟨D,hD,hb⟩ := threshold h (by decide : 2 ≤ 2)
  refine ⟨D,hD,?_⟩
  intro X _ _ w F hw hF
  obtain ⟨_,hp⟩ := hb X w F hw hF
  refine le_trans (compare_events ?_) hp
  rintro S c ⟨B,I,rfl,hi,hm,hI,hc⟩
  have hs : I ⊆ B 0 := by rw [← hI 1 0 (by decide)]; exact inter_subset_right
  have off (j : Fin 2) (x : X) (hx : x ∈ B j.succ \ B 0) : c x = j := by
    obtain ⟨hm',hn⟩ := mem_sdiff.mp hx
    exact hc j x (mem_sdiff.mpr ⟨hm',fun h => hn (hs h)⟩)
  refine ⟨B 1,(hm 1).1,B 2,(hm 2).1,hi.ne (by decide),off 0,off 1,
    (hI 1 0 (by decide)).trans (hI 2 0 (by decide)).symm,
    inter_subset_right,?_⟩
  intro hsub
  have hh : B 0 ⊆ B 1 := Subset.trans hsub inter_subset_left
  exact hi.ne (by decide : (0 : Fin 3) ≠ 1)
    (eq_of_subset_of_card_le hh (hm 1).2.le)

end Rainbow
