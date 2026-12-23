import Rainbow.Comparison
import Rainbow.Average
import Rainbow.Consequences

/-! The only mathematical premise beyond the library is PlanarPrice.
No input bound on ordinary sunflower-free families is used. -/
noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.Combinatorics.Sunflower OAI.Combinatorics.Sunflower.Placement
open Finset
namespace Rainbow

theorem rainbow (price : PlanarPrice) : RainbowBound := by
  intro q hq
  obtain ⟨n,rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  obtain ⟨φ,⟨p⟩,hd₀,tests⟩ := Geo.setup price n
  have hd : 0 < deficit φ := by
    refine hd₀.trans_eq ?_
    unfold deficit
    congr 1
    refine Finset.sum_congr rfl fun g _ => congrArg (maskDiagonalPrice φ 1) ?_
    ext s
    simp
  obtain ⟨C,hC⟩ := transversal φ p tests
  obtain ⟨B,δ,hB,hδ,hest⟩ := estimate hd
    (maskDiagonalPrice_nonneg φ zero_le_one {p.a,p.z})
    (maskDiagonalPrice_le_one φ _) (by exact_mod_cast Nat.succ_pos n : 1 ≤ ((n+1 : ℕ) : ℝ)) C
  refine ⟨4*(3*B),δ,by linarith,hδ,?_⟩
  intro X _ _ w F hn hw
  have hM : 1 ≤ (F.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  let t := (F.card : ℝ) ^ (-δ)
  have ht : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hT,he⟩ := hest _ hM
  refine average w F hn hw _ _ t (by linarith) ht ?_ ?_
  · intro hw0
    have hs : F ⊆ {∅} := by
      intro A hA
      have h := hw A hA
      exact mem_singleton.mpr (card_eq_zero.mp (by omega))
    have hc : F.card = 1 := le_antisymm (by simpa using card_le_card hs) (card_pos.mpr hn)
    simp [t,hc]
  intro k E hEF hk hbad
  apply layer_bound k E hk B _ hB hT
  intro G hGE hG c hc
  have hN : 0 < (G.card : ℝ) := by exact_mod_cast card_pos.mpr hG
  have hH : 0 < (Fintype.card (X → Fin (n+1)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hbound := hC X k F G t ht hG (Subset.trans hGE hEF)
    (fun A hA => hk A (hGE hA)) (fun A hA => hbad A (hGE hA)) c hc
  exact he k _ _ ((rows X (n+1) k t : ℕ) : ℝ) hN hH (Nat.le_ceil _) hbound

theorem conjecture51 (price : PlanarPrice) : Conjecture51 :=
  alwz51_of_bound (rainbow price)

theorem conjecture52 (price : PlanarPrice) : Conjecture52 :=
  alwz52_of_bound (rainbow price)

end Rainbow
