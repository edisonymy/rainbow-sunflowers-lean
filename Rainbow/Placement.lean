import Rainbow.Paint
import Rainbow.Geometry
import Rainbow.Rules
import Mathlib.Data.Finset.Sort

/-! The same normalized spectral point pays for the forcing rules and
for the entire communication path. -/
noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.Combinatorics.Sunflower OAI.Combinatorics.Sunflower.Placement
open OAI.Combinatorics.Sunflower.Planar OAI.Combinatorics.Sunflower.RuleDevices
namespace Rainbow.Geo

variable {n : ℕ}
abbrev Point (n : ℕ) := ↥(normalizedSpectrum ((· ≤ ·) :
  TensorClass.{0} (Site n) ℂ → _ → Prop))

theorem trail_exists (φ : Point n) (D : ℝ)
    (hp : ∀ S : Finset (Site n), S.Nonempty → maskDiagonalPrice φ 1 S = sizeW S / D) :
    Nonempty (Trail φ (@group n)) := by
  let v (s : Site n) := loc s 0 / D
  have edge (s t : Site n) (x y : ℝ) (hs : loc s = xy x 0) (ht : loc t = xy y 0)
      (h : y ≤ x) : maskDiagonalPrice φ 1 {s,t} = v s - v t := by
    rw [hp _ (Finset.insert_nonempty _ _), sizeW_eq _ (Finset.insert_nonempty _ _)]
    simp [v, hs, ht, meanWidth_pair, abs_of_nonneg (sub_nonneg.mpr h), sub_div]
  have chain (l : List (Fin n)) (hl : l.Pairwise (· ≥ ·))
      (s : Site n) (x : ℝ) (hs : loc s = xy x 0) (hx : 0 ≤ x)
      (hlx : ∀ i ∈ l, coord i ≤ x) : Path.Tight φ v (a 0) (s :: l.map z) := by
    induction l generalizing s x with
    | nil =>
      exact ⟨edge s (a 0) x 0 hs (by simp) hx, trivial⟩
    | cons i l ih =>
      obtain ⟨hi,ht⟩ := List.pairwise_cons.mp hl
      exact ⟨edge s (z i) x (coord i) hs (loc_z i) (hlx i (by simp)),
        ih ht (z i) (coord i) (loc_z i) (coord_pos i).le
          (fun j hj => increasing.monotone (hi j hj))⟩
  let l := (Finset.univ : Finset (Fin n)).sort (· ≥ ·)
  have hl : l.Pairwise (· ≥ ·) := Finset.pairwise_sort ..
  let col : Site n → Fin (n+1)
    | .inr (.inr i) => i.succ
    | _ => 0
  have hs : 0 ≤ side n := by linarith [side_gt n]
  refine ⟨⟨b 0,a 0,l.map z,col,v,rfl,?_,?_,
    chain l hl (b 0) (side n) (by simp) hs (fun i _ => (before i).le),
    edge (b 0) (a 0) (side n) 0 (by simp) (by simp) hs⟩⟩
  · intro s h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rfl
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨b 0,List.mem_cons_self ..,rfl⟩
    · refine ⟨z i,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,?_,rfl⟩),rfl⟩
      simp [l]

/-- All constants here are fixed before choosing a ground set or a family. -/
theorem setup (price : PlanarPrice) (n : ℕ) :
    ∃ φ : Point n, Nonempty (Trail φ (@group n)) ∧
      0 < 1 - ∑ g, maskDiagonalPrice φ 1 (fiber g) ∧
      ∀ r ∈ anchorRules (0 : Fin (n+2)) 1, UniformRule φ r := by
  obtain ⟨φ,hD,hφ⟩ := price (place n)
  let D := sizeW (Finset.univ : Finset (Site n))
  have hd : 0 < D := by simpa [D,sizeW_eq _ Finset.univ_nonempty] using hD
  have hp (S : Finset (Site n)) (hS : S.Nonempty) :
      maskDiagonalPrice φ 1 S = sizeW S / D := by
    simpa [maskDiagonalPrice,rawLogPrice,D,sizeW_eq S hS,
      sizeW_eq _ Finset.univ_nonempty] using hφ S hS
  refine ⟨φ,trail_exists φ D hp,?_,?_⟩
  · simp_rw [fun g => hp (fiber g) (fiber_nonempty g)]
    rw [← Finset.sum_div,sub_pos,div_lt_one hd]
    exact sub_pos.mp (deficit_pos n)
  · intro r hr
    obtain ⟨d,hw⟩ := rule_sites r hr
    exact exists_rule_device φ hr d (d.works_normalize hd hp hw)

end Rainbow.Geo
