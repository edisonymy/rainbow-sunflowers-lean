import OAI.Combinatorics.Sunflower.Comparison
import OAI.Combinatorics.Sunflower.Prices

/-! A deterministic state machine on a path. Each step has a separate
partial diagonal. In the induction the incoming state is visible only
at the first site, as enforced by the domain of the local map. -/
noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.Combinatorics.Sunflower OAI.Combinatorics.Sunflower.Comparison

namespace Rainbow.Path

variable {S C X : Type} [Fintype S] [Fintype X]

def runRow (R : Raw.{0} S ℂ) (M : ∀ s, R.Leg s → ℂ) : ℂ :=
  ∑ a, R.coeff a * ∏ s, M s (a s)

/-- Expose exactly one summation variable for a new edge. -/
theorem edge_sum (P : Finset S) (R : Raw.{0} S ℂ)
    (M : ∀ s, MaskLeg P X s → R.Leg s → ℂ) :
    runRow ((Raw.maskDiagonal ℂ P X).mul R) (fun s a => M s a.1 a.2) =
      ∑ x : X, runRow R (fun s => M s (fun _ => x)) := by
  let E := Raw.maskDiagonal ℂ P X
  unfold runRow
  let e := Equiv.arrowProdEquivProdArrow S E.Leg R.Leg
  calc
    _ = ∑ p : (∀ s, E.Leg s) × (∀ s, R.Leg s),
        E.coeff p.1 * R.coeff p.2 * ∏ s, M s (p.1 s) (p.2 s) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [mul_comm _ (R.coeff a), mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact congrArg (R.coeff a * ·)
        (contract_maskDiagonal (B := fun _ => Unit) P X
          (fun s _ y => M s y (a s)) (fun _ => ()))

variable [Nonempty S] [Nonempty X] [dec : DecidableEq S]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))

/-- A potential difference specifies the exact price of each successive edge. -/
def Tight (v : S → ℝ) (z : S) : List S → Prop
  | [] => True
  | a :: l => maskDiagonalPrice φ 1 {a, l.headD z} = v a - v (l.headD z) ∧
      Tight v z l

/-- Feed a state to the first site, update at each site of l, and
evaluate a terminal functional at z. Controls may include output rows. -/
theorem route (v : S → ℝ) (z : S) (l : List S) (ht : Tight φ v z l)
    (step : S → C → X → X) (test : C → X → ℂ) :
    ∃ R : Raw.{0} S ℂ, R.coeff ≠ 0 ∧
      rawLogPrice φ 1 R = (v (l.headD z) - v z) * Real.logb 2 (Fintype.card X) ∧
      ∃ M : ∀ s : S, C → (s = l.headD z → X) → R.Leg s → ℂ,
        ∀ (c : S → C) (x : X),
          runRow R (fun s => M s (c s) (fun _ => x)) =
            test (c z) (l.foldl (fun y s => step s (c s) y) x) := by
  have hdec := Subsingleton.elim dec (Classical.decEq S)
  subst dec
  induction l with
  | nil =>
    refine ⟨Raw.one S ℂ, fun h => one_ne_zero (congrFun h (fun _ => PUnit.unit)), ?_,
      fun s d u _ => if h : s = z then test d (u h) else 1, ?_⟩
    · simp [rawLogPrice, ofRaw_one, φ.property.2.1]
    · intro c x
      change (∑ _ : S → PUnit, (1 : ℂ) *
        ∏ s, (if h : s = z then test (c s) x else 1)) = test (c z) x
      simp
  | cons a l ih =>
    rw [Tight] at ht
    obtain ⟨R, hR, hprice, M, hM⟩ := ih ht.2
    let b := l.headD z
    let P : Finset S := {a,b}
    let E := Raw.maskDiagonal ℂ P X
    have hP : P.Nonempty := Finset.insert_nonempty _ _
    have hE := Raw.maskDiagonal_ne_zero (K := ℂ) P hP X
    let N (s : S) (d : C) (u : s = a → X) (w : MaskLeg P X s) (r : R.Leg s) :=
      (if ∀ h : s = a, w (by simp [P, h]) = step s d (u h) then (1 : ℂ) else 0) *
        M s d (fun h => w (by simp [P, show s = b from h])) r
    refine ⟨E.mul R, ?_, ?_, fun s d u p => N s d u p.1 p.2, ?_⟩
    · obtain ⟨x,hx⟩ := Function.ne_iff.mp hE
      obtain ⟨y,hy⟩ := Function.ne_iff.mp hR
      exact Function.ne_iff.mpr ⟨fun s => (x s,y s), mul_ne_zero hx hy⟩
    · rw [rawLogPrice_mul _ _ _ _ hE hR, hprice,
        rawLogPrice_maskDiagonal_card φ 1 P hP X]
      dsimp [P,b]
      rw [ht.1]
      ring
    · intro c x
      refine (edge_sum P R (fun s => N s (c s) (fun _ => x))).trans ?_
      rw [Finset.sum_eq_single (step a (c a) x)]
      · have H (s : S) : ∀ _ : s = a, step a (c a) x = step s (c s) x := by
          rintro rfl
          rfl
        have hn (s : S) : N s (c s) (fun _ => x) (fun _ => step a (c a) x) =
            M s (c s) (fun _ => step a (c a) x) := by
          funext r
          unfold N
          rw [if_pos (H s), one_mul]
        simp_rw [hn]
        exact hM c (step a (c a) x)
      · intro y _ hy
        unfold runRow
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [N, hy]), mul_zero]
      · simp

end Rainbow.Path

namespace Rainbow.Path

variable {S C X J : Type} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype X] [Nonempty X] [Fintype J] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))

/-- Endpoint rows are read locally. The source initializes the state using its
own row, while the destination tests against its own row. -/
theorem device (v : S → ℝ) (a z : S) (l : List S) (haz : a ≠ z)
    (ht : Tight φ v z (a :: l)) (hv : maskDiagonalPrice φ 1 {a,z} = v a - v z)
    (init : C → J → X) (step : S → C → X → X) (ok : C → J → X → Prop)
    (kill : (S → C) → Prop)
    (pass : ∀ c : C, ∀ i j, ok c j
      ((a :: l).foldl (fun x s => step s c x) (init c i)) ↔ j = i)
    (fail : ∀ c : S → C, kill c → ∀ i j, ¬ ok (c z) j
      ((a :: l).foldl (fun x s => step s (c s) x) (init (c a) i))) :
    ∃ D : Device S C, D.cost φ = maskDiagonalPrice φ 1 {a,z} *
        (Real.logb 2 (Fintype.card X) - Real.logb 2 (Fintype.card J)) ∧
      (∀ c, D.out (fun _ => c) = D.Q.coeff) ∧
      ∀ c, kill c → D.out c = 0 := by
  let P : Finset S := {a,z}
  have ha : a ∈ P := by simp [P]
  have hz : z ∈ P := by simp [P]
  have hP : P.Nonempty := ⟨a,ha⟩
  let Q := Raw.maskDiagonal ℂ P J
  let test (p : C × J) (x : X) := if ok p.1 p.2 x then (1 : ℂ) else 0
  obtain ⟨R,hR,hvR,M,hM⟩ := route φ v z (a :: l) ht
    (fun s (p : C × J) => step s p.1) test
  let row (s : S) (b : MaskLeg P J s) := if h : s ∈ P then b h else Classical.choice ‹Nonempty J›
  let N (s : S) (c : C) (b : MaskLeg P J s) :=
    M s (c, row s b) (fun _ => init c (row s b))
  let D : Device S C := ⟨R,Q,hR,Raw.maskDiagonal_ne_zero P hP J,N⟩
  have eval (c : S → C) (b : ∀ s, MaskLeg P J s) :
      D.out c b = if ok (c z) (b z hz)
        ((a :: l).foldl (fun x s => step s (c s) x) (init (c a) (b a ha))) then 1 else 0 := by
    let p := fun s => (c s, row s (b s))
    have he (s : S) : N s (c s) (b s) =
        M s (p s) (fun _ => init (c a) (b a ha)) := by
      unfold N
      apply congrArg (M s (p s))
      funext h
      change s = a at h
      subst s
      simp [row,ha]
    change runRow R (fun s => N s (c s) (b s)) = _
    simp_rw [he]
    rw [hM p]
    simp only [test,p,row,dif_pos hz] <;> rfl
  refine ⟨D, ?_, ?_, ?_⟩
  · change rawLogPrice φ 1 R - rawLogPrice φ 1 Q = _
    rw [hvR, rawLogPrice_maskDiagonal_card φ 1 P hP J]
    change (v a - v z) * _ - maskDiagonalPrice φ 1 {a,z} * _ = _
    rw [hv]
    ring
  · intro c
    funext b
    change D.out (fun _ => c) b = (Raw.maskDiagonal ℂ P J).coeff b
    refine (eval (fun _ => c) b).trans ?_
    refine Eq.trans ?_ (Raw.maskDiagonal_coeff_at (K := ℂ) (α := J) P ha b).symm
    have hh : (∀ s, ∀ h : s ∈ P, b s h = b a ha) ↔ b z hz = b a ha := by
      refine ⟨fun h => h z hz, fun h s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · rfl
      · obtain rfl := Finset.mem_singleton.mp hs'
        exact h
    simp only [pass, hh]
  · intro c hc
    funext b
    exact (eval c b).trans (if_neg (fail c hc _ _))

end Rainbow.Path
