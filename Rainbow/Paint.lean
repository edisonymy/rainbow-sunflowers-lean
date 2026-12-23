import Rainbow.Statements
import Rainbow.Path

/-! Use one representative per selected projection of a failing coloring.
Painting the first word overwrites its entire restriction, so discarded
coordinates in the representative cannot affect the output. -/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.Combinatorics.Sunflower OAI.Combinatorics.Sunflower.Comparison
namespace Rainbow

variable {X S : Type} [DecidableEq X] {q : ℕ}

def Outside (A : Finset X) (u v : X → Fin q) : Prop :=
  ∀ x, x ∉ A → u x = v x

def paint (col : S → Fin q) (s : S) (A : Finset X) (u : X → Fin q) (x : X) :=
  if x ∈ A then col s else u x

theorem paint_preserve (col : S → Fin q) (A : S → Finset X) (l : List S)
    (x : X) (d : Fin q) (h : ∀ s ∈ l, x ∈ A s → col s = d)
    (u : X → Fin q) (hu : u x = d) :
    l.foldl (fun y s => paint col s (A s) y) u x = d := by
  induction l generalizing u with
  | nil => exact hu
  | cons a l ih =>
    apply ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    by_cases hx : x ∈ A a
    · exact (if_pos hx : paint col a (A a) u x = _).trans (h a (by simp) hx)
    · exact (if_neg hx : paint col a (A a) u x = _).trans hu

theorem paint_hit (col : S → Fin q) (A : S → Finset X) (l : List S)
    (x : X) (d : Fin q) (h : ∀ s ∈ l, x ∈ A s → col s = d)
    (hit : ∃ s ∈ l, x ∈ A s) (u : X → Fin q) :
    l.foldl (fun y s => paint col s (A s) y) u x = d := by
  induction l generalizing u with
  | nil => simp at hit
  | cons a l ih =>
    have ht := fun s (hs : s ∈ l) => h s (List.mem_cons_of_mem _ hs)
    by_cases hx : x ∈ A a
    · apply paint_preserve col A l x d ht
      simp [paint,hx,h a (by simp) hx]
    · apply ih ht
      simpa [hx] using hit

/-- Nonconstant tuples passed by all the word tests will have this form. -/
def Flower {r : ℕ} (B : Fin r → Finset X) : Prop :=
  Function.Injective B ∧ ∃ I, ∀ i j, i ≠ j → B i ∩ B j = I

variable [Fintype S] [Nonempty S] [DecidableEq S] [Fintype X]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))

/-- The transmission path visits the colored groups before group zero. -/
structure Trail (g : S → Fin (q+1)) where
  a : S
  z : S
  l : List S
  col : S → Fin q
  v : S → ℝ
  stop : g z = 0
  colors : ∀ s ∈ a :: l, g s = (col s).succ
  covers : ∀ j : Fin q, ∃ s ∈ a :: l, g s = j.succ
  tight : Path.Tight φ v z (a :: l)
  ends : maskDiagonalPrice φ 1 {a,z} = v a - v z

variable {φ} {g : S → Fin (q+1)} {F G : Finset (Finset X)}
  {k m : ℕ} [NeZero q] [NeZero m]

theorem paint_device (p : Trail φ g) (hG : G ⊆ F) (hk : ∀ A ∈ G, A.card = k)
    (rep : G → Fin m → X → Fin q)
    (bad : ∀ A i, ¬ Good F A.val (rep A i))
    (sep : ∀ A i j, Outside A.val (rep A i) (rep A j) → i = j) :
    ∃ D : Device S G, D.cost φ = maskDiagonalPrice φ 1 {p.a,p.z} *
        (Real.logb 2 (Fintype.card (X → Fin q)) - Real.logb 2 m) ∧
      (∀ A, D.out (fun _ => A) = D.Q.coeff) ∧
      ∀ f : Fin (q+1) → G, Flower (fun i => (f i).val) → D.out (f ∘ g) = 0 := by
  have haz : p.a ≠ p.z := by
    intro he
    have h := p.colors p.a (by simp)
    exact (p.col p.a).succ_ne_zero (h.symm.trans ((congrArg g he).trans p.stop))
  let kill (c : S → G) := ∃ f : Fin (q+1) → G, c = f ∘ g ∧ Flower (fun i => (f i).val)
  let test := fun (A : G) (j : Fin m) u => Outside A.val u (rep A j)
  have pass (A : G) (i j : Fin m) : test A j
      ((p.a :: p.l).foldl (fun u s => paint p.col s A.val u) (rep A i)) ↔ j = i := by
    have h (x : X) (hx : x ∉ A.val) :=
      paint_preserve p.col (fun _ => A.val) (p.a :: p.l) x (rep A i x)
        (fun _ _ hm => (hx hm).elim) (rep A i) rfl
    constructor
    · intro he
      exact (sep A i j fun x hx => (h x hx).symm.trans (he x hx)).symm
    · rintro rfl
      exact h
  have fail (c : S → G) (hc : kill c) (i j : Fin m) : ¬ test (c p.z) j
      ((p.a :: p.l).foldl (fun u s => paint p.col s (c s).val u) (rep (c p.a) i)) := by
    obtain ⟨f,rfl,hinj,I,hI⟩ := hc
    simp only [Function.comp_apply, p.stop]
    intro he
    apply bad (f 0) j
    refine ⟨fun t => (f t).val,I,rfl,hinj,fun t => ⟨hG (f t).property,
      (hk _ (f t).property).trans (hk _ (f 0).property).symm⟩,hI,?_⟩
    intro d x hx
    obtain ⟨hd,hn⟩ := Finset.mem_sdiff.mp hx
    have unique (t) (ht : x ∈ (f t).val) : t = d.succ := by
      by_contra hne
      exact hn ((hI t d.succ hne) ▸ Finset.mem_inter.mpr ⟨ht,hd⟩)
    have hx0 : x ∉ (f 0).val := fun h => d.succ_ne_zero (unique 0 h).symm
    refine (he x hx0).symm.trans ?_
    apply paint_hit p.col (fun s => (f (g s)).val)
    · intro s hs h
      exact Fin.succ_injective _ ((p.colors s hs).symm.trans (unique _ h))
    · obtain ⟨s,hs,hs'⟩ := p.covers d
      exact ⟨s,hs,by rw [hs']; exact hd⟩
  obtain ⟨D,hcost,hpass,hfail⟩ := Path.device φ p.v p.a p.z p.l haz p.tight p.ends
    rep (fun s A => paint p.col s A.val) test kill pass fail
  exact ⟨D, by simpa using hcost, hpass, fun f hf => hfail _ ⟨f,rfl,hf⟩⟩

end Rainbow
