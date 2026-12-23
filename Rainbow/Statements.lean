import OAI.Combinatorics.Sunflower.Planar
import OAI.Combinatorics.Sunflower.Comparison

/-! Finite, uniform probabilities. A finset of finsets has no repetitions.
The external hypothesis is the signature of openai/math at 3344da5,
OAI.Combinatorics.Sunflower.exists_planar_point (PlanarInput.lean). -/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
namespace Rainbow

def PlanarPrice : Prop :=
  ∀ {I : Type} [Fintype I] [Nontrivial I] (x : I ↪ EuclideanSpace ℝ (Fin 2)),
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop),
      0 < meanWidth (Finset.univ.map x) Finset.univ_nonempty.map ∧
      ∀ (S : Finset I) (hS : S.Nonempty),
        Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal ℂ S (Fin 2))) : ℝ) =
          meanWidth (S.map x) hS.map /
            meanWidth (Finset.univ.map x) Finset.univ_nonempty.map

variable {X : Type} [Fintype X] [DecidableEq X] {q : ℕ}

/-- All functions have equal mass, so the colors are independent and uniform. -/
def failure (P : (X → Fin q) → Prop) : ℝ :=
  ((Finset.univ.filter fun c => ¬ P c).card : ℝ) / Fintype.card (X → Fin q)

/-- Sample a member uniformly, independently of the coloring. -/
def joint (F : Finset (Finset X)) (P : Finset X → (X → Fin q) → Prop) : ℝ :=
  (∑ A ∈ F, failure (P A)) / F.card

/-- Index zero is the sampled member. The other q petals have prescribed colors. -/
def Good (F : Finset (Finset X)) (A : Finset X) (c : X → Fin q) : Prop :=
  ∃ (B : Fin (q+1) → Finset X) (I : Finset X),
    B 0 = A ∧ Function.Injective B ∧
    (∀ i, B i ∈ F ∧ (B i).card = A.card) ∧
    (∀ i j, i ≠ j → B i ∩ B j = I) ∧
    ∀ j : Fin q, ∀ x ∈ B j.succ \ I, c x = j

/-- The constants depend only on q. All sizes through w are allowed. -/
def RainbowBound : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (w : ℕ) (F : Finset (Finset X)),
      F.Nonempty → (∀ A ∈ F, A.card ≤ w) →
      joint F (Good (q := q) F) ≤ C ^ w * (F.card : ℝ) ^ (-ρ)

/-- ALWZ 5.1. One absolute base, three distinct members, colors off the
triple intersection. High probability is quantified by failure at most 2⁻ʷ. -/
def Conjecture51 : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (w : ℕ) (F : Finset (Finset X)),
      (∀ A ∈ F, A.card ≤ w) → D ^ w ≤ F.card →
      failure (fun c : X → Fin 3 =>
        ∃ R ∈ F, ∃ G ∈ F, ∃ B ∈ F, R ≠ G ∧ R ≠ B ∧ G ≠ B ∧
          let Y := R ∩ G ∩ B
          (∀ x ∈ R \ Y, c x = 0) ∧ (∀ x ∈ G \ Y, c x = 1) ∧
          (∀ x ∈ B \ Y, c x = 2)) ≤ (1 / 2 : ℝ) ^ w

/-- ALWZ 5.2. One absolute base. In the joint experiment the two different
members meet the sampled set S in the same proper subset of S. -/
def Conjecture52 : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (w : ℕ) (F : Finset (Finset X)),
      (∀ A ∈ F, A.card ≤ w) → D ^ w ≤ F.card →
      joint F (fun S (c : X → Fin 2) =>
        ∃ R ∈ F, ∃ B ∈ F, R ≠ B ∧
          (∀ x ∈ R \ S, c x = 0) ∧ (∀ x ∈ B \ S, c x = 1) ∧
          R ∩ S = B ∩ S ∧ R ∩ S ⊂ S) ≤ (1 / 2 : ℝ) ^ w

end Rainbow
