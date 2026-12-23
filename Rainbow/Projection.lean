import Rainbow.Paint

/-! A projection is counted once, independently of how many extensions fail. -/
noncomputable section
open scoped Classical
open Finset
namespace Rainbow

variable {X : Type} [Fintype X] [DecidableEq X] {q k : ℕ} [NeZero q]
  {F : Finset (Finset X)} {A : Finset X}

/-- The common row count for the threshold argument, written without
a subtraction in the exponent. -/
def rows (X : Type) [Fintype X] [DecidableEq X] (q k : ℕ) (t : ℝ) : ℕ :=
  ⌈t * Fintype.card (X → Fin q) / (q : ℝ) ^ k⌉₊

theorem rows_pos {t : ℝ} (ht : 0 < t) : 0 < rows X q k t := by
  have h : (0 : ℝ) < Fintype.card (X → Fin q) := by exact_mod_cast Fintype.card_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  exact Nat.ceil_pos.mpr (div_pos (mul_pos ht h) (pow_pos hq k))

theorem choose_rows {t : ℝ} (hk : A.card = k)
    (ht : t ≤ failure (Good (q := q) F A)) :
    ∃ rep : Fin (rows X q k t) → X → Fin q,
      (∀ i, ¬ Good F A (rep i)) ∧
      ∀ i j, Outside A (rep i) (rep j) → i = j := by
  let D := univ.filter fun c : X → Fin q => ¬ Good F A c
  let proj := fun (c : X → Fin q) (x : ↥(Aᶜ)) => c x
  let P := D.image proj
  let splitColor (c : D) : P × (A → Fin q) :=
    (⟨proj c.val, mem_image_of_mem proj c.property⟩, fun x => c.val x)
  have hinj : Function.Injective splitColor := by
    intro u v h
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ A
    · exact congrFun (congrArg Prod.snd h) ⟨x,hx⟩
    · exact congrFun (congrArg (fun p : P × (A → Fin q) => p.1.val) h)
        ⟨x,mem_compl.mpr hx⟩
  have hcount : D.card ≤ P.card * q ^ k := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, hk] using Fintype.card_le_of_injective splitColor hinj
  have hrows : rows X q k t ≤ P.card := by
    apply Nat.ceil_le.mpr
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
    apply (div_le_iff₀ (pow_pos hq k)).mpr
    have h : 0 < (Fintype.card (X → Fin q) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hc : (D.card : ℝ) ≤ (P.card : ℝ) * (q : ℝ) ^ k := by exact_mod_cast hcount
    exact le_trans ((le_div_iff₀ h).mp ht) hc
  let e : Fin (rows X q k t) ↪ Fin P.card := Fin.castLEEmb hrows
  let row := fun i => P.equivFin.symm (e i)
  choose c hc he using fun i => mem_image.mp (show (row i).val ∈ D.image proj from (row i).property)
  refine ⟨c, fun i => (mem_filter.mp (hc i)).2, ?_⟩
  intro i j h
  apply e.injective
  apply P.equivFin.symm.injective
  apply Subtype.ext
  change (row i).val = (row j).val
  rw [← he, ← he]
  exact funext fun x => h x.val (mem_compl.mp x.property)

end Rainbow
