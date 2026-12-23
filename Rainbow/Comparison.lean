import Rainbow.Placement
import Rainbow.Projection
import OAI.Combinatorics.Sunflower.Transfer

/-! The word encoding is from openai/math 3344da5, Transfer.lean.
The parallel tests adapt Comparison.wordComparison from that source
(Apache-2.0), adding the controlled coloring path. -/
noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.Combinatorics.Sunflower OAI.Combinatorics.Sunflower.Comparison
open OAI.Combinatorics.Sunflower.RuleDevices
namespace Rainbow

private theorem rainbow_encoding {α : Type*} [DecidableEq α] {k : ℕ}
    (G : Finset (Finset α)) (c : α → Fin k)
    (hc : ∀ A ∈ G, Function.Bijective (fun x : A => c x)) :
    ∃ (n : ℕ) (encode : G → Fin k → Fin n) (decode : Fin n → α),
      Function.Injective decode ∧
      ∀ (A : G) (x : α), x ∈ (A : Finset α) ↔ decode (encode A (c x)) = x := by
  classical
  let U := G.biUnion id
  let e (A : G) : (A : Finset α) ≃ Fin k := Equiv.ofBijective _ (hc A A.property)
  let point (A : G) (j : Fin k) : U :=
    ⟨(e A).symm j, Finset.mem_biUnion.mpr ⟨A, A.property, ((e A).symm j).property⟩⟩
  let encode (A : G) (j : Fin k) := U.equivFin (point A j)
  let decode (u : Fin U.card) : α := U.equivFin.symm u
  have hdecode (A : G) (j : Fin k) :
      decode (encode A j) = ((e A).symm j).val := by
    simp [decode, encode, point]
  refine ⟨U.card, encode, decode, Subtype.val_injective.comp U.equivFin.symm.injective, ?_⟩
  intro A x
  rw [hdecode]
  constructor
  · intro hx
    have he : (e A) ⟨x, hx⟩ = c x := rfl
    rw [← he, Equiv.symm_apply_apply]
  · intro hx
    exact hx ▸ ((e A).symm (c x)).property


variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}

private theorem flower_of_rules {G : Finset (Finset X)} {m : ℕ}
    (c : X → Fin k) (encode : G → Fin k → Fin m) (decode : Fin m → X)
    (hd : Function.Injective decode)
    (hm : ∀ A x, x ∈ (A : G).val ↔ decode (encode A (c x)) = x)
    (f : Fin (n+2) → G) (hn : ¬ IsConstant f)
    (hr : ∀ i, ∀ r ∈ anchorRules (0 : Fin (n+2)) 1,
      r.Holds (fun j => encode (f j) i)) :
    Flower (fun i => (f i).val) := by
  have ha : WordAdmissible (fun i => encode (f i)) :=
    fun i => admissible_of_anchorRules Fin.zero_ne_one _ (hr i)
  have hi : Function.Injective (fun i => encode (f i)) := by
    apply ha.injective_of_not_isConstant
    intro he
    apply hn
    intro i j
    apply Subtype.ext
    ext x
    rw [hm,hm,show encode (f i) = encode (f j) from he i j]
  refine ⟨fun i j h => hi (congrArg encode (Subtype.ext h)),
    Finset.univ.filter (fun x => ∀ i, x ∈ (f i).val), ?_⟩
  intro i j hij
  ext x
  constructor
  · intro hx
    obtain ⟨hi',hj'⟩ := Finset.mem_inter.mp hx
    have h := hd (((hm _ _).mp hi').trans ((hm _ _).mp hj').symm)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases ha (c x) with hall | hdist
    · exact fun t => (hm _ _).mpr ((congrArg decode (hall t i)).trans ((hm _ _).mp hi'))
    · exact (hij (hdist h)).elim
  · intro hx
    have h := (Finset.mem_filter.mp hx).2
    exact Finset.mem_inter.mpr ⟨h i,h j⟩

open Placement (Site group group_surjective)

def deficit (φ : Geo.Point n) :=
  1 - ∑ j, maskDiagonalPrice φ 1 (fiber (@group n) j)

theorem transversal (φ : Geo.Point n) (p : Trail φ (@group n))
    (tests : ∀ r ∈ anchorRules (0 : Fin (n+2)) 1, UniformRule φ r) :
    ∃ C : ℝ, ∀ (X : Type) [Fintype X] [DecidableEq X] (k : ℕ)
        (F G : Finset (Finset X)) (t : ℝ), 0 < t → G.Nonempty → G ⊆ F →
        (∀ A ∈ G, A.card = k) → (∀ A ∈ G, t ≤ failure (Good (q := n+1) F A)) →
        ∀ c : X → Fin k, (∀ A ∈ G, Function.Bijective (fun x : A => c x)) →
        deficit φ * Real.logb 2 G.card ≤ (k : ℝ) * C +
          maskDiagonalPrice φ 1 {p.a,p.z} *
            (Real.logb 2 (Fintype.card (X → Fin (n+1))) -
              Real.logb 2 (rows X (n+1) k t)) := by
  let Q := ↥(anchorRules (0 : Fin (n+2)) 1)
  choose B hB using fun r : Q => tests r.val r.property
  refine ⟨∑ r : Q, B r,?_⟩
  intro X _ _ k F G t ht hne hG hk hbad c hc
  letI : Nonempty G := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  letI : NeZero (rows X (n+1) k t) := ⟨(rows_pos ht).ne'⟩
  choose rep hfail hsep using fun A : G => choose_rows (hk _ A.property) (hbad _ A.property)
  obtain ⟨U,hu,huPass,huKill⟩ := paint_device p hG hk rep hfail hsep
  obtain ⟨m,enc,dec,hd,hm⟩ := rainbow_encoding G c hc
  choose D hcost hpres hkill using fun r : Q => hB r m
  let test (z : Fin k × Q) : Device (Site n) G := (D z.2).pre (fun A => enc A z.1)
  let bad (z : Fin k × Q) (u : Site n → G) := ∃ f : Fin (n+2) → G,
      u = f ∘ group ∧ ¬ z.2.val.Holds (fun i => enc (f i) z.1)
  have hg (z : Fin k × Q) (u : Site n → G) (h : IsConstant u) :
      (test z).out u = (test z).Q.coeff := by
    let s₀ : Site n := Placement.a 0
    have he : u = fun _ => u s₀ := funext fun s => h s s₀
    rw [he]
    exact hpres z.2 (enc (u s₀) z.1)
  have hb (z : Fin k × Q) (u : Site n → G) (h : bad z u) : (test z).out u = 0 := by
    obtain ⟨f,rfl,hf⟩ := h
    exact hkill z.2 (fun i => enc (f i) z.1) hf
  obtain ⟨T,hT,hpass,hstop⟩ := parallel_tests φ Finset.univ test IsConstant bad
    (fun z _ => hg z) (fun z _ => hb z)
  have pass (u : Site n → G) (h : IsConstant u) :
      (T.parallel U).out u = (T.parallel U).Q.coeff := by
    have hp : U.out u = U.Q.coeff := by
      rw [show u = fun _ => u (Placement.a 0) from funext fun s => h s _]
      exact huPass _
    funext b
    rw [Device.out_parallel T U u b,hpass u h,hp]
    rfl
  have kill (u : Site n → G) (hh : Compatible group Finset.univ u) (hn : ¬ IsConstant u) :
      (T.parallel U).out u = 0 := by
    choose s hs using (@group_surjective n)
    let f := u ∘ s
    have he : u = f ∘ group := funext fun i =>
      hh i (s (group i)) (Finset.mem_univ _) (hs _).symm
    have hf : ¬ IsConstant f := fun h => hn fun i j =>
      (congrFun he i).trans ((h (group i) (group j)).trans (congrFun he j).symm)
    funext b
    rw [Device.out_parallel T U u b]
    by_cases hr : ∀ i, ∀ r ∈ anchorRules (0 : Fin (n+2)) 1,
        r.Holds (fun j => enc (f j) i)
    · have hz := huKill f (flower_of_rules c enc dec hd hm f hf hr)
      rw [he,hz]
      simp
    · push Not at hr
      obtain ⟨i,r,hr,hh'⟩ := hr
      rw [hstop (i,⟨r,hr⟩) (Finset.mem_univ _) u ⟨f,he,hh'⟩]
      simp
  have hbnd := diagonal_price_bound φ group group_surjective (T.parallel U) pass kill
  rw [Device.cost_parallel,hT,hu,Fintype.card_coe] at hbnd
  refine hbnd.trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ ∑ z : Fin k × Q, B z.2 := Finset.sum_le_sum fun z _ => hcost z.2
    _ = _ := by rw [Fintype.sum_prod_type]; simp

end Rainbow
