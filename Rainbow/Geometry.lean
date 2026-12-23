import OAI.Combinatorics.Sunflower.Placement
import OAI.Combinatorics.Sunflower.Placement.RuleSites

/-! Adapted from openai/math (3344da5), OAI/Combinatorics/Sunflower/Placement.lean
and Placement/Rules.lean, Apache-2.0. Here the satellites move to the bottom
of the rectangle, with geometrically spaced abscissas. -/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.Combinatorics.Sunflower
open OAI.Combinatorics.Sunflower.Planar OAI.Combinatorics.Sunflower.Placement

namespace Rainbow.Geo
variable {n : ℕ}

def eps (n : ℕ) : ℝ := 1 / (4 * 4 ^ n)
def side (n : ℕ) : ℝ := 1 + (eps n)^2/8
def coord (i : Fin n) : ℝ := eps n * 4 ^ i.val

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
theorem eps_le (i : Fin n) : eps n ≤ coord i :=
  le_mul_of_one_le_right (eps_pos n).le (one_le_pow₀ (by norm_num))

theorem coord_pos (i : Fin n) : 0 < coord i := (eps_pos n).trans_le (eps_le i)

theorem quarter (i : Fin n) : coord i ≤ 1/4 := by
  calc
    _ ≤ eps n * 4 ^ n := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) i.isLt.le) (eps_pos n).le
    _ = 1/4 := by unfold eps; field_simp

theorem side_gt (n : ℕ) : 1 < side n := by
  unfold side
  linarith [sq_pos_of_pos (eps_pos n)]

theorem before (i : Fin n) : coord i < side n := by linarith [quarter i, side_gt n]

theorem spacing {i j : Fin n} (h : i < j) : 4 * coord i ≤ coord j := by
  calc
    _ = eps n * 4 ^ (i.val+1) := by rw [pow_succ, coord]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (show i.val+1 ≤ j.val from h)) (eps_pos n).le

theorem increasing : StrictMono (@coord n) := by
  intro i j hij
  linarith [spacing hij,coord_pos i]

def loc : Site n → Plane
  | .inl j => xy 0 (height j)
  | .inr (.inl j) => xy (side n) (height j)
  | .inr (.inr i) => xy (coord i) 0

@[simp] theorem loc_a (j : Fin (n+2)) : loc (a j) = xy 0 (height j) := rfl
@[simp] theorem loc_b (j : Fin (n+2)) : loc (b j) = xy (side n) (height j) := rfl
@[simp] theorem loc_z (i : Fin n) : loc (z i) = xy (coord i) 0 := rfl

theorem loc_injective : Function.Injective (@loc n) := by
  have hs : side n ≠ 0 := ne_of_gt (by linarith [side_gt n])
  rintro (j|j|i) (k|k|l) h <;>
    simp only [loc, xy_eq_iff] at h <;>
    first | exact congrArg Sum.inl (height_injective h.2)
          | exact congrArg (fun i ↦ Sum.inr (Sum.inr i)) (increasing.injective h.1)
          | exact congrArg (fun j ↦ Sum.inr (Sum.inl j)) (height_injective h.2)
          | exact (hs h.1).elim | exact (hs h.1.symm).elim
          | exact ((coord_pos _).ne h.1).elim | exact ((coord_pos _).ne' h.1).elim
          | exact ((before _).ne h.1).elim | exact ((before _).ne' h.1).elim

def place (n : ℕ) : Site n ↪ Plane := ⟨loc, loc_injective⟩

@[simp] theorem coe_place (n : ℕ) : ⇑(place n) = loc := rfl

/-- The unnormalized semiperimeter of a group of sites. -/
def sizeW (S : Finset (Site n)) : ℝ :=
  if h : S.Nonempty then meanWidth (S.map (place n)) h.map else 0

theorem sizeW_eq (S : Finset (Site n)) (h : S.Nonempty) :
    sizeW S = meanWidth (S.map (place n)) h.map := by simp [sizeW, h]

private theorem sizeW_of_hull {S : Finset (Site n)} {V : Finset Plane} (hV : V.Nonempty)
    (hVS : V ⊆ S.map (place n))
    (hh : (↑(S.map (place n)) : Set Plane) ⊆ convexHull ℝ (V : Set Plane)) :
    sizeW S = meanWidth V hV := by
  have hs : S.Nonempty := Finset.map_nonempty.mp (hV.mono hVS)
  rw [sizeW_eq _ hs]
  have h := meanWidth_union_of_subset_convexHull hV hh
  refine (meanWidth_congr ?_ _ _).trans h
  ext p
  simp only [Finset.mem_union]
  exact ⟨Or.inr, fun hp ↦ hp.elim (fun hv ↦ hVS hv) id⟩

@[simp] theorem image_endsA (n : ℕ) : (endsA n).map (place n) = {xy 0 0, xy 0 1} := by
  simp [endsA]
@[simp] theorem image_endsB (n : ℕ) :
    (endsB n).map (place n) = {xy (side n) 0, xy (side n) 1} := by simp [endsB]

@[simp] theorem sizeW_endsA (n : ℕ) : sizeW (endsA n) = 1 := by
  rw [sizeW_eq (endsA n) (Finset.insert_nonempty _ _)]
  simp [meanWidth_pair]
@[simp] theorem sizeW_endsB (n : ℕ) : sizeW (endsB n) = 1 := by
  rw [sizeW_eq (endsB n) (Finset.insert_nonempty _ _)]
  simp [meanWidth_pair]

private theorem loc_in_rect (s : Site n) :
    loc s ∈ convexHull ℝ (rectangle 0 (side n) 0 1 : Set Plane) := by
  have hs : 0 < side n := by linarith [side_gt n]
  rcases s with j | j | i
  · exact xy_mem_hull_rectangle le_rfl hs.le (height_nonneg j) (height_le_one j)
  · exact xy_mem_hull_rectangle hs.le le_rfl (height_nonneg j) (height_le_one j)
  · exact xy_mem_hull_rectangle (coord_pos i).le (before i).le le_rfl zero_le_one

private theorem rectangle_eq_ends (n : ℕ) :
    rectangle 0 (side n) 0 1 = ((endsA n ∪ endsB n).map (place n)) := by
  ext p
  simp only [rectangle, Finset.map_union, image_endsA, image_endsB, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union]
  tauto

theorem sizeW_of_corners {S : Finset (Site n)} (h : endsA n ∪ endsB n ⊆ S) :
    sizeW S = 1 + side n := by
  have hsub : rectangle 0 (side n) 0 1 ⊆ S.map (place n) := by
    rw [rectangle_eq_ends]
    exact Finset.map_subset_map.mpr h
  have hh : (↑(S.map (place n)) : Set Plane) ⊆
      convexHull ℝ (rectangle 0 (side n) 0 1 : Set Plane) := by
    intro p hp
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hp
    exact loc_in_rect s
  rw [sizeW_of_hull (rectangle_nonempty ..) hsub hh, meanWidth_rectangle]
  simp [abs_of_pos (by linarith [side_gt n] : 0 < side n), add_comm]

@[simp] theorem sizeW_univ (n : ℕ) : sizeW (Finset.univ : Finset (Site n)) = 1 + side n :=
  sizeW_of_corners (Finset.subset_univ _)


private theorem sizeW_fiber_of_anchor (u : Fin (n+2) → Site n) (x : ℝ)
    (hu : ∀ j, loc (u j) = xy x (height j)) :
    sizeW (Finset.univ.image u) = 1 := by
  have he (j : Fin (n+2)) : xy x (height j) ∈ (Finset.univ.image u).map (place n) :=
    Finset.mem_map.mpr ⟨u j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hu _⟩
  have hsub : {xy x 0,xy x 1} ⊆ (Finset.univ.image u).map (place n) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa only [height_zero] using he 0
    · obtain rfl := Finset.mem_singleton.mp hp
      simpa only [height_top] using he (Fin.last (n+1))
  have hh : (↑((Finset.univ.image u).map (place n)) : Set Plane) ⊆
      convexHull ℝ (↑({xy x 0,xy x 1} : Finset Plane) : Set Plane) := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
    change loc (u j) ∈ _
    rw [hu]
    exact xy_mem_hull_vpair x (height_nonneg _) (height_le_one _)
  rw [sizeW_of_hull (Finset.insert_nonempty _ _) hsub hh, meanWidth_pair]
  simp

@[simp] theorem sizeW_fiber_zero (n : ℕ) : sizeW (fiber (0 : Fin (n+2))) = 1 := by
  rw [fiber_zero]
  exact sizeW_fiber_of_anchor a 0 loc_a

@[simp] theorem sizeW_fiber_one (n : ℕ) : sizeW (fiber (1 : Fin (n+2))) = 1 := by
  rw [fiber_one]
  exact sizeW_fiber_of_anchor b (side n) loc_b

@[simp] theorem sizeW_singleton (s : Site n) : sizeW {s} = 0 := by
  rw [sizeW_eq _ (Finset.singleton_nonempty _)]
  simpa using meanWidth_pair (loc s) (loc s)

theorem sizeW_groups_sum (n : ℕ) : ∑ g : Fin (n+2), sizeW (fiber g) = 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  norm_num

theorem deficit_pos (n : ℕ) :
    0 < sizeW (Finset.univ : Finset (Site n)) - ∑ g : Fin (n+2), sizeW (fiber g) := by
  rw [sizeW_univ, sizeW_groups_sum]
  linarith [side_gt n]

def base (n : ℕ) : Finset (Site n) := {a 0,b 0}

theorem bracket_copy (i : Fin n) :
    sizeW (base n ∪ {z i}) = sizeW (base n) := by
  let V := (base n).map (place n)
  have hb : (base n).Nonempty := Finset.insert_nonempty _ _
  have hV : V.Nonempty := hb.map
  have hV' : V =
      {xy 0 0, xy (side n) 0} := by simp [V,base]
  have hh : (↑(({z i} : Finset _).map (place n)) : Set Plane) ⊆
      convexHull ℝ (V : Set Plane) := by
    intro p hp
    have hp' : p = loc (z i) := by simpa using hp
    rw [hp', loc_z, hV']
    exact xy_mem_hull_hpair _ (coord_pos i).le (before i).le
  have hh' := meanWidth_union_of_subset_convexHull hV hh
  rw [sizeW_eq _ (hb.mono Finset.subset_union_left), sizeW_eq _ hb]
  refine (meanWidth_congr ?_ _ _).trans hh'
  ext p
  simp [V]

private theorem triangle_bound (u : Fin (n+2) → Site n) (x : ℝ) (i : Fin n)
    (hu : ∀ j, loc (u j) = xy x (height j)) (hx : eps n ≤ |x-coord i|) :
    1 + (eps n)^2/4 ≤ sizeW {z i, u 0, u (Fin.last (n+1))} := by
  rw [sizeW_eq _ (Finset.insert_nonempty _ _)]
  have h := meanWidth_triangle_vertical_lower (a := x) (z := coord i)
    (show (0 : ℝ) ≤ 0 from le_rfl) zero_le_one
    (eps_pos n).le (by linarith [eps_le i, quarter i]) hx
  refine h.trans_eq (meanWidth_congr ?_ _ _)
  ext p
  simp only [Finset.map_insert,Finset.map_singleton,coe_place,hu,height_zero,height_top,
    loc_z,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem gap_left (i : Fin n) :
    0 < sizeW (triA i) + sizeW (endsB n) - sizeW (triA i ∪ endsB n) := by
  have hh : endsA n ∪ endsB n ⊆ triA i ∪ endsB n :=
    Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
  rw [sizeW_of_corners hh, sizeW_endsB]
  have h := triangle_bound a 0 i loc_a (by simpa [abs_of_pos (coord_pos i)] using eps_le i)
  change 1 + (eps n)^2/4 ≤ sizeW (triA i) at h
  unfold side
  nlinarith [sq_pos_of_pos (eps_pos n)]

theorem gap_right (i : Fin n) :
    0 < sizeW (triB i) + sizeW (endsA n) - sizeW (triB i ∪ endsA n) := by
  have hh : endsA n ∪ endsB n ⊆ triB i ∪ endsA n := by
    rw [Finset.union_comm]
    exact Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
  rw [sizeW_of_corners hh, sizeW_endsA]
  have hx : eps n ≤ |side n - coord i| := by
    rw [abs_of_pos (sub_pos.mpr (before i))]
    linarith [side_gt n, quarter i, eps_le i]
  have h := triangle_bound b (side n) i loc_b hx
  change 1 + (eps n)^2/4 ≤ sizeW (triB i) at h
  unfold side
  nlinarith [sq_pos_of_pos (eps_pos n)]


private theorem pair_triangle {i j : Fin n} (hij : i < j) :
    sizeW (satPair i j ∪ endsA n) =
      meanWidth {xy 0 0, xy 0 1, xy (coord j) 0} (Finset.insert_nonempty _ _) := by
  let V : Finset Plane := {xy 0 0, xy 0 1, xy (coord j) 0}
  have he : (satPair i j ∪ endsA n).map (place n) = insert (xy (coord i) 0) V := by
    ext p
    simp only [satPair,V,Finset.map_union,Finset.map_insert,Finset.map_singleton,
      coe_place,loc_z,image_endsA,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  apply sizeW_of_hull
  · rw [he]
    exact Finset.subset_insert _ _
  · rw [he]
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · have hs : (↑({xy 0 0, xy (coord j) 0} : Finset Plane) : Set Plane) ⊆
          (V : Set Plane) := by
        intro y hy
        simp [V] at hy ⊢
        tauto
      exact convexHull_mono hs (xy_mem_hull_hpair 0 (coord_pos i).le (increasing hij).le)
    · exact subset_convexHull ℝ _ hp

theorem gap_pair {i j : Fin n} (hij : i < j) :
    0 < sizeW (satPair i j) + sizeW (endsA n) - sizeW (satPair i j ∪ endsA n) := by
  have hs : sizeW (satPair i j) = coord j - coord i := by
    unfold satPair
    rw [sizeW_eq _ (Finset.insert_nonempty _ _)]
    simp [ meanWidth_pair, abs_of_neg (sub_neg.mpr (increasing hij)), neg_sub]
  have hr : Real.sqrt ((0 - coord j)^2 + ((1:ℝ) - 0)^2) ≤ 1 + coord j / 4 := by
    apply Real.sqrt_le_iff.mpr
    have hp := coord_pos j
    exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left (quarter j) hp.le]⟩
  rw [hs,sizeW_endsA,pair_triangle hij,meanWidth_triangle,dist_xy_vert,dist_xy,dist_xy_horiz]
  simp only [zero_sub, abs_neg, abs_one, sub_zero, abs_of_pos (coord_pos j)] at hr ⊢
  linarith [spacing hij,coord_pos j]

private theorem endsA_subset_fiber (n : ℕ) : endsA n ⊆ fiber 0 := by
  simp [endsA, Finset.insert_subset_iff]

private theorem endsB_subset_fiber (n : ℕ) : endsB n ⊆ fiber 1 := by
  simp [endsB, Finset.insert_subset_iff]

theorem rule_sites (q : Rule (Fin (n + 2))) (hq : q ∈ anchorRules 0 1) :
    ∃ d : RuleSites q, d.Works sizeW := by
  apply anchorRules_fin_cases (P := fun q => ∃ d : RuleSites q, d.Works sizeW) _ _ _ _ hq
  · intro i
    refine ⟨⟨{a 0}, {b 0}, {z i}, by simp, by simp, by simp,
        by simp, by simp, by simp⟩, Or.inr ⟨z i, rfl, ?_⟩⟩
    change sizeW (insert (z i) ({a 0} ∪ {b 0})) =
      sizeW ({a 0} ∪ {b 0})
    rw [Finset.singleton_union]
    simpa only [base, Finset.union_singleton] using bracket_copy i
  · intro i
    refine ⟨⟨endsA n, {z i}, endsB n, by simp [endsA], by simp, by simp [endsB],
        endsA_subset_fiber n, by simp, endsB_subset_fiber n⟩, Or.inl ?_⟩
    simpa [triA, Finset.union_singleton] using gap_left i
  · intro i
    refine ⟨⟨endsB n, {z i}, endsA n, by simp [endsB], by simp, by simp [endsA],
        endsB_subset_fiber n, by simp, endsA_subset_fiber n⟩, Or.inl ?_⟩
    simpa [triB, Finset.union_singleton] using gap_right i
  · intro i j hij
    refine ⟨⟨{z i}, {z j}, endsA n, by simp, by simp, by simp [endsA],
        by simp, by simp, by simp [endsA, Finset.insert_subset_iff]⟩, Or.inl ?_⟩
    simpa [satPair] using gap_pair hij


end Rainbow.Geo
