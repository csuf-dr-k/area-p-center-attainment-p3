import Mathlib

namespace P3Attainment

abbrev Point := ℝ × ℝ

def sqDist (a b : Point) : ℝ :=
  (a.1 - b.1)^2 + (a.2 - b.2)^2

def InSquare (a : Point) : Prop :=
  0 ≤ a.1 ∧ a.1 ≤ 1 ∧ 0 ≤ a.2 ∧ a.2 ≤ 1

noncomputable def R2 : ℝ := (65 : ℝ) / 256

noncomputable def R : ℝ := Real.sqrt 65 / 16

private theorem R_nonneg : 0 ≤ R := by
  unfold R
  positivity

private theorem R_sq : R^2 = R2 := by
  unfold R R2
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 65)]
  norm_num

/-- Centers of the three circumcircles of a partition into rectangles. -/
noncomputable def optimal (k : Fin 3) : Point :=
  if k = 0 then ((1 : ℝ) / 2, (1 : ℝ) / 16)
  else if k = 1 then ((1 : ℝ) / 4, (9 : ℝ) / 16)
  else ((3 : ℝ) / 4, (9 : ℝ) / 16)

/-- The displayed three disks cover every point of the unit square. -/
theorem square_cover (p : Point) (hp : InSquare p) :
    ∃ k : Fin 3, sqDist p (optimal k) ≤ R2 := by
  rcases hp with ⟨hx0, hx1, hy0, hy1⟩
  by_cases hbottom : p.2 ≤ (1 : ℝ) / 8
  · refine ⟨0, ?_⟩
    have hxm : 0 ≤ p.1 * (1 - p.1) :=
      mul_nonneg hx0 (sub_nonneg.mpr hx1)
    have hym : 0 ≤ p.2 * ((1 : ℝ) / 8 - p.2) :=
      mul_nonneg hy0 (sub_nonneg.mpr hbottom)
    change (p.1 - (1 : ℝ) / 2)^2 +
      (p.2 - (1 : ℝ) / 16)^2 ≤ (65 : ℝ) / 256
    nlinarith [hxm, hym]
  · have htop : (1 : ℝ) / 8 ≤ p.2 := by
      push Not at hbottom
      linarith
    have hym : 0 ≤ (p.2 - (1 : ℝ) / 8) * (1 - p.2) :=
      mul_nonneg (sub_nonneg.mpr htop) (sub_nonneg.mpr hy1)
    by_cases hleft : p.1 ≤ (1 : ℝ) / 2
    · refine ⟨1, ?_⟩
      have hxm : 0 ≤ p.1 * ((1 : ℝ) / 2 - p.1) :=
        mul_nonneg hx0 (sub_nonneg.mpr hleft)
      change (p.1 - (1 : ℝ) / 4)^2 +
        (p.2 - (9 : ℝ) / 16)^2 ≤ (65 : ℝ) / 256
      nlinarith [hxm, hym]
    · refine ⟨2, ?_⟩
      have hright : (1 : ℝ) / 2 ≤ p.1 := by
        push Not at hleft
        linarith
      have hxm : 0 ≤ (p.1 - (1 : ℝ) / 2) * (1 - p.1) :=
        mul_nonneg (sub_nonneg.mpr hright) (sub_nonneg.mpr hx1)
      change (p.1 - (3 : ℝ) / 4)^2 +
        (p.2 - (9 : ℝ) / 16)^2 ≤ (65 : ℝ) / 256
      nlinarith [hxm, hym]

/-- The three explicit centers lie in the unit square. -/
theorem optimal_in_square (k : Fin 3) : InSquare (optimal k) := by
  fin_cases k <;> norm_num [InSquare, optimal]

/-! ## The 16 demand points, represented in integer coordinates / 8. -/

def scaled (i : Fin 16) : ℤ × ℤ :=
  match i.val with
  | 0  => (0, 0)
  | 1  => (0, 1)
  | 2  => (0, 4)
  | 3  => (0, 7)
  | 4  => (0, 8)
  | 5  => (1, 0)
  | 6  => (1, 8)
  | 7  => (4, 0)
  | 8  => (4, 8)
  | 9  => (7, 0)
  | 10 => (7, 8)
  | 11 => (8, 0)
  | 12 => (8, 1)
  | 13 => (8, 4)
  | 14 => (8, 7)
  | _  => (8, 8)

/-- The integer coordinate table has sixteen distinct entries. -/
theorem scaled_injective : Function.Injective scaled := by
  decide +kernel

noncomputable def witness (i : Fin 16) : Point :=
  (((scaled i).1 : ℝ) / 8, ((scaled i).2 : ℝ) / 8)

/-- An edge connects any two points whose distance is >= 2R.
    The predicate uses exact integer arithmetic: (2R)^2 * 64 = 65. -/
def far (i j : Fin 16) : Prop :=
  (65 : ℤ) ≤ ((scaled i).1 - (scaled j).1)^2 +
                 ((scaled i).2 - (scaled j).2)^2

private theorem witness_in_square (i : Fin 16) :
    InSquare (witness i) := by
  fin_cases i <;> norm_num [InSquare, witness, scaled]

-- Build the innermost decision procedure explicitly, rather than asking
-- typeclass search to unfold the user-defined proposition `far`.
-- Integer order and arithmetic are decidable constructively.
private def farDecider (i j : Fin 16) : Decidable (far i j) := by
  unfold far
  infer_instance

-- Construct the two bounded-existential deciders and the bounded-universal
-- decider from the explicitly decidable atomic predicate.
private def partnerDecider (S : Finset (Fin 16)) (i : Fin 16) :
    Decidable (∃ j ∈ S, far i j) :=
  @Finset.decidableExistsAndFinset
    (Fin 16) S (fun j => far i j)
    (fun j => farDecider i j)

private def farPairDecider (S : Finset (Fin 16)) :
    Decidable (∃ i ∈ S, ∃ j ∈ S, far i j) :=
  @Finset.decidableExistsAndFinset
    (Fin 16) S (fun i => ∃ j ∈ S, far i j)
    (fun i => partnerDecider S i)

private def sixPointsDecider :
    Decidable
      (∀ S ∈ Finset.powersetCard 6 (Finset.univ : Finset (Fin 16)),
        ∃ i ∈ S, ∃ j ∈ S, far i j) :=
  @Finset.decidableDforallFinset
    (Finset (Fin 16))
    (Finset.powersetCard 6 (Finset.univ : Finset (Fin 16)))
    (fun S _ => ∃ i ∈ S, ∃ j ∈ S, far i j)
    (fun S _ => farPairDecider S)

-- The finite certificate checks C(16,6) = 8008 six-element subsets.
-- Only this declaration has increased resource limits.
set_option maxHeartbeats 0 in
-- Kernel reduction checks all 8008 six-point subsets with exact integers;
-- the default heartbeat budget can interrupt this exhaustive certificate.
set_option maxRecDepth 32768 in
theorem six_points_contain_far_pair :
    ∀ S ∈ Finset.powersetCard 6 (Finset.univ : Finset (Fin 16)),
      ∃ i ∈ S, ∃ j ∈ S, far i j := by
  -- Pass the explicitly constructed decider to the reflection theorem;
  -- typeclass search never has to discover the nested deciders here.
  exact @of_decide_eq_true _ sixPointsDecider (by decide +kernel)

/-- Consequently every subset without a far pair contains at most five
    vertices.  This step is ordinary mathematical reasoning, not enumeration. -/
private theorem independent_set_bound (S : Finset (Fin 16))
    (hS : ∀ i ∈ S, ∀ j ∈ S, ¬ far i j) : S.card ≤ 5 := by
  by_contra hcard
  have h6 : 6 ≤ S.card := by omega
  obtain ⟨T, hTS, hT6⟩ := Finset.exists_subset_card_eq h6
  have hT : T ∈ Finset.powersetCard 6
      (Finset.univ : Finset (Fin 16)) := by
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT6⟩
  obtain ⟨i, hi, j, hj, hij⟩ := six_points_contain_far_pair T hT
  exact hS i (hTS hi) j (hTS hj) hij

/-- Squared Euclidean distance in the 1/8 grid, scaled by 64. -/
private theorem scaled_identity (i j : Fin 16) :
    64 * sqDist (witness i) (witness j) =
      (((scaled i).1 - (scaled j).1)^2 +
        ((scaled i).2 - (scaled j).2)^2 : ℤ) := by
  dsimp [sqDist, witness]
  push_cast
  ring

private theorem far_sqDist (i j : Fin 16) (h : far i j) :
    (65 : ℝ) / 64 ≤ sqDist (witness i) (witness j) := by
  change (65 : ℤ) ≤ ((scaled i).1 - (scaled j).1)^2 +
    ((scaled i).2 - (scaled j).2)^2 at h
  have hreal : (65 : ℝ) ≤
      (((scaled i).1 - (scaled j).1)^2 +
        ((scaled i).2 - (scaled j).2)^2 : ℤ) := by
    exact_mod_cast h
  have hscaled := scaled_identity i j
  nlinarith

/-- A useful consequence of the parallelogram identity. -/
private theorem sqDist_triangle_bound (a b c : Point) :
    sqDist a b ≤ 2 * sqDist a c + 2 * sqDist b c := by
  dsimp [sqDist]
  nlinarith [
    sq_nonneg ((a.1 - c.1) + (b.1 - c.1)),
    sq_nonneg ((a.2 - c.2) + (b.2 - c.2))]

/-- Any cover of the 16 witnesses by three disks must have r^2 >= 65/256. -/
theorem witness_lower_bound (C : Fin 3 → Point) (rSq : ℝ)
    (hc : ∀ i : Fin 16, ∃ k : Fin 3,
      sqDist (witness i) (C k) ≤ rSq) : R2 ≤ rSq := by
  by_contra! hr
  change rSq < (65 : ℝ) / 256 at hr
  classical
  choose f hf using hc
  let fiber (k : Fin 3) : Finset (Fin 16) :=
    Finset.univ.filter (fun i => f i = k)
  have small (k : Fin 3) : (fiber k).card ≤ 5 := by
    apply independent_set_bound (fiber k)
    intro i hi j hj hij
    have hfi : f i = k := by simpa [fiber] using hi
    have hfj : f j = k := by simpa [fiber] using hj
    have hci : sqDist (witness i) (C k) ≤ rSq := by
      simpa only [hfi] using hf i
    have hcj : sqDist (witness j) (C k) ≤ rSq := by
      simpa only [hfj] using hf j
    have hd := sqDist_triangle_bound (witness i) (witness j) (C k)
    have hfar := far_sqDist i j hij
    nlinarith
  let s0 := fiber 0
  let s1 := fiber 1
  let s2 := fiber 2
  have h0 : s0.card ≤ 5 := small 0
  have h1 : s1.card ≤ 5 := small 1
  have h2 : s2.card ≤ 5 := small 2
  have hpartition : (Finset.univ : Finset (Fin 16)) =
      (s0 ∪ s1) ∪ s2 := by
    ext i
    simp only [s0, s1, s2, fiber, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    have hv : (f i).val < 3 := (f i).isLt
    omega
  have h01 := Finset.card_union_le s0 s1
  have h012 := Finset.card_union_le (s0 ∪ s1) s2
  have hcard : ((s0 ∪ s1) ∪ s2).card = 16 := by
    rw [← hpartition]
    simp
  omega

/-- The full-square covering at the exact radius R = sqrt(65)/16. -/
theorem exact_square_cover :
    ∀ p : Point, InSquare p →
      ∃ k : Fin 3, sqDist p (optimal k) ≤ R^2 := by
  intro p hp
  rw [R_sq]
  exact square_cover p hp

/-- No smaller nonnegative radius can cover the finite witness. -/
theorem exact_witness_lower_bound (C : Fin 3 → Point) (r : ℝ)
    (hr : 0 ≤ r)
    (hc : ∀ i : Fin 16, ∃ k : Fin 3,
      sqDist (witness i) (C k) ≤ r^2) : R ≤ r := by
  have hbound : R2 ≤ r^2 := witness_lower_bound C (r^2) hc
  have hsq := R_sq
  have hR := R_nonneg
  nlinarith

/-- Exact attainment for p=3, formalized without invoking an abstract infimum.
    The integer-coordinate points are distinct and all lie in the square;
    the displayed centers give a full-square covering at R; and any
    covering of the sixteen witnesses forces radius at least R. -/
theorem exact_p3_attainment :
    Function.Injective scaled ∧
    (∀ i : Fin 16, InSquare (witness i)) ∧
    (∀ k : Fin 3, InSquare (optimal k)) ∧
    (∀ p : Point, InSquare p →
      ∃ k : Fin 3, sqDist p (optimal k) ≤ R^2) ∧
    (∀ C : Fin 3 → Point, ∀ r : ℝ, 0 ≤ r →
      (∀ i : Fin 16, ∃ k : Fin 3,
        sqDist (witness i) (C k) ≤ r^2) → R ≤ r) := by
  exact ⟨scaled_injective, witness_in_square, optimal_in_square,
    exact_square_cover, exact_witness_lower_bound⟩


/-! ## Global minimum-cardinality finite demand certificate

  The preceding declarations and proof terms are the already locally checked
  exact-attainment proof.  Below, the new argument formalizes the seven
  contacts, three representative perturbations, the finite-set uniformity
  lemma, and transport by the eight symmetries of the square.

  No new axiom and no sorry/admit/native_decide are intended.
  This extension must be checked in the user's Lean/Mathlib environment.
-/

/-! ### Seven exact contacts -/

noncomputable def active (j : Fin 7) : Point :=
  match j.val with
  | 0 => (0, 0)             -- a
  | 1 => (0, (1 : ℝ) / 8)  -- b
  | 2 => (0, 1)             -- c
  | 3 => ((1 : ℝ) / 2, 1)  -- d
  | 4 => (1, 0)             -- e
  | 5 => (1, (1 : ℝ) / 8)  -- f
  | _ => (1, 1)             -- g

/-- If a point reaches a rectangle's circumradius, it is a corner. -/
private theorem rectangle_corner (x y xl xu yl yu : ℝ)
    (hxl : xl ≤ x) (hxu : x ≤ xu)
    (hyl : yl ≤ y) (hyu : y ≤ yu)
    (hd : (xu - xl)^2 / 4 + (yu - yl)^2 / 4 ≤
      (x - (xl + xu)/2)^2 + (y - (yl + yu)/2)^2) :
    (x = xl ∨ x = xu) ∧ (y = yl ∨ y = yu) := by
  have hx : 0 ≤ (x - xl) * (xu - x) :=
    mul_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr hxu)
  have hy : 0 ≤ (y - yl) * (yu - y) :=
    mul_nonneg (sub_nonneg.mpr hyl) (sub_nonneg.mpr hyu)
  have hx0 : (x - xl) * (xu - x) = 0 := by nlinarith
  have hy0 : (y - yl) * (yu - y) = 0 := by nlinarith
  constructor
  · rcases mul_eq_zero.mp hx0 with h | h
    · left; linarith
    · right; linarith
  · rcases mul_eq_zero.mp hy0 with h | h
    · left; linarith
    · right; linarith

/-- A point of Q not strictly covered by any of the three displayed disks
    must be one of the seven exact contacts. -/
private theorem contact_classification (p : Point) (hp : InSquare p)
    (h : ∀ k : Fin 3, R2 ≤ sqDist p (optimal k)) :
    ∃ j : Fin 7, p = active j := by
  rcases p with ⟨x,y⟩
  rcases hp with ⟨hx0,hx1,hy0,hy1⟩
  by_cases hbottom : y ≤ (1 : ℝ)/8
  · have hh : ((1 : ℝ)-0)^2 / 4 + ((1 : ℝ)/8-0)^2 / 4 ≤
        (x-(0+(1 : ℝ))/2)^2 + (y-(0+(1 : ℝ)/8)/2)^2 := by
      have hb := h (0 : Fin 3)
      norm_num [sqDist, optimal, R2] at hb ⊢
      nlinarith
    obtain ⟨hx,hy⟩ := rectangle_corner x y 0 1 0 (1/8)
      hx0 hx1 hy0 hbottom hh
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · refine ⟨0, ?_⟩; apply Prod.ext <;> simp [active] <;> linarith
      · refine ⟨1, ?_⟩; apply Prod.ext <;> simp [active] <;> linarith
    · rcases hy with hy | hy
      · refine ⟨4, ?_⟩; apply Prod.ext <;> simp [active] <;> linarith
      · refine ⟨5, ?_⟩; apply Prod.ext <;> simp [active] <;> linarith
  · have htop : (1 : ℝ)/8 ≤ y := by
      push Not at hbottom
      linarith
    by_cases hleft : x ≤ (1 : ℝ)/2
    · have hh : (((1 : ℝ)/2)-0)^2 / 4 + (1-(1 : ℝ)/8)^2 / 4 ≤
          (x-(0+(1 : ℝ)/2)/2)^2 + (y-((1 : ℝ)/8+1)/2)^2 := by
        have hl := h (1 : Fin 3)
        norm_num [sqDist, optimal, R2] at hl ⊢
        nlinarith
      obtain ⟨hx,hy⟩ := rectangle_corner x y 0 (1/2) (1/8) 1
        hx0 hleft htop hy1 hh
      rcases hx with hx | hx
      · rcases hy with hy | hy
        · refine ⟨1, ?_⟩; apply Prod.ext <;> simp [active] <;> linarith
        · refine ⟨2, ?_⟩; apply Prod.ext <;> simp [active] <;> linarith
      · rcases hy with hy | hy
        · have hb := h (0 : Fin 3)
          have hx' : x = (1 : ℝ)/2 := hx
          have hy' : y = (1 : ℝ)/8 := hy
          rw [hx',hy'] at hb
          norm_num [sqDist, optimal, R2] at hb
        · refine ⟨3, ?_⟩; apply Prod.ext <;> simp [active] <;> linarith
    · have hright : (1 : ℝ)/2 ≤ x := by
        push Not at hleft
        linarith
      have hh : (1-(1 : ℝ)/2)^2 / 4 + (1-(1 : ℝ)/8)^2 / 4 ≤
          (x-((1 : ℝ)/2+1)/2)^2 + (y-((1 : ℝ)/8+1)/2)^2 := by
        have hu := h (2 : Fin 3)
        norm_num [sqDist, optimal, R2] at hu ⊢
        nlinarith
      obtain ⟨hx,hy⟩ := rectangle_corner x y (1/2) 1 (1/8) 1
        hright hx1 htop hy1 hh
      rcases hx with hx | hx
      · rcases hy with hy | hy
        · have hb := h (0 : Fin 3)
          rw [hx,hy] at hb
          norm_num [sqDist, optimal, R2] at hb
        · refine ⟨3, ?_⟩; apply Prod.ext <;> simp [active] <;> linarith
      · rcases hy with hy | hy
        · refine ⟨5, ?_⟩; apply Prod.ext <;> simp [active] <;> linarith
        · refine ⟨6, ?_⟩; apply Prod.ext <;> simp [active] <;> linarith

private theorem strict_or_contact (p : Point) (hp : InSquare p) :
    (∃ k : Fin 3, sqDist p (optimal k) < R2) ∨
      (∃ j : Fin 7, p = active j) := by
  classical
  by_cases hstrict : ∃ k : Fin 3, sqDist p (optimal k) < R2
  · exact Or.inl hstrict
  · right
    apply contact_classification p hp
    intro k
    by_contra hn
    exact hstrict ⟨k, lt_of_not_ge hn⟩

/-! ### The three exact perturbation certificates -/

noncomputable def missing (m : Fin 3) : Point :=
  if m = 0 then active 0 else if m = 1 then active 1 else active 3

/-- Integer axial direction for each of the three centers. -/
noncomputable def displacement (m k : Fin 3) : Point :=
  if m = 0 then
    if k = 0 then (1, 0) else if k = 1 then (-1, 0) else (0, 1)
  else if m = 1 then
    if k = 0 then (0, -1) else if k = 1 then (0, 1) else (1, 0)
  else
    if k = 0 then (0, -1) else if k = 1 then (-1, 0) else (1, 0)

/-- Contact-to-center assignments from the mathematical descent table. -/
def assigned (m : Fin 3) (j : Fin 7) : Fin 3 :=
  if m = 0 then
    if j = 1 ∨ j = 2 then 1
    else if j = 3 ∨ j = 6 then 2 else 0
  else if m = 1 then
    if j = 2 ∨ j = 3 then 1
    else if j = 5 ∨ j = 6 then 2 else 0
  else
    if j = 1 ∨ j = 2 then 1
    else if j = 5 ∨ j = 6 then 2 else 0

noncomputable def moved (m : Fin 3) (t : ℝ) (k : Fin 3) : Point :=
  ((optimal k).1 + t * (displacement m k).1,
   (optimal k).2 + t * (displacement m k).2)

private theorem move_zero (m k : Fin 3) : moved m 0 k = optimal k := by
  simp [moved]

private theorem displacement_axis (m k : Fin 3) :
    displacement m k = ((1 : ℝ),0) ∨
    displacement m k = (-1, 0) ∨
    displacement m k = (0, 1) ∨
    displacement m k = (0, -1) := by
  fin_cases m <;> fin_cases k <;> norm_num [displacement]

private theorem moved_in_square (m k : Fin 3) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ (1 : ℝ)/16) : InSquare (moved m t k) := by
  unfold InSquare
  fin_cases m <;> fin_cases k <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [moved, optimal, displacement] <;> linarith

/- The following finite certificate separates the rational arithmetic
   from the analytic perturbation step.  There are 3*7=21 cases.  For each
   omitted contact the first alternative is true; at each retained contact
   the assigned center is at squared distance R2, and the directional
   derivative coefficient is at most -1/16. -/
private theorem contact_descent_data (m : Fin 3) (j : Fin 7) :
    active j = missing m ∨
      (sqDist (active j) (optimal (assigned m j)) = R2 ∧
       ((optimal (assigned m j)).1 - (active j).1) *
         (displacement m (assigned m j)).1 +
       ((optimal (assigned m j)).2 - (active j).2) *
         (displacement m (assigned m j)).2 ≤ - (1 : ℝ) / 16) := by
  fin_cases m <;> fin_cases j <;>
    norm_num [active, missing, assigned, optimal, displacement, sqDist, R2]

/- Each displacement is a coordinate unit vector. -/
private theorem displacement_unit (m k : Fin 3) :
    (displacement m k).1 ^ 2 + (displacement m k).2 ^ 2 = (1 : ℝ) := by
  fin_cases m <;> fin_cases k <;> norm_num [displacement]

/- Exact quadratic expansion.  This lemma handles the real algebra once,
   rather than running a fragile polynomial tactic in each of 21 cases. -/
private theorem shift_sqDist (p c u : Point) (t : ℝ)
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    sqDist p (c.1 + t * u.1, c.2 + t * u.2) =
      sqDist p c +
        2 * t * ((c.1 - p.1) * u.1 + (c.2 - p.2) * u.2) + t ^ 2 := by
  calc
    sqDist p (c.1 + t * u.1, c.2 + t * u.2) =
        sqDist p c +
          2 * t * ((c.1 - p.1) * u.1 + (c.2 - p.2) * u.2) +
          t ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by
            unfold sqDist
            ring
    _ = sqDist p c +
        2 * t * ((c.1 - p.1) * u.1 + (c.2 - p.2) * u.2) + t ^ 2 := by
          rw [hu]
          ring

/- The strict improvement follows from the rational directional bound
   and 0 < t < 1/16; there is no goal-sensitive `at hj ⊢` tactic. -/
private theorem strict_contact_descent (m : Fin 3) (j : Fin 7)
    (hj : active j ≠ missing m) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t < (1 : ℝ) / 16) :
    sqDist (active j) (moved m t (assigned m j)) < R2 := by
  have hquad : t ^ 2 < t / 16 := by
    nlinarith [mul_pos ht0 (sub_pos.mpr ht1)]
  rcases contact_descent_data m j with heq | ⟨hbase, hdot⟩
  · exact (hj heq).elim
  · let k : Fin 3 := assigned m j
    let c : Point := optimal k
    let u : Point := displacement m k
    let d : ℝ := (c.1 - (active j).1) * u.1 +
      (c.2 - (active j).2) * u.2
    have hbase' : sqDist (active j) c = R2 := hbase
    have hdot' : d ≤ - (1 : ℝ) / 16 := hdot
    have hnonpos : d + (1 : ℝ) / 16 ≤ 0 := by linarith
    have hp : t * (d + (1 : ℝ) / 16) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht0) hnonpos
    have hmul : t * d ≤ - t / 16 := by
      nlinarith only [hp]
    have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := displacement_unit m k
    change sqDist (active j) (c.1 + t * u.1, c.2 + t * u.2) < R2
    rw [shift_sqDist (active j) c u t hu, hbase']
    nlinarith only [hmul, hquad, ht0]

/-! ### Pointwise stability of a slack covering -/

private theorem axial_lipschitz (p c u : Point)
    (hp : InSquare p) (hc : InSquare c)
    (hu : u = ((1 : ℝ),0) ∨ u = (-1, 0) ∨
          u = (0, 1) ∨ u = (0, -1))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sqDist p (c.1 + t*u.1, c.2 + t*u.2) ≤ sqDist p c + 3*t := by
  rcases hp with ⟨hpx0,hpx1,hpy0,hpy1⟩
  rcases hc with ⟨hcx0,hcx1,hcy0,hcy1⟩
  have hquad : t^2 ≤ t := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hxPlus : 0 ≤ t * (1 + (p.1 - c.1)) :=
    mul_nonneg ht0 (by linarith)
  have hxMinus : 0 ≤ t * (1 - (p.1 - c.1)) :=
    mul_nonneg ht0 (by linarith)
  have hyPlus : 0 ≤ t * (1 + (p.2 - c.2)) :=
    mul_nonneg ht0 (by linarith)
  have hyMinus : 0 ≤ t * (1 - (p.2 - c.2)) :=
    mul_nonneg ht0 (by linarith)
  rcases hu with hu | hu | hu | hu
  · rw [hu]; dsimp [sqDist]; nlinarith [hxPlus,hquad]
  · rw [hu]; dsimp [sqDist]; nlinarith [hxMinus,hquad]
  · rw [hu]; dsimp [sqDist]; nlinarith [hyPlus,hquad]
  · rw [hu]; dsimp [sqDist]; nlinarith [hyMinus,hquad]

private theorem moved_lipschitz (p : Point) (hp : InSquare p)
    (m k : Fin 3) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sqDist p (moved m t k) ≤ sqDist p (optimal k) + 3*t := by
  simpa only [moved] using
    axial_lipschitz p (optimal k) (displacement m k)
      hp (optimal_in_square k) (displacement_axis m k) t ht0 ht1

private theorem slack_point_survives (m k : Fin 3) (p : Point)
    (hp : InSquare p) (hslack : sqDist p (optimal k) < R2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
      0 < t → t < δ → t < (1 : ℝ)/16 →
      sqDist p (moved m t k) < R2 := by
  refine ⟨(R2 - sqDist p (optimal k)) / 4, by linarith, ?_⟩
  intro t ht0 htd ht16
  have hb := moved_lipschitz p hp m k t (le_of_lt ht0) (by linarith)
  linarith

private theorem pointwise_improvement (m : Fin 3) (p : Point)
    (hp : InSquare p) (hmissing : p ≠ missing m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
      0 < t → t < δ → t < (1 : ℝ)/16 →
      ∃ k : Fin 3, sqDist p (moved m t k) < R2 := by
  rcases strict_or_contact p hp with ⟨k,hk⟩ | ⟨j,hj⟩
  · obtain ⟨δ,hδ,hstable⟩ := slack_point_survives m k p hp hk
    refine ⟨δ,hδ,?_⟩
    intro t ht0 htd ht16
    exact ⟨k,hstable t ht0 htd ht16⟩
  · subst p
    refine ⟨(1 : ℝ)/16, by norm_num, ?_⟩
    intro t ht0 htd ht16
    exact ⟨assigned m j, strict_contact_descent m j hmissing t ht0 ht16⟩

/-! ### One small perturbation works for any finite set -/

private theorem finite_common_delta {α : Type*} (s : Finset α)
    (P : α → ℝ → Prop) :
    (∀ a ∈ s, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → P a t) →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ a ∈ s, P a t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1, by norm_num, ?_⟩
    intro t ht0 htd a ha
    simp at ha
  | @insert a s has ih =>
    intro hall
    obtain ⟨da,hda,hpa⟩ := hall a (Finset.mem_insert_self a s)
    have hs : ∀ x ∈ s, ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ → P x t := by
      intro x hx
      exact hall x (Finset.mem_insert_of_mem hx)
    obtain ⟨ds,hds,hps⟩ := ih hs
    refine ⟨min da ds, lt_min hda hds, ?_⟩
    intro t ht0 htd x hx
    rcases Finset.mem_insert.mp hx with heq | hx
    · subst x
      exact hpa t ht0 (lt_of_lt_of_le htd (min_le_left _ _))
    · exact hps t ht0 (lt_of_lt_of_le htd (min_le_right _ _)) x hx

/-- A finite square demand set missing one representative contact admits
    a three-center covering strictly better than R2. -/
theorem representative_strict_cover (m : Fin 3) (S : Finset Point)
    (hQ : ∀ p ∈ S, InSquare p) (hmiss : missing m ∉ S) :
    ∃ C : Fin 3 → Point,
      (∀ k : Fin 3, InSquare (C k)) ∧
      (∀ p ∈ S, ∃ k : Fin 3, sqDist p (C k) < R2) := by
  have hdelta : ∀ p ∈ S, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
      ∃ k : Fin 3, sqDist p (moved m t k) < R2 := by
    intro p hp
    obtain ⟨δ,hδ,hh⟩ := pointwise_improvement m p (hQ p hp) (by
      intro heq
      exact hmiss (heq ▸ hp))
    refine ⟨min δ ((1 : ℝ)/16), lt_min hδ (by norm_num), ?_⟩
    intro t ht0 htd
    exact hh t ht0 (lt_of_lt_of_le htd (min_le_left _ _))
      (lt_of_lt_of_le htd (min_le_right _ _))
  obtain ⟨δ,hδ,hcommon⟩ := finite_common_delta S
    (fun p t => ∃ k : Fin 3, sqDist p (moved m t k) < R2) hdelta
  let t : ℝ := min (δ/2) (1/32)
  have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
  have htδ : t < δ := by
    dsimp [t]
    have hl : min (δ/2) (1/32) ≤ δ/2 := min_le_left _ _
    linarith
  have ht16 : t < (1 : ℝ)/16 := by
    dsimp [t]
    have hr : min (δ/2) (1/32) ≤ (1 : ℝ)/32 := min_le_right _ _
    linarith
  refine ⟨moved m t, ?_, ?_⟩
  · intro k
    exact moved_in_square m k t (le_of_lt ht0) (le_of_lt ht16)
  · intro p hp
    exact hcommon t ht0 htδ p hp

/-! ### Transport by the eight square symmetries -/

noncomputable def symmetry (fx fy tr : Bool) (p : Point) : Point :=
  let q : Point := if tr then (p.2,p.1) else p
  ((if fx then 1-q.1 else q.1), (if fy then 1-q.2 else q.2))

noncomputable def inverseSymmetry (fx fy tr : Bool) (p : Point) : Point :=
  if tr then symmetry fy fx true p else symmetry fx fy false p

private theorem symmetry_sqDist (fx fy tr : Bool) (p q : Point) :
    sqDist (symmetry fx fy tr p) (symmetry fx fy tr q) = sqDist p q := by
  cases fx <;> cases fy <;> cases tr <;>
    simp [symmetry, sqDist] <;> ring

private theorem symmetry_in_square (fx fy tr : Bool) (p : Point)
    (hp : InSquare p) : InSquare (symmetry fx fy tr p) := by
  rcases hp with ⟨hx0,hx1,hy0,hy1⟩
  unfold InSquare
  cases fx <;> cases fy <;> cases tr <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [symmetry] <;> linarith

private theorem symmetry_inverse (fx fy tr : Bool) (p : Point) :
    symmetry fx fy tr (inverseSymmetry fx fy tr p) = p := by
  cases fx <;> cases fy <;> cases tr <;>
    apply Prod.ext <;> simp [inverseSymmetry, symmetry]

private theorem inverse_in_square (fx fy tr : Bool) (p : Point)
    (hp : InSquare p) : InSquare (inverseSymmetry fx fy tr p) := by
  cases tr
  · simpa [inverseSymmetry] using symmetry_in_square fx fy false p hp
  · simpa [inverseSymmetry] using symmetry_in_square fy fx true p hp

/-! Every witness point belongs to one of three symmetry orbits.  The
    constructors are listed explicitly to make the finite argument easy
    to inspect, without relying on classical choice or numerical search. -/
private theorem witness_orbit (i : Fin 16) :
    ∃ (m : Fin 3) (fx fy tr : Bool),
      symmetry fx fy tr (missing m) = witness i := by
  fin_cases i
  · exact ⟨0,false,false,false, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨1,false,false,false, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨2,true,false,true, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨1,false,true,false, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨0,false,true,false, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨1,false,false,true, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨1,false,true,true, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨2,false,true,false, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨2,false,false,false, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨1,true,false,true, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨1,true,true,true, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨0,true,false,false, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨1,true,false,false, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨2,false,false,true, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨1,true,true,false, by norm_num [symmetry,missing,active,witness,scaled]⟩
  · exact ⟨0,true,true,false, by norm_num [symmetry,missing,active,witness,scaled]⟩

/-- Global essentiality of every one of the sixteen demand points.  No
    arbitrary replacement set of square points can dispense with one. -/
theorem omitted_witness_strict_cover (S : Finset Point)
    (hQ : ∀ p ∈ S, InSquare p) (i : Fin 16)
    (homit : witness i ∉ S) :
    ∃ C : Fin 3 → Point,
      (∀ k : Fin 3, InSquare (C k)) ∧
      (∀ p ∈ S, ∃ k : Fin 3, sqDist p (C k) < R2) := by
  classical
  obtain ⟨m,fx,fy,tr,horbit⟩ := witness_orbit i
  let T : Finset Point := S.image (inverseSymmetry fx fy tr)
  have hTQ : ∀ p ∈ T, InSquare p := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact inverse_in_square fx fy tr x (hQ x hx)
  have hTmiss : missing m ∉ T := by
    intro hm
    obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp hm
    have hxw : x = witness i := by
      calc
        x = symmetry fx fy tr (inverseSymmetry fx fy tr x) :=
          (symmetry_inverse fx fy tr x).symm
        _ = symmetry fx fy tr (missing m) := congrArg _ heq
        _ = witness i := horbit
    exact homit (hxw ▸ hx)
  obtain ⟨C,hCQ,hcover⟩ := representative_strict_cover m T hTQ hTmiss
  refine ⟨fun k => symmetry fx fy tr (C k), ?_, ?_⟩
  · intro k
    exact symmetry_in_square fx fy tr (C k) (hCQ k)
  · intro p hp
    have hmem : inverseSymmetry fx fy tr p ∈ T :=
      Finset.mem_image.mpr ⟨p,hp,rfl⟩
    obtain ⟨k,hk⟩ := hcover (inverseSymmetry fx fy tr p) hmem
    refine ⟨k, ?_⟩
    have hdist := symmetry_sqDist fx fy tr
      (inverseSymmetry fx fy tr p) (C k)
    rw [symmetry_inverse] at hdist
    rw [hdist]
    exact hk

/-! ### Exact finite-attainment characterization and cardinality -/

/-- For a finite demand set in Q, the squared optimal covering radius
    is R2 iff no three centers can strictly cover every point at R2.
    The upper bound is provided by `square_cover`. -/
noncomputable def AttainsR2 (S : Finset Point) : Prop :=
  (∀ p ∈ S, InSquare p) ∧
  ∀ C : Fin 3 → Point, ¬ (∀ p ∈ S, ∃ k : Fin 3, sqDist p (C k) < R2)

private theorem finite_strict_upper {α : Type*} (S : Finset α)
    (g : α → ℝ) (r : ℝ) :
    (∀ a ∈ S, g a < r) →
    ∃ u : ℝ, u < r ∧ ∀ a ∈ S, g a ≤ u := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨r - 1, by linarith, ?_⟩
    intro a ha
    simp at ha
  | @insert a s ha ih =>
    intro h
    have hS : ∀ x ∈ s, g x < r := by
      intro x hx
      exact h x (Finset.mem_insert_of_mem hx)
    obtain ⟨u,hu,hg⟩ := ih hS
    have ha' : g a < r := h a (Finset.mem_insert_self a s)
    refine ⟨max u (g a), max_lt hu ha', ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_max_right u (g x)
    · exact le_trans (hg x hx) (le_max_left u (g a))

/-- For a finite set, pointwise strict inequalities have a common
    positive margin.  Consequently a strict cover at R2 yields a cover at
    a single smaller squared radius. -/
private theorem strict_cover_has_smaller_radius (S : Finset Point)
    (C : Fin 3 → Point)
    (hstrict : ∀ p ∈ S, ∃ k : Fin 3, sqDist p (C k) < R2) :
    ∃ u : ℝ, u < R2 ∧
      ∀ p ∈ S, ∃ k : Fin 3, sqDist p (C k) ≤ u := by
  classical
  let f (p : Point) : Fin 3 :=
    if hp : p ∈ S then Classical.choose (hstrict p hp) else 0
  have hf (p : Point) (hp : p ∈ S) :
      sqDist p (C (f p)) < R2 := by
    dsimp [f]
    simpa [hp] using (Classical.choose_spec (hstrict p hp))
  obtain ⟨u,hu,hbound⟩ := finite_strict_upper S
    (fun p => sqDist p (C (f p))) R2 hf
  refine ⟨u,hu,?_⟩
  intro p hp
  exact ⟨f p,hbound p hp⟩

/-- The exact squared-radius interpretation of `AttainsR2`.
    The universal quantifier ranges over all center triples, which is a
    stronger lower-bound statement than restricting centers to Q. -/
theorem attains_iff_no_smaller_radius (S : Finset Point)
    (hQ : ∀ p ∈ S, InSquare p) :
    AttainsR2 S ↔
      (∀ u : ℝ, u < R2 → ∀ C : Fin 3 → Point,
        ¬ (∀ p ∈ S, ∃ k : Fin 3, sqDist p (C k) ≤ u)) := by
  constructor
  · intro h u hu C hc
    apply h.2 C
    intro p hp
    obtain ⟨k,hk⟩ := hc p hp
    exact ⟨k, lt_of_le_of_lt hk hu⟩
  · intro h
    refine ⟨hQ, ?_⟩
    intro C hc
    obtain ⟨u,hu,hcover⟩ := strict_cover_has_smaller_radius S C hc
    exact h u hu C hcover

/-- A strict covering of all sixteen witnesses contradicts the already
    kernel-verified lower-bound certificate. -/
theorem no_strict_cover_witnesses (C : Fin 3 → Point) :
    ¬ ∀ i : Fin 16, ∃ k : Fin 3, sqDist (witness i) (C k) < R2 := by
  intro h
  classical
  choose f hf using h
  obtain ⟨u,hu,hall⟩ := finite_strict_upper
    (Finset.univ : Finset (Fin 16))
    (fun i => sqDist (witness i) (C (f i))) R2
    (by intro i hi; exact hf i)
  have hcover (i : Fin 16) :
      ∃ k : Fin 3, sqDist (witness i) (C k) ≤ u :=
    ⟨f i, hall i (Finset.mem_univ i)⟩
  have hlower := witness_lower_bound C u hcover
  linarith

/-- Exact characterization: a finite demand set attains R2 precisely if
    it contains every point of the 16-point witness configuration. -/
theorem exact_attainment_iff_contains_witness (S : Finset Point)
    (hQ : ∀ p ∈ S, InSquare p) :
    AttainsR2 S ↔ ∀ i : Fin 16, witness i ∈ S := by
  constructor
  · intro h i
    by_contra hnot
    obtain ⟨C,hCQ,hstrict⟩ := omitted_witness_strict_cover S hQ i hnot
    exact (h.2 C) hstrict
  · intro hall
    refine ⟨hQ, ?_⟩
    intro C hstrict
    apply no_strict_cover_witnesses C
    intro i
    exact hstrict (witness i) (hall i)

/-- The 16-point configuration as a finite set (rather than an index). -/
noncomputable def witnessSet : Finset Point := by
  classical
  exact Finset.univ.image witness

private theorem witness_injective : Function.Injective witness := by
  intro i j hij
  apply scaled_injective
  apply Prod.ext
  · have h := congrArg Prod.fst hij
    change ((scaled i).1 : ℝ)/8 = ((scaled j).1 : ℝ)/8 at h
    have hcast : ((scaled i).1 : ℝ) = ((scaled j).1 : ℝ) := by linarith
    exact_mod_cast hcast
  · have h := congrArg Prod.snd hij
    change ((scaled i).2 : ℝ)/8 = ((scaled j).2 : ℝ)/8 at h
    have hcast : ((scaled i).2 : ℝ) = ((scaled j).2 : ℝ) := by linarith
    exact_mod_cast hcast

private theorem witnessSet_card : witnessSet.card = 16 := by
  classical
  unfold witnessSet
  rw [Finset.card_image_of_injective Finset.univ witness_injective]
  simp

private theorem witness_mem_witnessSet (i : Fin 16) :
    witness i ∈ witnessSet := by
  classical
  change witness i ∈ (Finset.univ : Finset (Fin 16)).image witness
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

private theorem witnessSet_in_square : ∀ p ∈ witnessSet, InSquare p := by
  classical
  intro p hp
  change p ∈ (Finset.univ : Finset (Fin 16)).image witness at hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  exact exact_p3_attainment.2.1 i

/-- The global minimum number of demand points is sixteen. -/
theorem minimum_attaining_cardinality (S : Finset Point)
    (hS : AttainsR2 S) : 16 ≤ S.card := by
  classical
  have hh := (exact_attainment_iff_contains_witness S hS.1).mp hS
  have hsub : witnessSet ⊆ S := by
    intro p hp
    change p ∈ (Finset.univ : Finset (Fin 16)).image witness at hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact hh i
  have hcard := Finset.card_le_card hsub
  rw [witnessSet_card] at hcard
  exact hcard

/-- Uniqueness among all finite attaining sets of minimum cardinality. -/
theorem unique_minimum_attaining_set (S : Finset Point)
    (hS : AttainsR2 S) (hcard : S.card = 16) : S = witnessSet := by
  classical
  have hh := (exact_attainment_iff_contains_witness S hS.1).mp hS
  have hsub : witnessSet ⊆ S := by
    intro p hp
    change p ∈ (Finset.univ : Finset (Fin 16)).image witness at hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact hh i
  have hs : witnessSet = S :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hcard, witnessSet_card])
  exact hs.symm

/-- The witness set does attain the full-square value. -/
theorem witnessSet_attains : AttainsR2 witnessSet := by
  refine ⟨witnessSet_in_square, ?_⟩
  intro C hstrict
  apply no_strict_cover_witnesses C
  intro i
  exact hstrict (witness i) (witness_mem_witnessSet i)

/-- The final minimality and uniqueness package in one theorem. -/
theorem exact_p3_global_minimality :
    AttainsR2 witnessSet ∧ witnessSet.card = 16 ∧
    (∀ S : Finset Point, AttainsR2 S ↔ witnessSet ⊆ S ∧
       (∀ p ∈ S, InSquare p)) ∧
    (∀ S : Finset Point, AttainsR2 S → 16 ≤ S.card) ∧
    (∀ S : Finset Point, AttainsR2 S → S.card = 16 → S = witnessSet) := by
  refine ⟨witnessSet_attains, witnessSet_card, ?_,
          minimum_attaining_cardinality, unique_minimum_attaining_set⟩
  intro S
  constructor
  · intro h
    constructor
    · intro p hp
      have hh := (exact_attainment_iff_contains_witness S h.1).mp h
      change p ∈ (Finset.univ : Finset (Fin 16)).image witness at hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact hh i
    · exact h.1
  · rintro ⟨hsub,hQ⟩
    apply (exact_attainment_iff_contains_witness S hQ).mpr
    intro i
    exact hsub (witness_mem_witnessSet i)

end P3Attainment

-- The final proof must report only the standard foundational axioms.
-- A `sorryAx` entry means the formalization has NOT passed verification.
#print axioms P3Attainment.exact_p3_global_minimality
