import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ENat.Lattice
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Foundations for Lattice Ball Tensors

Core definitions and foundational properties for the formalisation of `paper/tensor.tex`
(Section 1, Section 5 boundary invariant, and Remark `rem:r2-precedent`(a)):

* `Box R`, `ballTensor`, `ballTensorIn`, `redBallTensor`, `sphereTensor`, `sphereTensorOn`,
  `redBallInterior`, `redBallCirc`, `tipTensor`, `IsSymmetric`, `IsBoundaryNonzero`,
  `IsFullSupport`, and `HasBoundaryInvariant`.
* Matrix flattenings (`flattening`, `cutFlattening`, `flatteningRank`, `cutFlatteningRank`)
  and permutation invariance for symmetric tensors.
* Polymorphic tensor ranks (`HasCPRankLe`, `cpRank`, `HasWaringRankLe`, `waringRank`,
  `HasBorderRankLe`, `borderRank`, `HasSymBorderRankLe`, `symBorderRank`) and the border-rank
  chain (`border_chain`).
* Monotonicity under linear maps on axes, coordinate restrictions, zero-extensions, and axis
  groupings (general, 2-way, and 3-way).
* Lower semicontinuity of matrix rank (`isClosed_rank_le`) and flattening lower bounds for
  CP rank and border rank.
* Reduced model equivalence (`ballTensor` ↔ `redBallTensor`), cropping invariance
  (`Box R` ↪ `Box R'`), diagonal rescaling invariance with the truncated Gaussian corollary,
  and the tip splitting identity (`tip_split`).
-/

namespace LatticeBall

open Filter Topology Matrix

/-! ## Section 1: Boxes, lattice ball and sphere tensors, fillings, and boundary invariant -/

/-- The integer bounding box `{-R, ..., R}`. -/
abbrev Box (R : ℕ) : Type :=
  { x : ℤ // -(R : ℤ) ≤ x ∧ x ≤ R }

/-- Explicit equivalence between `Box R` and `Fin (2 * R + 1)`. -/
def Box.equivFin (R : ℕ) : Box R ≃ Fin (2 * R + 1) where
  toFun x := ⟨(x.val + R).toNat, by
    have h1 := x.property.1
    have h2 := x.property.2
    omega⟩
  invFun j := ⟨(j.val : ℤ) - R, by omega⟩
  left_inv x := by
    apply Subtype.ext
    dsimp
    have h1 := x.property.1
    have h2 := x.property.2
    omega
  right_inv j := by
    apply Fin.ext
    dsimp
    omega

instance instFintypeBox (R : ℕ) : Fintype (Box R) :=
  Fintype.ofEquiv (Fin (2 * R + 1)) (Box.equivFin R).symm

instance instNonemptyBox (R : ℕ) : Nonempty (Box R) :=
  ⟨⟨0, by omega⟩⟩

namespace Box

/-- The origin `0 ∈ Box R`. -/
def zero (R : ℕ) : Box R :=
  ⟨0, by omega⟩

/-- Embed `{0, ..., R}` into `{-R, ..., R}`. -/
def ofFin {R : ℕ} (j : Fin (R + 1)) : Box R :=
  ⟨(j.val : ℤ), by omega⟩

/-- Embed `{-R, ..., 0}` from `{0, ..., R}` via negation. -/
def negOfFin {R : ℕ} (j : Fin (R + 1)) : Box R :=
  ⟨-(j.val : ℤ), by omega⟩

/-- Fold `{-R, ..., R}` onto `{0, ..., R}` by taking absolute value. -/
def absFin {R : ℕ} (x : Box R) : Fin (R + 1) :=
  ⟨x.val.natAbs, by
    have h1 := x.property.1
    have h2 := x.property.2
    omega⟩

/-- Negation on `Box R`. -/
def neg {R : ℕ} (x : Box R) : Box R :=
  ⟨-x.val, by
    have h1 := x.property.1
    have h2 := x.property.2
    omega⟩

/-- Monotone inclusion `Box R ↪ Box R'` for `R ≤ R'`. -/
def castLE {R R' : ℕ} (h : R ≤ R') (x : Box R) : Box R' :=
  ⟨x.val, by
    have h1 := x.property.1
    have h2 := x.property.2
    omega⟩

lemma castLE_injective {R R' : ℕ} (h : R ≤ R') : Function.Injective (castLE h) := by
  intro x y hxy
  exact Subtype.ext (congrArg (fun z : Box R' => z.val) hxy)

lemma ofFin_injective {R : ℕ} : Function.Injective (@ofFin R) := by
  intro x y hxy
  apply Fin.ext
  have := congrArg (fun z : Box R => z.val) hxy
  exact Int.ofNat.inj this

@[simp] lemma zero_val (R : ℕ) : (zero R).val = 0 := rfl
@[simp] lemma ofFin_val {R : ℕ} (j : Fin (R + 1)) : (ofFin j).val = (j.val : ℤ) := rfl
@[simp] lemma negOfFin_val {R : ℕ} (j : Fin (R + 1)) : (negOfFin j).val = -(j.val : ℤ) := rfl
@[simp] lemma absFin_val {R : ℕ} (x : Box R) : (absFin x).val = x.val.natAbs := rfl
@[simp] lemma neg_val {R : ℕ} (x : Box R) : (neg x).val = -x.val := rfl
@[simp] lemma castLE_val {R R' : ℕ} (h : R ≤ R') (x : Box R) : (castLE h x).val = x.val := rfl

@[simp] lemma absFin_ofFin {R : ℕ} (j : Fin (R + 1)) : absFin (ofFin j) = j := by
  ext
  simp [absFin, ofFin]

@[simp] lemma absFin_negOfFin {R : ℕ} (j : Fin (R + 1)) : absFin (negOfFin j) = j := by
  ext
  simp [absFin, negOfFin]

lemma absFin_sq_cast {R : ℕ} (x : Box R) : (((absFin x).val : ℤ) ^ 2) = x.val ^ 2 := by
  simp [absFin]

lemma card (R : ℕ) : Fintype.card (Box R) = 2 * R + 1 := by
  rw [Fintype.card_congr (equivFin R), Fintype.card_fin]

end Box

/-- The centred closed Euclidean lattice ball indicator tensor `T_{d,R}` on `{-R, ..., R}^d`. -/
def ballTensor (F : Type*) [Zero F] [One F] (d R : ℕ) : (Fin d → Box R) → F :=
  fun x => if ∑ i : Fin d, (x i).val ^ 2 ≤ (R : ℤ) ^ 2 then 1 else 0

/-- The centred closed lattice ball indicator of radius `R` embedded in the larger box
`{-R', ..., R'}^d`. -/
def ballTensorIn (F : Type*) [Zero F] [One F] (d R R' : ℕ) : (Fin d → Box R') → F :=
  fun x => if ∑ i : Fin d, (x i).val ^ 2 ≤ (R : ℤ) ^ 2 then 1 else 0

@[simp] lemma ballTensorIn_self (F : Type*) [Zero F] [One F] (d R : ℕ) :
    ballTensorIn F d R R = ballTensor F d R := rfl

/-- The reduced lattice ball indicator tensor on `{0, ..., R}^d`. -/
def redBallTensor (F : Type*) [Zero F] [One F] (d R : ℕ) : (Fin d → Fin (R + 1)) → F :=
  fun x => if ∑ i : Fin d, (x i).val ^ 2 ≤ R ^ 2 then 1 else 0

/-- The lattice sphere indicator tensor of squared radius `M` on `{0, ..., ⌊√M⌋}^d`. -/
def sphereTensor (F : Type*) [Zero F] [One F] (d M : ℕ) :
    (Fin d → Fin (Nat.sqrt M + 1)) → F :=
  fun x => if ∑ i : Fin d, (x i).val ^ 2 = M then 1 else 0

/-- The lattice sphere indicator tensor of squared radius `M` on `{0, ..., R}^d`. -/
def sphereTensorOn (F : Type*) [Zero F] [One F] (d R M : ℕ) :
    (Fin d → Fin (R + 1)) → F :=
  fun x => if ∑ i : Fin d, (x i).val ^ 2 = M then 1 else 0

/-- The interior `{0, ..., R-1}^d` portion of `redBallTensor`, zero-padded to `{0, ..., R}^d`. -/
def redBallInterior (F : Type*) [Zero F] [One F] (d R : ℕ) : (Fin d → Fin (R + 1)) → F :=
  fun x => if (∀ i : Fin d, (x i).val < R) ∧ ∑ i : Fin d, (x i).val ^ 2 ≤ R ^ 2 then 1 else 0

/-- The restriction of `redBallTensor` to `{0, ..., R-1}^d`. -/
def redBallCirc (F : Type*) [Zero F] [One F] (d R : ℕ) : (Fin d → Fin R) → F :=
  fun x => if ∑ i : Fin d, (x i).val ^ 2 ≤ R ^ 2 then 1 else 0

/-- The tip tensor supported at the `d` axis tips `(0, ..., R, ..., 0)` on `{0, ..., R}^d`. -/
def tipTensor (F : Type*) [AddCommMonoid F] [One F] (d R : ℕ) : (Fin d → Fin (R + 1)) → F :=
  fun x => ∑ i : Fin d, if (x i).val = R ∧ ∀ j : Fin d, j ≠ i → (x j).val = 0 then 1 else 0

/-- A homogeneous order-`d` tensor is symmetric if it is invariant under all axis permutations. -/
def IsSymmetric {α F : Type*} {d : ℕ} (T : (Fin d → α) → F) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → α), T (x ∘ σ) = T x

lemma ballTensor_isSymmetric (F : Type*) [Zero F] [One F] (d R : ℕ) :
    IsSymmetric (ballTensor F d R) := by
  intro σ x
  simp only [ballTensor, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (x i).val ^ 2)]

lemma ballTensorIn_isSymmetric (F : Type*) [Zero F] [One F] (d R R' : ℕ) :
    IsSymmetric (ballTensorIn F d R R') := by
  intro σ x
  simp only [ballTensorIn, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (x i).val ^ 2)]

lemma redBallTensor_isSymmetric (F : Type*) [Zero F] [One F] (d R : ℕ) :
    IsSymmetric (redBallTensor F d R) := by
  intro σ x
  simp only [redBallTensor, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (x i).val ^ 2)]

lemma sphereTensor_isSymmetric (F : Type*) [Zero F] [One F] (d M : ℕ) :
    IsSymmetric (sphereTensor F d M) := by
  intro σ x
  simp only [sphereTensor, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (x i).val ^ 2)]

lemma sphereTensorOn_isSymmetric (F : Type*) [Zero F] [One F] (d R M : ℕ) :
    IsSymmetric (sphereTensorOn F d R M) := by
  intro σ x
  simp only [sphereTensorOn, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (x i).val ^ 2)]

/-- A boundary-nonzero filling of the centred closed ball of radius `R` on `{-R, ..., R}^d`:
nonzero on the boundary `‖x‖₂² = R²`, zero outside `‖x‖₂² > R²`, arbitrary in the interior. -/
def IsBoundaryNonzero {F : Type*} [Zero F] {d R : ℕ} (A : (Fin d → Box R) → F) : Prop :=
  (∀ x, ∑ i : Fin d, (x i).val ^ 2 = (R : ℤ) ^ 2 → A x ≠ 0) ∧
  (∀ x, (R : ℤ) ^ 2 < ∑ i : Fin d, (x i).val ^ 2 → A x = 0)

/-- A full-support filling (lattice ball tensor) of radius `R` on `{-R, ..., R}^d`:
nonzero on all points `‖x‖₂² ≤ R²` and zero outside `‖x‖₂² > R²`. -/
def IsFullSupport {F : Type*} [Zero F] {d R : ℕ} (A : (Fin d → Box R) → F) : Prop :=
  (∀ x, ∑ i : Fin d, (x i).val ^ 2 ≤ (R : ℤ) ^ 2 → A x ≠ 0) ∧
  (∀ x, (R : ℤ) ^ 2 < ∑ i : Fin d, (x i).val ^ 2 → A x = 0)

lemma IsFullSupport.isBoundaryNonzero {F : Type*} [Zero F] {d R : ℕ}
    {A : (Fin d → Box R) → F} (h : IsFullSupport A) : IsBoundaryNonzero A :=
  ⟨fun x hx => h.1 x (le_of_eq hx), h.2⟩

lemma ballTensor_isFullSupport (F : Type*) [Zero F] [One F] [NeZero (1 : F)] (d R : ℕ) :
    IsFullSupport (ballTensor F d R) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp [ballTensor, hx, one_ne_zero]
  · simp [ballTensor, not_le.mpr hx]

lemma ballTensor_isBoundaryNonzero (F : Type*) [Zero F] [One F] [NeZero (1 : F)] (d R : ℕ) :
    IsBoundaryNonzero (ballTensor F d R) :=
  (ballTensor_isFullSupport F d R).isBoundaryNonzero

/-- Section 5 boundary invariant on an arbitrary nonnegative box `∏ᵢ {0, ..., uᵢ}`:
`B x ≠ 0` whenever `∑ (x i)² = R²` and `B x = 0` whenever `∑ (x i)² > R²`. -/
def HasBoundaryInvariant {F : Type*} [Zero F] {d : ℕ} (R : ℕ) (u : Fin d → ℕ)
    (B : ((i : Fin d) → Fin (u i + 1)) → F) : Prop :=
  (∀ x, ∑ i : Fin d, (x i).val ^ 2 = R ^ 2 → B x ≠ 0) ∧
  (∀ x, R ^ 2 < ∑ i : Fin d, (x i).val ^ 2 → B x = 0)

lemma redBallTensor_hasBoundaryInvariant (F : Type*) [Zero F] [One F] [NeZero (1 : F)] (d R : ℕ) :
    HasBoundaryInvariant R (fun _ => R) (redBallTensor F d R) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp [redBallTensor, hx, one_ne_zero]
  · simp [redBallTensor, not_le.mpr hx]

lemma IsBoundaryNonzero.restrict_hasBoundaryInvariant {F : Type*} [Zero F] {d R : ℕ}
    {A : (Fin d → Box R) → F} (hA : IsBoundaryNonzero A) :
    HasBoundaryInvariant R (fun _ => R) (fun x : Fin d → Fin (R + 1) => A (Box.ofFin ∘ x)) := by
  refine ⟨fun x hx => hA.1 (Box.ofFin ∘ x) ?_, fun x hx => hA.2 (Box.ofFin ∘ x) ?_⟩
  · simp only [Function.comp_apply, Box.ofFin_val]
    exact_mod_cast hx
  · simp only [Function.comp_apply, Box.ofFin_val]
    exact_mod_cast hx

/-! ## Section 2: Matrix flattenings and flattening rank -/

/-- Reassemble a tuple on `Fin d` from its restrictions to `S` and `Sᶜ`. -/
def splitCombine {d : ℕ} {ι : Fin d → Type*} (S : Finset (Fin d))
    (x : (i : S) → ι i.1) (y : (i : (Sᶜ : Finset (Fin d))) → ι i.1) : (i : Fin d) → ι i :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, Finset.mem_compl.mpr h⟩

/-- Equivalence between `((i : S) → ι i.1) × ((i : Sᶜ) → ι i.1)` and `(i : Fin d) → ι i`. -/
def splitEquiv {d : ℕ} {ι : Fin d → Type*} (S : Finset (Fin d)) :
    (((i : S) → ι i.1) × ((i : (Sᶜ : Finset (Fin d))) → ι i.1)) ≃ ((i : Fin d) → ι i) where
  toFun p := splitCombine S p.1 p.2
  invFun z := (fun i => z i.1, fun i => z i.1)
  left_inv p := by
    ext i
    · simp [splitCombine, i.2]
    · simp [splitCombine, Finset.mem_compl.mp i.2]
  right_inv z := by
    funext i
    by_cases h : i ∈ S <;> simp [splitCombine, h]

/-- Matrix flattening of a tensor `T` across a subset `S ⊆ Fin d` of row axes and `Sᶜ` of column
axes. -/
def flattening {F : Type*} {d : ℕ} {ι : Fin d → Type*} (S : Finset (Fin d))
    (T : ((i : Fin d) → ι i) → F) :
    Matrix ((i : S) → ι i.1) ((i : (Sᶜ : Finset (Fin d))) → ι i.1) F :=
  fun x y => T (splitCombine S x y)

/-- Matrix rank of the flattening of `T` across `S : Sᶜ`. -/
noncomputable def flatteningRank (F : Type*) [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    [∀ i, Fintype (ι i)] (S : Finset (Fin d)) (T : ((i : Fin d) → ι i) → F) : ℕ :=
  (flattening S T).rank

/-- The initial subset `{0, ..., k - 1} ⊆ Fin d`. -/
def cutSet {d : ℕ} (k : ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun i : Fin d => i.val < k)

lemma card_cutSet {d k : ℕ} (hk : k ≤ d) : (cutSet (d := d) k).card = k := by
  have heq : (cutSet (d := d) k) = Finset.univ.image (Fin.castLE hk) := by
    ext i
    simp only [cutSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
    Fintype.card_fin]

/-- Reassemble a tuple on `Fin d` from its first `k` coordinates and remaining `d - k`
coordinates. -/
def cutCombine {d k : ℕ} {ι : Fin d → Type*} (hk : k ≤ d)
    (x : (i : Fin k) → ι (Fin.castLE hk i))
    (y : (j : Fin (d - k)) → ι ⟨k + j.val, by omega⟩) : (i : Fin d) → ι i :=
  fun i =>
    if h : i.val < k then
      cast (by congr 1) (x ⟨i.val, h⟩)
    else
      cast (by congr 1; ext; dsimp; omega) (y ⟨i.val - k, by omega⟩)

/-- The `k : (d - k)` matrix flattening of `T` grouping the first `k` axes as rows and the
remaining `d - k` axes as columns. -/
def cutFlattening {F : Type*} {d k : ℕ} {ι : Fin d → Type*} (hk : k ≤ d)
    (T : ((i : Fin d) → ι i) → F) :
    Matrix ((i : Fin k) → ι (Fin.castLE hk i))
           ((j : Fin (d - k)) → ι ⟨k + j.val, by omega⟩) F :=
  fun x y => T (cutCombine hk x y)

/-- Matrix rank of the `k : (d - k)` flattening of `T`. -/
noncomputable def cutFlatteningRank (F : Type*) [CommSemiring F] {d k : ℕ} {ι : Fin d → Type*}
    [∀ i, Fintype (ι i)] (hk : k ≤ d) (T : ((i : Fin d) → ι i) → F) : ℕ :=
  (cutFlattening hk T).rank

lemma cutFlatteningRank_eq_flatteningRank (F : Type*) [CommSemiring F] {d k : ℕ}
    {ι : Fin d → Type*} [∀ i, Fintype (ι i)] (hk : k ≤ d)
    (T : ((i : Fin d) → ι i) → F) :
    cutFlatteningRank F hk T = flatteningRank F (cutSet k) T := by
  let eL : ((i : Fin k) → ι (Fin.castLE hk i)) ≃ ((i : cutSet (d := d) k) → ι i.1) :=
    { toFun := fun x i => cast (by congr 1) (x ⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩)
      invFun := fun x i => x ⟨Fin.castLE hk i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
      left_inv := fun x => by
        funext i
        rfl
      right_inv := fun x => by
        funext i
        cases i with
        | mk a ha =>
          cases a with
          | mk v hv => rfl }
  have hnot_lt : ∀ i : ((cutSet (d := d) k)ᶜ : Finset (Fin d)), ¬ i.1.val < k := by
    intro i
    have := Finset.mem_compl.mp i.2
    simpa [cutSet] using this
  let eR : ((j : Fin (d - k)) → ι ⟨k + j.val, by omega⟩) ≃
      ((i : ((cutSet (d := d) k)ᶜ : Finset (Fin d))) → ι i.1) :=
    { toFun := fun y i =>
        cast (by
          have hi := hnot_lt i
          congr 1
          ext
          dsimp
          omega)
          (y ⟨i.1.val - k, by
            have hi := hnot_lt i
            have hd := i.1.isLt
            omega⟩)
      invFun := fun y j =>
        y ⟨⟨k + j.val, by omega⟩, by
          simp [cutSet]⟩
      left_inv := fun y => by
        funext j
        apply eq_of_heq
        refine (cast_heq _ _).trans ?_
        congr 1
        ext
        dsimp
        omega
      right_inv := fun y => by
        funext i
        apply eq_of_heq
        refine (cast_heq _ _).trans ?_
        have hi := hnot_lt i
        have heq : (⟨⟨k + (i.1.val - k), by have := i.1.isLt; omega⟩, by
            simp [cutSet]⟩ : ((cutSet (d := d) k)ᶜ : Finset (Fin d))) = i := by
          ext
          dsimp
          omega
        exact congr_arg_heq y heq }
  have hmat : cutFlattening hk T = (flattening (cutSet k) T).submatrix eL eR := by
    ext x y
    simp only [cutFlattening, flattening, Matrix.submatrix_apply]
    congr 1
    funext i
    by_cases hi : i.val < k
    · have him : i ∈ cutSet (d := d) k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simp [cutCombine, splitCombine, hi, him, eL]
    · have him : i ∉ cutSet (d := d) k := by simp [cutSet, hi]
      simp [cutCombine, splitCombine, hi, him, eR]
  unfold cutFlatteningRank flatteningRank
  rw [hmat]
  exact Matrix.rank_submatrix (flattening (cutSet k) T) eL eR

lemma flatteningRank_compl (F : Type*) [Field F] {d : ℕ} {ι : Fin d → Type*}
    [∀ i, Fintype (ι i)] (S : Finset (Fin d)) (T : ((i : Fin d) → ι i) → F) :
    flatteningRank F (Sᶜ) T = flatteningRank F S T := by
  let eL : ((i : (Sᶜ : Finset (Fin d))) → ι i.1) ≃ ((i : (Sᶜ : Finset (Fin d))) → ι i.1) :=
    Equiv.refl _
  let eR : ((i : ((Sᶜ)ᶜ : Finset (Fin d))) → ι i.1) ≃ ((i : S) → ι i.1) :=
    { toFun := fun y i => y ⟨i.1, by simp [i.2]⟩
      invFun := fun y i => y ⟨i.1, by simpa using i.2⟩
      left_inv := fun y => by funext i; rfl
      right_inv := fun y => by funext i; rfl }
  have hmat : flattening (Sᶜ) T = (flattening S T)ᵀ.submatrix eL eR := by
    ext x y
    simp only [flattening, Matrix.submatrix_apply, Matrix.transpose_apply]
    congr 1
    funext i
    by_cases hi : i ∈ S
    · have hni : i ∉ Sᶜ := by simp [hi]
      simp [splitCombine, hi, hni, eR]
    · have hci : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      simp [splitCombine, hi, hci, eL]
  unfold flatteningRank
  rw [hmat, Matrix.rank_submatrix, Matrix.rank_transpose]

/-- For a symmetric tensor, any two subsets of axes of the same cardinality give the same
flattening rank. -/
lemma IsSymmetric.flatteningRank_eq_of_card_eq (F : Type*) [CommSemiring F] {d : ℕ} {α : Type*}
    [Fintype α] {T : (Fin d → α) → F} (hT : IsSymmetric T)
    {S₁ S₂ : Finset (Fin d)} (hcard : S₁.card = S₂.card) :
    flatteningRank F S₁ T = flatteningRank F S₂ T := by
  have eS : { i : Fin d // i ∈ S₁ } ≃ { i : Fin d // i ∈ S₂ } :=
    Fintype.equivOfCardEq (by simp [hcard])
  have eSc : { i : Fin d // i ∈ S₁ᶜ } ≃ { i : Fin d // i ∈ S₂ᶜ } :=
    Fintype.equivOfCardEq (by simp [hcard])
  let σ : Equiv.Perm (Fin d) :=
    { toFun := fun i =>
        if h : i ∈ S₁ then (eS ⟨i, h⟩).1 else (eSc ⟨i, Finset.mem_compl.mpr h⟩).1
      invFun := fun j =>
        if h : j ∈ S₂ then (eS.symm ⟨j, h⟩).1 else (eSc.symm ⟨j, Finset.mem_compl.mpr h⟩).1
      left_inv := fun i => by
        by_cases h : i ∈ S₁
        · have h2 : (eS ⟨i, h⟩).1 ∈ S₂ := (eS ⟨i, h⟩).2
          simp [h, h2]
        · have h2 : (eSc ⟨i, Finset.mem_compl.mpr h⟩).1 ∉ S₂ :=
            Finset.mem_compl.mp (eSc ⟨i, Finset.mem_compl.mpr h⟩).2
          simp [h, h2]
      right_inv := fun j => by
        by_cases h : j ∈ S₂
        · have h1 : (eS.symm ⟨j, h⟩).1 ∈ S₁ := (eS.symm ⟨j, h⟩).2
          simp [h, h1]
        · have h1 : (eSc.symm ⟨j, Finset.mem_compl.mpr h⟩).1 ∉ S₁ :=
            Finset.mem_compl.mp (eSc.symm ⟨j, Finset.mem_compl.mpr h⟩).2
          simp [h, h1] }
  let eRow : ((i : S₁) → α) ≃ ((j : S₂) → α) := Equiv.arrowCongr eS (Equiv.refl α)
  let eCol : ((i : (S₁ᶜ : Finset (Fin d))) → α) ≃ ((j : (S₂ᶜ : Finset (Fin d))) → α) :=
    Equiv.arrowCongr eSc (Equiv.refl α)
  have hmat : flattening S₁ T = (flattening S₂ T).submatrix eRow eCol := by
    ext x y
    simp only [flattening, Matrix.submatrix_apply]
    rw [← hT σ (splitCombine S₂ (eRow x) (eCol y))]
    congr 1
    funext i
    simp only [Function.comp_apply]
    by_cases h : i ∈ S₁
    · have h2 : (eS ⟨i, h⟩).1 ∈ S₂ := (eS ⟨i, h⟩).2
      simp [splitCombine, σ, h, h2, eRow]
    · have h2 : (eSc ⟨i, Finset.mem_compl.mpr h⟩).1 ∉ S₂ :=
        Finset.mem_compl.mp (eSc ⟨i, Finset.mem_compl.mpr h⟩).2
      simp [splitCombine, σ, h, h2, eCol]
  unfold flatteningRank
  rw [hmat]
  exact Matrix.rank_submatrix (flattening S₂ T) eRow eCol

lemma IsSymmetric.flatteningRank_eq_cutFlatteningRank (F : Type*) [CommSemiring F] {d : ℕ}
    {α : Type*} [Fintype α] {T : (Fin d → α) → F} (hT : IsSymmetric T) (S : Finset (Fin d)) :
    flatteningRank F S T = cutFlatteningRank F (Finset.card_le_univ S |>.trans (by simp)) T := by
  have hk : S.card ≤ d := (Finset.card_le_univ S).trans (by simp)
  rw [cutFlatteningRank_eq_flatteningRank]
  exact hT.flatteningRank_eq_of_card_eq F (card_cutSet hk).symm

/-! ## Section 3: CP rank, weighted Waring rank, border rank, and symmetric border rank -/

section RankDefs

private lemma enat_iInf_le_iff {P : ℕ → Prop} (hmono : ∀ {a b}, a ≤ b → P a → P b) (r : ℕ) :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) ≤ (r : ℕ∞) ↔ P r := by
  constructor
  · intro h
    by_contra hnr
    have hge : ((r + 1 : ℕ) : ℕ∞) ≤ ⨅ (k : ℕ) (_ : P k), (k : ℕ∞) := by
      refine le_iInf fun k => le_iInf fun hk => ?_
      have hlt : r < k := by
        by_contra hle
        exact hnr (hmono (not_lt.mp hle) hk)
      exact Nat.cast_le.mpr hlt
    have hbad : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := hge.trans h
    have : r + 1 ≤ r := Nat.cast_le.mp hbad
    omega
  · intro hr
    exact iInf₂_le r hr

/-- A tensor has CP rank at most `r` over `F` if it is a weighted sum of `r` rank-one tensors.
For `d ≥ 1`, this is equivalent to an unweighted sum of `r` rank-one tensors (see
`hasCPRankLe_iff_unweighted`). -/
def HasCPRankLe {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    (r : ℕ) (T : ((i : Fin d) → ι i) → F) : Prop :=
  ∃ (w : Fin r → F) (v : Fin r → (i : Fin d) → ι i → F),
    ∀ x, T x = ∑ s : Fin r, w s * ∏ i : Fin d, v s i (x i)

/-- The CP rank of an order-`d` tensor over `F`, valued in `ℕ∞`. -/
noncomputable def cpRank (F : Type*) [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    (T : ((i : Fin d) → ι i) → F) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasCPRankLe r T), (r : ℕ∞)

/-- A homogeneous order-`d` tensor has weighted Waring (symmetric) rank at most `r` over `F` if
it is a weighted sum of `r` symmetric tensor powers `w s * v s ⊗ ... ⊗ v s`. -/
def HasWaringRankLe {F : Type*} [CommSemiring F] {d : ℕ} {α : Type*}
    (r : ℕ) (T : (Fin d → α) → F) : Prop :=
  ∃ (w : Fin r → F) (v : Fin r → α → F),
    ∀ x, T x = ∑ s : Fin r, w s * ∏ i : Fin d, v s (x i)

/-- The weighted Waring (symmetric) rank of a homogeneous tensor over `F`, valued in `ℕ∞`. -/
noncomputable def waringRank (F : Type*) [CommSemiring F] {d : ℕ} {α : Type*}
    (T : (Fin d → α) → F) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasWaringRankLe r T), (r : ℕ∞)

/-- A tensor has border rank at most `r` over `F` if it lies in the closure (in the product
topology) of tensors of CP rank at most `r`. -/
def HasBorderRankLe {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} (r : ℕ) (T : ((i : Fin d) → ι i) → F) : Prop :=
  T ∈ closure { A : ((i : Fin d) → ι i) → F | HasCPRankLe r A }

/-- The border rank of an order-`d` tensor over `F`, valued in `ℕ∞`. -/
noncomputable def borderRank (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} (T : ((i : Fin d) → ι i) → F) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasBorderRankLe r T), (r : ℕ∞)

/-- A homogeneous tensor has symmetric border rank at most `r` over `F` if it lies in the closure
(in the product topology) of tensors of weighted Waring rank at most `r`. -/
def HasSymBorderRankLe {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α : Type*} (r : ℕ) (T : (Fin d → α) → F) : Prop :=
  T ∈ closure { A : (Fin d → α) → F | HasWaringRankLe r A }

/-- The symmetric border rank of a homogeneous tensor over `F`, valued in `ℕ∞`. -/
noncomputable def symBorderRank (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α : Type*} (T : (Fin d → α) → F) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasSymBorderRankLe r T), (r : ℕ∞)

/-! ### Basic properties of CP rank -/

lemma HasCPRankLe.mono {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    {r₁ r₂ : ℕ} {T : ((i : Fin d) → ι i) → F} (h : r₁ ≤ r₂) (hT : HasCPRankLe r₁ T) :
    HasCPRankLe r₂ T := by
  rcases hT with ⟨w, v, hT⟩
  refine ⟨fun s => if hs : s.val < r₁ then w ⟨s.val, hs⟩ else 0,
    fun s i a => if hs : s.val < r₁ then v ⟨s.val, hs⟩ i a else 0, ?_⟩
  intro x
  rw [hT x]
  symm
  calc ∑ s : Fin r₂, (if hs : s.val < r₁ then w ⟨s.val, hs⟩ else 0) *
        ∏ i : Fin d, (if hs : s.val < r₁ then v ⟨s.val, hs⟩ i (x i) else 0)
      = ∑ s ∈ Finset.univ.filter (fun s : Fin r₂ => s.val < r₁),
          (if hs : s.val < r₁ then w ⟨s.val, hs⟩ else 0) *
            ∏ i : Fin d, (if hs : s.val < r₁ then v ⟨s.val, hs⟩ i (x i) else 0) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro s _ hs
        have hnot : ¬ s.val < r₁ := by simpa using hs
        simp [hnot]
    _ = ∑ s : Fin r₁, w s * ∏ i : Fin d, v s i (x i) := by
        refine Finset.sum_bij (fun s hs => ⟨s.val, (Finset.mem_filter.mp hs).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab
          exact Fin.ext (congrArg (fun z : Fin r₁ => z.val) hab)
        · intro b _
          exact ⟨Fin.castLE h b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
        · intro s hs
          have hlt : s.val < r₁ := (Finset.mem_filter.mp hs).2
          simp [hlt]

lemma cpRank_le_iff_hasCPRankLe {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    {T : ((i : Fin d) → ι i) → F} {r : ℕ} :
    cpRank F T ≤ (r : ℕ∞) ↔ HasCPRankLe r T :=
  enat_iInf_le_iff (fun h => HasCPRankLe.mono h) r

lemma HasCPRankLe.cpRank_le {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    {r : ℕ} {T : ((i : Fin d) → ι i) → F} (h : HasCPRankLe r T) :
    cpRank F T ≤ (r : ℕ∞) :=
  cpRank_le_iff_hasCPRankLe.mpr h

lemma hasCPRankLe_iff_unweighted {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    (hd : 0 < d) {r : ℕ} {T : ((i : Fin d) → ι i) → F} :
    HasCPRankLe r T ↔
      ∃ (v : Fin r → (i : Fin d) → ι i → F),
        ∀ x, T x = ∑ s : Fin r, ∏ i : Fin d, v s i (x i) := by
  constructor
  · rintro ⟨w, v, hT⟩
    let i₀ : Fin d := ⟨0, hd⟩
    refine ⟨fun s i a => if i = i₀ then w s * v s i a else v s i a, fun x => ?_⟩
    rw [hT x]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i => v s i (x i)) (Finset.mem_univ i₀)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => if i = i₀ then w s * v s i (x i) else v s i (x i)) (Finset.mem_univ i₀)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp [hne]
  · rintro ⟨v, hT⟩
    exact ⟨fun _ => 1, v, fun x => by simp [hT x]⟩

lemma HasCPRankLe.zero {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*} :
    HasCPRankLe 0 (0 : ((i : Fin d) → ι i) → F) :=
  ⟨Fin.elim0, Fin.elim0, fun _ => by simp⟩

@[simp] lemma cpRank_zero (F : Type*) [CommSemiring F] {d : ℕ} {ι : Fin d → Type*} :
    cpRank F (0 : ((i : Fin d) → ι i) → F) = 0 :=
  le_antisymm HasCPRankLe.zero.cpRank_le (zero_le)

lemma HasCPRankLe.smul {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    {r : ℕ} {T : ((i : Fin d) → ι i) → F} (c : F) (hT : HasCPRankLe r T) :
    HasCPRankLe r (c • T) := by
  rcases hT with ⟨w, v, hT⟩
  refine ⟨fun s => c * w s, v, fun x => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hT x, Finset.mul_sum, mul_assoc]

lemma cpRank_smul_le (F : Type*) [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    (c : F) (T : ((i : Fin d) → ι i) → F) :
    cpRank F (c • T) ≤ cpRank F T := by
  refine le_iInf fun r => le_iInf fun hr => (hr.smul c).cpRank_le

lemma HasCPRankLe.add {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    {r₁ r₂ : ℕ} {A B : ((i : Fin d) → ι i) → F}
    (hA : HasCPRankLe r₁ A) (hB : HasCPRankLe r₂ B) :
    HasCPRankLe (r₁ + r₂) (A + B) := by
  rcases hA with ⟨w₁, v₁, hA⟩
  rcases hB with ⟨w₂, v₂, hB⟩
  refine ⟨Fin.append w₁ w₂, Fin.append v₁ v₂, fun x => ?_⟩
  simp only [Pi.add_apply, hA x, hB x, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma cpRank_add_le (F : Type*) [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    (A B : ((i : Fin d) → ι i) → F) :
    cpRank F (A + B) ≤ cpRank F A + cpRank F B := by
  by_cases hA : cpRank F A = ⊤
  · simp [hA]
  · by_cases hB : cpRank F B = ⊤
    · simp [hB]
    · lift cpRank F A to ℕ using hA with r₁ hr₁
      lift cpRank F B to ℕ using hB with r₂ hr₂
      have h1 : HasCPRankLe r₁ A := cpRank_le_iff_hasCPRankLe.mp hr₁.ge
      have h2 : HasCPRankLe r₂ B := cpRank_le_iff_hasCPRankLe.mp hr₂.ge
      exact_mod_cast (h1.add h2).cpRank_le

lemma cpRank_lt_top (F : Type*) [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    [∀ i, Fintype (ι i)] (T : ((i : Fin d) → ι i) → F) :
    cpRank F T < ⊤ := by
  classical
  let e : Fin (Fintype.card ((i : Fin d) → ι i)) ≃ ((i : Fin d) → ι i) :=
    (Fintype.equivFin _).symm
  have hcp : HasCPRankLe (Fintype.card ((i : Fin d) → ι i)) T := by
    refine ⟨fun s => T (e s), fun s i a => if a = e s i then 1 else 0, fun x => ?_⟩
    have hprod : ∀ s : Fin (Fintype.card ((i : Fin d) → ι i)),
        (∏ i : Fin d, if x i = e s i then (1 : F) else 0) = if x = e s then 1 else 0 := by
      intro s
      by_cases hx : x = e s
      · subst hx; simp
      · rw [if_neg hx]
        have hex : ∃ i, x i ≠ e s i := by
          by_contra hall
          push Not at hall
          exact hx (funext hall)
        rcases hex with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp_rw [hprod]
    rw [Finset.sum_eq_single (e.symm x)]
    · simp
    · intro s _ hs
      have hne : x ≠ e s := fun h => hs (by rw [h, e.symm_apply_apply])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact lt_of_le_of_lt hcp.cpRank_le (WithTop.coe_lt_top _)

lemma HasCPRankLe.map {F E : Type*} [CommSemiring F] [CommSemiring E]
    {d : ℕ} {ι : Fin d → Type*} (φ : F →+* E) {r : ℕ} {T : ((i : Fin d) → ι i) → F}
    (hT : HasCPRankLe r T) : HasCPRankLe r (φ ∘ T) := by
  rcases hT with ⟨w, v, hT⟩
  refine ⟨fun s => φ (w s), fun s i a => φ (v s i a), fun x => ?_⟩
  simp only [Function.comp_apply, hT x, map_sum, map_mul, map_prod]

lemma cpRank_map_le {F E : Type*} [CommSemiring F] [CommSemiring E]
    {d : ℕ} {ι : Fin d → Type*} (φ : F →+* E) (T : ((i : Fin d) → ι i) → F) :
    cpRank E (φ ∘ T) ≤ cpRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.map φ).cpRank_le

/-! ### Basic properties of weighted Waring rank -/

lemma HasWaringRankLe.mono {F : Type*} [CommSemiring F] {d : ℕ} {α : Type*}
    {r₁ r₂ : ℕ} {T : (Fin d → α) → F} (h : r₁ ≤ r₂) (hT : HasWaringRankLe r₁ T) :
    HasWaringRankLe r₂ T := by
  rcases hT with ⟨w, v, hT⟩
  refine ⟨fun s => if hs : s.val < r₁ then w ⟨s.val, hs⟩ else 0,
    fun s a => if hs : s.val < r₁ then v ⟨s.val, hs⟩ a else 0, ?_⟩
  intro x
  rw [hT x]
  symm
  calc ∑ s : Fin r₂, (if hs : s.val < r₁ then w ⟨s.val, hs⟩ else 0) *
        ∏ i : Fin d, (if hs : s.val < r₁ then v ⟨s.val, hs⟩ (x i) else 0)
      = ∑ s ∈ Finset.univ.filter (fun s : Fin r₂ => s.val < r₁),
          (if hs : s.val < r₁ then w ⟨s.val, hs⟩ else 0) *
            ∏ i : Fin d, (if hs : s.val < r₁ then v ⟨s.val, hs⟩ (x i) else 0) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro s _ hs
        have hnot : ¬ s.val < r₁ := by simpa using hs
        simp [hnot]
    _ = ∑ s : Fin r₁, w s * ∏ i : Fin d, v s (x i) := by
        refine Finset.sum_bij (fun s hs => ⟨s.val, (Finset.mem_filter.mp hs).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab
          exact Fin.ext (congrArg (fun z : Fin r₁ => z.val) hab)
        · intro b _
          exact ⟨Fin.castLE h b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
        · intro s hs
          have hlt : s.val < r₁ := (Finset.mem_filter.mp hs).2
          simp [hlt]

lemma waringRank_le_iff_hasWaringRankLe {F : Type*} [CommSemiring F] {d : ℕ} {α : Type*}
    {T : (Fin d → α) → F} {r : ℕ} :
    waringRank F T ≤ (r : ℕ∞) ↔ HasWaringRankLe r T :=
  enat_iInf_le_iff (fun h => HasWaringRankLe.mono h) r

lemma HasWaringRankLe.waringRank_le {F : Type*} [CommSemiring F] {d : ℕ} {α : Type*}
    {r : ℕ} {T : (Fin d → α) → F} (h : HasWaringRankLe r T) :
    waringRank F T ≤ (r : ℕ∞) :=
  waringRank_le_iff_hasWaringRankLe.mpr h

lemma HasWaringRankLe.isSymmetric {F : Type*} [CommSemiring F] {d : ℕ} {α : Type*}
    {r : ℕ} {T : (Fin d → α) → F} (h : HasWaringRankLe r T) : IsSymmetric T := by
  rcases h with ⟨w, v, hT⟩
  intro σ x
  rw [hT (x ∘ σ), hT x]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  exact Equiv.prod_comp σ (fun i => v s (x i))

lemma HasWaringRankLe.hasCPRankLe {F : Type*} [CommSemiring F] {d : ℕ} {α : Type*}
    {r : ℕ} {T : (Fin d → α) → F} (h : HasWaringRankLe r T) : HasCPRankLe r T := by
  rcases h with ⟨w, v, hT⟩
  exact ⟨w, fun s _ => v s, hT⟩

lemma cpRank_le_waringRank (F : Type*) [CommSemiring F] {d : ℕ} {α : Type*}
    (T : (Fin d → α) → F) :
    cpRank F T ≤ waringRank F T :=
  le_iInf fun _ => le_iInf fun hr => hr.hasCPRankLe.cpRank_le

lemma HasWaringRankLe.zero {F : Type*} [CommSemiring F] {d : ℕ} {α : Type*} :
    HasWaringRankLe 0 (0 : (Fin d → α) → F) :=
  ⟨Fin.elim0, Fin.elim0, fun _ => by simp⟩

@[simp] lemma waringRank_zero (F : Type*) [CommSemiring F] {d : ℕ} {α : Type*} :
    waringRank F (0 : (Fin d → α) → F) = 0 :=
  le_antisymm HasWaringRankLe.zero.waringRank_le (zero_le)

lemma HasWaringRankLe.smul {F : Type*} [CommSemiring F] {d : ℕ} {α : Type*}
    {r : ℕ} {T : (Fin d → α) → F} (c : F) (hT : HasWaringRankLe r T) :
    HasWaringRankLe r (c • T) := by
  rcases hT with ⟨w, v, hT⟩
  refine ⟨fun s => c * w s, v, fun x => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hT x, Finset.mul_sum, mul_assoc]

lemma waringRank_smul_le (F : Type*) [CommSemiring F] {d : ℕ} {α : Type*}
    (c : F) (T : (Fin d → α) → F) :
    waringRank F (c • T) ≤ waringRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.smul c).waringRank_le

lemma HasWaringRankLe.add {F : Type*} [CommSemiring F] {d : ℕ} {α : Type*}
    {r₁ r₂ : ℕ} {A B : (Fin d → α) → F}
    (hA : HasWaringRankLe r₁ A) (hB : HasWaringRankLe r₂ B) :
    HasWaringRankLe (r₁ + r₂) (A + B) := by
  rcases hA with ⟨w₁, v₁, hA⟩
  rcases hB with ⟨w₂, v₂, hB⟩
  refine ⟨Fin.append w₁ w₂, Fin.append v₁ v₂, fun x => ?_⟩
  simp only [Pi.add_apply, hA x, hB x, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma waringRank_add_le (F : Type*) [CommSemiring F] {d : ℕ} {α : Type*}
    (A B : (Fin d → α) → F) :
    waringRank F (A + B) ≤ waringRank F A + waringRank F B := by
  by_cases hA : waringRank F A = ⊤
  · simp [hA]
  · by_cases hB : waringRank F B = ⊤
    · simp [hB]
    · lift waringRank F A to ℕ using hA with r₁ hr₁
      lift waringRank F B to ℕ using hB with r₂ hr₂
      have h1 : HasWaringRankLe r₁ A := waringRank_le_iff_hasWaringRankLe.mp hr₁.ge
      have h2 : HasWaringRankLe r₂ B := waringRank_le_iff_hasWaringRankLe.mp hr₂.ge
      exact_mod_cast (h1.add h2).waringRank_le

lemma HasWaringRankLe.map {F E : Type*} [CommSemiring F] [CommSemiring E]
    {d : ℕ} {α : Type*} (φ : F →+* E) {r : ℕ} {T : (Fin d → α) → F}
    (hT : HasWaringRankLe r T) : HasWaringRankLe r (φ ∘ T) := by
  rcases hT with ⟨w, v, hT⟩
  refine ⟨fun s => φ (w s), fun s a => φ (v s a), fun x => ?_⟩
  simp only [Function.comp_apply, hT x, map_sum, map_mul, map_prod]

lemma waringRank_map_le {F E : Type*} [CommSemiring F] [CommSemiring E]
    {d : ℕ} {α : Type*} (φ : F →+* E) (T : (Fin d → α) → F) :
    waringRank E (φ ∘ T) ≤ waringRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.map φ).waringRank_le

/-! ### Basic properties of border rank and symmetric border rank -/

lemma HasBorderRankLe.mono {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} {r₁ r₂ : ℕ} {T : ((i : Fin d) → ι i) → F}
    (h : r₁ ≤ r₂) (hT : HasBorderRankLe r₁ T) : HasBorderRankLe r₂ T :=
  closure_mono (fun _ hA => hA.mono h) hT

lemma borderRank_le_iff_hasBorderRankLe {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} {T : ((i : Fin d) → ι i) → F} {r : ℕ} :
    borderRank F T ≤ (r : ℕ∞) ↔ HasBorderRankLe r T :=
  enat_iInf_le_iff (fun h => HasBorderRankLe.mono h) r

lemma HasBorderRankLe.borderRank_le {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} {r : ℕ} {T : ((i : Fin d) → ι i) → F}
    (h : HasBorderRankLe r T) : borderRank F T ≤ (r : ℕ∞) :=
  borderRank_le_iff_hasBorderRankLe.mpr h

lemma HasCPRankLe.hasBorderRankLe {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} {r : ℕ} {T : ((i : Fin d) → ι i) → F}
    (h : HasCPRankLe r T) : HasBorderRankLe r T :=
  subset_closure h

lemma borderRank_le_cpRank (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} (T : ((i : Fin d) → ι i) → F) :
    borderRank F T ≤ cpRank F T :=
  le_iInf fun _ => le_iInf fun hr => hr.hasBorderRankLe.borderRank_le

lemma borderRank_lt_top (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] (T : ((i : Fin d) → ι i) → F) :
    borderRank F T < ⊤ :=
  lt_of_le_of_lt (borderRank_le_cpRank F T) (cpRank_lt_top F T)

lemma tendsto_hasBorderRankLe {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} {α : Type*} {l : Filter α} [l.NeBot]
    {r : ℕ} {A : α → ((i : Fin d) → ι i) → F} {T : ((i : Fin d) → ι i) → F}
    (hA : ∀ᶠ a in l, HasCPRankLe r (A a)) (hlim : Tendsto A l (𝓝 T)) :
    HasBorderRankLe r T :=
  mem_closure_of_tendsto hlim hA

lemma tendsto_of_hasBorderRankLe {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} {α : Type*} {l : Filter α} [l.NeBot]
    {r : ℕ} {A : α → ((i : Fin d) → ι i) → F} {T : ((i : Fin d) → ι i) → F}
    (hA : ∀ᶠ a in l, HasBorderRankLe r (A a)) (hlim : Tendsto A l (𝓝 T)) :
    HasBorderRankLe r T :=
  isClosed_closure.mem_of_tendsto hlim hA

lemma HasBorderRankLe.zero {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} :
    HasBorderRankLe 0 (0 : ((i : Fin d) → ι i) → F) :=
  HasCPRankLe.zero.hasBorderRankLe

@[simp] lemma borderRank_zero (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι : Fin d → Type*} :
    borderRank F (0 : ((i : Fin d) → ι i) → F) = 0 :=
  le_antisymm HasBorderRankLe.zero.borderRank_le (zero_le)

lemma HasBorderRankLe.smul {F : Type*} [CommSemiring F] [TopologicalSpace F] [ContinuousMul F]
    {d : ℕ} {ι : Fin d → Type*} {r : ℕ} {T : ((i : Fin d) → ι i) → F}
    (c : F) (hT : HasBorderRankLe r T) : HasBorderRankLe r (c • T) := by
  have hcont : Continuous (fun A : ((i : Fin d) → ι i) → F => c • A) :=
    continuous_pi fun x => continuous_const.mul (continuous_apply x)
  have hmem : c • T ∈ (fun A => c • A) '' closure { A | HasCPRankLe r A } := ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.smul c

lemma borderRank_smul_le (F : Type*) [CommSemiring F] [TopologicalSpace F] [ContinuousMul F]
    {d : ℕ} {ι : Fin d → Type*} (c : F) (T : ((i : Fin d) → ι i) → F) :
    borderRank F (c • T) ≤ borderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.smul c).borderRank_le

lemma HasBorderRankLe.add {F : Type*} [CommSemiring F] [TopologicalSpace F] [ContinuousAdd F]
    {d : ℕ} {ι : Fin d → Type*} {r₁ r₂ : ℕ} {A B : ((i : Fin d) → ι i) → F}
    (hA : HasBorderRankLe r₁ A) (hB : HasBorderRankLe r₂ B) :
    HasBorderRankLe (r₁ + r₂) (A + B) := by
  have hcont : Continuous (fun p : (((i : Fin d) → ι i) → F) × (((i : Fin d) → ι i) → F) =>
      p.1 + p.2) :=
    continuous_pi fun x =>
      ((continuous_apply x).comp continuous_fst).add ((continuous_apply x).comp continuous_snd)
  have hpair : (A, B) ∈ closure ({ X | HasCPRankLe r₁ X } ×ˢ { Y | HasCPRankLe r₂ Y }) := by
    rw [closure_prod_eq]
    exact ⟨hA, hB⟩
  have hmem : A + B ∈ (fun p : _ × _ => p.1 + p.2) ''
      closure ({ X | HasCPRankLe r₁ X } ×ˢ { Y | HasCPRankLe r₂ Y }) :=
    ⟨(A, B), hpair, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩
  exact hX.add hY

lemma borderRank_add_le (F : Type*) [CommSemiring F] [TopologicalSpace F] [ContinuousAdd F]
    {d : ℕ} {ι : Fin d → Type*} (A B : ((i : Fin d) → ι i) → F) :
    borderRank F (A + B) ≤ borderRank F A + borderRank F B := by
  by_cases hA : borderRank F A = ⊤
  · simp [hA]
  · by_cases hB : borderRank F B = ⊤
    · simp [hB]
    · lift borderRank F A to ℕ using hA with r₁ hr₁
      lift borderRank F B to ℕ using hB with r₂ hr₂
      have h1 : HasBorderRankLe r₁ A := borderRank_le_iff_hasBorderRankLe.mp hr₁.ge
      have h2 : HasBorderRankLe r₂ B := borderRank_le_iff_hasBorderRankLe.mp hr₂.ge
      exact_mod_cast (h1.add h2).borderRank_le

lemma HasBorderRankLe.map {F E : Type*} [CommSemiring F] [TopologicalSpace F]
    [CommSemiring E] [TopologicalSpace E] {d : ℕ} {ι : Fin d → Type*}
    (φ : F →+* E) (hφ : Continuous φ) {r : ℕ} {T : ((i : Fin d) → ι i) → F}
    (hT : HasBorderRankLe r T) : HasBorderRankLe r (φ ∘ T) := by
  have hcont : Continuous (fun A : ((i : Fin d) → ι i) → F => φ ∘ A) :=
    continuous_pi fun x => hφ.comp (continuous_apply x)
  have hmem : φ ∘ T ∈ (fun A => φ ∘ A) '' closure { A | HasCPRankLe r A } := ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.map φ

lemma borderRank_map_le {F E : Type*} [CommSemiring F] [TopologicalSpace F]
    [CommSemiring E] [TopologicalSpace E] {d : ℕ} {ι : Fin d → Type*}
    (φ : F →+* E) (hφ : Continuous φ) (T : ((i : Fin d) → ι i) → F) :
    borderRank E (φ ∘ T) ≤ borderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.map φ hφ).borderRank_le

lemma HasSymBorderRankLe.mono {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α : Type*} {r₁ r₂ : ℕ} {T : (Fin d → α) → F}
    (h : r₁ ≤ r₂) (hT : HasSymBorderRankLe r₁ T) : HasSymBorderRankLe r₂ T :=
  closure_mono (fun _ hA => hA.mono h) hT

lemma symBorderRank_le_iff_hasSymBorderRankLe {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α : Type*} {T : (Fin d → α) → F} {r : ℕ} :
    symBorderRank F T ≤ (r : ℕ∞) ↔ HasSymBorderRankLe r T :=
  enat_iInf_le_iff (fun h => HasSymBorderRankLe.mono h) r

lemma HasSymBorderRankLe.symBorderRank_le {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α : Type*} {r : ℕ} {T : (Fin d → α) → F}
    (h : HasSymBorderRankLe r T) : symBorderRank F T ≤ (r : ℕ∞) :=
  symBorderRank_le_iff_hasSymBorderRankLe.mpr h

lemma HasWaringRankLe.hasSymBorderRankLe {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α : Type*} {r : ℕ} {T : (Fin d → α) → F}
    (h : HasWaringRankLe r T) : HasSymBorderRankLe r T :=
  subset_closure h

lemma symBorderRank_le_waringRank (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α : Type*} (T : (Fin d → α) → F) :
    symBorderRank F T ≤ waringRank F T :=
  le_iInf fun _ => le_iInf fun hr => hr.hasSymBorderRankLe.symBorderRank_le

lemma HasSymBorderRankLe.hasBorderRankLe {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α : Type*} {r : ℕ} {T : (Fin d → α) → F}
    (h : HasSymBorderRankLe r T) : HasBorderRankLe r T :=
  closure_mono (fun _ hA => hA.hasCPRankLe) h

lemma borderRank_le_symBorderRank (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α : Type*} (T : (Fin d → α) → F) :
    borderRank F T ≤ symBorderRank F T :=
  le_iInf fun _ => le_iInf fun hr => hr.hasBorderRankLe.borderRank_le

lemma tendsto_hasSymBorderRankLe {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α β : Type*} {l : Filter β} [l.NeBot]
    {r : ℕ} {A : β → (Fin d → α) → F} {T : (Fin d → α) → F}
    (hA : ∀ᶠ a in l, HasWaringRankLe r (A a)) (hlim : Tendsto A l (𝓝 T)) :
    HasSymBorderRankLe r T :=
  mem_closure_of_tendsto hlim hA

lemma tendsto_of_hasSymBorderRankLe {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α β : Type*} {l : Filter β} [l.NeBot]
    {r : ℕ} {A : β → (Fin d → α) → F} {T : (Fin d → α) → F}
    (hA : ∀ᶠ a in l, HasSymBorderRankLe r (A a)) (hlim : Tendsto A l (𝓝 T)) :
    HasSymBorderRankLe r T :=
  isClosed_closure.mem_of_tendsto hlim hA

lemma HasSymBorderRankLe.zero {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α : Type*} :
    HasSymBorderRankLe 0 (0 : (Fin d → α) → F) :=
  HasWaringRankLe.zero.hasSymBorderRankLe

@[simp] lemma symBorderRank_zero (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α : Type*} :
    symBorderRank F (0 : (Fin d → α) → F) = 0 :=
  le_antisymm HasSymBorderRankLe.zero.symBorderRank_le (zero_le)

lemma HasSymBorderRankLe.smul {F : Type*} [CommSemiring F] [TopologicalSpace F] [ContinuousMul F]
    {d : ℕ} {α : Type*} {r : ℕ} {T : (Fin d → α) → F}
    (c : F) (hT : HasSymBorderRankLe r T) : HasSymBorderRankLe r (c • T) := by
  have hcont : Continuous (fun A : (Fin d → α) → F => c • A) :=
    continuous_pi fun x => continuous_const.mul (continuous_apply x)
  have hmem : c • T ∈ (fun A => c • A) '' closure { A | HasWaringRankLe r A } := ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.smul c

lemma symBorderRank_smul_le (F : Type*) [CommSemiring F] [TopologicalSpace F] [ContinuousMul F]
    {d : ℕ} {α : Type*} (c : F) (T : (Fin d → α) → F) :
    symBorderRank F (c • T) ≤ symBorderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.smul c).symBorderRank_le

lemma HasSymBorderRankLe.add {F : Type*} [CommSemiring F] [TopologicalSpace F] [ContinuousAdd F]
    {d : ℕ} {α : Type*} {r₁ r₂ : ℕ} {A B : (Fin d → α) → F}
    (hA : HasSymBorderRankLe r₁ A) (hB : HasSymBorderRankLe r₂ B) :
    HasSymBorderRankLe (r₁ + r₂) (A + B) := by
  have hcont : Continuous (fun p : ((Fin d → α) → F) × ((Fin d → α) → F) => p.1 + p.2) :=
    continuous_pi fun x =>
      ((continuous_apply x).comp continuous_fst).add ((continuous_apply x).comp continuous_snd)
  have hpair : (A, B) ∈ closure ({ X | HasWaringRankLe r₁ X } ×ˢ { Y | HasWaringRankLe r₂ Y }) := by
    rw [closure_prod_eq]
    exact ⟨hA, hB⟩
  have hmem : A + B ∈ (fun p : _ × _ => p.1 + p.2) ''
      closure ({ X | HasWaringRankLe r₁ X } ×ˢ { Y | HasWaringRankLe r₂ Y }) :=
    ⟨(A, B), hpair, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩
  exact hX.add hY

lemma symBorderRank_add_le (F : Type*) [CommSemiring F] [TopologicalSpace F] [ContinuousAdd F]
    {d : ℕ} {α : Type*} (A B : (Fin d → α) → F) :
    symBorderRank F (A + B) ≤ symBorderRank F A + symBorderRank F B := by
  by_cases hA : symBorderRank F A = ⊤
  · simp [hA]
  · by_cases hB : symBorderRank F B = ⊤
    · simp [hB]
    · lift symBorderRank F A to ℕ using hA with r₁ hr₁
      lift symBorderRank F B to ℕ using hB with r₂ hr₂
      have h1 : HasSymBorderRankLe r₁ A := symBorderRank_le_iff_hasSymBorderRankLe.mp hr₁.ge
      have h2 : HasSymBorderRankLe r₂ B := symBorderRank_le_iff_hasSymBorderRankLe.mp hr₂.ge
      exact_mod_cast (h1.add h2).symBorderRank_le

lemma HasSymBorderRankLe.map {F E : Type*} [CommSemiring F] [TopologicalSpace F]
    [CommSemiring E] [TopologicalSpace E] {d : ℕ} {α : Type*}
    (φ : F →+* E) (hφ : Continuous φ) {r : ℕ} {T : (Fin d → α) → F}
    (hT : HasSymBorderRankLe r T) : HasSymBorderRankLe r (φ ∘ T) := by
  have hcont : Continuous (fun A : (Fin d → α) → F => φ ∘ A) :=
    continuous_pi fun x => hφ.comp (continuous_apply x)
  have hmem : φ ∘ T ∈ (fun A => φ ∘ A) '' closure { A | HasWaringRankLe r A } := ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.map φ

lemma symBorderRank_map_le {F E : Type*} [CommSemiring F] [TopologicalSpace F]
    [CommSemiring E] [TopologicalSpace E] {d : ℕ} {α : Type*}
    (φ : F →+* E) (hφ : Continuous φ) (T : (Fin d → α) → F) :
    symBorderRank E (φ ∘ T) ≤ symBorderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.map φ hφ).symBorderRank_le

/-! ### The border-rank chain (`eq:border-chain`) -/

lemma borderRank_complex_le_real {d : ℕ} {ι : Fin d → Type*}
    (T : ((i : Fin d) → ι i) → ℝ) :
    borderRank ℂ (Complex.ofReal ∘ T) ≤ borderRank ℝ T :=
  borderRank_map_le Complex.ofRealHom Complex.continuous_ofReal T

lemma symBorderRank_complex_le_real {d : ℕ} {α : Type*}
    (T : (Fin d → α) → ℝ) :
    symBorderRank ℂ (Complex.ofReal ∘ T) ≤ symBorderRank ℝ T :=
  symBorderRank_map_le Complex.ofRealHom Complex.continuous_ofReal T

/-- Equation `eq:border-chain` of `paper/tensor.tex`: for every real tensor `T`,
`bR_ℂ(T) ≤ bR_ℝ(T) ≤ bR_{S,ℝ}(T)` and `bR_ℂ(T) ≤ bR_{S,ℂ}(T) ≤ bR_{S,ℝ}(T)`. -/
theorem border_chain {d : ℕ} {α : Type*} (T : (Fin d → α) → ℝ) :
    (borderRank ℂ (Complex.ofReal ∘ T) ≤ borderRank ℝ T ∧
     borderRank ℝ T ≤ symBorderRank ℝ T) ∧
    (borderRank ℂ (Complex.ofReal ∘ T) ≤ symBorderRank ℂ (Complex.ofReal ∘ T) ∧
     symBorderRank ℂ (Complex.ofReal ∘ T) ≤ symBorderRank ℝ T) :=
  ⟨⟨borderRank_complex_le_real T, borderRank_le_symBorderRank ℝ T⟩,
   ⟨borderRank_le_symBorderRank ℂ (Complex.ofReal ∘ T), symBorderRank_complex_le_real T⟩⟩

/-- When a lower bound on `bR_ℂ(T)` matches an upper bound on `bR_{S,ℝ}(T)`, all four border
ranks coincide. -/
theorem border_chain_eq {d : ℕ} {α : Type*} {T : (Fin d → α) → ℝ} {r : ℕ∞}
    (hlb : r ≤ borderRank ℂ (Complex.ofReal ∘ T))
    (hub : symBorderRank ℝ T ≤ r) :
    borderRank ℂ (Complex.ofReal ∘ T) = r ∧
    borderRank ℝ T = r ∧
    symBorderRank ℂ (Complex.ofReal ∘ T) = r ∧
    symBorderRank ℝ T = r := by
  have ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := border_chain T
  exact ⟨le_antisymm (h1.trans (h2.trans hub)) hlb,
         le_antisymm (h2.trans hub) (hlb.trans h1),
         le_antisymm (h4.trans hub) (hlb.trans h3),
         le_antisymm hub (hlb.trans (h1.trans h2))⟩

end RankDefs

/-! ## Section 4: Monotonicity under linear maps, restrictions, zero-extensions, and groupings -/

section Monotonicity

/-- Pullback (coordinate restriction/reindexing) of a tensor along maps `f i : κ i → ι i`. -/
def restrictAxes {F : Type*} {d : ℕ} {ι κ : Fin d → Type*}
    (f : (i : Fin d) → κ i → ι i) (T : ((i : Fin d) → ι i) → F) :
    ((i : Fin d) → κ i) → F :=
  fun y => T (fun i => f i (y i))

/-- Symmetric pullback of a homogeneous tensor along `f : β → α`. -/
def restrictSymAxes {F : Type*} {d : ℕ} {α β : Type*}
    (f : β → α) (T : (Fin d → α) → F) : (Fin d → β) → F :=
  fun y => T (f ∘ y)

lemma HasCPRankLe.restrictAxes {F : Type*} [CommSemiring F] {d : ℕ} {ι κ : Fin d → Type*}
    (f : (i : Fin d) → κ i → ι i) {r : ℕ} {T : ((i : Fin d) → ι i) → F}
    (hT : HasCPRankLe r T) : HasCPRankLe r (LatticeBall.restrictAxes f T) := by
  rcases hT with ⟨w, v, hT⟩
  exact ⟨w, fun s i a => v s i (f i a), fun y => hT (fun i => f i (y i))⟩

lemma cpRank_restrictAxes_le (F : Type*) [CommSemiring F] {d : ℕ} {ι κ : Fin d → Type*}
    (f : (i : Fin d) → κ i → ι i) (T : ((i : Fin d) → ι i) → F) :
    cpRank F (restrictAxes f T) ≤ cpRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.restrictAxes f).cpRank_le

lemma HasBorderRankLe.restrictAxes {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι κ : Fin d → Type*} (f : (i : Fin d) → κ i → ι i)
    {r : ℕ} {T : ((i : Fin d) → ι i) → F} (hT : HasBorderRankLe r T) :
    HasBorderRankLe r (LatticeBall.restrictAxes f T) := by
  have hcont : Continuous (LatticeBall.restrictAxes (F := F) f) :=
    continuous_pi fun y => continuous_apply (fun i => f i (y i))
  have hmem : LatticeBall.restrictAxes f T ∈
      LatticeBall.restrictAxes f '' closure { A | HasCPRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.restrictAxes f

lemma borderRank_restrictAxes_le (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι κ : Fin d → Type*} (f : (i : Fin d) → κ i → ι i)
    (T : ((i : Fin d) → ι i) → F) :
    borderRank F (restrictAxes f T) ≤ borderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.restrictAxes f).borderRank_le

lemma HasWaringRankLe.restrictSymAxes {F : Type*} [CommSemiring F] {d : ℕ} {α β : Type*}
    (f : β → α) {r : ℕ} {T : (Fin d → α) → F} (hT : HasWaringRankLe r T) :
    HasWaringRankLe r (LatticeBall.restrictSymAxes f T) := by
  rcases hT with ⟨w, v, hT⟩
  exact ⟨w, fun s b => v s (f b), fun y => hT (f ∘ y)⟩

lemma waringRank_restrictSymAxes_le (F : Type*) [CommSemiring F] {d : ℕ} {α β : Type*}
    (f : β → α) (T : (Fin d → α) → F) :
    waringRank F (restrictSymAxes f T) ≤ waringRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.restrictSymAxes f).waringRank_le

lemma HasSymBorderRankLe.restrictSymAxes {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α β : Type*} (f : β → α) {r : ℕ} {T : (Fin d → α) → F}
    (hT : HasSymBorderRankLe r T) : HasSymBorderRankLe r (LatticeBall.restrictSymAxes f T) := by
  have hcont : Continuous (LatticeBall.restrictSymAxes (F := F) (d := d) f) :=
    continuous_pi fun y => continuous_apply (f ∘ y)
  have hmem : LatticeBall.restrictSymAxes f T ∈
      LatticeBall.restrictSymAxes f '' closure { A | HasWaringRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.restrictSymAxes f

lemma symBorderRank_restrictSymAxes_le (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α β : Type*} (f : β → α) (T : (Fin d → α) → F) :
    symBorderRank F (restrictSymAxes f T) ≤ symBorderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.restrictSymAxes f).symBorderRank_le

lemma flatteningRank_restrictAxes_le (F : Type*) [CommSemiring F] [StrongRankCondition F]
    {d : ℕ} {ι κ : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    (f : (i : Fin d) → κ i → ι i) (S : Finset (Fin d)) (T : ((i : Fin d) → ι i) → F) :
    flatteningRank F S (restrictAxes f T) ≤ flatteningRank F S T := by
  let rMap : ((i : S) → κ i.1) → ((i : S) → ι i.1) := fun y i => f i.1 (y i)
  let cMap : ((i : (Sᶜ : Finset (Fin d))) → κ i.1) → ((i : (Sᶜ : Finset (Fin d))) → ι i.1) :=
    fun y i => f i.1 (y i)
  have hmat : flattening S (restrictAxes f T) = (flattening S T).submatrix rMap cMap := by
    ext x y
    simp only [flattening, restrictAxes, Matrix.submatrix_apply]
    congr 1
    funext i
    by_cases h : i ∈ S <;> simp [splitCombine, h, rMap, cMap]
  unfold flatteningRank
  rw [hmat]
  exact Matrix.rank_submatrix_le (flattening S T) rMap cMap

lemma cutFlatteningRank_restrictAxes_le (F : Type*) [CommSemiring F] [StrongRankCondition F]
    {d k : ℕ} {ι κ : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    (f : (i : Fin d) → κ i → ι i) (hk : k ≤ d) (T : ((i : Fin d) → ι i) → F) :
    cutFlatteningRank F hk (restrictAxes f T) ≤ cutFlatteningRank F hk T := by
  rw [cutFlatteningRank_eq_flatteningRank, cutFlatteningRank_eq_flatteningRank]
  exact flatteningRank_restrictAxes_le F f (cutSet k) T

/-- Multilinear action of axis linear maps `M i : κ i → ι i → F` on a tensor `T`. -/
def multilinearMap {F : Type*} [CommSemiring F] {d : ℕ} {ι κ : Fin d → Type*}
    [∀ i, Fintype (ι i)] (M : (i : Fin d) → κ i → ι i → F)
    (T : ((i : Fin d) → ι i) → F) : ((i : Fin d) → κ i) → F :=
  fun y => ∑ x : (i : Fin d) → ι i, (∏ i : Fin d, M i (y i) (x i)) * T x

/-- Symmetric multilinear action applying the same linear map `L : β → α → F` to every axis. -/
def symMultilinearMap {F : Type*} [CommSemiring F] {d : ℕ} {α β : Type*} [Fintype α]
    (L : β → α → F) (T : (Fin d → α) → F) : (Fin d → β) → F :=
  multilinearMap (fun _ => L) T

lemma continuous_multilinearMap {F : Type*} [CommSemiring F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousMul F] {d : ℕ} {ι κ : Fin d → Type*} [∀ i, Fintype (ι i)]
    (M : (i : Fin d) → κ i → ι i → F) :
    Continuous (multilinearMap M) :=
  continuous_pi fun _ =>
    continuous_finsetSum Finset.univ fun x _ =>
      continuous_const.mul (continuous_apply x)

lemma HasCPRankLe.multilinearMap {F : Type*} [CommSemiring F] {d : ℕ} {ι κ : Fin d → Type*}
    [∀ i, Fintype (ι i)] (M : (i : Fin d) → κ i → ι i → F)
    {r : ℕ} {T : ((i : Fin d) → ι i) → F} (hT : HasCPRankLe r T) :
    HasCPRankLe r (LatticeBall.multilinearMap M T) := by
  rcases hT with ⟨w, v, hT⟩
  refine ⟨w, fun s i b => ∑ a : ι i, M i b a * v s i a, fun y => ?_⟩
  simp only [LatticeBall.multilinearMap, hT]
  calc ∑ x : (i : Fin d) → ι i,
        (∏ i : Fin d, M i (y i) (x i)) * ∑ s : Fin r, w s * ∏ i : Fin d, v s i (x i)
      = ∑ x : (i : Fin d) → ι i, ∑ s : Fin r,
          w s * ((∏ i : Fin d, M i (y i) (x i)) * ∏ i : Fin d, v s i (x i)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s : Fin r, w s * ∑ x : (i : Fin d) → ι i,
          ∏ i : Fin d, (M i (y i) (x i) * v s i (x i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.prod_mul_distrib]
    _ = ∑ s : Fin r, w s * ∏ i : Fin d, ∑ a : ι i, M i (y i) a * v s i a := by
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        symm
        exact Fintype.prod_sum (fun i a => M i (y i) a * v s i a)

lemma cpRank_linearMap_le (F : Type*) [CommSemiring F] {d : ℕ} {ι κ : Fin d → Type*}
    [∀ i, Fintype (ι i)] (M : (i : Fin d) → κ i → ι i → F)
    (T : ((i : Fin d) → ι i) → F) :
    cpRank F (multilinearMap M T) ≤ cpRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.multilinearMap M).cpRank_le

lemma HasBorderRankLe.multilinearMap {F : Type*} [CommSemiring F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousMul F] {d : ℕ} {ι κ : Fin d → Type*} [∀ i, Fintype (ι i)]
    (M : (i : Fin d) → κ i → ι i → F) {r : ℕ} {T : ((i : Fin d) → ι i) → F}
    (hT : HasBorderRankLe r T) : HasBorderRankLe r (LatticeBall.multilinearMap M T) := by
  have hmem : LatticeBall.multilinearMap M T ∈
      LatticeBall.multilinearMap M '' closure { A | HasCPRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_multilinearMap M) hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.multilinearMap M

lemma borderRank_linearMap_le (F : Type*) [CommSemiring F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousMul F] {d : ℕ} {ι κ : Fin d → Type*} [∀ i, Fintype (ι i)]
    (M : (i : Fin d) → κ i → ι i → F) (T : ((i : Fin d) → ι i) → F) :
    borderRank F (multilinearMap M T) ≤ borderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.multilinearMap M).borderRank_le

lemma HasWaringRankLe.symMultilinearMap {F : Type*} [CommSemiring F] {d : ℕ} {α β : Type*}
    [Fintype α] (L : β → α → F) {r : ℕ} {T : (Fin d → α) → F} (hT : HasWaringRankLe r T) :
    HasWaringRankLe r (LatticeBall.symMultilinearMap L T) := by
  rcases hT with ⟨w, v, hT⟩
  refine ⟨w, fun s b => ∑ a : α, L b a * v s a, fun y => ?_⟩
  simp only [LatticeBall.symMultilinearMap, LatticeBall.multilinearMap, hT]
  calc ∑ x : Fin d → α,
        (∏ i : Fin d, L (y i) (x i)) * ∑ s : Fin r, w s * ∏ i : Fin d, v s (x i)
      = ∑ x : Fin d → α, ∑ s : Fin r,
          w s * ((∏ i : Fin d, L (y i) (x i)) * ∏ i : Fin d, v s (x i)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s : Fin r, w s * ∑ x : Fin d → α, ∏ i : Fin d, (L (y i) (x i) * v s (x i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.prod_mul_distrib]
    _ = ∑ s : Fin r, w s * ∏ i : Fin d, ∑ a : α, L (y i) a * v s a := by
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        symm
        exact Fintype.prod_sum (fun i a => L (y i) a * v s a)

lemma waringRank_linearMap_le (F : Type*) [CommSemiring F] {d : ℕ} {α β : Type*} [Fintype α]
    (L : β → α → F) (T : (Fin d → α) → F) :
    waringRank F (symMultilinearMap L T) ≤ waringRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.symMultilinearMap L).waringRank_le

lemma HasSymBorderRankLe.symMultilinearMap {F : Type*} [CommSemiring F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousMul F] {d : ℕ} {α β : Type*} [Fintype α]
    (L : β → α → F) {r : ℕ} {T : (Fin d → α) → F} (hT : HasSymBorderRankLe r T) :
    HasSymBorderRankLe r (LatticeBall.symMultilinearMap L T) := by
  have hmem : LatticeBall.symMultilinearMap L T ∈
      LatticeBall.symMultilinearMap L '' closure { A | HasWaringRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_
    (image_closure_subset_closure_image (continuous_multilinearMap (fun _ => L)) hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.symMultilinearMap L

lemma symBorderRank_linearMap_le (F : Type*) [CommSemiring F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousMul F] {d : ℕ} {α β : Type*} [Fintype α]
    (L : β → α → F) (T : (Fin d → α) → F) :
    symBorderRank F (symMultilinearMap L T) ≤ symBorderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.symMultilinearMap L).symBorderRank_le

lemma flatteningRank_linearMap_le (F : Type*) [CommSemiring F] [StrongRankCondition F]
    {d : ℕ} {ι κ : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    (M : (i : Fin d) → κ i → ι i → F) (S : Finset (Fin d))
    (T : ((i : Fin d) → ι i) → F) :
    flatteningRank F S (multilinearMap M T) ≤ flatteningRank F S T := by
  let ML : Matrix ((i : S) → κ i.1) ((i : S) → ι i.1) F :=
    fun y x => ∏ i : S, M i.1 (y i) (x i)
  let MR : Matrix ((i : (Sᶜ : Finset (Fin d))) → ι i.1)
      ((i : (Sᶜ : Finset (Fin d))) → κ i.1) F :=
    fun x y => ∏ i : (Sᶜ : Finset (Fin d)), M i.1 (y i) (x i)
  have hmat : flattening S (multilinearMap M T) = ML * flattening S T * MR := by
    ext y₁ y₂
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [flattening, multilinearMap, ML, MR]
    rw [← Equiv.sum_comp (splitEquiv S)]
    rw [Fintype.sum_prod_type]
    calc ∑ x₁ : (i : S) → ι i.1, ∑ x₂ : (i : (Sᶜ : Finset (Fin d))) → ι i.1,
          (∏ i : Fin d, M i (splitCombine S y₁ y₂ i) (splitCombine S x₁ x₂ i)) *
            T (splitCombine S x₁ x₂)
        = ∑ x₁ : (i : S) → ι i.1, ∑ x₂ : (i : (Sᶜ : Finset (Fin d))) → ι i.1,
            (∏ i : S, M i.1 (y₁ i) (x₁ i)) * T (splitCombine S x₁ x₂) *
              (∏ i : (Sᶜ : Finset (Fin d)), M i.1 (y₂ i) (x₂ i)) := by
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          have hprod : (∏ i : Fin d, M i (splitCombine S y₁ y₂ i) (splitCombine S x₁ x₂ i)) =
              (∏ i : S, M i.1 (y₁ i) (x₁ i)) *
                (∏ i : (Sᶜ : Finset (Fin d)), M i.1 (y₂ i) (x₂ i)) := by
            rw [← Finset.prod_mul_prod_compl S
              (fun i => M i (splitCombine S y₁ y₂ i) (splitCombine S x₁ x₂ i))]
            congr 1
            · rw [← Finset.prod_coe_sort S]
              refine Finset.prod_congr rfl fun i _ => ?_
              simp [splitCombine, i.2]
            · rw [← Finset.prod_coe_sort Sᶜ]
              refine Finset.prod_congr rfl fun i _ => ?_
              simp [splitCombine, Finset.mem_compl.mp i.2]
          rw [hprod]
          ring
      _ = ∑ x₂ : (i : (Sᶜ : Finset (Fin d))) → ι i.1,
            (∑ x₁ : (i : S) → ι i.1,
              (∏ i : S, M i.1 (y₁ i) (x₁ i)) * T (splitCombine S x₁ x₂)) *
              (∏ i : (Sᶜ : Finset (Fin d)), M i.1 (y₂ i) (x₂ i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_mul]
  unfold flatteningRank
  rw [hmat]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma cutFlatteningRank_linearMap_le (F : Type*) [CommSemiring F] [StrongRankCondition F]
    {d k : ℕ} {ι κ : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    (M : (i : Fin d) → κ i → ι i → F) (hk : k ≤ d)
    (T : ((i : Fin d) → ι i) → F) :
    cutFlatteningRank F hk (multilinearMap M T) ≤ cutFlatteningRank F hk T := by
  rw [cutFlatteningRank_eq_flatteningRank, cutFlatteningRank_eq_flatteningRank]
  exact flatteningRank_linearMap_le F M (cutSet k) T

/-! ### Zero-padding along injective coordinate maps -/

/-- Extend a tensor by zero outside the image of injective coordinate maps `f i : ι i ↪ κ i`. -/
noncomputable def zeroExtendAxes {F : Type*} [Zero F] {d : ℕ} {ι κ : Fin d → Type*}
    (f : (i : Fin d) → ι i → κ i) (T : ((i : Fin d) → ι i) → F) :
    ((i : Fin d) → κ i) → F := by
  classical
  exact fun y =>
    if h : ∀ i : Fin d, ∃ a : ι i, f i a = y i then
      T (fun i => Classical.choose (h i))
    else 0

lemma zeroExtendAxes_apply_map {F : Type*} [Zero F] {d : ℕ} {ι κ : Fin d → Type*}
    {f : (i : Fin d) → ι i → κ i} (hf : ∀ i, Function.Injective (f i))
    (T : ((i : Fin d) → ι i) → F) (x : (i : Fin d) → ι i) :
    zeroExtendAxes f T (fun i => f i (x i)) = T x := by
  classical
  have h : ∀ i : Fin d, ∃ a : ι i, f i a = f i (x i) := fun i => ⟨x i, rfl⟩
  simp only [zeroExtendAxes, dif_pos h]
  congr 1
  funext i
  exact hf i (Classical.choose_spec (h i))

lemma restrictAxes_zeroExtendAxes {F : Type*} [Zero F] {d : ℕ} {ι κ : Fin d → Type*}
    {f : (i : Fin d) → ι i → κ i} (hf : ∀ i, Function.Injective (f i))
    (T : ((i : Fin d) → ι i) → F) :
    restrictAxes f (zeroExtendAxes f T) = T := by
  funext x
  exact zeroExtendAxes_apply_map hf T x

lemma HasCPRankLe.zeroExtendAxes {F : Type*} [CommSemiring F] {d : ℕ} {ι κ : Fin d → Type*}
    {f : (i : Fin d) → ι i → κ i}
    {r : ℕ} {T : ((i : Fin d) → ι i) → F} (hT : HasCPRankLe r T) :
    HasCPRankLe r (LatticeBall.zeroExtendAxes f T) := by
  classical
  rcases hT with ⟨w, v, hT⟩
  refine ⟨w, fun s i b => if hb : ∃ a : ι i, f i a = b then v s i (Classical.choose hb) else 0,
    fun y => ?_⟩
  by_cases hy : ∀ i : Fin d, ∃ a : ι i, f i a = y i
  · simp only [LatticeBall.zeroExtendAxes, dif_pos hy, hT]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [dif_pos (hy i)]
  · simp only [LatticeBall.zeroExtendAxes, dif_neg hy]
    push Not at hy
    rcases hy with ⟨i₀, hi₀⟩
    have hnot : ¬ ∃ a : ι i₀, f i₀ a = y i₀ := by
      rintro ⟨a, ha⟩
      exact hi₀ a ha
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hnot]), mul_zero]

lemma continuous_zeroExtendAxes {F : Type*} [Zero F] [TopologicalSpace F]
    {d : ℕ} {ι κ : Fin d → Type*} (f : (i : Fin d) → ι i → κ i) :
    Continuous (zeroExtendAxes (F := F) f) := by
  classical
  refine continuous_pi fun y => ?_
  by_cases hy : ∀ i : Fin d, ∃ a : ι i, f i a = y i
  · simp only [zeroExtendAxes, dif_pos hy]
    exact continuous_apply _
  · simp only [zeroExtendAxes, dif_neg hy]
    exact continuous_const

lemma HasBorderRankLe.zeroExtendAxes {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι κ : Fin d → Type*} {f : (i : Fin d) → ι i → κ i}
    {r : ℕ} {T : ((i : Fin d) → ι i) → F}
    (hT : HasBorderRankLe r T) : HasBorderRankLe r (LatticeBall.zeroExtendAxes f T) := by
  have hmem : LatticeBall.zeroExtendAxes f T ∈
      LatticeBall.zeroExtendAxes f '' closure { A | HasCPRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_zeroExtendAxes f) hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.zeroExtendAxes

lemma cpRank_zeroExtendAxes (F : Type*) [CommSemiring F] {d : ℕ} {ι κ : Fin d → Type*}
    {f : (i : Fin d) → ι i → κ i} (hf : ∀ i, Function.Injective (f i))
    (T : ((i : Fin d) → ι i) → F) :
    cpRank F (zeroExtendAxes f T) = cpRank F T := by
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun hr => hr.zeroExtendAxes.cpRank_le
  · conv_lhs => rw [← restrictAxes_zeroExtendAxes hf T]
    exact cpRank_restrictAxes_le F f (zeroExtendAxes f T)

lemma borderRank_zeroExtendAxes (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {ι κ : Fin d → Type*} {f : (i : Fin d) → ι i → κ i}
    (hf : ∀ i, Function.Injective (f i)) (T : ((i : Fin d) → ι i) → F) :
    borderRank F (zeroExtendAxes f T) = borderRank F T := by
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun hr => hr.zeroExtendAxes.borderRank_le
  · conv_lhs => rw [← restrictAxes_zeroExtendAxes hf T]
    exact borderRank_restrictAxes_le F f (zeroExtendAxes f T)

lemma HasWaringRankLe.zeroExtendSymAxes {F : Type*} [CommSemiring F] {d : ℕ} {α β : Type*}
    {f : α → β} {r : ℕ} {T : (Fin d → α) → F}
    (hT : HasWaringRankLe r T) : HasWaringRankLe r (zeroExtendAxes (fun _ => f) T) := by
  classical
  rcases hT with ⟨w, v, hT⟩
  refine ⟨w, fun s b => if hb : ∃ a : α, f a = b then v s (Classical.choose hb) else 0,
    fun y => ?_⟩
  by_cases hy : ∀ i : Fin d, ∃ a : α, f a = y i
  · simp only [zeroExtendAxes, dif_pos hy, hT]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [dif_pos (hy i)]
  · simp only [zeroExtendAxes, dif_neg hy]
    push Not at hy
    rcases hy with ⟨i₀, hi₀⟩
    have hnot : ¬ ∃ a : α, f a = y i₀ := by
      rintro ⟨a, ha⟩
      exact hi₀ a ha
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hnot]), mul_zero]

lemma HasSymBorderRankLe.zeroExtendSymAxes {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α β : Type*} {f : α → β}
    {r : ℕ} {T : (Fin d → α) → F} (hT : HasSymBorderRankLe r T) :
    HasSymBorderRankLe r (zeroExtendAxes (fun _ => f) T) := by
  have hmem : zeroExtendAxes (fun _ => f) T ∈
      zeroExtendAxes (fun _ => f) '' closure { A | HasWaringRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_
    (image_closure_subset_closure_image (continuous_zeroExtendAxes (fun _ => f)) hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.zeroExtendSymAxes

lemma waringRank_zeroExtendSymAxes (F : Type*) [CommSemiring F] {d : ℕ} {α β : Type*}
    {f : α → β} (hf : Function.Injective f) (T : (Fin d → α) → F) :
    waringRank F (zeroExtendAxes (fun _ => f) T) = waringRank F T := by
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun hr => hr.zeroExtendSymAxes.waringRank_le
  · have hres : restrictSymAxes f (zeroExtendAxes (fun _ => f) T) = T :=
      restrictAxes_zeroExtendAxes (fun _ => hf) T
    conv_lhs => rw [← hres]
    exact waringRank_restrictSymAxes_le F f (zeroExtendAxes (fun _ => f) T)

lemma symBorderRank_zeroExtendSymAxes (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d : ℕ} {α β : Type*} {f : α → β} (hf : Function.Injective f) (T : (Fin d → α) → F) :
    symBorderRank F (zeroExtendAxes (fun _ => f) T) = symBorderRank F T := by
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun hr => hr.zeroExtendSymAxes.symBorderRank_le
  · have hres : restrictSymAxes f (zeroExtendAxes (fun _ => f) T) = T :=
      restrictAxes_zeroExtendAxes (fun _ => hf) T
    conv_lhs => rw [← hres]
    exact symBorderRank_restrictSymAxes_le F f (zeroExtendAxes (fun _ => f) T)

lemma flatteningRank_zeroExtendAxes (F : Type*) [CommSemiring F] [StrongRankCondition F]
    {d : ℕ} {ι κ : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    {f : (i : Fin d) → ι i → κ i} (hf : ∀ i, Function.Injective (f i))
    (S : Finset (Fin d)) (T : ((i : Fin d) → ι i) → F) :
    flatteningRank F S (zeroExtendAxes f T) = flatteningRank F S T := by
  classical
  apply le_antisymm
  · let M : (i : Fin d) → κ i → ι i → F := fun i b a => if f i a = b then 1 else 0
    have hmul : multilinearMap M T = zeroExtendAxes f T := by
      funext y
      simp only [multilinearMap, M]
      by_cases hy : ∀ i : Fin d, ∃ a : ι i, f i a = y i
      · simp only [zeroExtendAxes, dif_pos hy]
        let x₀ : (i : Fin d) → ι i := fun i => Classical.choose (hy i)
        rw [Finset.sum_eq_single x₀]
        · have h1 : (∏ i : Fin d, if f i (x₀ i) = y i then (1 : F) else 0) = 1 :=
            Finset.prod_eq_one fun i _ => by simp [x₀, Classical.choose_spec (hy i)]
          rw [h1, one_mul]
        · intro x _ hx
          have hex : ∃ i, x i ≠ x₀ i := by
            by_contra hall; push Not at hall; exact hx (funext hall)
          rcases hex with ⟨i, hi⟩
          have hne : f i (x i) ≠ y i := by
            intro heq
            exact hi (hf i (heq.trans (Classical.choose_spec (hy i)).symm))
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hne]), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [zeroExtendAxes, dif_neg hy]
        push Not at hy
        rcases hy with ⟨i₀, hi₀⟩
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀ (x i₀)]), zero_mul]
    rw [← hmul]
    exact flatteningRank_linearMap_le F M S T
  · conv_lhs => rw [← restrictAxes_zeroExtendAxes hf T]
    exact flatteningRank_restrictAxes_le F f S (zeroExtendAxes f T)

lemma cutFlatteningRank_zeroExtendAxes (F : Type*) [CommSemiring F] [StrongRankCondition F]
    {d k : ℕ} {ι κ : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    {f : (i : Fin d) → ι i → κ i} (hf : ∀ i, Function.Injective (f i))
    (hk : k ≤ d) (T : ((i : Fin d) → ι i) → F) :
    cutFlatteningRank F hk (zeroExtendAxes f T) = cutFlatteningRank F hk T := by
  rw [cutFlatteningRank_eq_flatteningRank, cutFlatteningRank_eq_flatteningRank]
  exact flatteningRank_zeroExtendAxes F hf (cutSet k) T

/-! ### Axis groupings (general, 2-way, and 3-way) -/

/-- Bundle the `d` axes of `T` into `m` blocks according to `g : Fin d → Fin m`. -/
def groupAxes {F : Type*} {d m : ℕ} {ι : Fin d → Type*} (g : Fin d → Fin m)
    (T : ((i : Fin d) → ι i) → F) :
    ((b : Fin m) → ((i : { i : Fin d // g i = b }) → ι i.1)) → F :=
  fun y => T (fun i => y (g i) ⟨i, rfl⟩)

lemma HasCPRankLe.groupAxes {F : Type*} [CommSemiring F] {d m : ℕ} {ι : Fin d → Type*}
    (g : Fin d → Fin m) {r : ℕ} {T : ((i : Fin d) → ι i) → F}
    (hT : HasCPRankLe r T) : HasCPRankLe r (LatticeBall.groupAxes g T) := by
  rcases hT with ⟨w, v, hT⟩
  refine ⟨w, fun s b z => ∏ i : { i : Fin d // g i = b }, v s i.1 (z i), fun y => ?_⟩
  simp only [LatticeBall.groupAxes, hT]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [← Fintype.prod_fiberwise g (fun i => v s i (y (g i) ⟨i, rfl⟩))]
  refine Finset.prod_congr rfl fun b _ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i with
  | mk j hj =>
    subst hj
    rfl

lemma cpRank_groupAxes_le (F : Type*) [CommSemiring F] {d m : ℕ} {ι : Fin d → Type*}
    (g : Fin d → Fin m) (T : ((i : Fin d) → ι i) → F) :
    cpRank F (groupAxes g T) ≤ cpRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.groupAxes g).cpRank_le

lemma HasBorderRankLe.groupAxes {F : Type*} [CommSemiring F] [TopologicalSpace F]
    {d m : ℕ} {ι : Fin d → Type*} (g : Fin d → Fin m)
    {r : ℕ} {T : ((i : Fin d) → ι i) → F} (hT : HasBorderRankLe r T) :
    HasBorderRankLe r (LatticeBall.groupAxes g T) := by
  have hcont : Continuous (LatticeBall.groupAxes (F := F) (ι := ι) g) :=
    continuous_pi fun y => continuous_apply (fun i => y (g i) ⟨i, rfl⟩)
  have hmem : LatticeBall.groupAxes g T ∈
      LatticeBall.groupAxes g '' closure { A | HasCPRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.groupAxes g

lemma borderRank_groupAxes_le (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d m : ℕ} {ι : Fin d → Type*} (g : Fin d → Fin m)
    (T : ((i : Fin d) → ι i) → F) :
    borderRank F (groupAxes g T) ≤ borderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.groupAxes g).borderRank_le

/-- Two-axis type family indexed by `Fin 2`. -/
def pairAxis.{u} (A B : Type u) : Fin 2 → Type u
  | 0 => A
  | 1 => B

/-- View a matrix `M : Matrix A B F` as a 2-way tensor on `pairAxis A B`. -/
def ofMatrix.{u, v} {A B : Type u} {F : Type v} (M : Matrix A B F) :
    ((i : Fin 2) → pairAxis A B i) → F :=
  fun x => M (x 0) (x 1)

/-- Three-axis type family indexed by `Fin 3`. -/
def triAxis.{u} (A B C : Type u) : Fin 3 → Type u
  | 0 => A
  | 1 => B
  | 2 => C

/-- View a 3-way array `M : A → B → C → F` as a 3-way tensor on `triAxis A B C`. -/
def ofTri.{u, v} {A B C : Type u} {F : Type v} (M : A → B → C → F) :
    ((i : Fin 3) → triAxis A B C i) → F :=
  fun x => M (x 0) (x 1) (x 2)

/-- Combine tuples on `Fin a` and `Fin b` into a tuple on `Fin d` given `a + b = d`. -/
def combine2 {α : Type*} {a b d : ℕ} (h : a + b = d)
    (x : Fin a → α) (y : Fin b → α) : Fin d → α :=
  fun i =>
    if hi : i.val < a then x ⟨i.val, hi⟩
    else y ⟨i.val - a, by omega⟩

/-- Concrete 2-way grouping `a : b` (`a + b = d`) of a homogeneous tensor `T : (Fin d → α) → F`. -/
def group2 {α F : Type*} {a b d : ℕ} (h : a + b = d) (T : (Fin d → α) → F) :
    ((i : Fin 2) → pairAxis (Fin a → α) (Fin b → α) i) → F :=
  ofMatrix (fun x y => T (combine2 h x y))

/-- Combine tuples on `Fin a`, `Fin b`, and `Fin c` into a tuple on `Fin d` given `a + b + c = d`. -/
def combine3 {α : Type*} {a b c d : ℕ} (h : a + b + c = d)
    (x : Fin a → α) (y : Fin b → α) (z : Fin c → α) : Fin d → α :=
  fun i =>
    if hi : i.val < a then x ⟨i.val, hi⟩
    else if hj : i.val < a + b then y ⟨i.val - a, by omega⟩
    else z ⟨i.val - (a + b), by omega⟩

/-- Concrete 3-way grouping `a : b : c` (`a + b + c = d`) of a homogeneous tensor
`T : (Fin d → α) → F`. -/
def group3 {α F : Type*} {a b c d : ℕ} (h : a + b + c = d) (T : (Fin d → α) → F) :
    ((i : Fin 3) → triAxis (Fin a → α) (Fin b → α) (Fin c → α) i) → F :=
  ofTri (fun x y z => T (combine3 h x y z))

/-- Concrete `1 : b : c` (`1 + b + c = d`) grouping with a single unbundled first axis `α`
(e.g. `1:3:3` in `d = 7` or `1:2:2` in `d = 5`). -/
def group1bc {α F : Type*} {b c d : ℕ} (h : 1 + b + c = d) (T : (Fin d → α) → F) :
    ((i : Fin 3) → triAxis α (Fin b → α) (Fin c → α) i) → F :=
  ofTri (fun a y z => T (combine3 h (fun _ => a) y z))

lemma HasCPRankLe.group2 {α F : Type*} [CommSemiring F] {a b d : ℕ} (h : a + b = d)
    {r : ℕ} {T : (Fin d → α) → F} (hT : HasCPRankLe r T) :
    HasCPRankLe r (LatticeBall.group2 h T) := by
  let g : Fin d → Fin 2 := fun i => if i.val < a then 0 else 1
  let f : (j : Fin 2) → pairAxis (Fin a → α) (Fin b → α) j →
      ({ i : Fin d // g i = j } → α)
    | 0, x, i => x ⟨i.1.val, by
        have hg := i.2
        dsimp [g] at hg
        by_contra hnot
        simp [hnot] at hg⟩
    | 1, y, i => y ⟨i.1.val - a, by
        have hg := i.2
        have hd := i.1.isLt
        dsimp [g] at hg
        by_cases hlt : i.1.val < a
        · simp [hlt] at hg
        · omega⟩
  have heq : LatticeBall.group2 h T = LatticeBall.restrictAxes f (LatticeBall.groupAxes g T) := by
    funext p
    simp only [LatticeBall.group2, ofMatrix, LatticeBall.restrictAxes, LatticeBall.groupAxes]
    congr 1
    funext i
    have hstep : ∀ (j : Fin 2) (hj : g i = j),
        f (g i) (p (g i)) ⟨i, rfl⟩ = f j (p j) ⟨i, hj⟩ := by
      rintro j rfl
      rfl
    by_cases hi : i.val < a
    · have hg : g i = 0 := by simp [g, hi]
      simp only [combine2, hi, ↓reduceDIte]
      rw [hstep 0 hg]
    · have hg : g i = 1 := by simp [g, hi]
      simp only [combine2, hi, ↓reduceDIte]
      rw [hstep 1 hg]
  rw [heq]
  exact (hT.groupAxes g).restrictAxes f

lemma cpRank_group2_le (F : Type*) [CommSemiring F] {α : Type*} {a b d : ℕ} (h : a + b = d)
    (T : (Fin d → α) → F) :
    cpRank F (group2 h T) ≤ cpRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.group2 h).cpRank_le

lemma HasBorderRankLe.group2 {α F : Type*} [CommSemiring F] [TopologicalSpace F]
    {a b d : ℕ} (h : a + b = d) {r : ℕ} {T : (Fin d → α) → F}
    (hT : HasBorderRankLe r T) : HasBorderRankLe r (LatticeBall.group2 h T) := by
  have hcont : Continuous (LatticeBall.group2 (α := α) (F := F) h) :=
    continuous_pi fun p => continuous_apply (combine2 h (p 0) (p 1))
  have hmem : LatticeBall.group2 h T ∈
      LatticeBall.group2 h '' closure { A | HasCPRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.group2 h

lemma borderRank_group2_le (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {α : Type*} {a b d : ℕ} (h : a + b = d) (T : (Fin d → α) → F) :
    borderRank F (group2 h T) ≤ borderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.group2 h).borderRank_le

lemma HasCPRankLe.group3 {α F : Type*} [CommSemiring F] {a b c d : ℕ} (h : a + b + c = d)
    {r : ℕ} {T : (Fin d → α) → F} (hT : HasCPRankLe r T) :
    HasCPRankLe r (LatticeBall.group3 h T) := by
  let g : Fin d → Fin 3 := fun i =>
    if i.val < a then 0 else if i.val < a + b then 1 else 2
  let f : (j : Fin 3) → triAxis (Fin a → α) (Fin b → α) (Fin c → α) j →
      ({ i : Fin d // g i = j } → α)
    | 0, x, i => x ⟨i.1.val, by
        have hg := i.2
        dsimp [g] at hg
        split_ifs at hg with h1 h2
        · exact h1
        · simp at hg
        · simp at hg⟩
    | 1, y, i => y ⟨i.1.val - a, by
        have hg := i.2
        dsimp [g] at hg
        split_ifs at hg with h1 h2
        · simp at hg
        · omega
        · simp at hg⟩
    | 2, z, i => z ⟨i.1.val - (a + b), by
        have hg := i.2
        have hd := i.1.isLt
        dsimp [g] at hg
        split_ifs at hg with h1 h2
        · simp at hg
        · simp at hg
        · omega⟩
  have heq : LatticeBall.group3 h T = LatticeBall.restrictAxes f (LatticeBall.groupAxes g T) := by
    funext p
    simp only [LatticeBall.group3, ofTri, LatticeBall.restrictAxes, LatticeBall.groupAxes]
    congr 1
    funext i
    have hstep : ∀ (j : Fin 3) (hj : g i = j),
        f (g i) (p (g i)) ⟨i, rfl⟩ = f j (p j) ⟨i, hj⟩ := by
      rintro j rfl
      rfl
    by_cases h1 : i.val < a
    · have hg : g i = 0 := by simp [g, h1]
      simp only [combine3, h1, ↓reduceDIte]
      rw [hstep 0 hg]
    · by_cases h2 : i.val < a + b
      · have hg : g i = 1 := by simp [g, h1, h2]
        simp only [combine3, h1, h2, ↓reduceDIte]
        rw [hstep 1 hg]
      · have hg : g i = 2 := by simp [g, h1, h2]
        simp only [combine3, h1, h2, ↓reduceDIte]
        rw [hstep 2 hg]
  rw [heq]
  exact (hT.groupAxes g).restrictAxes f

lemma cpRank_group3_le (F : Type*) [CommSemiring F] {α : Type*} {a b c d : ℕ}
    (h : a + b + c = d) (T : (Fin d → α) → F) :
    cpRank F (group3 h T) ≤ cpRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.group3 h).cpRank_le

lemma HasBorderRankLe.group3 {α F : Type*} [CommSemiring F] [TopologicalSpace F]
    {a b c d : ℕ} (h : a + b + c = d) {r : ℕ} {T : (Fin d → α) → F}
    (hT : HasBorderRankLe r T) : HasBorderRankLe r (LatticeBall.group3 h T) := by
  have hcont : Continuous (LatticeBall.group3 (α := α) (F := F) h) :=
    continuous_pi fun p => continuous_apply (combine3 h (p 0) (p 1) (p 2))
  have hmem : LatticeBall.group3 h T ∈
      LatticeBall.group3 h '' closure { A | HasCPRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.group3 h

lemma borderRank_group3_le (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {α : Type*} {a b c d : ℕ} (h : a + b + c = d) (T : (Fin d → α) → F) :
    borderRank F (group3 h T) ≤ borderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.group3 h).borderRank_le

lemma HasCPRankLe.group1bc {α F : Type*} [CommSemiring F] {b c d : ℕ} (h : 1 + b + c = d)
    {r : ℕ} {T : (Fin d → α) → F} (hT : HasCPRankLe r T) :
    HasCPRankLe r (LatticeBall.group1bc h T) := by
  let f : (j : Fin 3) → triAxis α (Fin b → α) (Fin c → α) j →
      triAxis (Fin 1 → α) (Fin b → α) (Fin c → α) j
    | 0, a => fun _ => a
    | 1, y => y
    | 2, z => z
  have heq : LatticeBall.group1bc h T = LatticeBall.restrictAxes f (LatticeBall.group3 h T) := by
    funext p
    rfl
  rw [heq]
  exact (hT.group3 h).restrictAxes f

lemma cpRank_group1bc_le (F : Type*) [CommSemiring F] {α : Type*} {b c d : ℕ}
    (h : 1 + b + c = d) (T : (Fin d → α) → F) :
    cpRank F (group1bc h T) ≤ cpRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.group1bc h).cpRank_le

lemma HasBorderRankLe.group1bc {α F : Type*} [CommSemiring F] [TopologicalSpace F]
    {b c d : ℕ} (h : 1 + b + c = d) {r : ℕ} {T : (Fin d → α) → F}
    (hT : HasBorderRankLe r T) : HasBorderRankLe r (LatticeBall.group1bc h T) := by
  have hcont : Continuous (LatticeBall.group1bc (α := α) (F := F) h) :=
    continuous_pi fun p => continuous_apply (combine3 h (fun _ => p 0) (p 1) (p 2))
  have hmem : LatticeBall.group1bc h T ∈
      LatticeBall.group1bc h '' closure { A | HasCPRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.group1bc h

lemma borderRank_group1bc_le (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {α : Type*} {b c d : ℕ} (h : 1 + b + c = d) (T : (Fin d → α) → F) :
    borderRank F (group1bc h T) ≤ borderRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.group1bc h).borderRank_le

end Monotonicity

/-! ## Section 5: Matrix rank lower semicontinuity and flattening lower bounds -/

section FlatteningLowerBounds

private lemma exists_linearIndependent_cols_of_le_rank {F : Type*} [Field F]
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n F) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ g : Fin k → n, LinearIndependent F (fun j : Fin k => A.col (g j)) := by
  classical
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent F (Set.range A.col)
  have ht_fin : t.Finite := (Set.finite_range A.col).subset ht_sub
  let s : Finset (m → F) := ht_fin.toFinset
  have hs_coe : (s : Set (m → F)) = t := ht_fin.coe_toFinset
  have hs_li : LinearIndependent F (fun v : s => (v : m → F)) := by
    let e_st : s ≃ t := Equiv.setCongr hs_coe
    exact ht_li.comp e_st e_st.injective
  have hs_card : s.card = A.rank := by
    rw [A.rank_eq_finrank_span_cols, ← ht_span, ← hs_coe]
    have hfr := finrank_span_eq_card hs_li
    have hrange : Set.range (fun v : s => (v : m → F)) = (s : Set (m → F)) := by
      ext v
      simp
    rw [hrange] at hfr
    simpa [Fintype.card_coe] using hfr.symm
  let eqv : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let e : Fin k → s := fun j => eqv ⟨j.val, by omega⟩
  have he_inj : Function.Injective e := by
    intro a b hab
    have hval := congrArg Fin.val (eqv.injective hab)
    exact Fin.ext hval
  have hmem : ∀ j : Fin k, (e j : m → F) ∈ Set.range A.col := fun j =>
    ht_sub (hs_coe ▸ (e j).2)
  let g : Fin k → n := fun j => Classical.choose (hmem j)
  have hg : ∀ j : Fin k, A.col (g j) = (e j : m → F) := fun j => Classical.choose_spec (hmem j)
  refine ⟨g, ?_⟩
  have hcomp : LinearIndependent F ((fun v : s => (v : m → F)) ∘ e) := hs_li.comp e he_inj
  convert hcomp using 1
  funext j
  exact hg j

private lemma det_ne_zero_of_linearIndependent_cols {F : Type*} [Field F] {k : ℕ}
    {M : Matrix (Fin k) (Fin k) F} (hli : LinearIndependent F M.col) : M.det ≠ 0 := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsum : ∑ j : Fin k, v j • M.col j = 0 := by
      funext i
      have hi := congrFun hv i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
    have hzero := (Fintype.linearIndependent_iff.mp hli) v hsum
    exact funext hzero
  have hbij : Function.Bijective M.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eqv : (Fin k → F) ≃ₗ[F] (Fin k → F) := LinearEquiv.ofBijective M.mulVecLin hbij
  let e_j : Fin k → Fin k → F := fun j => Pi.single j (1 : F)
  let N : Matrix (Fin k) (Fin k) F := fun i j => eqv.symm (e_j j) i
  have hmul : M * N = 1 := by
    ext i j
    have hij : eqv (eqv.symm (e_j j)) i = e_j j i := congrFun (eqv.apply_symm_apply (e_j j)) i
    have hmv : M.mulVec (eqv.symm (e_j j)) i = e_j j i := by
      simpa only [eqv, LinearEquiv.ofBijective_apply, Matrix.mulVecLin_apply] using hij
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Matrix.mulVec, dotProduct, N, e_j, Pi.single_apply, eq_comm] using hmv
  have hdet : M.det * N.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet

/-- Over any field, `A.rank ≤ r` holds iff every `(r + 1) × (r + 1)` minor of `A` vanishes. -/
theorem matrix_rank_le_iff_submatrix_det_eq_zero {F : Type*} [Field F]
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n F) (r : ℕ) :
    A.rank ≤ r ↔
      ∀ (f : Fin (r + 1) → m) (g : Fin (r + 1) → n), (A.submatrix f g).det = 0 := by
  constructor
  · intro hA f g
    by_contra hdet
    have hrk : (A.submatrix f g).rank = r + 1 := by
      rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
    have hle : (A.submatrix f g).rank ≤ A.rank := Matrix.rank_submatrix_le A f g
    omega
  · intro hminors
    by_contra hgt
    have hk : r + 1 ≤ A.rank := by omega
    obtain ⟨g, hg⟩ := exists_linearIndependent_cols_of_le_rank A hk
    let B : Matrix m (Fin (r + 1)) F := A.submatrix id g
    have hB_li : LinearIndependent F B.col := by
      convert hg using 1
      funext j i; rfl
    have hB_rk : B.rank = r + 1 := by
      simpa using hB_li.rank_matrix
    have hBt_rk : Bᵀ.rank = r + 1 := by
      rw [Matrix.rank_transpose, hB_rk]
    obtain ⟨f, hf⟩ := exists_linearIndependent_cols_of_le_rank Bᵀ (le_of_eq hBt_rk.symm)
    let M : Matrix (Fin (r + 1)) (Fin (r + 1)) F := A.submatrix f g
    have hMt_li : LinearIndependent F Mᵀ.col := by
      convert hf using 1
      funext j i; rfl
    have hMt_det : Mᵀ.det ≠ 0 := det_ne_zero_of_linearIndependent_cols hMt_li
    have hM_det : M.det ≠ 0 := by
      rwa [Matrix.det_transpose] at hMt_det
    exact hM_det (hminors f g)

/-- Lower semicontinuity of matrix rank: `{ A | A.rank ≤ r }` is closed in the product topology
over any T1 topological field (in particular `ℝ` and `ℂ`). -/
theorem isClosed_rank_le (F : Type*) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [T1Space F] {m n : Type*} [Fintype m] [Fintype n] (r : ℕ) :
    IsClosed { A : Matrix m n F | A.rank ≤ r } := by
  have heq : { A : Matrix m n F | A.rank ≤ r } =
      ⋂ (f : Fin (r + 1) → m) (g : Fin (r + 1) → n),
        { A : Matrix m n F | (A.submatrix f g).det = 0 } := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact matrix_rank_le_iff_submatrix_det_eq_zero A r
  rw [heq]
  refine isClosed_iInter fun f => isClosed_iInter fun g => ?_
  have hcont : Continuous (fun A : Matrix m n F => (A.submatrix f g).det) := by
    have hfun : (fun A : Matrix m n F => (A.submatrix f g).det) =
        fun A => ∑ σ : Equiv.Perm (Fin (r + 1)),
          ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i : Fin (r + 1), A (f (σ i)) (g i) := by
      funext A
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply]
    rw [hfun]
    refine continuous_finsetSum Finset.univ fun σ _ => continuous_const.mul ?_
    refine continuous_finsetProd Finset.univ fun i _ => ?_
    exact (continuous_apply (g i)).comp (continuous_apply (f (σ i)))
  exact isClosed_singleton.preimage hcont

lemma HasCPRankLe.flatteningRank_le {F : Type*} [CommSemiring F] [StrongRankCondition F]
    {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] (S : Finset (Fin d))
    {r : ℕ} {T : ((i : Fin d) → ι i) → F} (hT : HasCPRankLe r T) :
    flatteningRank F S T ≤ r := by
  rcases hT with ⟨w, v, hT⟩
  let P : Matrix ((i : S) → ι i.1) (Fin r) F :=
    fun x s => w s * ∏ i : S, v s i.1 (x i)
  let Q : Matrix (Fin r) ((i : (Sᶜ : Finset (Fin d))) → ι i.1) F :=
    fun s y => ∏ i : (Sᶜ : Finset (Fin d)), v s i.1 (y i)
  have hfac : flattening S T = P * Q := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [flattening, hT, P, Q]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc]
    congr 1
    rw [← Finset.prod_mul_prod_compl S (fun i => v s i (splitCombine S x y i))]
    congr 1
    · rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [splitCombine, i.2]
    · rw [← Finset.prod_coe_sort Sᶜ]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [splitCombine, Finset.mem_compl.mp i.2]
  unfold flatteningRank
  rw [hfac]
  calc (P * Q).rank ≤ P.rank := Matrix.rank_mul_le_left P Q
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width P
    _ = r := Fintype.card_fin r

/-- Every matrix flattening rank lower-bounds CP rank over any field (more generally any
commutative semiring with `StrongRankCondition`). -/
theorem flatteningRank_le_cpRank (F : Type*) [CommSemiring F] [StrongRankCondition F]
    {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] (S : Finset (Fin d))
    (T : ((i : Fin d) → ι i) → F) :
    (flatteningRank F S T : ℕ∞) ≤ cpRank F T :=
  le_iInf fun _ => le_iInf fun hr => Nat.cast_le.mpr (hr.flatteningRank_le S)

theorem cutFlatteningRank_le_cpRank (F : Type*) [CommSemiring F] [StrongRankCondition F]
    {d k : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] (hk : k ≤ d)
    (T : ((i : Fin d) → ι i) → F) :
    (cutFlatteningRank F hk T : ℕ∞) ≤ cpRank F T := by
  rw [cutFlatteningRank_eq_flatteningRank]
  exact flatteningRank_le_cpRank F (cutSet k) T

lemma HasBorderRankLe.flatteningRank_le {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [T1Space F] {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    (S : Finset (Fin d)) {r : ℕ} {T : ((i : Fin d) → ι i) → F} (hT : HasBorderRankLe r T) :
    flatteningRank F S T ≤ r := by
  have hcont : Continuous (flattening (F := F) (ι := ι) S) :=
    continuous_pi fun x => continuous_pi fun y => continuous_apply (splitCombine S x y)
  have hclosed : IsClosed { A : ((i : Fin d) → ι i) → F | (flattening S A).rank ≤ r } :=
    (isClosed_rank_le F r).preimage hcont
  have hsub : { A : ((i : Fin d) → ι i) → F | HasCPRankLe r A } ⊆
      { A : ((i : Fin d) → ι i) → F | (flattening S A).rank ≤ r } :=
    fun _ hA => hA.flatteningRank_le S
  exact closure_minimal hsub hclosed hT

/-- Every matrix flattening rank lower-bounds border rank over `ℝ`, `ℂ`, or any T1 topological
field. -/
theorem flatteningRank_le_borderRank (F : Type*) [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [T1Space F] {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    (S : Finset (Fin d)) (T : ((i : Fin d) → ι i) → F) :
    (flatteningRank F S T : ℕ∞) ≤ borderRank F T :=
  le_iInf fun _ => le_iInf fun hr => Nat.cast_le.mpr (hr.flatteningRank_le S)

theorem cutFlatteningRank_le_borderRank (F : Type*) [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [T1Space F] {d k : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    (hk : k ≤ d) (T : ((i : Fin d) → ι i) → F) :
    (cutFlatteningRank F hk T : ℕ∞) ≤ borderRank F T := by
  rw [cutFlatteningRank_eq_flatteningRank]
  exact flatteningRank_le_borderRank F (cutSet k) T

end FlatteningLowerBounds

/-! ## Section 6: Reduced model equivalence, cropping, diagonal rescaling, and tip split -/

section Equivalences

/-! ### Reduced model equivalence (`ballTensor` ↔ `redBallTensor`) -/

lemma restrictSymAxes_ofFin_ballTensor (F : Type*) [Zero F] [One F] (d R : ℕ) :
    restrictSymAxes Box.ofFin (ballTensor F d R) = redBallTensor F d R := by
  funext x
  simp only [restrictSymAxes, ballTensor, redBallTensor, Function.comp_apply]
  have hiff : (∑ i : Fin d, (Box.ofFin (x i)).val ^ 2 ≤ (R : ℤ) ^ 2) ↔
      (∑ i : Fin d, (x i).val ^ 2 ≤ R ^ 2) := by
    simp only [Box.ofFin_val]
    exact_mod_cast Iff.rfl
  by_cases h : ∑ i : Fin d, (x i).val ^ 2 ≤ R ^ 2
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

lemma restrictSymAxes_absFin_redBallTensor (F : Type*) [Zero F] [One F] (d R : ℕ) :
    restrictSymAxes Box.absFin (redBallTensor F d R) = ballTensor F d R := by
  funext x
  simp only [restrictSymAxes, ballTensor, redBallTensor, Function.comp_apply]
  have hsum : ((∑ i : Fin d, (Box.absFin (x i)).val ^ 2 : ℕ) : ℤ) =
      ∑ i : Fin d, (x i).val ^ 2 := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Box.absFin_sq_cast (x i)
  have hiff : (∑ i : Fin d, (Box.absFin (x i)).val ^ 2 ≤ R ^ 2) ↔
      (∑ i : Fin d, (x i).val ^ 2 ≤ (R : ℤ) ^ 2) := by
    rw [← hsum]
    exact_mod_cast Iff.rfl
  by_cases h : ∑ i : Fin d, (x i).val ^ 2 ≤ (R : ℤ) ^ 2
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

theorem flatteningRank_ballTensor_eq_redBallTensor (F : Type*) [CommSemiring F]
    [StrongRankCondition F] (d R : ℕ) (S : Finset (Fin d)) :
    flatteningRank F S (ballTensor F d R) = flatteningRank F S (redBallTensor F d R) := by
  apply le_antisymm
  · rw [← restrictSymAxes_absFin_redBallTensor F d R]
    exact flatteningRank_restrictAxes_le F (fun _ => Box.absFin) S (redBallTensor F d R)
  · rw [← restrictSymAxes_ofFin_ballTensor F d R]
    exact flatteningRank_restrictAxes_le F (fun _ => Box.ofFin) S (ballTensor F d R)

theorem cutFlatteningRank_ballTensor_eq_redBallTensor (F : Type*) [CommSemiring F]
    [StrongRankCondition F] {d k : ℕ} (hk : k ≤ d) (R : ℕ) :
    cutFlatteningRank F hk (ballTensor F d R) = cutFlatteningRank F hk (redBallTensor F d R) := by
  rw [cutFlatteningRank_eq_flatteningRank, cutFlatteningRank_eq_flatteningRank]
  exact flatteningRank_ballTensor_eq_redBallTensor F d R (cutSet k)

theorem cpRank_ballTensor_eq_redBallTensor (F : Type*) [CommSemiring F] (d R : ℕ) :
    cpRank F (ballTensor F d R) = cpRank F (redBallTensor F d R) := by
  apply le_antisymm
  · rw [← restrictSymAxes_absFin_redBallTensor F d R]
    exact cpRank_restrictAxes_le F (fun _ => Box.absFin) (redBallTensor F d R)
  · rw [← restrictSymAxes_ofFin_ballTensor F d R]
    exact cpRank_restrictAxes_le F (fun _ => Box.ofFin) (ballTensor F d R)

theorem waringRank_ballTensor_eq_redBallTensor (F : Type*) [CommSemiring F] (d R : ℕ) :
    waringRank F (ballTensor F d R) = waringRank F (redBallTensor F d R) := by
  apply le_antisymm
  · rw [← restrictSymAxes_absFin_redBallTensor F d R]
    exact waringRank_restrictSymAxes_le F Box.absFin (redBallTensor F d R)
  · rw [← restrictSymAxes_ofFin_ballTensor F d R]
    exact waringRank_restrictSymAxes_le F Box.ofFin (ballTensor F d R)

theorem borderRank_ballTensor_eq_redBallTensor (F : Type*) [CommSemiring F] [TopologicalSpace F]
    (d R : ℕ) :
    borderRank F (ballTensor F d R) = borderRank F (redBallTensor F d R) := by
  apply le_antisymm
  · rw [← restrictSymAxes_absFin_redBallTensor F d R]
    exact borderRank_restrictAxes_le F (fun _ => Box.absFin) (redBallTensor F d R)
  · rw [← restrictSymAxes_ofFin_ballTensor F d R]
    exact borderRank_restrictAxes_le F (fun _ => Box.ofFin) (ballTensor F d R)

theorem symBorderRank_ballTensor_eq_redBallTensor (F : Type*) [CommSemiring F] [TopologicalSpace F]
    (d R : ℕ) :
    symBorderRank F (ballTensor F d R) = symBorderRank F (redBallTensor F d R) := by
  apply le_antisymm
  · rw [← restrictSymAxes_absFin_redBallTensor F d R]
    exact symBorderRank_restrictSymAxes_le F Box.absFin (redBallTensor F d R)
  · rw [← restrictSymAxes_ofFin_ballTensor F d R]
    exact symBorderRank_restrictSymAxes_le F Box.ofFin (ballTensor F d R)

/-! ### Cropping invariance (`Box R` ↪ `Box R'` for `R ≤ R'`) -/

lemma zeroExtendAxes_castLE_ballTensor (F : Type*) [Zero F] [One F] {d R R' : ℕ} (h : R ≤ R') :
    zeroExtendAxes (fun _ => Box.castLE h) (ballTensor F d R) = ballTensorIn F d R R' := by
  classical
  funext y
  by_cases hy : ∀ i : Fin d, ∃ a : Box R, Box.castLE h a = y i
  · simp only [zeroExtendAxes, dif_pos hy, ballTensor, ballTensorIn]
    have hval : ∀ i : Fin d, (Classical.choose (hy i)).val = (y i).val := fun i =>
      congrArg Subtype.val (Classical.choose_spec (hy i))
    simp_rw [hval]
  · simp only [zeroExtendAxes, dif_neg hy, ballTensorIn]
    push Not at hy
    rcases hy with ⟨i₀, hi₀⟩
    have hgt_abs : (R : ℤ) < |(y i₀).val| := by
      by_contra hle
      have hbounds : -(R : ℤ) ≤ (y i₀).val ∧ (y i₀).val ≤ R := abs_le.mp (not_lt.mp hle)
      exact hi₀ ⟨(y i₀).val, hbounds⟩ (Subtype.ext rfl)
    have hsq_gt : (R : ℤ) ^ 2 < (y i₀).val ^ 2 := by
      have h0 : (0 : ℤ) ≤ R := Int.natCast_nonneg R
      have h1 : (R : ℤ) ^ 2 < |(y i₀).val| ^ 2 := by nlinarith
      simpa [sq_abs] using h1
    have hsum_ge : (y i₀).val ^ 2 ≤ ∑ i : Fin d, (y i).val ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (y i).val) (Finset.mem_univ i₀)
    have hnot : ¬ ∑ i : Fin d, (y i).val ^ 2 ≤ (R : ℤ) ^ 2 := by omega
    rw [if_neg hnot]

theorem flatteningRank_ballTensorIn (F : Type*) [CommSemiring F] [StrongRankCondition F]
    {d R R' : ℕ} (h : R ≤ R') (S : Finset (Fin d)) :
    flatteningRank F S (ballTensorIn F d R R') = flatteningRank F S (ballTensor F d R) := by
  rw [← zeroExtendAxes_castLE_ballTensor F h]
  exact flatteningRank_zeroExtendAxes F (fun _ => Box.castLE_injective h) S (ballTensor F d R)

theorem cutFlatteningRank_ballTensorIn (F : Type*) [CommSemiring F] [StrongRankCondition F]
    {d k R R' : ℕ} (hk : k ≤ d) (h : R ≤ R') :
    cutFlatteningRank F hk (ballTensorIn F d R R') = cutFlatteningRank F hk (ballTensor F d R) := by
  rw [cutFlatteningRank_eq_flatteningRank, cutFlatteningRank_eq_flatteningRank]
  exact flatteningRank_ballTensorIn F h (cutSet k)

theorem cpRank_ballTensorIn (F : Type*) [CommSemiring F] {d R R' : ℕ} (h : R ≤ R') :
    cpRank F (ballTensorIn F d R R') = cpRank F (ballTensor F d R) := by
  rw [← zeroExtendAxes_castLE_ballTensor F h]
  exact cpRank_zeroExtendAxes F (fun _ => Box.castLE_injective h) (ballTensor F d R)

theorem waringRank_ballTensorIn (F : Type*) [CommSemiring F] {d R R' : ℕ} (h : R ≤ R') :
    waringRank F (ballTensorIn F d R R') = waringRank F (ballTensor F d R) := by
  rw [← zeroExtendAxes_castLE_ballTensor F h]
  exact waringRank_zeroExtendSymAxes F (Box.castLE_injective h) (ballTensor F d R)

theorem borderRank_ballTensorIn (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d R R' : ℕ} (h : R ≤ R') :
    borderRank F (ballTensorIn F d R R') = borderRank F (ballTensor F d R) := by
  rw [← zeroExtendAxes_castLE_ballTensor F h]
  exact borderRank_zeroExtendAxes F (fun _ => Box.castLE_injective h) (ballTensor F d R)

theorem symBorderRank_ballTensorIn (F : Type*) [CommSemiring F] [TopologicalSpace F]
    {d R R' : ℕ} (h : R ≤ R') :
    symBorderRank F (ballTensorIn F d R R') = symBorderRank F (ballTensor F d R) := by
  rw [← zeroExtendAxes_castLE_ballTensor F h]
  exact symBorderRank_zeroExtendSymAxes F (Box.castLE_injective h) (ballTensor F d R)

/-! ### Diagonal rescaling invariance and the truncated Gaussian (`rem:r2-precedent`(a)) -/

/-- Diagonal rescaling of a tensor by axis weight functions `s i : ι i → F`. -/
def diagScale {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    (s : (i : Fin d) → ι i → F) (T : ((i : Fin d) → ι i) → F) :
    ((i : Fin d) → ι i) → F :=
  fun x => (∏ i : Fin d, s i (x i)) * T x

lemma diagScale_inv {F : Type*} [Field F] {d : ℕ} {ι : Fin d → Type*}
    {s : (i : Fin d) → ι i → F} (hs : ∀ i a, s i a ≠ 0) (T : ((i : Fin d) → ι i) → F) :
    diagScale (fun i a => (s i a)⁻¹) (diagScale s T) = T := by
  funext x
  simp only [diagScale, ← mul_assoc, ← Finset.prod_mul_distrib]
  have h1 : (∏ i : Fin d, (s i (x i))⁻¹ * s i (x i)) = 1 :=
    Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (hs i (x i))
  rw [h1, one_mul]

lemma HasCPRankLe.diagScale {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    (s : (i : Fin d) → ι i → F) {r : ℕ} {T : ((i : Fin d) → ι i) → F}
    (hT : HasCPRankLe r T) : HasCPRankLe r (LatticeBall.diagScale s T) := by
  rcases hT with ⟨w, v, hT⟩
  refine ⟨w, fun k i a => s i a * v k i a, fun x => ?_⟩
  simp only [LatticeBall.diagScale, hT x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

lemma cpRank_diagScale_le (F : Type*) [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    (s : (i : Fin d) → ι i → F) (T : ((i : Fin d) → ι i) → F) :
    cpRank F (diagScale s T) ≤ cpRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.diagScale s).cpRank_le

theorem cpRank_diagScale (F : Type*) [Field F] {d : ℕ} {ι : Fin d → Type*}
    {s : (i : Fin d) → ι i → F} (hs : ∀ i a, s i a ≠ 0) (T : ((i : Fin d) → ι i) → F) :
    cpRank F (diagScale s T) = cpRank F T := by
  apply le_antisymm (cpRank_diagScale_le F s T)
  conv_lhs => rw [← diagScale_inv hs T]
  exact cpRank_diagScale_le F (fun i a => (s i a)⁻¹) (diagScale s T)

lemma HasWaringRankLe.diagScale {F : Type*} [CommSemiring F] {d : ℕ} {α : Type*}
    (s : α → F) {r : ℕ} {T : (Fin d → α) → F} (hT : HasWaringRankLe r T) :
    HasWaringRankLe r (LatticeBall.diagScale (fun _ => s) T) := by
  rcases hT with ⟨w, v, hT⟩
  refine ⟨w, fun k a => s a * v k a, fun x => ?_⟩
  simp only [LatticeBall.diagScale, hT x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

lemma waringRank_diagScale_le (F : Type*) [CommSemiring F] {d : ℕ} {α : Type*}
    (s : α → F) (T : (Fin d → α) → F) :
    waringRank F (diagScale (fun _ => s) T) ≤ waringRank F T :=
  le_iInf fun _ => le_iInf fun hr => (hr.diagScale s).waringRank_le

theorem waringRank_diagScale (F : Type*) [Field F] {d : ℕ} {α : Type*}
    {s : α → F} (hs : ∀ a, s a ≠ 0) (T : (Fin d → α) → F) :
    waringRank F (diagScale (fun _ => s) T) = waringRank F T := by
  apply le_antisymm (waringRank_diagScale_le F s T)
  conv_lhs => rw [← diagScale_inv (fun _ => hs) T]
  exact waringRank_diagScale_le F (fun a => (s a)⁻¹) (diagScale (fun _ => s) T)

lemma HasBorderRankLe.diagScale {F : Type*} [CommSemiring F] [TopologicalSpace F]
    [ContinuousMul F] {d : ℕ} {ι : Fin d → Type*} (s : (i : Fin d) → ι i → F)
    {r : ℕ} {T : ((i : Fin d) → ι i) → F} (hT : HasBorderRankLe r T) :
    HasBorderRankLe r (LatticeBall.diagScale s T) := by
  have hcont : Continuous (LatticeBall.diagScale s) :=
    continuous_pi fun x => continuous_const.mul (continuous_apply x)
  have hmem : LatticeBall.diagScale s T ∈
      LatticeBall.diagScale s '' closure { A | HasCPRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.diagScale s

theorem borderRank_diagScale (F : Type*) [Field F] [TopologicalSpace F] [ContinuousMul F]
    {d : ℕ} {ι : Fin d → Type*} {s : (i : Fin d) → ι i → F} (hs : ∀ i a, s i a ≠ 0)
    (T : ((i : Fin d) → ι i) → F) :
    borderRank F (diagScale s T) = borderRank F T := by
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun hr => (hr.diagScale s).borderRank_le
  · conv_lhs => rw [← diagScale_inv hs T]
    exact le_iInf fun _ => le_iInf fun hr => (hr.diagScale (fun i a => (s i a)⁻¹)).borderRank_le

lemma HasSymBorderRankLe.diagScale {F : Type*} [CommSemiring F] [TopologicalSpace F]
    [ContinuousMul F] {d : ℕ} {α : Type*} (s : α → F)
    {r : ℕ} {T : (Fin d → α) → F} (hT : HasSymBorderRankLe r T) :
    HasSymBorderRankLe r (LatticeBall.diagScale (fun _ => s) T) := by
  have hcont : Continuous (LatticeBall.diagScale (d := d) (fun _ => s)) :=
    continuous_pi fun x => continuous_const.mul (continuous_apply x)
  have hmem : LatticeBall.diagScale (fun _ => s) T ∈
      LatticeBall.diagScale (fun _ => s) '' closure { A | HasWaringRankLe r A } :=
    ⟨T, hT, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont hmem)
  rintro _ ⟨A, hA, rfl⟩
  exact hA.diagScale s

theorem symBorderRank_diagScale (F : Type*) [Field F] [TopologicalSpace F] [ContinuousMul F]
    {d : ℕ} {α : Type*} {s : α → F} (hs : ∀ a, s a ≠ 0) (T : (Fin d → α) → F) :
    symBorderRank F (diagScale (fun _ => s) T) = symBorderRank F T := by
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun hr => (hr.diagScale s).symBorderRank_le
  · conv_lhs => rw [← diagScale_inv (fun _ => hs) T]
    exact le_iInf fun _ => le_iInf fun hr => (hr.diagScale (fun a => (s a)⁻¹)).symBorderRank_le

lemma flatteningRank_diagScale_le (F : Type*) [CommSemiring F] [StrongRankCondition F]
    {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] (s : (i : Fin d) → ι i → F)
    (S : Finset (Fin d)) (T : ((i : Fin d) → ι i) → F) :
    flatteningRank F S (diagScale s T) ≤ flatteningRank F S T := by
  classical
  let M : (i : Fin d) → ι i → ι i → F := fun i b a => if a = b then s i b else 0
  have hmul : multilinearMap M T = diagScale s T := by
    funext y
    simp only [multilinearMap, diagScale, M]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      have hex : ∃ i, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      rcases hex with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [← hmul]
  exact flatteningRank_linearMap_le F M S T

theorem flatteningRank_diagScale (F : Type*) [Field F] {d : ℕ} {ι : Fin d → Type*}
    [∀ i, Fintype (ι i)] {s : (i : Fin d) → ι i → F} (hs : ∀ i a, s i a ≠ 0)
    (S : Finset (Fin d)) (T : ((i : Fin d) → ι i) → F) :
    flatteningRank F S (diagScale s T) = flatteningRank F S T := by
  apply le_antisymm (flatteningRank_diagScale_le F s S T)
  conv_lhs => rw [← diagScale_inv hs T]
  exact flatteningRank_diagScale_le F (fun i a => (s i a)⁻¹) S (diagScale s T)

theorem cutFlatteningRank_diagScale (F : Type*) [Field F] {d k : ℕ} {ι : Fin d → Type*}
    [∀ i, Fintype (ι i)] {s : (i : Fin d) → ι i → F} (hs : ∀ i a, s i a ≠ 0)
    (hk : k ≤ d) (T : ((i : Fin d) → ι i) → F) :
    cutFlatteningRank F hk (diagScale s T) = cutFlatteningRank F hk T := by
  rw [cutFlatteningRank_eq_flatteningRank, cutFlatteningRank_eq_flatteningRank]
  exact flatteningRank_diagScale F hs (cutSet k) T

/-- The truncated Gaussian filling `exp(-a ∑ xᵢ²) · 1{∑ xᵢ² ≤ R²}` on `{-R, ..., R}^d`. -/
noncomputable abbrev truncatedGaussian (d R : ℕ) (a : ℝ) : (Fin d → Box R) → ℝ :=
  fun x => Real.exp (-a * ∑ i : Fin d, ((x i).val : ℝ) ^ 2) * ballTensor ℝ d R x

lemma truncatedGaussian_eq_diagScale (d R : ℕ) (a : ℝ) :
    truncatedGaussian d R a =
      diagScale (fun (_ : Fin d) (y : Box R) => Real.exp (-a * (y.val : ℝ) ^ 2))
        (ballTensor ℝ d R) := by
  funext x
  simp only [truncatedGaussian, diagScale, Finset.mul_sum, Real.exp_sum]

/-- Corollary (`rem:r2-precedent`(a)): the truncated Gaussian filling has the exact same CP rank
as `ballTensor ℝ d R`. -/
theorem cpRank_truncatedGaussian (d R : ℕ) (a : ℝ) :
    cpRank ℝ (truncatedGaussian d R a) = cpRank ℝ (ballTensor ℝ d R) := by
  rw [truncatedGaussian_eq_diagScale]
  exact cpRank_diagScale ℝ (fun _ y => Real.exp_ne_zero _) (ballTensor ℝ d R)

/-- Corollary (`rem:r2-precedent`(a)): the truncated Gaussian filling has the exact same weighted
Waring rank as `ballTensor ℝ d R`. -/
theorem waringRank_truncatedGaussian (d R : ℕ) (a : ℝ) :
    waringRank ℝ (truncatedGaussian d R a) = waringRank ℝ (ballTensor ℝ d R) := by
  rw [truncatedGaussian_eq_diagScale]
  exact waringRank_diagScale ℝ (fun y => Real.exp_ne_zero _) (ballTensor ℝ d R)

theorem borderRank_truncatedGaussian (d R : ℕ) (a : ℝ) :
    borderRank ℝ (truncatedGaussian d R a) = borderRank ℝ (ballTensor ℝ d R) := by
  rw [truncatedGaussian_eq_diagScale]
  exact borderRank_diagScale ℝ (fun _ y => Real.exp_ne_zero _) (ballTensor ℝ d R)

theorem symBorderRank_truncatedGaussian (d R : ℕ) (a : ℝ) :
    symBorderRank ℝ (truncatedGaussian d R a) = symBorderRank ℝ (ballTensor ℝ d R) := by
  rw [truncatedGaussian_eq_diagScale]
  exact symBorderRank_diagScale ℝ (fun y => Real.exp_ne_zero _) (ballTensor ℝ d R)

theorem flatteningRank_truncatedGaussian (d R : ℕ) (a : ℝ) (S : Finset (Fin d)) :
    flatteningRank ℝ S (truncatedGaussian d R a) = flatteningRank ℝ S (ballTensor ℝ d R) := by
  rw [truncatedGaussian_eq_diagScale]
  exact flatteningRank_diagScale ℝ (fun _ y => Real.exp_ne_zero _) S (ballTensor ℝ d R)

/-! ### Tip splitting (`eq:tip-split`) -/

/-- Equation `eq:tip-split` of `paper/tensor.tex`: for `R ≥ 1`, `redBallTensor F d R` splits as
the sum of its interior `{0, ..., R - 1}^d` part and the `d`-tip tensor. -/
theorem tip_split (F : Type*) [AddCommMonoid F] [One F] {d R : ℕ} (hR : 1 ≤ R) :
    redBallTensor F d R = redBallInterior F d R + tipTensor F d R := by
  funext x
  simp only [Pi.add_apply, redBallTensor, redBallInterior, tipTensor]
  by_cases hall : ∀ i : Fin d, (x i).val < R
  · have htip : (∑ i : Fin d,
        if (x i).val = R ∧ ∀ j : Fin d, j ≠ i → (x j).val = 0 then (1 : F) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (x i).val ≠ R := ne_of_lt (hall i)
      simp [hne]
    rw [htip, add_zero]
    simp [hall]
  · have hint : ¬ ((∀ i : Fin d, (x i).val < R) ∧ ∑ i : Fin d, (x i).val ^ 2 ≤ R ^ 2) :=
      fun h => hall h.1
    rw [if_neg hint, zero_add]
    push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    have hxi₀ : (x i₀).val = R := by
      have hlt := (x i₀).isLt
      omega
    by_cases hother : ∀ j : Fin d, j ≠ i₀ → (x j).val = 0
    · have hsum : ∑ i : Fin d, (x i).val ^ 2 = R ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · rw [hxi₀]
        · intro j _ hj
          simp [hother j hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [if_pos (le_of_eq hsum)]
      rw [Finset.sum_eq_single i₀]
      · rw [if_pos ⟨hxi₀, hother⟩]
      · intro j _ hj
        have hfalse : ¬ ((x j).val = R ∧ ∀ k : Fin d, k ≠ j → (x k).val = 0) := by
          rintro ⟨_, hk⟩
          have h0 : (x i₀).val = 0 := hk i₀ hj.symm
          omega
        rw [if_neg hfalse]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · push Not at hother
      rcases hother with ⟨j₀, hj₀ne, hj₀pos⟩
      have hsq_j : 1 ≤ (x j₀).val ^ 2 := by
        have : 1 ≤ (x j₀).val := by omega
        nlinarith
      have hpair : (x i₀).val ^ 2 + (x j₀).val ^ 2 ≤ ∑ i : Fin d, (x i).val ^ 2 := by
        have hsub : ({i₀, j₀} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin d => (x i).val ^ 2) hsub
        rwa [Finset.sum_pair hj₀ne.symm] at hle
      have hgt : ¬ ∑ i : Fin d, (x i).val ^ 2 ≤ R ^ 2 := by
        rw [hxi₀] at hpair
        omega
      rw [if_neg hgt]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i₀
      · subst hki
        have hfalse : ¬ ((x k).val = R ∧ ∀ j : Fin d, j ≠ k → (x j).val = 0) := by
          rintro ⟨_, hj⟩
          exact hj₀pos (hj j₀ hj₀ne)
        rw [if_neg hfalse]
      · have hfalse : ¬ ((x k).val = R ∧ ∀ j : Fin d, j ≠ k → (x j).val = 0) := by
          rintro ⟨_, hj⟩
          have h0 : (x i₀).val = 0 := hj i₀ (Ne.symm hki)
          omega
        rw [if_neg hfalse]

lemma zeroExtendAxes_castSucc_redBallCirc (F : Type*) [Zero F] [One F] (d R : ℕ) :
    zeroExtendAxes (fun _ => Fin.castSucc) (redBallCirc F d R) = redBallInterior F d R := by
  classical
  funext x
  by_cases hx : ∀ i : Fin d, ∃ a : Fin R, Fin.castSucc a = x i
  · simp only [zeroExtendAxes, dif_pos hx, redBallCirc, redBallInterior]
    have hlt : ∀ i : Fin d, (x i).val < R := by
      intro i
      rcases hx i with ⟨a, ha⟩
      rw [← ha]
      exact a.isLt
    have hval : ∀ i : Fin d, (Classical.choose (hx i)).val = (x i).val := by
      intro i
      have hspec := Classical.choose_spec (hx i)
      exact congrArg Fin.val hspec
    simp_rw [hval]
    simp [hlt]
  · simp only [zeroExtendAxes, dif_neg hx, redBallInterior]
    have hnot : ¬ ∀ i : Fin d, (x i).val < R := by
      intro hall
      exact hx fun i => ⟨⟨(x i).val, hall i⟩, by ext; rfl⟩
    simp [hnot]

theorem cpRank_redBallInterior (F : Type*) [CommSemiring F] (d R : ℕ) :
    cpRank F (redBallInterior F d R) = cpRank F (redBallCirc F d R) := by
  rw [← zeroExtendAxes_castSucc_redBallCirc F d R]
  exact cpRank_zeroExtendAxes F (fun _ => Fin.castSucc_injective R) (redBallCirc F d R)

theorem waringRank_redBallInterior (F : Type*) [CommSemiring F] (d R : ℕ) :
    waringRank F (redBallInterior F d R) = waringRank F (redBallCirc F d R) := by
  rw [← zeroExtendAxes_castSucc_redBallCirc F d R]
  exact waringRank_zeroExtendSymAxes F (Fin.castSucc_injective R) (redBallCirc F d R)

theorem borderRank_redBallInterior (F : Type*) [CommSemiring F] [TopologicalSpace F] (d R : ℕ) :
    borderRank F (redBallInterior F d R) = borderRank F (redBallCirc F d R) := by
  rw [← zeroExtendAxes_castSucc_redBallCirc F d R]
  exact borderRank_zeroExtendAxes F (fun _ => Fin.castSucc_injective R) (redBallCirc F d R)

theorem symBorderRank_redBallInterior (F : Type*) [CommSemiring F] [TopologicalSpace F] (d R : ℕ) :
    symBorderRank F (redBallInterior F d R) = symBorderRank F (redBallCirc F d R) := by
  rw [← zeroExtendAxes_castSucc_redBallCirc F d R]
  exact symBorderRank_zeroExtendSymAxes F (Fin.castSucc_injective R) (redBallCirc F d R)

end Equivalences

end LatticeBall
