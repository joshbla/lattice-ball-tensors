import LatticeBall.Basic
import LatticeBall.Squares
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix Flattenings, Sums of Squares, and Tensor-Train Tightness

Formalisation of Section 2 of `paper/tensor.tex` (`sec:flattenings`):

* Lemma `lem:nested-flat` (`nested_flatteningRank`): exact field-independent formula for the
  `k : (d - k)` flattening rank of `ballTensor F d R` via `nestedThreshold`, with upper bound
  `min |L_k| |L_{d-k}|`.
* Proposition `prop:four-square-flat`: exact flattening ranks whenever `d - k ≥ 4` or `k ≥ 4`,
  including parts (a)–(d) and the asymptotic `5/6 * R^2 + O(log R^2)` for `d ≥ 7, k = 3`.
* Proposition `prop:single-axis`: `rank_{1:(d-1), F}(T_{d,R}) = R + 1` for all `d ≥ 4`.
* Proposition `prop:universal-ub` (`symBorderRank_ballTensor_le`): direct real Vandermonde
  extraction lemma (`hasSymBorderRankLe_poly_coeff_sum`, `hasSymBorderRankLe_poly_le`,
  `hasSymBorderRankLe_poly_eq`) yielding `bR_ℂ ≤ bR_ℝ ≤ bR_{S,ℝ} ≤ R^2 + 1`.
* Corollary `cor:d8-border` (`d8_borderRank_eq`): all four border ranks of `T_{d,R}` equal
  `R^2 + 1` for every `d ≥ 8`.
* Proposition `prop:33-rank`: `rank_{3:3, F}(T_{6,R}) = R^2 + 1 - 2 g(R^2) = 2/3 R^2 + O(log R^2)`.
* Proposition `prop:22-23-rank`: exact `2:2` and `2:3` flattening rank formulas via adjacent
  collisions, step bound `{1, 2}`, odd-`R` collision obstruction (`a ≥ 2`), no collisions for
  odd `R ≤ 9`, and the explicit first odd-`R` collision at `R = 11` (rows `9, 10`, gap `112`).
* Proposition `prop:tt-tight`: explicit tensor-train (TT) decomposition structure, general
  flattening lower bound, explicit `0/1` prefix/suffix TT decomposition of `ballTensor F d R`
  with bond dimensions `min |L_k| |L_{d-k}|`, and exact tightness for `d ≥ 8`.
* Example (`d = 8, R = 10`): `|L_1| = 11`, `|L_2| = 44`, `|L_3| = 86`, `|L_4| = 101`, and the
  exact TT-rank profile `[11, 44, 86, 101, 86, 44, 11]` over every field `F`.
-/

namespace LatticeBall

open Finset Filter Topology Matrix Asymptotics

/-! ## Section 2.0: Nested threshold helper and Lemma `lem:nested-flat` -/

section NestedFlat

lemma zero_mem_sumSqSet (k : ℕ) : 0 ∈ sumSqSet k :=
  ⟨fun _ => 0, by simp⟩

lemma zero_mem_levelSet (k R : ℕ) : 0 ∈ levelSet k R :=
  mem_levelSet.mpr ⟨Nat.zero_le _, zero_mem_sumSqSet k⟩

lemma sq_mem_levelSet_of_pos {k : ℕ} (hk : 1 ≤ k) (R : ℕ) : R ^ 2 ∈ levelSet k R := by
  rw [mem_levelSet]
  refine ⟨le_refl _, sumSqSet_mono hk ?_⟩
  exact ⟨fun _ => R, by simp⟩

lemma levelSet_nonempty (k R : ℕ) : (levelSet k R).Nonempty :=
  ⟨0, zero_mem_levelSet k R⟩

lemma filter_levelSet_nonempty (l R α : ℕ) :
    ((levelSet l R).filter (· ≤ R ^ 2 - α)).Nonempty :=
  ⟨0, mem_filter.mpr ⟨zero_mem_levelSet l R, Nat.zero_le _⟩⟩

/-- For squared norm `α`, the maximum level `β ∈ L_l` satisfying `β ≤ R^2 - α`. -/
def nestedThreshold (l R α : ℕ) : ℕ :=
  ((levelSet l R).filter (· ≤ R ^ 2 - α)).max' (filter_levelSet_nonempty l R α)

lemma nestedThreshold_mem (l R α : ℕ) : nestedThreshold l R α ∈ levelSet l R :=
  (mem_filter.mp (max'_mem _ (filter_levelSet_nonempty l R α))).1

lemma nestedThreshold_le (l R α : ℕ) : nestedThreshold l R α ≤ R ^ 2 - α :=
  (mem_filter.mp (max'_mem _ (filter_levelSet_nonempty l R α))).2

lemma le_nestedThreshold {l R α β : ℕ} (hβ : β ∈ levelSet l R) (hle : β ≤ R ^ 2 - α) :
    β ≤ nestedThreshold l R α :=
  le_max' _ _ (mem_filter.mpr ⟨hβ, hle⟩)

lemma le_nestedThreshold_iff {l R α β : ℕ} (hβ : β ∈ levelSet l R) :
    β ≤ nestedThreshold l R α ↔ β ≤ R ^ 2 - α :=
  ⟨fun h => h.trans (nestedThreshold_le l R α), le_nestedThreshold hβ⟩

lemma add_le_sq_iff_le_nestedThreshold {l R α β : ℕ} (hα : α ≤ R ^ 2) (hβ : β ∈ levelSet l R) :
    α + β ≤ R ^ 2 ↔ β ≤ nestedThreshold l R α := by
  rw [le_nestedThreshold_iff hβ]
  omega

lemma nestedThreshold_anti (l R : ℕ) : Antitone (nestedThreshold l R) := by
  intro a b hab
  exact le_nestedThreshold (nestedThreshold_mem l R b)
    ((nestedThreshold_le l R b).trans (Nat.sub_le_sub_left hab (R ^ 2)))

lemma nestedThreshold_eq_sub {l R α : ℕ} (hmem : R ^ 2 - α ∈ levelSet l R) :
    nestedThreshold l R α = R ^ 2 - α :=
  le_antisymm (nestedThreshold_le l R α) (le_nestedThreshold hmem (le_refl _))

lemma exists_tuple_sum_sq_eq {k R α : ℕ} (hα : α ∈ levelSet k R) :
    ∃ x : Fin k → Fin (R + 1), ∑ i : Fin k, (x i).val ^ 2 = α := by
  obtain ⟨hle, x, hx⟩ := mem_levelSet.mp hα
  refine ⟨fun i => ⟨x i, ?_⟩, hx⟩
  have hsq : x i ^ 2 ≤ R ^ 2 := by
    have hi : x i ^ 2 ≤ ∑ j : Fin k, x j ^ 2 :=
      single_le_sum (f := fun j => x j ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  nlinarith

private lemma sum_sq_cutCombine {d k R : ℕ} (hk : k ≤ d)
    (x : Fin k → Fin (R + 1)) (y : Fin (d - k) → Fin (R + 1)) :
    ∑ i : Fin d, (cutCombine (ι := fun _ => Fin (R + 1)) hk x y i).val ^ 2 =
      (∑ i : Fin k, (x i).val ^ 2) + (∑ j : Fin (d - k), (y j).val ^ 2) := by
  rw [← sum_filter_add_sum_filter_not (s := (univ : Finset (Fin d))) (p := fun i : Fin d => i.val < k)]
  congr 1
  · refine sum_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a _ b _ hab
      exact Fin.ext (congrArg (fun z : Fin k => z.val) hab)
    · intro b _
      exact ⟨Fin.castLE hk b, mem_filter.mpr ⟨mem_univ _, b.isLt⟩, rfl⟩
    · intro i hi
      have hlt : i.val < k := (mem_filter.mp hi).2
      simp [cutCombine, hlt]
  · refine sum_bij (fun i hi => ⟨i.val - k, by
        have hnot : ¬ i.val < k := (mem_filter.mp hi).2
        have hlt := i.isLt
        omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a ha b hb hab
      have hna : ¬ a.val < k := (mem_filter.mp ha).2
      have hnb : ¬ b.val < k := (mem_filter.mp hb).2
      have hval : a.val - k = b.val - k := congrArg (fun z : Fin (d - k) => z.val) hab
      exact Fin.ext (by omega)
    · intro b _
      refine ⟨⟨k + b.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, ?_⟩
      ext
      dsimp
      omega
    · intro i hi
      have hnot : ¬ i.val < k := (mem_filter.mp hi).2
      simp [cutCombine, hnot]

/-- A lower-triangular `0/1` matrix `(i, j) ↦ 1{j ≤ i}` on `Fin m` has determinant `1`. -/
private lemma det_lowerTri_ones (F : Type*) [CommRing F] (m : ℕ) :
    (Matrix.of (fun i j : Fin m => if j ≤ i then (1 : F) else 0)).det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp
  · intro σ _ hσ
    have hex : ∃ i : Fin m, σ i < i := by
      by_contra hall
      push Not at hall
      have hsum : ∑ i : Fin m, (σ i).val = ∑ i : Fin m, i.val :=
        Equiv.sum_comp σ (fun i : Fin m => i.val)
      have hle : ∀ i ∈ (univ : Finset (Fin m)), i.val ≤ (σ i).val := fun i _ => hall i
      have heq : ∀ i ∈ (univ : Finset (Fin m)), i.val = (σ i).val :=
        (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm
      apply hσ
      ext i
      exact (heq i (mem_univ i)).symm
    obtain ⟨i, hi⟩ := hex
    have hnot : ¬ i ≤ σ i := not_le.mpr hi
    have hprod : (∏ j : Fin m, (if j ≤ σ j then (1 : F) else 0)) = 0 :=
      Finset.prod_eq_zero (mem_univ i) (by simp [hnot])
    simp [hprod]
  · intro h; exact (h (mem_univ _)).elim

/-- The reduced binary threshold matrix `M^{(k, l)}_{α, β} = 1{α + β ≤ R^2}` on `L_k × L_l`. -/
def thresholdMatrix (F : Type*) [Zero F] [One F] (k l R : ℕ) :
    Matrix (levelSet k R) (levelSet l R) F :=
  fun α β => if α.1 + β.1 ≤ R ^ 2 then 1 else 0

lemma rank_thresholdMatrix (F : Type*) [Field F] (k l R : ℕ) :
    (thresholdMatrix F k l R).rank = ((levelSet k R).image (nestedThreshold l R)).card := by
  classical
  let S : Finset ℕ := (levelSet k R).image (nestedThreshold l R)
  apply le_antisymm
  · let A : Matrix (levelSet k R) S F :=
      fun α s => if nestedThreshold l R α.1 = s.1 then 1 else 0
    let B : Matrix S (levelSet l R) F :=
      fun s β => if β.1 ≤ s.1 then 1 else 0
    have hfac : thresholdMatrix F k l R = A * B := by
      ext α β
      rw [Matrix.mul_apply]
      have hmemS : nestedThreshold l R α.1 ∈ S := mem_image_of_mem _ α.2
      rw [Finset.sum_eq_single (⟨nestedThreshold l R α.1, hmemS⟩ : S)]
      · simp only [A, B, thresholdMatrix, ↓reduceIte, one_mul]
        have hαle : α.1 ≤ R ^ 2 := (mem_levelSet.mp α.2).1
        have hiff := add_le_sq_iff_le_nestedThreshold hαle β.2
        by_cases h : α.1 + β.1 ≤ R ^ 2
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (mt hiff.mpr h)]
      · intro s _ hs
        have hne : nestedThreshold l R α.1 ≠ s.1 := fun h => hs (Subtype.ext h.symm)
        simp [A, hne]
      · intro h; exact (h (mem_univ _)).elim
    rw [hfac]
    calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
      _ ≤ Fintype.card S := Matrix.rank_le_card_width A
      _ = S.card := Fintype.card_coe S
  · let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin S.card, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
    have hex_row : ∀ i : Fin S.card, ∃ α : levelSet k R, nestedThreshold l R α.1 = e i := by
      intro i
      obtain ⟨α, hα, hEq⟩ := mem_image.mp (he_mem i)
      exact ⟨⟨α, hα⟩, hEq⟩
    let r : Fin S.card → levelSet k R := fun i => Classical.choose (hex_row i)
    have hr : ∀ i : Fin S.card, nestedThreshold l R (r i).1 = e i :=
      fun i => Classical.choose_spec (hex_row i)
    have hc_mem : ∀ j : Fin S.card, e j ∈ levelSet l R := by
      intro j
      rw [← hr j]
      exact nestedThreshold_mem l R (r j).1
    let c : Fin S.card → levelSet l R := fun j => ⟨e j, hc_mem j⟩
    let N : Matrix (Fin S.card) (Fin S.card) F := (thresholdMatrix F k l R).submatrix r c
    have hN : N = Matrix.of (fun i j : Fin S.card => if j ≤ i then (1 : F) else 0) := by
      ext i j
      simp only [N, Matrix.submatrix_apply, thresholdMatrix, Matrix.of_apply, c]
      have hαle : (r i).1 ≤ R ^ 2 := (mem_levelSet.mp (r i).2).1
      have hiff : (r i).1 + e j ≤ R ^ 2 ↔ j ≤ i := by
        rw [add_le_sq_iff_le_nestedThreshold hαle (hc_mem j), hr i]
        exact e.le_iff_le
      by_cases h : j ≤ i
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    have hdet : N.det ≠ 0 := by
      rw [hN, det_lowerTri_ones]
      exact one_ne_zero
    calc S.card = Fintype.card (Fin S.card) := (Fintype.card_fin S.card).symm
      _ = N.rank := (Matrix.rank_of_det_ne_zero hdet).symm
      _ ≤ (thresholdMatrix F k l R).rank := Matrix.rank_submatrix_le _ r c

/-- Lemma `lem:nested-flat` of `paper/tensor.tex`: for all `k ≤ d`, `R : ℕ`, and every field `F`,
the `k : (d - k)` flattening rank of `ballTensor F d R` equals the number of distinct nested
thresholds `max (L_{d-k} ∩ [0, R^2 - α])` as `α` ranges over `L_k`. -/
theorem nested_flatteningRank (F : Type*) [Field F] {d k : ℕ} (hk : k ≤ d) (R : ℕ) :
    cutFlatteningRank F hk (ballTensor F d R) =
      ((levelSet k R).image (nestedThreshold (d - k) R)).card := by
  classical
  rw [cutFlatteningRank_ballTensor_eq_redBallTensor F hk R, ← rank_thresholdMatrix F k (d - k) R]
  unfold cutFlatteningRank
  let rowSq : (Fin k → Fin (R + 1)) → ℕ := fun x => ∑ i : Fin k, (x i).val ^ 2
  let colSq : (Fin (d - k) → Fin (R + 1)) → ℕ := fun y => ∑ j : Fin (d - k), (y j).val ^ 2
  have hentry : ∀ (x : Fin k → Fin (R + 1)) (y : Fin (d - k) → Fin (R + 1)),
      cutFlattening hk (redBallTensor F d R) x y =
        if rowSq x + colSq y ≤ R ^ 2 then 1 else 0 := by
    intro x y
    simp only [cutFlattening, redBallTensor, rowSq, colSq]
    rw [sum_sq_cutCombine hk x y]
  apply le_antisymm
  · let P : Matrix (Fin k → Fin (R + 1)) (levelSet k R) F :=
      fun x α => if rowSq x = α.1 then 1 else 0
    let Q : Matrix (levelSet (d - k) R) (Fin (d - k) → Fin (R + 1)) F :=
      fun β y => if colSq y = β.1 then 1 else 0
    have hfac : cutFlattening hk (redBallTensor F d R) = P * thresholdMatrix F k (d - k) R * Q := by
      ext x y
      rw [hentry x y, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply]
      by_cases hx : rowSq x ≤ R ^ 2
      · have hxmem : rowSq x ∈ levelSet k R :=
          mem_levelSet.mpr ⟨hx, ⟨fun i => (x i).val, rfl⟩⟩
        by_cases hy : colSq y ≤ R ^ 2
        · have hymem : colSq y ∈ levelSet (d - k) R :=
            mem_levelSet.mpr ⟨hy, ⟨fun j => (y j).val, rfl⟩⟩
          rw [Finset.sum_eq_single (⟨colSq y, hymem⟩ : levelSet (d - k) R)]
          · rw [Finset.sum_eq_single (⟨rowSq x, hxmem⟩ : levelSet k R)]
            · simp [P, Q, thresholdMatrix]
            · intro α _ hα
              have hne : rowSq x ≠ α.1 := fun h => hα (Subtype.ext h.symm)
              simp [P, hne]
            · intro h; exact (h (mem_univ _)).elim
          · intro β _ hβ
            have hne : colSq y ≠ β.1 := fun h => hβ (Subtype.ext h.symm)
            simp [Q, hne]
          · intro h; exact (h (mem_univ _)).elim
        · have hnot : ¬ rowSq x + colSq y ≤ R ^ 2 := by omega
          rw [if_neg hnot]
          symm
          refine Finset.sum_eq_zero fun β _ => ?_
          have hne : colSq y ≠ β.1 := by
            have hβle : β.1 ≤ R ^ 2 := (mem_levelSet.mp β.2).1
            omega
          simp [Q, hne]
      · have hnot : ¬ rowSq x + colSq y ≤ R ^ 2 := by omega
        rw [if_neg hnot]
        symm
        refine Finset.sum_eq_zero fun β _ => ?_
        have hzero : (∑ α : levelSet k R, P x α * thresholdMatrix F k (d - k) R α β) = 0 := by
          refine Finset.sum_eq_zero fun α _ => ?_
          have hne : rowSq x ≠ α.1 := by
            have hαle : α.1 ≤ R ^ 2 := (mem_levelSet.mp α.2).1
            omega
          simp [P, hne]
        rw [hzero, zero_mul]
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · let rRep : levelSet k R → (Fin k → Fin (R + 1)) :=
      fun α => Classical.choose (exists_tuple_sum_sq_eq α.2)
    have hrRep : ∀ α : levelSet k R, rowSq (rRep α) = α.1 :=
      fun α => Classical.choose_spec (exists_tuple_sum_sq_eq α.2)
    let cRep : levelSet (d - k) R → (Fin (d - k) → Fin (R + 1)) :=
      fun β => Classical.choose (exists_tuple_sum_sq_eq β.2)
    have hcRep : ∀ β : levelSet (d - k) R, colSq (cRep β) = β.1 :=
      fun β => Classical.choose_spec (exists_tuple_sum_sq_eq β.2)
    have hsub : thresholdMatrix F k (d - k) R =
        (cutFlattening hk (redBallTensor F d R)).submatrix rRep cRep := by
      ext α β
      simp only [Matrix.submatrix_apply, hentry, hrRep, hcRep, thresholdMatrix]
    rw [hsub]
    exact Matrix.rank_submatrix_le _ rRep cRep

/-- Field-independence of all matrix flattening ranks of `ballTensor`. -/
theorem cutFlatteningRank_ballTensor_field_indep (F E : Type*) [Field F] [Field E]
    {d k : ℕ} (hk : k ≤ d) (R : ℕ) :
    cutFlatteningRank F hk (ballTensor F d R) = cutFlatteningRank E hk (ballTensor E d R) := by
  rw [nested_flatteningRank F hk R, nested_flatteningRank E hk R]

/-- Universal flattening upper bound `rank_{k:(d-k), F}(T_{d,R}) ≤ min(|L_k|, |L_{d-k}|)`. -/
theorem cutFlatteningRank_ballTensor_le_min (F : Type*) [Field F] {d k : ℕ} (hk : k ≤ d) (R : ℕ) :
    cutFlatteningRank F hk (ballTensor F d R) ≤ min (levelSet k R).card (levelSet (d - k) R).card := by
  rw [nested_flatteningRank F hk R, le_min_iff]
  refine ⟨Finset.card_image_le, ?_⟩
  refine Finset.card_le_card ?_
  intro β hβ
  obtain ⟨α, _, rfl⟩ := mem_image.mp hβ
  exact nestedThreshold_mem (d - k) R α

/-- Symmetry of the `k : (d - k)` and `(d - k) : k` flattening ranks of `ballTensor`. -/
theorem cutFlatteningRank_ballTensor_symm (F : Type*) [Field F] {d k : ℕ} (hk : k ≤ d) (R : ℕ) :
    cutFlatteningRank F hk (ballTensor F d R) =
      cutFlatteningRank F (Nat.sub_le d k) (ballTensor F d R) := by
  rw [cutFlatteningRank_eq_flatteningRank, ← flatteningRank_compl F (cutSet k)]
  have hcard : (cutSet (d := d) k)ᶜ.card = (cutSet (d := d) (d - k)).card := by
    rw [Finset.card_compl, Fintype.card_fin, card_cutSet hk, card_cutSet (Nat.sub_le d k)]
  rw [(ballTensor_isSymmetric F d R).flatteningRank_eq_of_card_eq F hcard]
  exact (cutFlatteningRank_eq_flatteningRank F (Nat.sub_le d k) (ballTensor F d R)).symm

end NestedFlat

/-! ## Section 2.1: Four-square flattenings, single-axis rank, and `d ≥ 8` border rank -/

section FourSquareAndSingleAxis

/-- Proposition `prop:four-square-flat` (left form): whenever `d - k ≥ 4`, the `k : (d - k)`
flattening rank of `ballTensor F d R` equals `|L_k|` over every field `F`. -/
theorem cutFlatteningRank_ballTensor_of_four_le_sub (F : Type*) [Field F]
    {d k : ℕ} (hk : k ≤ d) (h4 : 4 ≤ d - k) (R : ℕ) :
    cutFlatteningRank F hk (ballTensor F d R) = (levelSet k R).card := by
  rw [nested_flatteningRank F hk R]
  have hL : levelSet (d - k) R = range (R ^ 2 + 1) := levelSet_eq_range_of_four_le (d - k) R h4
  have hEq : ∀ α ∈ levelSet k R, nestedThreshold (d - k) R α = R ^ 2 - α := by
    intro α hα
    apply nestedThreshold_eq_sub
    rw [hL, mem_range]
    have hαle : α ≤ R ^ 2 := (mem_levelSet.mp hα).1
    omega
  rw [Finset.image_congr hEq]
  refine Finset.card_image_of_injOn ?_
  intro a ha b hb hab
  have ha' : a ≤ R ^ 2 := (mem_levelSet.mp ha).1
  have hb' : b ≤ R ^ 2 := (mem_levelSet.mp hb).1
  omega

/-- Proposition `prop:four-square-flat` (symmetric form): whenever `k ≥ 4`, the `k : (d - k)`
flattening rank of `ballTensor F d R` equals `|L_{d-k}|` over every field `F`. -/
theorem cutFlatteningRank_ballTensor_of_four_le (F : Type*) [Field F]
    {d k : ℕ} (hk : k ≤ d) (h4 : 4 ≤ k) (R : ℕ) :
    cutFlatteningRank F hk (ballTensor F d R) = (levelSet (d - k) R).card := by
  rw [cutFlatteningRank_ballTensor_symm F hk R]
  exact cutFlatteningRank_ballTensor_of_four_le_sub F (Nat.sub_le d k) (by omega) R

/-- Proposition `prop:four-square-flat`(a): for `d ≥ 5`, `rank_{1:(d-1), F}(T_{d,R}) = R + 1`. -/
theorem cutFlatteningRank_one_of_five_le (F : Type*) [Field F]
    {d : ℕ} (hd : 5 ≤ d) (R : ℕ) :
    cutFlatteningRank F (by omega : 1 ≤ d) (ballTensor F d R) = R + 1 := by
  rw [cutFlatteningRank_ballTensor_of_four_le_sub F (by omega) (by omega) R, card_levelSet_one]

/-- Proposition `prop:four-square-flat`(b): for `d ≥ 6`, `rank_{2:(d-2), F}(T_{d,R}) = |L_2|`.
(Landau's asymptotic `|L_2| ~ K R^2 / √(log R^2)` with Landau–Ramanujan constant `K ≈ 0.7642`
is an external classical citation.) -/
theorem cutFlatteningRank_two_of_six_le (F : Type*) [Field F]
    {d : ℕ} (hd : 6 ≤ d) (R : ℕ) :
    cutFlatteningRank F (by omega : 2 ≤ d) (ballTensor F d R) = (levelSet 2 R).card :=
  cutFlatteningRank_ballTensor_of_four_le_sub F (by omega) (by omega) R

/-- Proposition `prop:four-square-flat`(c) (exact formula): for `d ≥ 7`,
`rank_{3:(d-3), F}(T_{d,R}) = R^2 + 1 - g(R^2)`. -/
theorem cutFlatteningRank_three_of_seven_le (F : Type*) [Field F]
    {d : ℕ} (hd : 7 ≤ d) (R : ℕ) :
    cutFlatteningRank F (by omega : 3 ≤ d) (ballTensor F d R) = R ^ 2 + 1 - gapCount (R ^ 2) := by
  rw [cutFlatteningRank_ballTensor_of_four_le_sub F (by omega) (by omega) R, card_levelSet_three]

private lemma tendsto_sq_atTop : Tendsto (fun R : ℕ => R ^ 2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun R hR => by nlinarith⟩

private lemma gapCount_le_succ (N : ℕ) : gapCount N ≤ N + 1 := by
  unfold gapCount gapSet
  calc ((range (N + 1)).filter IsGap).card ≤ (range (N + 1)).card := card_filter_le _ _
    _ = N + 1 := card_range _

private lemma const_isBigO_log_sq :
    (fun _ : ℕ => (1 : ℝ)) =O[atTop] (fun R : ℕ => Real.log ((R ^ 2 : ℕ) : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_sq_atTop)).eventually (eventually_ge_atTop 1)]
    with R hlog
  change 1 ≤ Real.log ((R ^ 2 : ℕ) : ℝ) at hlog
  simp only [Real.norm_eq_abs, abs_one, one_mul, abs_of_pos (by linarith : 0 < Real.log ((R ^ 2 : ℕ) : ℝ))]
  exact hlog

/-- Proposition `prop:four-square-flat`(c) (asymptotic): for `d ≥ 7`,
`rank_{3:(d-3), F}(T_{d,R}) = (5/6) R^2 + O(log R^2)` as `R → ∞`. -/
theorem cutFlatteningRank_three_of_seven_le_isBigO (F : Type*) [Field F]
    {d : ℕ} (hd : 7 ≤ d) :
    (fun R : ℕ => (cutFlatteningRank F (by omega : 3 ≤ d) (ballTensor F d R) : ℝ) -
        (5 : ℝ) / 6 * ((R ^ 2 : ℕ) : ℝ)) =O[atTop]
      (fun R : ℕ => Real.log ((R ^ 2 : ℕ) : ℝ)) := by
  have hg : (fun R : ℕ => (gapCount (R ^ 2) : ℝ) - ((R ^ 2 : ℕ) : ℝ) / 6) =O[atTop]
      (fun R : ℕ => Real.log ((R ^ 2 : ℕ) : ℝ)) :=
    gapCount_isBigO.comp_tendsto tendsto_sq_atTop
  have hsub := const_isBigO_log_sq.sub hg
  refine hsub.congr' (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun _ => rfl)
  dsimp only
  rw [cutFlatteningRank_three_of_seven_le F hd R]
  have hle : gapCount (R ^ 2) ≤ R ^ 2 + 1 := gapCount_le_succ (R ^ 2)
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Proposition `prop:four-square-flat`(d): for `d ≥ 8` and `4 ≤ k ≤ d - 4`,
`rank_{k:(d-k), F}(T_{d,R}) = R^2 + 1`. -/
theorem cutFlatteningRank_middle_of_eight_le (F : Type*) [Field F]
    {d k : ℕ} (hd : 8 ≤ d) (hk1 : 4 ≤ k) (hk2 : k ≤ d - 4) (R : ℕ) :
    cutFlatteningRank F (by omega : k ≤ d) (ballTensor F d R) = R ^ 2 + 1 := by
  rw [cutFlatteningRank_ballTensor_of_four_le_sub F (by omega) (by omega) R,
    levelSet_eq_range_of_four_le k R hk1, card_range]

/-- Proposition `prop:single-axis`: for every `d ≥ 4`, every `R : ℕ`, and every field `F`,
`rank_{1:(d-1), F}(T_{d,R}) = R + 1`. -/
theorem cutFlatteningRank_one_of_four_le (F : Type*) [Field F]
    {d : ℕ} (hd : 4 ≤ d) (R : ℕ) :
    cutFlatteningRank F (by omega : 1 ≤ d) (ballTensor F d R) = R + 1 := by
  by_cases hd5 : 5 ≤ d
  · exact cutFlatteningRank_one_of_five_le F hd5 R
  · have hd4 : d = 4 := by omega
    subst hd4
    rw [nested_flatteningRank F (by omega : 1 ≤ 4) R]
    have h41 : 4 - 1 = 3 := rfl
    rw [h41, ← card_levelSet_one R]
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne) (by omega)
    obtain ⟨ha_le, xa, hxa⟩ := mem_levelSet.mp ha
    obtain ⟨hb_le, xb, hxb⟩ := mem_levelSet.mp hb
    have ha_eq : a = (xa 0) ^ 2 := by simpa using hxa.symm
    have hb_eq : b = (xb 0) ^ 2 := by simpa using hxb.symm
    let i := xa 0
    let j := xb 0
    have hij : i < j := by nlinarith
    have hjR : j ≤ R := by nlinarith
    have hex : ∃ m ∈ levelSet 3 R, R ^ 2 - b < m ∧ m ≤ R ^ 2 - a := by
      by_cases hi0 : i = 0
      · refine ⟨R ^ 2, sq_mem_levelSet_of_pos (by decide : 1 ≤ 3) R, ?_, ?_⟩
        · have hbpos : 0 < b := by rw [hb_eq]; nlinarith
          omega
        · have ha0 : a = 0 := by rw [ha_eq]; change i ^ 2 = 0; rw [hi0]; simp
          rw [ha0]; simp
      · have hi1 : 1 ≤ i := by omega
        have hbge : a + 3 ≤ b := by
          have : (i + 1) ^ 2 ≤ j ^ 2 := by nlinarith
          nlinarith
        have h3le : 3 ≤ R ^ 2 - a := by omega
        let n := R ^ 2 - a - 2
        have hno := gap_no_three_consecutive n
        have hor : ¬ IsGap n ∨ ¬ IsGap (n + 1) ∨ ¬ IsGap (n + 2) := by tauto
        rcases hor with h0 | h1 | h2
        · refine ⟨n, mem_levelSet.mpr ⟨by omega, (mem_sumSqSet_three_iff n).mpr h0⟩, by omega, by omega⟩
        · refine ⟨n + 1, mem_levelSet.mpr ⟨by omega, (mem_sumSqSet_three_iff (n + 1)).mpr h1⟩, by omega, by omega⟩
        · refine ⟨n + 2, mem_levelSet.mpr ⟨by omega, (mem_sumSqSet_three_iff (n + 2)).mpr h2⟩, by omega, by omega⟩
    obtain ⟨m, hmL, hmlt, hmle⟩ := hex
    have hm1 : m ≤ nestedThreshold 3 R a := le_nestedThreshold hmL hmle
    have hm2 : nestedThreshold 3 R b ≤ R ^ 2 - b := nestedThreshold_le 3 R b
    omega

end FourSquareAndSingleAxis

/-! ## Section 2.1 (cont.): Universal Vandermonde upper bound (`prop:universal-ub`) and `cor:d8-border` -/

section UniversalUpperBound

/-- Existence of real Vandermonde nodes `c_0, ..., c_M` and inverse weights `μ` satisfying
`∑_j μ n j * c j ^ r = δ_{n, r}` for `0 ≤ n, r ≤ M`. -/
theorem exists_vandermonde_weights (M : ℕ) :
    ∃ (c : Fin (M + 1) → ℝ) (μ : Fin (M + 1) → Fin (M + 1) → ℝ),
      ∀ n r : Fin (M + 1), ∑ j : Fin (M + 1), μ n j * c j ^ r.val = if n = r then 1 else 0 := by
  let c : Fin (M + 1) → ℝ := fun j => (j.val : ℝ)
  have hc_inj : Function.Injective c := by
    intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  let V : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := Matrix.vandermonde c
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hc_inj
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  let Vinv : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := V⁻¹
  refine ⟨c, fun n j => Vinv n j, fun n r => ?_⟩
  have hmul : (Vinv * V) n r = (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) n r := by
    rw [Matrix.nonsing_inv_mul V hunit]
  simpa only [Matrix.mul_apply, V, Matrix.vandermonde_apply, Matrix.one_apply] using hmul

/-- General Vandermonde extraction primitive: for any polynomial vector `U : α → ℝ[X]`, degree
cutoff `M`, and weights `a : Fin (M + 1) → ℝ`, the symmetric tensor
`x ↦ ∑_{n ≤ M} a_n [t^n] (∏_i U(x_i)(t))` has real symmetric border rank at most `M + 1`. -/
theorem hasSymBorderRankLe_poly_coeff_sum {d M : ℕ} {α : Type*}
    (U : α → Polynomial ℝ) (a : Fin (M + 1) → ℝ) :
    HasSymBorderRankLe (M + 1)
      (fun x : Fin d → α => ∑ n : Fin (M + 1), a n * (∏ i : Fin d, U (x i)).coeff n.val) := by
  obtain ⟨c, μ, hμ⟩ := exists_vandermonde_weights M
  let T : (Fin d → α) → ℝ :=
    fun x => ∑ n : Fin (M + 1), a n * (∏ i : Fin d, U (x i)).coeff n.val
  let A : ℝ → (Fin d → α) → ℝ := fun ε x =>
    ∑ j : Fin (M + 1),
      (∑ n : Fin (M + 1), a n * μ n j * (ε ^ n.val)⁻¹) *
        ∏ i : Fin d, (U (x i)).eval (ε * c j)
  have hWaring : ∀ ε : ℝ, HasWaringRankLe (M + 1) (A ε) := fun ε =>
    ⟨fun j => ∑ n : Fin (M + 1), a n * μ n j * (ε ^ n.val)⁻¹,
     fun j u => (U u).eval (ε * c j),
     fun _ => rfl⟩
  have hne : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  refine tendsto_hasSymBorderRankLe (l := 𝓝[Set.Ioi (0 : ℝ)] 0)
    (Eventually.of_forall hWaring) ?_
  rw [tendsto_pi_nhds]
  intro x
  let P : Polynomial ℝ := ∏ i : Fin d, U (x i)
  let D : ℕ := max (M + 1) (P.natDegree + 1)
  have hMD : M + 1 ≤ D := le_max_left _ _
  have hdegD : P.natDegree < D := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  let tail : ℝ → ℝ := fun ε =>
    ∑ k ∈ Ico (M + 1) D, P.coeff k *
      ∑ n : Fin (M + 1), a n * (∑ j : Fin (M + 1), μ n j * c j ^ k) * ε ^ (k - n.val)
  have heq : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, A ε x = T x + tail ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hprod : ∀ j : Fin (M + 1), (∏ i : Fin d, (U (x i)).eval (ε * c j)) =
        ∑ k ∈ range D, P.coeff k * (ε * c j) ^ k := by
      intro j
      rw [← Polynomial.eval_prod]
      exact Polynomial.eval_eq_sum_range' hdegD (ε * c j)
    have hA : A ε x = ∑ k ∈ range D, P.coeff k *
        ∑ n : Fin (M + 1), a n * ((ε ^ n.val)⁻¹ * ε ^ k) *
          (∑ j : Fin (M + 1), μ n j * c j ^ k) := by
      simp only [A, hprod]
      calc ∑ j : Fin (M + 1), (∑ n : Fin (M + 1), a n * μ n j * (ε ^ n.val)⁻¹) *
              ∑ k ∈ range D, P.coeff k * (ε * c j) ^ k
          = ∑ j : Fin (M + 1), ∑ k ∈ range D,
              P.coeff k * ∑ n : Fin (M + 1), a n * ((ε ^ n.val)⁻¹ * ε ^ k) * (μ n j * c j ^ k) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [mul_pow]
            ring
        _ = ∑ k ∈ range D, P.coeff k *
              ∑ n : Fin (M + 1), a n * ((ε ^ n.val)⁻¹ * ε ^ k) *
                ∑ j : Fin (M + 1), μ n j * c j ^ k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← Finset.mul_sum]
    rw [hA, ← Finset.sum_range_add_sum_Ico _ hMD]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hinner : (∑ n : Fin (M + 1), a n * ((ε ^ n.val)⁻¹ * ε ^ r.val) *
          ∑ j : Fin (M + 1), μ n j * c j ^ r.val) = a r := by
        simp_rw [hμ _ r]
        rw [Finset.sum_eq_single r]
        · simp [inv_mul_cancel₀ (pow_ne_zero r.val hε0)]
        · intro n _ hnr
          simp [hnr]
        · intro h; exact (h (mem_univ _)).elim
      rw [hinner, mul_comm]
    · refine Finset.sum_congr rfl fun k hk => ?_
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have hnk : n.val ≤ k := by
        have hk1 : M + 1 ≤ k := (mem_Ico.mp hk).1
        omega
      have hpow : (ε ^ n.val)⁻¹ * ε ^ k = ε ^ (k - n.val) := by
        have hsplit : ε ^ k = ε ^ n.val * ε ^ (k - n.val) := by
          rw [← pow_add, Nat.add_sub_of_le hnk]
        rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n.val hε0), one_mul]
      rw [hpow]
      ring
  have htail : Tendsto tail (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    have hcont : Continuous tail := by
      refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
      refine continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_pow (k - n.val))
    have h0 : tail 0 = 0 := by
      simp only [tail]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hinner : (∑ n : Fin (M + 1), a n * (∑ j : Fin (M + 1), μ n j * c j ^ k) *
          (0 : ℝ) ^ (k - n.val)) = 0 := by
        refine Finset.sum_eq_zero fun n _ => ?_
        have hpos : k - n.val ≠ 0 := by
          have hk1 : M + 1 ≤ k := (mem_Ico.mp hk).1
          omega
        simp [zero_pow hpos]
      rw [hinner, mul_zero]
    have htend : Tendsto tail (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (tail 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at htend
  have hlim : Tendsto (fun ε => T x + tail ε) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (T x)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail
  exact hlim.congr' (heq.mono fun _ h => h.symm)

/-- Specialization of `hasSymBorderRankLe_poly_coeff_sum` to `[t^{≤ M}] U(t)^d`. -/
theorem hasSymBorderRankLe_poly_le {d M : ℕ} {α : Type*} (U : α → Polynomial ℝ) :
    HasSymBorderRankLe (M + 1)
      (fun x : Fin d → α => ∑ n : Fin (M + 1), (∏ i : Fin d, U (x i)).coeff n.val) := by
  simpa only [one_mul] using hasSymBorderRankLe_poly_coeff_sum (d := d) (M := M) U (fun _ => 1)

/-- Specialization of `hasSymBorderRankLe_poly_coeff_sum` to `[t^M] U(t)^d`. -/
theorem hasSymBorderRankLe_poly_eq {d M : ℕ} {α : Type*} (U : α → Polynomial ℝ) :
    HasSymBorderRankLe (M + 1)
      (fun x : Fin d → α => (∏ i : Fin d, U (x i)).coeff M) := by
  have h := hasSymBorderRankLe_poly_coeff_sum (d := d) (M := M) U
    (fun n => if n = ⟨M, Nat.lt_succ_self M⟩ then 1 else 0)
  convert h using 1
  funext x
  symm
  rw [Finset.sum_eq_single ⟨M, Nat.lt_succ_self M⟩]
  · simp
  · intro n _ hn; simp [hn]
  · intro h'; exact (h' (mem_univ _)).elim

/-- Real symmetric border-rank upper bound on the reduced tensor `redBallTensor ℝ d R`. -/
theorem symBorderRank_redBallTensor_le (d R : ℕ) :
    symBorderRank ℝ (redBallTensor ℝ d R) ≤ ((R ^ 2 + 1 : ℕ) : ℕ∞) := by
  have h := hasSymBorderRankLe_poly_le (d := d) (M := R ^ 2)
    (fun a : Fin (R + 1) => Polynomial.monomial (a.val ^ 2) (1 : ℝ))
  have heq : (fun x : Fin d → Fin (R + 1) =>
      ∑ n : Fin (R ^ 2 + 1), (∏ i : Fin d, Polynomial.monomial ((x i).val ^ 2) (1 : ℝ)).coeff n.val) =
      redBallTensor ℝ d R := by
    funext x
    have hprod : (∏ i : Fin d, Polynomial.monomial ((x i).val ^ 2) (1 : ℝ)) =
        Polynomial.monomial (∑ i : Fin d, (x i).val ^ 2) (1 : ℝ) := by
      have hgen : ∀ s : Finset (Fin d),
          (∏ i ∈ s, Polynomial.monomial ((x i).val ^ 2) (1 : ℝ)) =
            Polynomial.monomial (∑ i ∈ s, (x i).val ^ 2) (1 : ℝ) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s has ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih, Polynomial.monomial_mul_monomial, one_mul]
      exact hgen univ
    simp_rw [hprod, Polynomial.coeff_monomial]
    simp only [redBallTensor]
    by_cases hs : ∑ i : Fin d, (x i).val ^ 2 ≤ R ^ 2
    · rw [if_pos hs]
      rw [Finset.sum_eq_single (⟨∑ i : Fin d, (x i).val ^ 2, Nat.lt_succ_of_le hs⟩ : Fin (R ^ 2 + 1))]
      · simp
      · intro n _ hn
        have hne : ∑ i : Fin d, (x i).val ^ 2 ≠ n.val := fun h => hn (Fin.ext h.symm)
        simp [hne]
      · intro h'; exact (h' (mem_univ _)).elim
    · rw [if_neg hs]
      refine Finset.sum_eq_zero fun n _ => ?_
      have hne : ∑ i : Fin d, (x i).val ^ 2 ≠ n.val := by omega
      simp [hne]
  rw [heq] at h
  exact h.symBorderRank_le

/-- Proposition `prop:universal-ub`: universal real symmetric border-rank upper bound
`bR_ℂ(T_{d,R}) ≤ bR_ℝ(T_{d,R}) ≤ bR_{S,ℝ}(T_{d,R}) ≤ R^2 + 1`. -/
theorem symBorderRank_ballTensor_le (d R : ℕ) :
    borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ d R) ≤ borderRank ℝ (ballTensor ℝ d R) ∧
    borderRank ℝ (ballTensor ℝ d R) ≤ symBorderRank ℝ (ballTensor ℝ d R) ∧
    symBorderRank ℝ (ballTensor ℝ d R) ≤ ((R ^ 2 + 1 : ℕ) : ℕ∞) := by
  have ⟨⟨h1, h2⟩, _⟩ := border_chain (ballTensor ℝ d R)
  refine ⟨h1, h2, ?_⟩
  rw [symBorderRank_ballTensor_eq_redBallTensor ℝ d R]
  exact symBorderRank_redBallTensor_le d R

lemma ofReal_comp_ballTensor (d R : ℕ) :
    Complex.ofReal ∘ ballTensor ℝ d R = ballTensor ℂ d R := by
  funext x
  simp only [Function.comp_apply, ballTensor]
  split_ifs <;> simp

/-- Corollary `cor:d8-border`: for every `d ≥ 8` and every `R : ℕ`, all four border ranks of
`ballTensor ℝ d R` equal `R^2 + 1`. -/
theorem d8_borderRank_eq {d : ℕ} (hd : 8 ≤ d) (R : ℕ) :
    borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ d R) = ((R ^ 2 + 1 : ℕ) : ℕ∞) ∧
    borderRank ℝ (ballTensor ℝ d R) = ((R ^ 2 + 1 : ℕ) : ℕ∞) ∧
    symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ d R) = ((R ^ 2 + 1 : ℕ) : ℕ∞) ∧
    symBorderRank ℝ (ballTensor ℝ d R) = ((R ^ 2 + 1 : ℕ) : ℕ∞) := by
  refine border_chain_eq ?_ (symBorderRank_ballTensor_le d R).2.2
  rw [ofReal_comp_ballTensor d R]
  have hflat := cutFlatteningRank_middle_of_eight_le ℂ hd (le_refl 4) (by omega) R
  rw [← hflat]
  exact cutFlatteningRank_le_borderRank ℂ (by omega : 4 ≤ d) (ballTensor ℂ d R)

end UniversalUpperBound

/-! ## Section 2.2: Exact `3:3`, `2:2`, and `2:3` flattening ranks -/

section ExactLowFlattenings

private lemma isGap_mod_eight {n : ℕ} (h : IsGap n) :
    n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = 7 := by
  obtain ⟨a, q, rfl⟩ := h
  match a with
  | 0 => right; right; omega
  | 1 => right; left; omega
  | a + 2 =>
    left
    have hdiv : 8 ∣ 4 ^ (a + 2) * (8 * q + 7) := by
      have : 4 ^ (a + 2) = 16 * 4 ^ a := by rw [pow_add]; ring
      rw [this, mul_assoc]
      exact dvd_mul_of_dvd_left (by decide : 8 ∣ 16) _
    exact Nat.mod_eq_zero_of_dvd hdiv

private lemma sq_mod_eight (R : ℕ) :
    R ^ 2 % 8 = 0 ∨ R ^ 2 % 8 = 1 ∨ R ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt R (by decide : 0 < 8)
  interval_cases R % 8 <;> decide

private lemma isGap_pos {n : ℕ} (h : IsGap n) : 0 < n := by
  obtain ⟨a, q, rfl⟩ := h
  positivity

private lemma not_isGap_sq (R : ℕ) : ¬ IsGap (R ^ 2) := by
  rw [← mem_sumSqSet_three_iff]
  exact sumSqSet_mono (by decide : 1 ≤ 3) ⟨fun _ => R, by simp⟩

/-- Proposition `prop:33-rank` (exact formula): for every `R : ℕ` and every field `F`,
`rank_{3:3, F}(T_{6,R}) = R^2 + 1 - 2 g(R^2)`. -/
theorem cutFlatteningRank_three_six (F : Type*) [Field F] (R : ℕ) :
    cutFlatteningRank F (by omega : 3 ≤ 6) (ballTensor F 6 R) = R ^ 2 + 1 - 2 * gapCount (R ^ 2) := by
  rw [nested_flatteningRank F (by omega : 3 ≤ 6) R]
  have h63 : 6 - 3 = 3 := rfl
  rw [h63]
  let N := R ^ 2
  let N' : Finset ℕ := (gapSet N).image (fun γ => N - γ)
  let M : Finset ℕ := levelSet 3 R \ N'
  have hN'_sub : N' ⊆ levelSet 3 R := by
    intro α hα
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hα
    exact sub_gap_mem_levelSet_three hγ
  have hN'_card : N'.card = gapCount N := by
    unfold gapCount
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    dsimp only at hab
    have ha' : a ≤ N := (mem_gapSet.mp ha).1
    have hb' : b ≤ N := (mem_gapSet.mp hb).1
    omega
  have hM_card : M.card = N + 1 - 2 * gapCount N := by
    rw [Finset.card_sdiff_of_subset hN'_sub, card_levelSet_three R, hN'_card]
    dsimp only [N]
    omega
  have hM_iff : ∀ α, α ∈ M ↔ α ∈ levelSet 3 R ∧ N - α ∈ levelSet 3 R := by
    intro α
    simp only [M, Finset.mem_sdiff, N', mem_image, mem_gapSet]
    constructor
    · rintro ⟨hα, hnot⟩
      refine ⟨hα, ?_⟩
      have hαle : α ≤ N := (mem_levelSet.mp hα).1
      rw [mem_levelSet, mem_sumSqSet_three_iff]
      refine ⟨Nat.sub_le _ _, fun hgap => hnot ⟨N - α, ⟨Nat.sub_le _ _, hgap⟩, by omega⟩⟩
    · rintro ⟨hα, hsub⟩
      refine ⟨hα, ?_⟩
      rintro ⟨γ, ⟨hγle, hγgap⟩, rfl⟩
      have hNsub : N - (N - γ) = γ := by omega
      rw [hNsub, mem_levelSet, mem_sumSqSet_three_iff] at hsub
      exact hsub.2 hγgap
  have himg : (levelSet 3 R).image (nestedThreshold 3 R) = M := by
    ext β
    constructor
    · intro hβ
      obtain ⟨α, hα, rfl⟩ := mem_image.mp hβ
      -- Strong induction on `N - α`
      suffices ∀ d : ℕ, ∀ α ∈ levelSet 3 R, N - α = d → nestedThreshold 3 R α ∈ M by
        exact this (N - α) α hα rfl
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro α hα hd
        by_cases hαM : α ∈ M
        · have hsub : N - α ∈ levelSet 3 R := ((hM_iff α).mp hαM).2
          rw [nestedThreshold_eq_sub hsub, hM_iff]
          have hαle : α ≤ N := (mem_levelSet.mp hα).1
          exact ⟨hsub, by simpa [N, show R ^ 2 - (R ^ 2 - α) = α by dsimp only [N] at hαle; omega] using hα⟩
        · have hαle : α ≤ N := (mem_levelSet.mp hα).1
          have hsub_not : N - α ∉ levelSet 3 R := fun h => hαM ((hM_iff α).mpr ⟨hα, h⟩)
          have hγgap : IsGap (N - α) := by
            by_contra hng
            exact hsub_not (mem_levelSet.mpr ⟨Nat.sub_le _ _, (mem_sumSqSet_three_iff _).mpr hng⟩)
          have hγpos : 0 < N - α := isGap_pos hγgap
          have hα1_le : α + 1 ≤ N := by omega
          have hα1_ng : ¬ IsGap (α + 1) := by
            intro hgap1
            have h1 := isGap_mod_eight hgap1
            have h2 := isGap_mod_eight hγgap
            have hR := sq_mod_eight R
            have hsum : (α + 1) + (N - α) = R ^ 2 + 1 := by dsimp only [N]; omega
            omega
          have hα1_mem : α + 1 ∈ levelSet 3 R :=
            mem_levelSet.mpr ⟨hα1_le, (mem_sumSqSet_three_iff _).mpr hα1_ng⟩
          have hflt : (levelSet 3 R).filter (· ≤ R ^ 2 - α) =
              (levelSet 3 R).filter (· ≤ R ^ 2 - (α + 1)) := by
            ext x
            simp only [mem_filter]
            constructor
            · rintro ⟨hx, hle⟩
              refine ⟨hx, ?_⟩
              have hne : x ≠ R ^ 2 - α := fun h => hsub_not (h ▸ hx)
              omega
            · rintro ⟨hx, hle⟩
              exact ⟨hx, by omega⟩
          have hth : nestedThreshold 3 R α = nestedThreshold 3 R (α + 1) := by
            unfold nestedThreshold
            congr 1
          rw [hth]
          exact ih (N - (α + 1)) (by omega) (α + 1) hα1_mem rfl
    · intro hβM
      obtain ⟨hβL, hsubL⟩ := (hM_iff β).mp hβM
      have hβle : β ≤ N := (mem_levelSet.mp hβL).1
      refine mem_image.mpr ⟨N - β, hsubL, ?_⟩
      have hsub2 : R ^ 2 - (N - β) = β := by dsimp only [N]; omega
      rw [nestedThreshold_eq_sub (by simpa [hsub2] using hβL), hsub2]
  rw [himg, hM_card]

/-- Proposition `prop:33-rank` (asymptotic): `rank_{3:3, F}(T_{6,R}) = (2/3) R^2 + O(log R^2)`. -/
theorem cutFlatteningRank_three_six_isBigO (F : Type*) [Field F] :
    (fun R : ℕ => (cutFlatteningRank F (by omega : 3 ≤ 6) (ballTensor F 6 R) : ℝ) -
        (2 : ℝ) / 3 * ((R ^ 2 : ℕ) : ℝ)) =O[atTop]
      (fun R : ℕ => Real.log ((R ^ 2 : ℕ) : ℝ)) := by
  have hg : (fun R : ℕ => (gapCount (R ^ 2) : ℝ) - ((R ^ 2 : ℕ) : ℝ) / 6) =O[atTop]
      (fun R : ℕ => Real.log ((R ^ 2 : ℕ) : ℝ)) :=
    gapCount_isBigO.comp_tendsto tendsto_sq_atTop
  have h2g : (fun R : ℕ => 2 * ((gapCount (R ^ 2) : ℝ) - ((R ^ 2 : ℕ) : ℝ) / 6)) =O[atTop]
      (fun R : ℕ => Real.log ((R ^ 2 : ℕ) : ℝ)) :=
    hg.const_mul_left 2
  have hsub := const_isBigO_log_sq.sub h2g
  refine hsub.congr' (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun _ => rfl)
  dsimp only
  rw [cutFlatteningRank_three_six F R]
  have h2le : 2 * gapCount (R ^ 2) ≤ R ^ 2 + 1 := by
    have hsubN : (gapSet (R ^ 2)).image (fun γ => R ^ 2 - γ) ⊆ levelSet 3 R := by
      intro α hα
      obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hα
      exact sub_gap_mem_levelSet_three hγ
    have hcard : ((gapSet (R ^ 2)).image (fun γ => R ^ 2 - γ)).card = gapCount (R ^ 2) := by
      unfold gapCount
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      have ha' := (mem_gapSet.mp ha).1
      have hb' := (mem_gapSet.mp hb).1
      omega
    have hle := (Finset.card_le_card hsubN)
    rw [hcard, card_levelSet_three R] at hle
    have := gapCount_le_succ (R ^ 2)
    omega
  rw [Nat.cast_sub h2le]
  push_cast
  ring

/-- Increasing enumeration `0 = l_0 < l_1 < ... < l_{m-1}` of `levelSet k R`. -/
def levelEnum (k R : ℕ) : Fin (levelSet k R).card ↪o ℕ :=
  (levelSet k R).orderEmbOfFin rfl

lemma levelEnum_mem (k R : ℕ) (i : Fin (levelSet k R).card) :
    levelEnum k R i ∈ levelSet k R :=
  Finset.orderEmbOfFin_mem (levelSet k R) rfl i

lemma levelEnum_le_sq (k R : ℕ) (i : Fin (levelSet k R).card) :
    levelEnum k R i ≤ R ^ 2 :=
  (mem_levelSet.mp (levelEnum_mem k R i)).1

lemma levelSet_card_pos (k R : ℕ) : 1 ≤ (levelSet k R).card :=
  Finset.card_pos.mpr (levelSet_nonempty k R)

/-- The `t`-th element `l_t` in the increasing enumeration of `levelSet k R` (`t < m - 1`). -/
def levelEnumAt (k R : ℕ) (t : Fin ((levelSet k R).card - 1)) : ℕ :=
  levelEnum k R ⟨t.val, by have := levelSet_card_pos k R; omega⟩

/-- The `(t + 1)`-st element `l_{t+1}` in the increasing enumeration of `levelSet k R` (`t < m - 1`). -/
def levelEnumNext (k R : ℕ) (t : Fin ((levelSet k R).card - 1)) : ℕ :=
  levelEnum k R ⟨t.val + 1, by have := levelSet_card_pos k R; omega⟩

/-- For an antitone function `f : Fin m → ℕ` (`m ≥ 1`), the size of its image equals `m` minus the
number of adjacent equal pairs `f t = f (t + 1)`. -/
private lemma card_image_antitone_fin {m : ℕ} (hm : 1 ≤ m) {f : Fin m → ℕ} (hf : Antitone f) :
    (univ.image f).card =
      m - (univ.filter (fun t : Fin (m - 1) =>
        f ⟨t.val, by omega⟩ = f ⟨t.val + 1, by omega⟩)).card := by
  let S_eq := univ.filter (fun t : Fin (m - 1) => f ⟨t.val, by omega⟩ = f ⟨t.val + 1, by omega⟩)
  let S_lt := univ.filter (fun t : Fin (m - 1) => f ⟨t.val + 1, by omega⟩ < f ⟨t.val, by omega⟩)
  have hpart : S_eq.card + S_lt.card = m - 1 := by
    have hdisj : Disjoint S_eq S_lt := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := (mem_filter.mp ht1).2
      have h2 := (mem_filter.mp ht2).2
      omega
    have hunion : S_eq ∪ S_lt = univ := by
      ext t
      simp only [S_eq, S_lt, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have hle : f ⟨t.val + 1, by omega⟩ ≤ f ⟨t.val, by omega⟩ :=
        hf (show (⟨t.val, by omega⟩ : Fin m) ≤ ⟨t.val + 1, by omega⟩ from Nat.le_succ t.val)
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have himg : univ.image f = insert (f ⟨0, by omega⟩)
      (S_lt.image (fun t : Fin (m - 1) => f ⟨t.val + 1, by omega⟩)) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_insert, S_lt, mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      suffices ∀ k : ℕ, (hk : k < m) →
          f ⟨k, hk⟩ = f ⟨0, by omega⟩ ∨
            ∃ t : Fin (m - 1), f ⟨t.val + 1, by omega⟩ < f ⟨t.val, by omega⟩ ∧
              f ⟨t.val + 1, by omega⟩ = f ⟨k, hk⟩ by
        exact this i.val i.isLt
      intro k
      induction k with
      | zero => intro _; left; rfl
      | succ k ih =>
        intro hk
        by_cases heq : f ⟨k, by omega⟩ = f ⟨k + 1, hk⟩
        · rw [← heq]; exact ih (by omega)
        · right
          have hle : f ⟨k + 1, hk⟩ ≤ f ⟨k, by omega⟩ :=
            hf (show (⟨k, by omega⟩ : Fin m) ≤ ⟨k + 1, hk⟩ from Nat.le_succ k)
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          dsimp only
          omega
    · rintro (rfl | ⟨t, _, rfl⟩)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨t.val + 1, by omega⟩, rfl⟩
  have hnotin : f ⟨0, by omega⟩ ∉ S_lt.image (fun t : Fin (m - 1) => f ⟨t.val + 1, by omega⟩) := by
    intro hmem
    obtain ⟨t, ht, hEq⟩ := mem_image.mp hmem
    have hlt : f ⟨t.val + 1, by omega⟩ < f ⟨t.val, by omega⟩ := (mem_filter.mp ht).2
    have hle : f ⟨t.val, by omega⟩ ≤ f ⟨0, by omega⟩ :=
      hf (show (⟨0, by omega⟩ : Fin m) ≤ ⟨t.val, by omega⟩ from Nat.zero_le _)
    omega
  have hinj : Set.InjOn (fun t : Fin (m - 1) => f ⟨t.val + 1, by omega⟩) S_lt := by
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    wlog hlt : a.val < b.val generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne) (by omega)
    have hb_drop : f ⟨b.val + 1, by omega⟩ < f ⟨b.val, by omega⟩ := (mem_filter.mp hb).2
    have hle : f ⟨b.val, by omega⟩ ≤ f ⟨a.val + 1, by omega⟩ :=
      hf (show (⟨a.val + 1, by omega⟩ : Fin m) ≤ ⟨b.val, by omega⟩ by change a.val + 1 ≤ b.val; omega)
    omega
  rw [himg, Finset.card_insert_of_notMem hnotin, Finset.card_image_of_injOn hinj]
  change S_lt.card + 1 = m - S_eq.card
  omega

private lemma nestedThreshold_eq_iff_no_level {k l R : ℕ} {α₁ α₂ : ℕ}
    (h1 : α₁ ∈ levelSet k R) (h2 : α₂ ∈ levelSet k R) (hlt : α₁ < α₂) :
    nestedThreshold l R α₁ = nestedThreshold l R α₂ ↔
      ∀ j ∈ levelSet l R, ¬ (R ^ 2 - α₂ < j ∧ j ≤ R ^ 2 - α₁) := by
  have h1le : α₁ ≤ R ^ 2 := (mem_levelSet.mp h1).1
  have h2le : α₂ ≤ R ^ 2 := (mem_levelSet.mp h2).1
  constructor
  · intro heq j hj ⟨hgt, hle⟩
    have hj1 : j ≤ nestedThreshold l R α₁ := le_nestedThreshold hj hle
    have hj2 : nestedThreshold l R α₂ ≤ R ^ 2 - α₂ := nestedThreshold_le l R α₂
    omega
  · intro hno
    apply le_antisymm
    · have hm := nestedThreshold_mem l R α₁
      have hle := nestedThreshold_le l R α₁
      have hle2 : nestedThreshold l R α₁ ≤ R ^ 2 - α₂ := by
        by_contra hgt
        exact hno _ hm ⟨by omega, hle⟩
      exact le_nestedThreshold hm hle2
    · exact nestedThreshold_anti l R (le_of_lt hlt)

/-- General adjacent-collision formula for `cutFlatteningRank` using `levelEnum`. -/
theorem cutFlatteningRank_eq_sub_collisions (F : Type*) [Field F] {d k : ℕ} (hk : k ≤ d) (R : ℕ) :
    cutFlatteningRank F hk (ballTensor F d R) =
      (levelSet k R).card -
        (univ.filter (fun t : Fin ((levelSet k R).card - 1) =>
          ∀ j ∈ levelSet (d - k) R,
            ¬ (R ^ 2 - levelEnum k R ⟨t.val + 1, by have := levelSet_card_pos k R; omega⟩ < j ∧
               j ≤ R ^ 2 - levelEnum k R ⟨t.val, by have := levelSet_card_pos k R; omega⟩))).card := by
  rw [nested_flatteningRank F hk R]
  have hpos := levelSet_card_pos k R
  let e := levelEnum k R
  have himg : (levelSet k R).image (nestedThreshold (d - k) R) =
      univ.image (fun i : Fin (levelSet k R).card => nestedThreshold (d - k) R (e i)) := by
    ext y
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨α, hα, rfl⟩
      have hmem : α ∈ Set.range e := by
        dsimp only [e, levelEnum]
        rw [Finset.range_orderEmbOfFin]
        exact hα
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, levelEnum_mem k R i, rfl⟩
  rw [himg, card_image_antitone_fin hpos (fun a b hab => nestedThreshold_anti (d - k) R (e.monotone hab))]
  congr 2
  ext t
  simp only [mem_filter, mem_univ, true_and]
  have hlt : e ⟨t.val, by omega⟩ < e ⟨t.val + 1, by omega⟩ :=
    e.strictMono (show (⟨t.val, by omega⟩ : Fin (levelSet k R).card) < ⟨t.val + 1, by omega⟩ from Nat.lt_succ_self t.val)
  exact nestedThreshold_eq_iff_no_level (levelEnum_mem k R _) (levelEnum_mem k R _) hlt

/-- Proposition `prop:22-23-rank`(a): exact `2:2` flattening rank of `T_{4,R}` over every field `F`. -/
theorem cutFlatteningRank_two_four (F : Type*) [Field F] (R : ℕ) :
    cutFlatteningRank F (by omega : 2 ≤ 4) (ballTensor F 4 R) =
      (levelSet 2 R).card -
        (univ.filter (fun t : Fin ((levelSet 2 R).card - 1) =>
          ∀ j ∈ levelSet 2 R,
            ¬ (R ^ 2 - levelEnum 2 R ⟨t.val + 1, by have := levelSet_card_pos 2 R; omega⟩ < j ∧
               j ≤ R ^ 2 - levelEnum 2 R ⟨t.val, by have := levelSet_card_pos 2 R; omega⟩))).card :=
  cutFlatteningRank_eq_sub_collisions F (by omega : 2 ≤ 4) R

/-- Predicate asserting that the half-open interval `(R^2 - l_{t+1}, R^2 - l_t]` consists
entirely of Legendre three-square gaps (a `2:3` collision). -/
def IsTwoThreeCollision (R : ℕ) (t : Fin ((levelSet 2 R).card - 1)) : Prop :=
  ∀ j ∈ Finset.Ioc (R ^ 2 - levelEnumNext 2 R t) (R ^ 2 - levelEnumAt 2 R t), IsGap j

instance decidableIsTwoThreeCollision (R : ℕ) : DecidablePred (IsTwoThreeCollision R) :=
  fun _ => Finset.decidableDforallFinset

/-- Proposition `prop:22-23-rank`(b) (formula): exact `2:3` flattening rank of `T_{5,R}` over
every field `F`. -/
theorem cutFlatteningRank_two_five (F : Type*) [Field F] (R : ℕ) :
    cutFlatteningRank F (by omega : 2 ≤ 5) (ballTensor F 5 R) =
      (levelSet 2 R).card - (univ.filter (IsTwoThreeCollision R)).card := by
  rw [cutFlatteningRank_eq_sub_collisions F (by omega : 2 ≤ 5) R]
  congr 2
  ext t
  simp only [mem_filter, mem_univ, true_and, IsTwoThreeCollision, Finset.mem_Ioc,
    levelEnumAt, levelEnumNext]
  have h52 : 5 - 2 = 3 := rfl
  rw [h52]
  constructor
  · intro h j ⟨hgt, hle⟩
    by_contra hng
    have hjL : j ∈ levelSet 3 R :=
      mem_levelSet.mpr ⟨hle.trans (Nat.sub_le _ _), (mem_sumSqSet_three_iff j).mpr hng⟩
    exact h j hjL ⟨hgt, hle⟩
  · intro h j hjL ⟨hgt, hle⟩
    have hng : ¬ IsGap j := (mem_sumSqSet_three_iff j).mp (mem_levelSet.mp hjL).2
    exact hng (h j ⟨hgt, hle⟩)

/-- Proposition `prop:22-23-rank`(b): every `2:3` collision satisfies `l_{t+1} - l_t ∈ {1, 2}`. -/
theorem two_three_collision_step {R : ℕ} (t : Fin ((levelSet 2 R).card - 1))
    (hcol : ∀ j, R ^ 2 - levelEnum 2 R ⟨t.val + 1, by have := levelSet_card_pos 2 R; omega⟩ < j →
      j ≤ R ^ 2 - levelEnum 2 R ⟨t.val, by have := levelSet_card_pos 2 R; omega⟩ → IsGap j) :
    levelEnum 2 R ⟨t.val + 1, by have := levelSet_card_pos 2 R; omega⟩ -
      levelEnum 2 R ⟨t.val, by have := levelSet_card_pos 2 R; omega⟩ = 1 ∨
    levelEnum 2 R ⟨t.val + 1, by have := levelSet_card_pos 2 R; omega⟩ -
      levelEnum 2 R ⟨t.val, by have := levelSet_card_pos 2 R; omega⟩ = 2 := by
  have hpos := levelSet_card_pos 2 R
  set l0 := levelEnum 2 R ⟨t.val, by omega⟩
  set l1 := levelEnum 2 R ⟨t.val + 1, by omega⟩
  have hlt : l0 < l1 :=
    (levelEnum 2 R).strictMono (show (⟨t.val, by omega⟩ : Fin _) < ⟨t.val + 1, by omega⟩ from Nat.lt_succ_self _)
  have hl1 : l1 ≤ R ^ 2 := levelEnum_le_sq 2 R _
  by_contra hnot
  have h3 : 3 ≤ l1 - l0 := by omega
  let n := R ^ 2 - l0 - 2
  have hg0 : IsGap n := hcol n (by omega) (by omega)
  have hg1 : IsGap (n + 1) := hcol (n + 1) (by omega) (by omega)
  have hg2 : IsGap (n + 2) := hcol (n + 2) (by omega) (by omega)
  exact gap_no_three_consecutive n ⟨hg0, hg1, hg2⟩

private lemma sumSqSet_two_mod_eight {n : ℕ} (h : n ∈ sumSqSet 2) :
    n % 8 ≠ 3 ∧ n % 8 ≠ 6 ∧ n % 8 ≠ 7 := by
  obtain ⟨x, hx⟩ := h
  have hn : n = (x 0) ^ 2 + (x 1) ^ 2 := by simpa [Fin.sum_univ_succ] using hx.symm
  have h0 := sq_mod_eight (x 0)
  have h1 := sq_mod_eight (x 1)
  omega

private lemma odd_sq_mod_eight {R : ℕ} (hR : Odd R) : R ^ 2 % 8 = 1 := by
  obtain ⟨m, rfl⟩ := hR
  have : (2 * m + 1) ^ 2 = 4 * m * (m + 1) + 1 := by ring
  rw [this]
  have h2 : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
  obtain ⟨k, hk⟩ := h2
  have : 4 * m * (m + 1) + 1 = 8 * k + 1 := by linarith
  omega

/-- Proposition `prop:22-23-rank`(b): for odd `R`, every `2:3` collision has step `l_{t+1} - l_t = 1`
and gap exponent `gapExp (R^2 - l_t) ≥ 2`. -/
theorem two_three_collision_odd {R : ℕ} (hR : Odd R) (t : Fin ((levelSet 2 R).card - 1))
    (hcol : ∀ j, R ^ 2 - levelEnum 2 R ⟨t.val + 1, by have := levelSet_card_pos 2 R; omega⟩ < j →
      j ≤ R ^ 2 - levelEnum 2 R ⟨t.val, by have := levelSet_card_pos 2 R; omega⟩ → IsGap j) :
    levelEnum 2 R ⟨t.val + 1, by have := levelSet_card_pos 2 R; omega⟩ -
      levelEnum 2 R ⟨t.val, by have := levelSet_card_pos 2 R; omega⟩ = 1 ∧
    2 ≤ gapExp (R ^ 2 - levelEnum 2 R ⟨t.val, by have := levelSet_card_pos 2 R; omega⟩) := by
  have hpos := levelSet_card_pos 2 R
  set l0 := levelEnum 2 R ⟨t.val, by omega⟩
  set l1 := levelEnum 2 R ⟨t.val + 1, by omega⟩
  have hlt : l0 < l1 :=
    (levelEnum 2 R).strictMono (show (⟨t.val, by omega⟩ : Fin _) < ⟨t.val + 1, by omega⟩ from Nat.lt_succ_self _)
  have hl1_mem : l1 ∈ levelSet 2 R := levelEnum_mem 2 R _
  have hl1_le : l1 ≤ R ^ 2 := (mem_levelSet.mp hl1_mem).1
  have hl1_mod := sumSqSet_two_mod_eight (mem_levelSet.mp hl1_mem).2
  have hR_mod := odd_sq_mod_eight hR
  have hstep := two_three_collision_step t hcol
  rcases hstep with h1 | h2
  · refine ⟨h1, ?_⟩
    set γ := R ^ 2 - l0
    have hγgap : IsGap γ := hcol γ (by omega) (le_refl γ)
    have hdecomp := (isGap_iff γ).mp hγgap
    set a := gapExp γ
    set q := γ / 4 ^ a / 8
    by_contra hlt2
    have hcases : a = 0 ∨ a = 1 := by omega
    rcases hcases with ha0 | ha1
    · rw [ha0] at hdecomp
      have : γ % 8 = 7 := by omega
      have : l1 + γ = R ^ 2 + 1 := by omega
      omega
    · rw [ha1] at hdecomp
      have : γ % 8 = 4 := by omega
      have : l1 + γ = R ^ 2 + 1 := by omega
      omega
  · exfalso
    set γ := R ^ 2 - l0
    have hγge : 2 ≤ γ := by omega
    have hg0 : IsGap (γ - 1) := hcol (γ - 1) (by omega) (by omega)
    have hg1 : IsGap γ := hcol γ (by omega) (le_refl γ)
    have hcon := gap_consecutive hg0 (by simpa [show γ - 1 + 1 = γ by omega] using hg1)
    have hdiv : 16 ∣ γ := by simpa [show γ - 1 + 1 = γ by omega] using hcon.2
    have hγ8 : γ % 8 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 8 ∣ 16) hdiv)
    have hsum : l1 + γ = R ^ 2 + 2 := by omega
    omega

/-- Proposition `prop:22-23-rank`(b): for every odd `R ≤ 9` and every field `F`,
`rank_{2:3, F}(T_{5,R}) = |L_2|`. -/
theorem cutFlatteningRank_two_five_odd_le_nine (F : Type*) [Field F] {R : ℕ}
    (hR : Odd R) (hR9 : R ≤ 9) :
    cutFlatteningRank F (by omega : 2 ≤ 5) (ballTensor F 5 R) = (levelSet 2 R).card := by
  rw [cutFlatteningRank_two_five F R]
  have hempty : univ.filter (IsTwoThreeCollision R) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have hcol : ∀ j, R ^ 2 - levelEnum 2 R ⟨t.val + 1, by have := levelSet_card_pos 2 R; omega⟩ < j →
        j ≤ R ^ 2 - levelEnum 2 R ⟨t.val, by have := levelSet_card_pos 2 R; omega⟩ → IsGap j :=
      fun j h1 h2 => (mem_filter.mp ht).2 j (Finset.mem_Ioc.mpr ⟨h1, h2⟩)
    have hpos := levelSet_card_pos 2 R
    have ⟨hstep, hexp⟩ := two_three_collision_odd hR t hcol
    have hl1_le : levelEnum 2 R ⟨t.val + 1, by omega⟩ ≤ R ^ 2 := levelEnum_le_sq 2 R _
    set γ := R ^ 2 - levelEnum 2 R ⟨t.val, by omega⟩
    have hγgap : IsGap γ := hcol γ (by omega) (le_refl γ)
    have hdecomp := (isGap_iff γ).mp hγgap
    have h4pow : 16 ≤ 4 ^ gapExp γ := by
      have := Nat.pow_le_pow_right (by decide : 0 < 4) hexp
      simpa using this
    have hγge : 112 ≤ γ := by
      rw [hdecomp]
      calc 112 = 16 * 7 := by decide
        _ ≤ 4 ^ gapExp γ * (8 * (γ / 4 ^ gapExp γ / 8) + 7) :=
          Nat.mul_le_mul h4pow (Nat.le_add_left _ _)
    have hR2 : R ^ 2 ≤ 81 := by nlinarith
    have hγle : γ ≤ R ^ 2 := Nat.sub_le _ _
    omega
  rw [hempty, card_empty, Nat.sub_zero]

/-- Explicit `2:3` collision at `R = 11` (`N = 121`): rows `9` and `10` collide across gap `112`. -/
theorem two_three_collision_eleven_explicit :
    9 ∈ levelSet 2 11 ∧ 10 ∈ levelSet 2 11 ∧ IsGap 112 ∧
      nestedThreshold 3 11 9 = nestedThreshold 3 11 10 := by
  have h9 : 9 ∈ levelSet 2 11 :=
    mem_levelSet.mpr ⟨by decide, ⟨![3, 0], by decide⟩⟩
  have h10 : 10 ∈ levelSet 2 11 :=
    mem_levelSet.mpr ⟨by decide, ⟨![3, 1], by decide⟩⟩
  have h112 : IsGap 112 := ⟨2, 0, by decide⟩
  refine ⟨h9, h10, h112, ?_⟩
  have hflt : (levelSet 3 11).filter (· ≤ 11 ^ 2 - 9) =
      (levelSet 3 11).filter (· ≤ 11 ^ 2 - 10) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hle⟩
      refine ⟨hx, ?_⟩
      have hne : x ≠ 112 := by
        intro hEq
        subst hEq
        exact (mem_sumSqSet_three_iff 112).mp (mem_levelSet.mp hx).2 h112
      omega
    · rintro ⟨hx, hle⟩
      exact ⟨hx, by omega⟩
  unfold nestedThreshold
  congr 1

/-- Proposition `prop:22-23-rank`(b): at `R = 11`, the `2:3` flattening rank drops strictly below
`|L_2|` over every field `F`. -/
theorem cutFlatteningRank_two_five_eleven_lt (F : Type*) [Field F] :
    cutFlatteningRank F (by omega : 2 ≤ 5) (ballTensor F 5 11) < (levelSet 2 11).card := by
  rw [nested_flatteningRank F (by omega : 2 ≤ 5) 11]
  have h52 : 5 - 2 = 3 := rfl
  rw [h52]
  obtain ⟨h9, h10, _, hcol⟩ := two_three_collision_eleven_explicit
  have hle : ((levelSet 2 11).image (nestedThreshold 3 11)).card ≤ (levelSet 2 11).card :=
    Finset.card_image_le
  refine lt_of_le_of_ne hle fun heq => ?_
  have hinj := Finset.card_image_iff.mp heq
  have := hinj h9 h10 hcol
  omega

end ExactLowFlattenings

/-! ## Section 2.3: Tensor-train decomposition and tightness (`prop:tt-tight`) -/

section TensorTrain

/-- Extended bond dimensions `r_0 = 1, r_1, ..., r_{d-1}, r_d = 1` for `r : Fin (d - 1) → ℕ`. -/
def ttBondDim {d : ℕ} (r : Fin (d - 1) → ℕ) (k : ℕ) : ℕ :=
  if h1 : 1 ≤ k then
    if h2 : k < d then r ⟨k - 1, by omega⟩ else 1
  else 1

lemma ttBondDim_zero {d : ℕ} (r : Fin (d - 1) → ℕ) : ttBondDim r 0 = 1 := by
  simp [ttBondDim]

lemma ttBondDim_last {d : ℕ} (r : Fin (d - 1) → ℕ) : ttBondDim r d = 1 := by
  unfold ttBondDim
  split_ifs <;> omega

lemma ttBondDim_mid {d k : ℕ} (r : Fin (d - 1) → ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ d - 1) :
    ttBondDim r k = r ⟨k - 1, by omega⟩ := by
  unfold ttBondDim
  have hlt : k < d := by omega
  simp [hk1, hlt]

/-- Sequential matrix contraction of TT cores from axis `a` across `len` steps (`a + len ≤ d`). -/
def ttContractRange {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    {r : Fin (d - 1) → ℕ}
    (G : (i : Fin d) → ι i → Matrix (Fin (ttBondDim r i.val)) (Fin (ttBondDim r (i.val + 1))) F)
    (x : (i : Fin d) → ι i) (a : ℕ) :
    (len : ℕ) → (h : a + len ≤ d) →
      Matrix (Fin (ttBondDim r a)) (Fin (ttBondDim r (a + len))) F
  | 0, _ => 1
  | len + 1, h =>
      ttContractRange G x a len (by omega) * G ⟨a + len, by omega⟩ (x ⟨a + len, by omega⟩)

private lemma ttContractRange_eq_of_eq {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    {r : Fin (d - 1) → ℕ}
    (G : (i : Fin d) → ι i → Matrix (Fin (ttBondDim r i.val)) (Fin (ttBondDim r (i.val + 1))) F)
    (x : (i : Fin d) → ι i) {a a' len len' : ℕ} (ha : a = a') (hlen : len = len')
    (h : a + len ≤ d) (h' : a' + len' ≤ d)
    (u : Fin (ttBondDim r a)) (v : Fin (ttBondDim r (a + len))) :
    ttContractRange G x a len h u v =
      ttContractRange G x a' len' h'
        (Fin.cast (by subst ha; rfl) u)
        (Fin.cast (by subst ha; subst hlen; rfl) v) := by
  subst ha; subst hlen; rfl

private lemma ttContractRange_add_cast {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    {r : Fin (d - 1) → ℕ}
    (G : (i : Fin d) → ι i → Matrix (Fin (ttBondDim r i.val)) (Fin (ttBondDim r (i.val + 1))) F)
    (x : (i : Fin d) → ι i) (a len₁ len₂ : ℕ) (h : a + len₁ + len₂ ≤ d)
    (u : Fin (ttBondDim r a)) (v : Fin (ttBondDim r (a + (len₁ + len₂)))) :
    ttContractRange G x a (len₁ + len₂) (by omega) u v =
      (ttContractRange G x a len₁ (by omega) *
        ttContractRange G x (a + len₁) len₂ h) u (Fin.cast (by rw [Nat.add_assoc]) v) := by
  induction len₂ with
  | zero =>
    simp [ttContractRange]
  | succ len₂ ih =>
    have h' : a + len₁ + len₂ ≤ d := by omega
    have hstepL : ttContractRange G x a (len₁ + (len₂ + 1)) (by omega) u v =
        ∑ t : Fin (ttBondDim r (a + (len₁ + len₂))),
          ttContractRange G x a (len₁ + len₂) (by omega) u t *
            G ⟨a + (len₁ + len₂), by omega⟩ (x ⟨a + (len₁ + len₂), by omega⟩) t v := by
      exact Matrix.mul_apply (M := ttContractRange G x a (len₁ + len₂) (by omega))
        (N := G ⟨a + (len₁ + len₂), by omega⟩ (x ⟨a + (len₁ + len₂), by omega⟩))
    have hstepR :
        (ttContractRange G x a len₁ (by omega) *
          ttContractRange G x (a + len₁) (len₂ + 1) h) u (Fin.cast (by rw [Nat.add_assoc]) v) =
        ∑ s : Fin (ttBondDim r (a + len₁)),
          ttContractRange G x a len₁ (by omega) u s *
            ∑ t : Fin (ttBondDim r (a + len₁ + len₂)),
              ttContractRange G x (a + len₁) len₂ h' s t *
                G ⟨a + len₁ + len₂, by omega⟩ (x ⟨a + len₁ + len₂, by omega⟩) t
                  (Fin.cast (by congr 1; dsimp; omega) v) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
    rw [hstepL, hstepR]
    simp_rw [ih h', Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun t _ => Fin.cast (by rw [Nat.add_assoc]) t) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro p _ q _ hpq
      exact Fin.ext (congrArg (fun z : Fin (ttBondDim r (a + len₁ + len₂)) => z.val) hpq)
    · intro q _; exact ⟨Fin.cast (by rw [Nat.add_assoc]) q, mem_univ _, by ext; rfl⟩
    · intro t _
      congr 1
      have hG : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : k₁ < d) (h2 : k₂ < d)
          (p : Fin (ttBondDim r k₁)) (q : Fin (ttBondDim r (k₁ + 1))),
          G ⟨k₁, h1⟩ (x ⟨k₁, h1⟩) p q =
            G ⟨k₂, h2⟩ (x ⟨k₂, h2⟩) (Fin.cast (by subst hk; rfl) p)
              (Fin.cast (by subst hk; rfl) q) := by
        intro k₁ k₂ hk h1 h2 p q; subst hk; rfl
      exact hG (a + (len₁ + len₂)) (a + len₁ + len₂) (Nat.add_assoc a len₁ len₂).symm _ _ t v

lemma ttContractRange_congr {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    {r : Fin (d - 1) → ℕ}
    (G : (i : Fin d) → ι i → Matrix (Fin (ttBondDim r i.val)) (Fin (ttBondDim r (i.val + 1))) F)
    {x y : (i : Fin d) → ι i} {a len : ℕ} (h : a + len ≤ d)
    (hxy : ∀ i : Fin d, a ≤ i.val → i.val < a + len → x i = y i) :
    ttContractRange G x a len h = ttContractRange G y a len h := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [ttContractRange]
    rw [ih (by omega) (fun i hi1 hi2 => hxy i hi1 (by omega))]
    rw [hxy ⟨a + len, by omega⟩ (by dsimp; omega) (by dsimp; omega)]

/-- Full scalar contraction `G_0(x_0) * ... * G_{d-1}(x_{d-1})` at the unique `(0, 0)` entry. -/
def ttContract {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    {r : Fin (d - 1) → ℕ}
    (G : (i : Fin d) → ι i → Matrix (Fin (ttBondDim r i.val)) (Fin (ttBondDim r (i.val + 1))) F)
    (x : (i : Fin d) → ι i) : F :=
  ttContractRange G x 0 d (by omega)
    ⟨0, by rw [ttBondDim_zero]; exact Nat.zero_lt_one⟩
    ⟨0, by rw [Nat.zero_add, ttBondDim_last]; exact Nat.zero_lt_one⟩

/-- An explicit tensor-train (TT) decomposition of an order-`d` tensor `T` with bond dimensions
`r : Fin (d - 1) → ℕ`. -/
structure TTDecomposition {F : Type*} [CommSemiring F] {d : ℕ} {ι : Fin d → Type*}
    (r : Fin (d - 1) → ℕ) (T : ((i : Fin d) → ι i) → F) where
  cores : (i : Fin d) → ι i →
    Matrix (Fin (ttBondDim r i.val)) (Fin (ttBondDim r (i.val + 1))) F
  eq_contract : ∀ x, T x = ttContract cores x

/-- Any explicit TT decomposition with bond dimensions `r` satisfies
`cutFlatteningRank F k T ≤ r (k - 1)` for every `1 ≤ k ≤ d - 1`. -/
theorem TTDecomposition.cutFlatteningRank_le {F : Type*} [CommSemiring F] [StrongRankCondition F]
    {d k : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    {r : Fin (d - 1) → ℕ} {T : ((i : Fin d) → ι i) → F}
    (tt : TTDecomposition r T) (hk1 : 1 ≤ k) (hk2 : k ≤ d - 1) :
    cutFlatteningRank F (by omega : k ≤ d) T ≤ r ⟨k - 1, by omega⟩ := by
  have hk : k ≤ d := by omega
  let defY : (j : Fin (d - k)) → ι ⟨k + j.val, by omega⟩ := fun j => Classical.arbitrary _
  let defX : (i : Fin k) → ι (Fin.castLE hk i) := fun i => Classical.arbitrary _
  let i0 : Fin (ttBondDim r 0) := ⟨0, by rw [ttBondDim_zero]; exact Nat.zero_lt_one⟩
  let iLast : Fin (ttBondDim r (0 + k + (d - k))) :=
    ⟨0, by rw [show 0 + k + (d - k) = d by omega, ttBondDim_last]; exact Nat.zero_lt_one⟩
  let P : Matrix ((i : Fin k) → ι (Fin.castLE hk i)) (Fin (ttBondDim r (0 + k))) F :=
    fun x s => ttContractRange tt.cores (cutCombine hk x defY) 0 k (by omega) i0 s
  let Q : Matrix (Fin (ttBondDim r (0 + k)))
      ((j : Fin (d - k)) → ι ⟨k + j.val, by omega⟩) F :=
    fun s y => ttContractRange tt.cores (cutCombine hk defX y) (0 + k) (d - k) (by omega) s iLast
  have hfac : cutFlattening hk T = P * Q := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [cutFlattening, tt.eq_contract, ttContract]
    have hsplit : ttContractRange tt.cores (cutCombine hk x y) 0 d (by omega)
        i0 ⟨0, by rw [Nat.zero_add, ttBondDim_last]; exact Nat.zero_lt_one⟩ =
        (ttContractRange tt.cores (cutCombine hk x y) 0 k (by omega) *
          ttContractRange tt.cores (cutCombine hk x y) (0 + k) (d - k) (by omega)) i0 iLast := by
      have hkd : d = k + (d - k) := (Nat.add_sub_of_le hk).symm
      rw [ttContractRange_eq_of_eq tt.cores (cutCombine hk x y) rfl hkd (by omega) (by omega)]
      rw [ttContractRange_add_cast tt.cores (cutCombine hk x y) 0 k (d - k) (by omega)]
      rfl
    have hL : ttContractRange tt.cores (cutCombine hk x y) 0 k (by omega) =
        ttContractRange tt.cores (cutCombine hk x defY) 0 k (by omega) :=
      ttContractRange_congr tt.cores (by omega) fun i _ hi2 => by
        have hlt : i.val < k := by omega
        simp [cutCombine, hlt]
    have hR : ttContractRange tt.cores (cutCombine hk x y) (0 + k) (d - k) (by omega) =
        ttContractRange tt.cores (cutCombine hk defX y) (0 + k) (d - k) (by omega) :=
      ttContractRange_congr tt.cores (by omega) fun i hi1 _ => by
        have hnot : ¬ i.val < k := by omega
        simp [cutCombine, hnot]
    rw [hsplit, hL, hR, Matrix.mul_apply]
  unfold cutFlatteningRank
  rw [hfac]
  calc (P * Q).rank ≤ P.rank := Matrix.rank_mul_le_left P Q
    _ ≤ Fintype.card (Fin (ttBondDim r (0 + k))) := Matrix.rank_le_card_width P
    _ = ttBondDim r k := by rw [Fintype.card_fin, Nat.zero_add]
    _ = r ⟨k - 1, by omega⟩ := ttBondDim_mid r hk1 hk2

/-- The prefix/suffix TT bond dimensions `min(|L_k|, |L_{d-k}|)` for `1 ≤ k ≤ d - 1`. -/
def ballTTBondDim (d R : ℕ) : Fin (d - 1) → ℕ :=
  fun j => min (levelSet (j.val + 1) R).card (levelSet (d - (j.val + 1)) R).card

private def ballTTStateSet (d R k : ℕ) : Finset ℕ :=
  if k ≤ d / 2 then levelSet k R else levelSet (d - k) R

private lemma card_levelSet_zero (R : ℕ) : (levelSet 0 R).card = 1 := by
  have heq : levelSet 0 R = {0} := by
    ext n
    simp only [mem_levelSet, mem_singleton, sumSqSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, x, hx⟩; simpa using hx.symm
    · rintro rfl; exact ⟨Nat.zero_le _, Fin.elim0, by simp⟩
  rw [heq, card_singleton]

private lemma card_ballTTStateSet {d : ℕ} (hd : 2 ≤ d) (R k : ℕ) (hk : k ≤ d) :
    (ballTTStateSet d R k).card = ttBondDim (ballTTBondDim d R) k := by
  unfold ballTTStateSet ttBondDim ballTTBondDim
  by_cases hk0 : k = 0
  · subst hk0
    simp [card_levelSet_zero]
  · have hk1 : 1 ≤ k := by omega
    by_cases hkd : k < d
    · simp only [hk1, hkd, ↓reduceDIte]
      have hidx : k - 1 + 1 = k := by omega
      simp only [hidx]
      by_cases hhalf : k ≤ d / 2
      · rw [if_pos hhalf]
        have hle : k ≤ d - k := by omega
        exact (min_eq_left (Finset.card_le_card (levelSet_mono hle))).symm
      · rw [if_neg hhalf]
        have hle : d - k ≤ k := by omega
        exact (min_eq_right (Finset.card_le_card (levelSet_mono hle))).symm
    · have hkeq : k = d := by omega
      have hnhalf : ¬ k ≤ d / 2 := by omega
      rw [if_neg hnhalf, hkeq, Nat.sub_self, card_levelSet_zero]
      simp

private def ballTTStateVal {d : ℕ} (hd : 2 ≤ d) (R k : ℕ) (hk : k ≤ d) :
    Fin (ttBondDim (ballTTBondDim d R) k) ↪o ℕ :=
  (ballTTStateSet d R k).orderEmbOfFin (card_ballTTStateSet hd R k hk)

private lemma ballTTStateVal_eq_of_eq {d : ℕ} (hd : 2 ≤ d) (R : ℕ) {k k' : ℕ} (heq : k = k')
    (hk : k ≤ d) (hk' : k' ≤ d) (u : Fin (ttBondDim (ballTTBondDim d R) k)) :
    ballTTStateVal hd R k hk u = ballTTStateVal hd R k' hk' (Fin.cast (by subst heq; rfl) u) := by
  subst heq; rfl

private lemma ballTTStateVal_mem {d : ℕ} (hd : 2 ≤ d) (R k : ℕ) (hk : k ≤ d)
    (u : Fin (ttBondDim (ballTTBondDim d R) k)) :
    ballTTStateVal hd R k hk u ∈ ballTTStateSet d R k :=
  Finset.orderEmbOfFin_mem (ballTTStateSet d R k) (card_ballTTStateSet hd R k hk) u

private lemma exists_unique_ballTTStateVal {d : ℕ} (hd : 2 ≤ d) (R k : ℕ) (hk : k ≤ d)
    {s : ℕ} (hs : s ∈ ballTTStateSet d R k) :
    ∃! u : Fin (ttBondDim (ballTTBondDim d R) k), ballTTStateVal hd R k hk u = s := by
  have hmem : s ∈ Set.range (ballTTStateVal hd R k hk) := by
    rw [ballTTStateVal, Finset.range_orderEmbOfFin]
    exact hs
  obtain ⟨u, hu⟩ := hmem
  exact ⟨u, hu, fun v hv => (ballTTStateVal hd R k hk).injective (hv.trans hu.symm)⟩

/-- Explicit `0/1` cores for the prefix/suffix TT representation of `ballTensor F d R`. -/
def ballTTCores (F : Type*) [Zero F] [One F] {d : ℕ} (hd : 2 ≤ d) (R : ℕ) :
    (i : Fin d) → Box R →
      Matrix (Fin (ttBondDim (ballTTBondDim d R) i.val))
             (Fin (ttBondDim (ballTTBondDim d R) (i.val + 1))) F :=
  fun i x u v =>
    if i.val < d / 2 then
      if ballTTStateVal hd R i.val (by omega) u + x.val.natAbs ^ 2 =
          ballTTStateVal hd R (i.val + 1) (by omega) v
        then 1 else 0
    else if i.val = d / 2 then
      if ballTTStateVal hd R i.val (by omega) u + x.val.natAbs ^ 2 +
          ballTTStateVal hd R (i.val + 1) (by omega) v ≤ R ^ 2
        then 1 else 0
    else
      if x.val.natAbs ^ 2 + ballTTStateVal hd R (i.val + 1) (by omega) v =
          ballTTStateVal hd R i.val (by omega) u
        then 1 else 0

lemma ballTTCores_zero_or_one (F : Type*) [Zero F] [One F] {d : ℕ} (hd : 2 ≤ d) (R : ℕ)
    (i : Fin d) (x : Box R) (u) (v) :
    ballTTCores F hd R i x u v = 0 ∨ ballTTCores F hd R i x u v = 1 := by
  unfold ballTTCores
  split_ifs <;> simp

private lemma ballTT_prefix_contract (F : Type*) [CommSemiring F] {d : ℕ} (hd : 2 ≤ d) (R : ℕ)
    (x : Fin d → Box R) :
    ∀ (k : ℕ) (hk : k ≤ d / 2)
      (v : Fin (ttBondDim (ballTTBondDim d R) (0 + k))),
      ttContractRange (ballTTCores F hd R) x 0 k (by omega)
        ⟨0, by rw [ttBondDim_zero]; exact Nat.zero_lt_one⟩ v =
      if (∑ i : Fin k, (x ⟨i.val, by omega⟩).val.natAbs ^ 2) =
          ballTTStateVal hd R (0 + k) (by omega) v
      then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro _ v
    have hval0 : ballTTStateVal hd R (0 + 0) (by omega) v = 0 := by
      have hm := ballTTStateVal_mem hd R (0 + 0) (by omega) v
      have : ballTTStateSet d R (0 + 0) = levelSet 0 R := by simp [ballTTStateSet]
      rw [this, mem_levelSet] at hm
      obtain ⟨_, y, hy⟩ := hm
      simpa using hy.symm
    have hv0 : v = ⟨0, by rw [Nat.add_zero, ttBondDim_zero]; exact Nat.zero_lt_one⟩ := by
      have hvlt := v.isLt
      have h1 : ttBondDim (ballTTBondDim d R) (0 + 0) = 1 := ttBondDim_zero _
      ext; dsimp; omega
    rw [ttContractRange, hv0, Matrix.one_apply_eq]
    rw [← hv0, hval0]
    simp
  | succ k ih =>
    intro hk v
    have hmul : ttContractRange (ballTTCores F hd R) x 0 (k + 1) (by omega)
        ⟨0, by rw [ttBondDim_zero]; exact Nat.zero_lt_one⟩ v =
        ∑ u : Fin (ttBondDim (ballTTBondDim d R) (0 + k)),
          ttContractRange (ballTTCores F hd R) x 0 k (by omega)
            ⟨0, by rw [ttBondDim_zero]; exact Nat.zero_lt_one⟩ u *
          ballTTCores F hd R ⟨0 + k, by omega⟩ (x ⟨0 + k, by omega⟩) u v :=
      Matrix.mul_apply (M := ttContractRange (ballTTCores F hd R) x 0 k (by omega))
        (N := ballTTCores F hd R ⟨0 + k, by omega⟩ (x ⟨0 + k, by omega⟩))
    rw [hmul]
    have hlt : k < d / 2 := by omega
    have hsum_split : (∑ i : Fin (k + 1), (x ⟨i.val, by omega⟩).val.natAbs ^ 2) =
        (∑ i : Fin k, (x ⟨i.val, by omega⟩).val.natAbs ^ 2) +
          (x ⟨0 + k, by omega⟩).val.natAbs ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp
    have hcore : ∀ u, ballTTCores F hd R ⟨0 + k, by omega⟩ (x ⟨0 + k, by omega⟩) u v =
        if ballTTStateVal hd R (0 + k) (by omega) u + (x ⟨0 + k, by omega⟩).val.natAbs ^ 2 =
            ballTTStateVal hd R (0 + (k + 1)) (by omega) v
        then 1 else 0 := by
      intro u
      unfold ballTTCores
      have hlt' : (0 + k) < d / 2 := by omega
      rw [if_pos hlt']
      rfl
    simp_rw [ih (by omega), hcore, hsum_split]
    set S := ∑ i : Fin k, (x ⟨i.val, by omega⟩).val.natAbs ^ 2
    by_cases heq : S + (x ⟨0 + k, by omega⟩).val.natAbs ^ 2 =
        ballTTStateVal hd R (0 + (k + 1)) (by omega) v
    · rw [if_pos heq]
      have hSle : S ≤ R ^ 2 := by
        have hm := ballTTStateVal_mem hd R (0 + (k + 1)) (by omega) v
        have hst : ballTTStateSet d R (0 + (k + 1)) = levelSet (k + 1) R := by
          simp [ballTTStateSet, hk]
        rw [hst, mem_levelSet] at hm
        omega
      have hSmem : S ∈ ballTTStateSet d R (0 + k) := by
        have hst : ballTTStateSet d R (0 + k) = levelSet k R := by
          simp [ballTTStateSet, show k ≤ d / 2 by omega]
        rw [hst, mem_levelSet]
        exact ⟨hSle, ⟨fun i => (x ⟨i.val, by omega⟩).val.natAbs, rfl⟩⟩
      obtain ⟨u₀, hu₀, huniq⟩ := exists_unique_ballTTStateVal hd R (0 + k) (by omega) hSmem
      rw [Finset.sum_eq_single u₀]
      · rw [hu₀, if_pos rfl, one_mul, if_pos heq]
      · intro u _ hu
        have hne : S ≠ ballTTStateVal hd R (0 + k) (by omega) u := fun h => hu (huniq u h.symm)
        rw [if_neg hne, zero_mul]
      · intro h; exact (h (mem_univ _)).elim
    · rw [if_neg heq]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : S = ballTTStateVal hd R (0 + k) (by omega) u
      · rw [if_pos hu, one_mul, ← hu, if_neg heq]
      · rw [if_neg hu, zero_mul]

private lemma ballTT_suffix_contract (F : Type*) [CommSemiring F] {d : ℕ} (hd : 2 ≤ d) (R : ℕ)
    (x : Fin d → Box R) :
    ∀ (len : ℕ) (hlen : d / 2 + 1 + len ≤ d)
      (u : Fin (ttBondDim (ballTTBondDim d R) (d - len))),
      ttContractRange (ballTTCores F hd R) x (d - len) len (by omega) u
        ⟨0, by rw [show d - len + len = d by omega, ttBondDim_last]; exact Nat.zero_lt_one⟩ =
      if (∑ j : Fin len, (x ⟨d - len + j.val, by omega⟩).val.natAbs ^ 2) =
          ballTTStateVal hd R (d - len) (by omega) u
      then 1 else 0 := by
  intro len
  induction len with
  | zero =>
    intro _ u
    have hval0 : ballTTStateVal hd R (d - 0) (by omega) u = 0 := by
      have hm := ballTTStateVal_mem hd R (d - 0) (by omega) u
      have hst : ballTTStateSet d R (d - 0) = levelSet 0 R := by
        simp [ballTTStateSet, show ¬ d ≤ d / 2 by omega]
      rw [hst, mem_levelSet] at hm
      obtain ⟨_, y, hy⟩ := hm
      simpa using hy.symm
    have hu0 : u = ⟨0, by rw [Nat.sub_zero, ttBondDim_last]; exact Nat.zero_lt_one⟩ := by
      have hult := u.isLt
      have h1 : ttBondDim (ballTTBondDim d R) (d - 0) = 1 := ttBondDim_last _
      ext; dsimp; omega
    rw [ttContractRange, hu0, Matrix.one_apply_eq, ← hu0, hval0]
    simp
  | succ len ih =>
    intro hlen u
    have h1len : len + 1 = 1 + len := Nat.add_comm len 1
    have hdl : d - (len + 1) + 1 = d - len := by omega
    have hmul :
        ttContractRange (ballTTCores F hd R) x (d - (len + 1)) (len + 1) (by omega) u
          ⟨0, by rw [show d - (len + 1) + (len + 1) = d by omega, ttBondDim_last]; exact Nat.zero_lt_one⟩ =
        ∑ v : Fin (ttBondDim (ballTTBondDim d R) (d - (len + 1) + 1)),
          ballTTCores F hd R ⟨d - (len + 1), by omega⟩ (x ⟨d - (len + 1), by omega⟩) u v *
          ttContractRange (ballTTCores F hd R) x (d - (len + 1) + 1) len (by omega) v
            ⟨0, by rw [show d - (len + 1) + 1 + len = d by omega, ttBondDim_last]; exact Nat.zero_lt_one⟩ := by
      rw [ttContractRange_eq_of_eq (ballTTCores F hd R) x rfl h1len (by omega) (by omega)]
      rw [ttContractRange_add_cast (ballTTCores F hd R) x (d - (len + 1)) 1 len (by omega)]
      have hstep1 : ttContractRange (ballTTCores F hd R) x (d - (len + 1)) 1 (by omega) =
          ballTTCores F hd R ⟨d - (len + 1), by omega⟩ (x ⟨d - (len + 1), by omega⟩) := by
        simp [ttContractRange]
      rw [hstep1, Matrix.mul_apply]
      rfl
    rw [hmul]
    have hsum_split :
        (∑ j : Fin (len + 1), (x ⟨d - (len + 1) + j.val, by omega⟩).val.natAbs ^ 2) =
        (x ⟨d - (len + 1), by omega⟩).val.natAbs ^ 2 +
          ∑ j : Fin len, (x ⟨d - len + j.val, by omega⟩).val.natAbs ^ 2 := by
      rw [Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : (⟨d - (len + 1) + j.succ.val, by omega⟩ : Fin d) = ⟨d - len + j.val, by omega⟩ := by
        ext; simp only [Fin.val_succ]; omega
      rw [hidx]
    have htail : ∀ v : Fin (ttBondDim (ballTTBondDim d R) (d - (len + 1) + 1)),
        ttContractRange (ballTTCores F hd R) x (d - (len + 1) + 1) len (by omega) v
          ⟨0, by rw [show d - (len + 1) + 1 + len = d by omega, ttBondDim_last]; exact Nat.zero_lt_one⟩ =
        if (∑ j : Fin len, (x ⟨d - len + j.val, by omega⟩).val.natAbs ^ 2) =
            ballTTStateVal hd R (d - (len + 1) + 1) (by omega) v then 1 else 0 := by
      intro v
      rw [ttContractRange_eq_of_eq (ballTTCores F hd R) x hdl rfl (by omega) (by omega)]
      rw [ballTTStateVal_eq_of_eq hd R hdl (by omega) (by omega)]
      exact ih (by omega) (Fin.cast (by rw [hdl]) v)
    have hcore : ∀ v : Fin (ttBondDim (ballTTBondDim d R) (d - (len + 1) + 1)),
        ballTTCores F hd R ⟨d - (len + 1), by omega⟩ (x ⟨d - (len + 1), by omega⟩) u v =
        if (x ⟨d - (len + 1), by omega⟩).val.natAbs ^ 2 +
            ballTTStateVal hd R (d - (len + 1) + 1) (by omega) v =
            ballTTStateVal hd R (d - (len + 1)) (by omega) u
        then 1 else 0 := by
      intro v
      unfold ballTTCores
      have hnotlt : ¬ d - (len + 1) < d / 2 := by omega
      have hnoteq : d - (len + 1) ≠ d / 2 := by omega
      simp [hnotlt, hnoteq]
    simp_rw [htail, hcore, hsum_split]
    set Tsum := ∑ j : Fin len, (x ⟨d - len + j.val, by omega⟩).val.natAbs ^ 2
    by_cases heq : (x ⟨d - (len + 1), by omega⟩).val.natAbs ^ 2 + Tsum =
        ballTTStateVal hd R (d - (len + 1)) (by omega) u
    · rw [if_pos heq]
      have hTle : Tsum ≤ R ^ 2 := by
        have hm := ballTTStateVal_mem hd R (d - (len + 1)) (by omega) u
        have hst : ballTTStateSet d R (d - (len + 1)) = levelSet (len + 1) R := by
          have : d - (d - (len + 1)) = len + 1 := by omega
          simp [ballTTStateSet, show ¬ d - (len + 1) ≤ d / 2 by omega, this]
        rw [hst, mem_levelSet] at hm
        omega
      have hTmem : Tsum ∈ ballTTStateSet d R (d - (len + 1) + 1) := by
        have hst : ballTTStateSet d R (d - (len + 1) + 1) = levelSet len R := by
          have : d - (d - (len + 1) + 1) = len := by omega
          simp [ballTTStateSet, show ¬ d - (len + 1) + 1 ≤ d / 2 by omega, this]
        rw [hst, mem_levelSet]
        exact ⟨hTle, ⟨fun j => (x ⟨d - len + j.val, by omega⟩).val.natAbs, rfl⟩⟩
      obtain ⟨v₀, hv₀, huniq⟩ := exists_unique_ballTTStateVal hd R (d - (len + 1) + 1) (by omega) hTmem
      rw [Finset.sum_eq_single v₀]
      · rw [hv₀, if_pos heq, if_pos rfl, mul_one]
      · intro v _ hv
        have hne : Tsum ≠ ballTTStateVal hd R (d - (len + 1) + 1) (by omega) v :=
          fun h => hv (huniq v h.symm)
        rw [if_neg hne, mul_zero]
      · intro h; exact (h (mem_univ _)).elim
    · rw [if_neg heq]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : Tsum = ballTTStateVal hd R (d - (len + 1) + 1) (by omega) v
      · rw [if_pos hv, mul_one, ← hv, if_neg heq]
      · rw [if_neg hv, mul_zero]

/-- Proposition `prop:tt-tight` (constructive part): explicit `0/1` prefix/suffix TT decomposition
of `ballTensor F d R` with bond dimensions `min(|L_k|, |L_{d-k}|)` over every commutative
semiring `F` (in particular every field `F`). -/
def ballTTDecomposition (F : Type*) [CommSemiring F] {d : ℕ} (hd : 2 ≤ d) (R : ℕ) :
    TTDecomposition (ballTTBondDim d R) (ballTensor F d R) where
  cores := ballTTCores F hd R
  eq_contract := by
    intro x
    let m := d / 2
    have hm1 : 1 ≤ m := by omega
    have hmd : m + 1 ≤ d := by omega
    let lenR := d - (m + 1)
    have hsplit_len : d = m + (1 + lenR) := by omega
    have hdl : 0 + m + 1 = d - lenR := by omega
    let i0 : Fin (ttBondDim (ballTTBondDim d R) 0) :=
      ⟨0, by rw [ttBondDim_zero]; exact Nat.zero_lt_one⟩
    have hcontract : ttContract (ballTTCores F hd R) x =
        ∑ u : Fin (ttBondDim (ballTTBondDim d R) (0 + m)),
          ∑ v : Fin (ttBondDim (ballTTBondDim d R) (0 + m + 1)),
            ttContractRange (ballTTCores F hd R) x 0 m (by omega) i0 u *
              (if ballTTStateVal hd R (0 + m) (by omega) u + (x ⟨m, by omega⟩).val.natAbs ^ 2 +
                  ballTTStateVal hd R (0 + m + 1) (by omega) v ≤ R ^ 2 then (1 : F) else 0) *
              ttContractRange (ballTTCores F hd R) x (0 + m + 1) lenR (by omega) v
                ⟨0, by rw [show 0 + m + 1 + lenR = d by omega, ttBondDim_last]; exact Nat.zero_lt_one⟩ := by
      unfold ttContract
      rw [ttContractRange_eq_of_eq (ballTTCores F hd R) x rfl hsplit_len (by omega) (by omega)]
      rw [ttContractRange_add_cast (ballTTCores F hd R) x 0 m (1 + lenR) (by omega)]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ttContractRange_add_cast (ballTTCores F hd R) x (0 + m) 1 lenR (by omega)]
      have hstep1 : ttContractRange (ballTTCores F hd R) x (0 + m) 1 (by omega) =
          ballTTCores F hd R ⟨0 + m, by omega⟩ (x ⟨0 + m, by omega⟩) := by
        simp [ttContractRange]
      rw [hstep1, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← mul_assoc]
      congr 1
      congr 1
      unfold ballTTCores
      have hnotlt : ¬ (0 + m) < d / 2 := by omega
      have heqm : (0 + m) = d / 2 := by omega
      rw [if_neg hnotlt, if_pos heqm]
      have hxidx : x ⟨0 + m, by omega⟩ = x ⟨m, by omega⟩ := by
        congr 1; ext; dsimp; omega
      rw [hxidx]
    rw [hcontract]
    have htail : ∀ v : Fin (ttBondDim (ballTTBondDim d R) (0 + m + 1)),
        ttContractRange (ballTTCores F hd R) x (0 + m + 1) lenR (by omega) v
          ⟨0, by rw [show 0 + m + 1 + lenR = d by omega, ttBondDim_last]; exact Nat.zero_lt_one⟩ =
        if (∑ j : Fin lenR, (x ⟨d - lenR + j.val, by omega⟩).val.natAbs ^ 2) =
            ballTTStateVal hd R (0 + m + 1) (by omega) v then 1 else 0 := by
      intro v
      rw [ttContractRange_eq_of_eq (ballTTCores F hd R) x hdl rfl (by omega) (by omega)]
      rw [ballTTStateVal_eq_of_eq hd R hdl (by omega) (by omega)]
      exact ballTT_suffix_contract F hd R x lenR (by omega) (Fin.cast (by rw [hdl]) v)
    have hpref : ∀ u : Fin (ttBondDim (ballTTBondDim d R) (0 + m)),
        ttContractRange (ballTTCores F hd R) x 0 m (by omega) i0 u =
        if (∑ i : Fin m, (x ⟨i.val, by omega⟩).val.natAbs ^ 2) =
            ballTTStateVal hd R (0 + m) (by omega) u then 1 else 0 :=
      fun u => ballTT_prefix_contract F hd R x m (le_refl m) u
    simp_rw [hpref, htail]
    set S := ∑ i : Fin m, (x ⟨i.val, by omega⟩).val.natAbs ^ 2
    set Tsum := ∑ j : Fin lenR, (x ⟨d - lenR + j.val, by omega⟩).val.natAbs ^ 2
    have htotal : (∑ i : Fin d, (x i).val.natAbs ^ 2) =
        S + (x ⟨m, by omega⟩).val.natAbs ^ 2 + Tsum := by
      have h1 : (∑ i : Fin d, (x i).val.natAbs ^ 2) =
          (∑ i ∈ univ.filter (fun i : Fin d => i.val < m), (x i).val.natAbs ^ 2) +
          (∑ i ∈ univ.filter (fun i : Fin d => ¬ i.val < m), (x i).val.natAbs ^ 2) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [h1]
      have hpart1 : (∑ i ∈ univ.filter (fun i : Fin d => i.val < m), (x i).val.natAbs ^ 2) = S := by
        refine Finset.sum_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ hab; exact Fin.ext (congrArg (fun z : Fin m => z.val) hab)
        · intro b _; exact ⟨⟨b.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, b.isLt⟩, rfl⟩
        · intro _ _; rfl
      have h2 : (∑ i ∈ univ.filter (fun i : Fin d => ¬ i.val < m), (x i).val.natAbs ^ 2) =
          (x ⟨m, by omega⟩).val.natAbs ^ 2 + Tsum := by
        have hmemm : (⟨m, by omega⟩ : Fin d) ∈ univ.filter (fun i : Fin d => ¬ i.val < m) :=
          mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
        rw [← Finset.add_sum_erase _ _ hmemm]
        congr 1
        refine Finset.sum_bij (fun i hi => ⟨i.val - (m + 1), by
            have h1 := (mem_erase.mp hi).1
            have h2 := (mem_filter.mp (mem_erase.mp hi).2).2
            have h3 := i.isLt
            have hne : i.val ≠ m := fun h => h1 (Fin.ext h)
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a ha b hb hab
          have ha1 := (mem_erase.mp ha).1
          have ha2 := (mem_filter.mp (mem_erase.mp ha).2).2
          have hb1 := (mem_erase.mp hb).1
          have hb2 := (mem_filter.mp (mem_erase.mp hb).2).2
          have hna : a.val ≠ m := fun h => ha1 (Fin.ext h)
          have hnb : b.val ≠ m := fun h => hb1 (Fin.ext h)
          have hv : a.val - (m + 1) = b.val - (m + 1) := congrArg (fun z : Fin lenR => z.val) hab
          exact Fin.ext (by omega)
        · intro b _
          refine ⟨⟨d - lenR + b.val, by omega⟩, ?_, ?_⟩
          · rw [mem_erase, mem_filter]
            refine ⟨fun h => ?_, mem_univ _, by dsimp; omega⟩
            have := congrArg (fun z : Fin d => z.val) h
            dsimp at this; omega
          · ext; dsimp; omega
        · intro i hi
          have h1 := (mem_erase.mp hi).1
          have h2 := (mem_filter.mp (mem_erase.mp hi).2).2
          have hne : i.val ≠ m := fun h => h1 (Fin.ext h)
          have hidx : i = ⟨d - lenR + (i.val - (m + 1)), by omega⟩ := by
            ext; dsimp; omega
          conv_lhs => rw [hidx]
      rw [hpart1, h2, add_assoc]
    have hball_iff : (∑ i : Fin d, (x i).val ^ 2 ≤ (R : ℤ) ^ 2) ↔
        S + (x ⟨m, by omega⟩).val.natAbs ^ 2 + Tsum ≤ R ^ 2 := by
      rw [← htotal]
      have hcast : ((∑ i : Fin d, (x i).val.natAbs ^ 2 : ℕ) : ℤ) = ∑ i : Fin d, (x i).val ^ 2 := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        exact sq_abs (x i).val
      rw [← hcast]
      exact_mod_cast Iff.rfl
    simp only [ballTensor]
    by_cases hle : S + (x ⟨m, by omega⟩).val.natAbs ^ 2 + Tsum ≤ R ^ 2
    · rw [if_pos (hball_iff.mpr hle)]
      have hSmem : S ∈ ballTTStateSet d R (0 + m) := by
        have hst : ballTTStateSet d R (0 + m) = levelSet m R := by
          simp [ballTTStateSet, m]
        rw [hst, mem_levelSet]
        exact ⟨by omega, ⟨fun i => (x ⟨i.val, by omega⟩).val.natAbs, rfl⟩⟩
      have hTmem : Tsum ∈ ballTTStateSet d R (0 + m + 1) := by
        have hst : ballTTStateSet d R (0 + m + 1) = levelSet lenR R := by
          unfold ballTTStateSet
          rw [if_neg (by dsimp only [m]; omega)]
          congr 1
          dsimp only [m, lenR]
          omega
        rw [hst, mem_levelSet]
        exact ⟨by omega, ⟨fun j => (x ⟨d - lenR + j.val, by omega⟩).val.natAbs, rfl⟩⟩
      obtain ⟨u₀, hu₀, hu_uniq⟩ := exists_unique_ballTTStateVal hd R (0 + m) (by omega) hSmem
      obtain ⟨v₀, hv₀, hv_uniq⟩ := exists_unique_ballTTStateVal hd R (0 + m + 1) (by omega) hTmem
      symm
      rw [Finset.sum_eq_single u₀]
      · rw [Finset.sum_eq_single v₀]
        · rw [hu₀, hv₀, if_pos rfl, if_pos rfl, if_pos hle, one_mul, mul_one]
        · intro v _ hv
          have hne : Tsum ≠ ballTTStateVal hd R (0 + m + 1) (by omega) v :=
            fun h => hv (hv_uniq v h.symm)
          rw [if_neg hne, mul_zero]
        · intro h; exact (h (mem_univ _)).elim
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ => ?_
        have hne : S ≠ ballTTStateVal hd R (0 + m) (by omega) u :=
          fun h => hu (hu_uniq u h.symm)
        rw [if_neg hne, zero_mul, zero_mul]
      · intro h; exact (h (mem_univ _)).elim
    · rw [if_neg (mt hball_iff.mp hle)]
      symm
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      by_cases hu : S = ballTTStateVal hd R (0 + m) (by omega) u
      · by_cases hv : Tsum = ballTTStateVal hd R (0 + m + 1) (by omega) v
        · rw [if_pos hu, if_pos hv, one_mul, mul_one, ← hu, ← hv, if_neg hle]
        · rw [if_neg hv, mul_zero]
      · rw [if_neg hu, zero_mul, zero_mul]

/-- Proposition `prop:tt-tight` (exact tightness for `d ≥ 8`): for every `d ≥ 8`, `R : ℕ`,
`1 ≤ k ≤ d - 1`, and every field `F`, the `k : (d - k)` flattening rank (minimal TT rank) of
`ballTensor F d R` equals `min(|L_k|, |L_{d-k}|)`. -/
theorem tt_tight_of_eight_le (F : Type*) [Field F] {d k : ℕ}
    (hd : 8 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d - 1) (R : ℕ) :
    cutFlatteningRank F (by omega : k ≤ d) (ballTensor F d R) =
      min (levelSet k R).card (levelSet (d - k) R).card := by
  by_cases hsub : 4 ≤ d - k
  · rw [cutFlatteningRank_ballTensor_of_four_le_sub F (by omega) hsub R]
    have hle : (levelSet k R).card ≤ (levelSet (d - k) R).card := by
      rw [levelSet_eq_range_of_four_le (d - k) R hsub]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    exact (min_eq_left hle).symm
  · have h4 : 4 ≤ k := by omega
    rw [cutFlatteningRank_ballTensor_of_four_le F (by omega) h4 R]
    have hle : (levelSet (d - k) R).card ≤ (levelSet k R).card := by
      rw [levelSet_eq_range_of_four_le k R h4]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    exact (min_eq_right hle).symm

end TensorTrain

/-! ## Example at `d = 8, R = 10` -/

section ExampleD8R10

private def sqList10 : List ℕ := [0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100]

private lemma mem_sqList10_iff (s : ℕ) : s ∈ sqList10 ↔ ∃ a ≤ 10, a ^ 2 = s := by
  constructor
  · intro hs
    simp only [sqList10, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨9, by decide, by decide⟩
    · exact ⟨10, by decide, by decide⟩
  · rintro ⟨a, ha, rfl⟩
    interval_cases a <;> decide

private def isSumTwoSq10 (n : ℕ) : Bool :=
  sqList10.any fun s => s ≤ n && sqList10.elem (n - s)

private lemma isSumTwoSq10_iff {n : ℕ} (hn : n ≤ 100) :
    isSumTwoSq10 n = true ↔ n ∈ sumSqSet 2 := by
  unfold isSumTwoSq10
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.elem_eq_mem,
    mem_sqList10_iff, sumSqSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, ⟨a, _, rfl⟩, hle, b, _, hb⟩
    refine ⟨![a, b], ?_⟩
    simp [Fin.sum_univ_succ]
    omega
  · rintro ⟨x, hx⟩
    have hsum : (x 0) ^ 2 + (x 1) ^ 2 = n := by simpa [Fin.sum_univ_succ] using hx
    refine ⟨(x 0) ^ 2, ⟨x 0, by nlinarith, rfl⟩, by omega, x 1, by nlinarith, by omega⟩

theorem card_levelSet_one_ten : (levelSet 1 10).card = 11 := by
  rw [card_levelSet_one]

theorem card_levelSet_two_ten : (levelSet 2 10).card = 44 := by
  have hflt : levelSet 2 10 = (range 101).filter (fun n => isSumTwoSq10 n = true) := by
    ext n
    simp only [mem_levelSet, mem_filter, mem_range]
    have h100 : 10 ^ 2 = 100 := by decide
    rw [h100]
    constructor
    · rintro ⟨hle, hsum⟩
      exact ⟨by omega, (isSumTwoSq10_iff hle).mpr hsum⟩
    · rintro ⟨hlt, hbool⟩
      have hle : n ≤ 100 := by omega
      exact ⟨hle, (isSumTwoSq10_iff hle).mp hbool⟩
  have hlist : ∀ l : List ℕ, l.Nodup →
      (∑ x ∈ l.toFinset, if isSumTwoSq10 x = true then 1 else 0) =
        (l.filter isSumTwoSq10).length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), ih hnd.2, List.filter_cons]
      cases hb : isSumTwoSq10 a <;> simp [Nat.add_comm]
  have hto : range 101 = (List.range 101).toFinset := by
    ext n; simp
  have heq : (levelSet 2 10).card = ((List.range 101).filter isSumTwoSq10).length := by
    rw [hflt, Finset.card_eq_sum_ones, Finset.sum_filter, hto]
    exact hlist (List.range 101) List.nodup_range
  rw [heq]
  decide

theorem card_levelSet_three_ten : (levelSet 3 10).card = 86 := by
  rw [card_levelSet_three 10]
  have h100 : gapCount 100 = 15 := by
    rw [gapCount_rec 100, show (100 + 1) / 8 = 12 by decide, show 100 / 4 = 25 by decide,
        gapCount_rec 25, show (25 + 1) / 8 = 3 by decide, show 25 / 4 = 6 by decide,
        gapCount_rec 6, show (6 + 1) / 8 = 0 by decide, show 6 / 4 = 1 by decide,
        gapCount_rec 1, show (1 + 1) / 8 = 0 by decide, gapCount_zero]
  rw [show 10 ^ 2 = 100 by decide, h100]

theorem card_levelSet_four_ten : (levelSet 4 10).card = 101 := by
  rw [levelSet_eq_range_of_four_le 4 10 (le_refl 4), card_range]
  decide

/-- Example (`d = 8, R = 10`): exact TT-rank profile `[11, 44, 86, 101, 86, 44, 11]` over every
field `F`. -/
theorem example_d8_R10_profile (F : Type*) [Field F] :
    [cutFlatteningRank F (by omega : 1 ≤ 8) (ballTensor F 8 10),
     cutFlatteningRank F (by omega : 2 ≤ 8) (ballTensor F 8 10),
     cutFlatteningRank F (by omega : 3 ≤ 8) (ballTensor F 8 10),
     cutFlatteningRank F (by omega : 4 ≤ 8) (ballTensor F 8 10),
     cutFlatteningRank F (by omega : 5 ≤ 8) (ballTensor F 8 10),
     cutFlatteningRank F (by omega : 6 ≤ 8) (ballTensor F 8 10),
     cutFlatteningRank F (by omega : 7 ≤ 8) (ballTensor F 8 10)] =
      [11, 44, 86, 101, 86, 44, 11] := by
  have h1 : cutFlatteningRank F (by omega : 1 ≤ 8) (ballTensor F 8 10) = 11 := by
    rw [tt_tight_of_eight_le F (le_refl 8) (by omega) (by omega) 10, card_levelSet_one_ten,
      levelSet_eq_range_of_four_le 7 10 (by omega), card_range]
    decide
  have h2 : cutFlatteningRank F (by omega : 2 ≤ 8) (ballTensor F 8 10) = 44 := by
    rw [tt_tight_of_eight_le F (le_refl 8) (by omega) (by omega) 10, card_levelSet_two_ten,
      levelSet_eq_range_of_four_le 6 10 (by omega), card_range]
    decide
  have h3 : cutFlatteningRank F (by omega : 3 ≤ 8) (ballTensor F 8 10) = 86 := by
    rw [tt_tight_of_eight_le F (le_refl 8) (by omega) (by omega) 10, card_levelSet_three_ten,
      levelSet_eq_range_of_four_le 5 10 (by omega), card_range]
    decide
  have h4 : cutFlatteningRank F (by omega : 4 ≤ 8) (ballTensor F 8 10) = 101 := by
    rw [tt_tight_of_eight_le F (le_refl 8) (by omega) (by omega) 10, card_levelSet_four_ten]
    decide
  have h5 : cutFlatteningRank F (by omega : 5 ≤ 8) (ballTensor F 8 10) = 86 := by
    rw [tt_tight_of_eight_le F (le_refl 8) (by omega) (by omega) 10, card_levelSet_three_ten,
      levelSet_eq_range_of_four_le 5 10 (by omega), card_range]
    decide
  have h6 : cutFlatteningRank F (by omega : 6 ≤ 8) (ballTensor F 8 10) = 44 := by
    rw [tt_tight_of_eight_le F (le_refl 8) (by omega) (by omega) 10, card_levelSet_two_ten,
      levelSet_eq_range_of_four_le 6 10 (by omega), card_range]
    decide
  have h7 : cutFlatteningRank F (by omega : 7 ≤ 8) (ballTensor F 8 10) = 11 := by
    rw [tt_tight_of_eight_le F (le_refl 8) (by omega) (by omega) 10, card_levelSet_one_ten,
      levelSet_eq_range_of_four_le 7 10 (by omega), card_range]
    decide
  simp only [h1, h2, h3, h4, h5, h6, h7]

end ExampleD8R10

end LatticeBall
