import LatticeBall.Basic
import LatticeBall.Squares
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

open Finset Matrix
noncomputable section
namespace LatticeBall

section
variable {F : Type*} [Field F] {B C : Type*} [Fintype B] [Fintype C]

omit [Fintype B] in
private lemma kRankAdd (M N : Matrix B C F) : (M + N).rank ≤ M.rank + N.rank := by
  classical
  unfold Matrix.rank
  rw [mulVecLin_add, ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Nat.le_add_right _ _)

omit [Fintype B] in
private lemma kRankSum {I : Type*} (s : Finset I) (M : I → Matrix B C F) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (kRankAdd _ _).trans (Nat.add_le_add_left ih _)
end

section Phi
variable {F : Type*} [Field F] {B C : Type}

def koszulSkew (v : Fin 3 → F) : Matrix (Fin 3) (Fin 3) F :=
  !![0, v 2, -v 1; -v 2, 0, v 0; v 1, -v 0, 0]

def koszulPhi (T : Fin 3 → B → C → F) : Matrix (Fin 3 × B) (Fin 3 × C) F :=
  .of fun i j => koszulSkew (fun k => T k i.2 j.2) i.1 j.1

def koszulPsi (T : Fin 3 → B → C → F) : Matrix (Fin 3 × B) (Fin 3 × C) F :=
  .of fun i j => (!![-T 1 i.2 j.2, T 0 i.2 j.2, 0;
    -T 2 i.2 j.2, 0, T 0 i.2 j.2; 0, -T 2 i.2 j.2, T 1 i.2 j.2] :
    Matrix (Fin 3) (Fin 3) F) i.1 j.1

private def triPoint (a : Fin 3) (b : B) (c : C) : (i : Fin 3) → triAxis (Fin 3) B C i
  | 0 => a
  | 1 => b
  | 2 => c

variable [Fintype B] [Fintype C]

theorem koszulPsi_rank (T : Fin 3 → B → C → F) : (koszulPsi T).rank = (koszulPhi T).rank := by
  classical
  let e := (Equiv.swap (0 : Fin 3) 2).prodCongr (Equiv.refl B)
  let D : Matrix (Fin 3 × B) (Fin 3 × B) F := diagonal fun i => if i.1 = 1 then 1 else -1
  have h : koszulPsi T = D * (koszulPhi T).submatrix e (Equiv.refl _) := by
    ext ⟨i,b⟩ ⟨j,c⟩
    fin_cases i <;> fin_cases j <;>
      simp [D, diagonal_mul, e, Equiv.swap_apply_def, koszulPsi, koszulPhi, koszulSkew]
  rw [h, rank_mul_eq_right_of_det_ne_zero D _ _, rank_submatrix]
  simp [D, det_diagonal, prod_ne_zero_iff]
  intros; split <;> simp

private lemma skewRank (v : Fin 3 → F) : (koszulSkew v).rank ≤ 2 := by
  have hd : (koszulSkew v).det = 0 := by simp [det_fin_three, koszulSkew]; ring
  rw [matrix_rank_le_iff_submatrix_det_eq_zero]
  intro f g
  have eq : (koszulSkew v).submatrix f g =
      (1 : Matrix (Fin 3) (Fin 3) F).submatrix f id * koszulSkew v *
      (1 : Matrix (Fin 3) (Fin 3) F).submatrix id g := by
    ext i j
    simp [mul_apply, one_apply]
  rw [eq, det_mul, det_mul, hd, mul_zero, zero_mul]

omit [Fintype B] in
private lemma pureRank (v : Fin 3 → F) (u : B → F) (w : C → F) :
    (koszulPhi fun k i j => v k * (u i * w j)).rank ≤ 2 := by
  let U : Matrix (Fin 3 × B) (Fin 3) F := .of fun i j => if i.1 = j then u i.2 else 0
  let V : Matrix (Fin 3) (Fin 3 × C) F := .of fun i j => if i = j.1 then w j.2 else 0
  have eq : (koszulPhi fun k i j => v k * (u i * w j)) = U * koszulSkew v * V := by
    ext ⟨i,b⟩ ⟨j,c⟩
    simp [mul_apply, U, V]
    fin_cases i <;> fin_cases j <;> simp [koszulPhi, koszulSkew] <;> ring
  rw [eq]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (skewRank v))

private def phiTri (T : ((i : Fin 3) → triAxis (Fin 3) B C i) → F) :=
  koszulPhi fun a b c => T (triPoint a b c)

omit [Fintype B] in
private lemma phiBound {T : ((i : Fin 3) → triAxis (Fin 3) B C i) → F} {r : ℕ}
    (h : HasCPRankLe r T) : (phiTri T).rank ≤ 2 * r := by
  obtain ⟨v,hv⟩ := (hasCPRankLe_iff_unweighted (by decide : 0 < 3)).mp h
  let M := fun s => koszulPhi fun (k : Fin 3) (i : B) (j : C) => v s 0 k * (v s 1 i * v s 2 j)
  have eq : phiTri T = ∑ s, M s := by
    ext ⟨i,b⟩ ⟨j,c⟩
    rw [Matrix.sum_apply]
    fin_cases i <;> fin_cases j <;>
      simp [phiTri, koszulPhi, koszulSkew, M, hv, Fin.prod_univ_succ, triPoint, sum_neg_distrib]
  rw [eq]
  refine (kRankSum _ _).trans ((sum_le_sum (g := fun _ => 2) (fun s _ =>
    pureRank (B := B) (C := C) (v s 0) (v s 1) (v s 2))).trans ?_)
  simp [mul_comm]

private lemma twiceBound (n : ℕ) (r : ℕ∞) (h : ∀ m : ℕ, r ≤ m → n ≤ 2 * m) :
    (n : ℕ∞) ≤ 2 * r := by
  by_cases hr : r = ⊤
  · simp [hr]
  have H := h r.toNat (ENat.natCast_toNat hr).ge
  simpa [ENat.natCast_toNat hr] using (Nat.cast_le (α := ℕ∞)).mpr H

omit [Fintype B] in
theorem koszulPhi_rank_le_two_mul_cpRank (T : Fin 3 → B → C → F) :
    ((koszulPhi T).rank : ℕ∞) ≤ 2 * cpRank F (ofTri T) :=
  twiceBound _ _ fun _ h => phiBound (B := B) (C := C) (T := ofTri T) (cpRank_le_iff_hasCPRankLe.mp h)

variable [TopologicalSpace F] [IsTopologicalRing F] [T1Space F]

omit [Fintype B] [Fintype C] [T1Space F] in
private lemma continuousPhi : Continuous (phiTri (B := B) (C := C) (F := F)) := by
  apply continuous_matrix
  rintro ⟨i,b⟩ ⟨j,c⟩
  fin_cases i <;> fin_cases j <;> simp [phiTri, koszulPhi, koszulSkew] <;>
    first | exact continuous_const | exact continuous_apply _ | exact (continuous_apply _).neg

private lemma borderPhi {S : ((i : Fin 3) → triAxis (Fin 3) B C i) → F} {m : ℕ}
    (h : HasBorderRankLe m S) : (phiTri S).rank ≤ 2*m := by
  have hc := continuousPhi (F := F) (B := B) (C := C)
  have H : IsClosed {S : ((i : Fin 3) → triAxis (Fin 3) B C i) → F | (phiTri S).rank ≤ 2*m} :=
    (isClosed_rank_le F (2*m)).preimage hc
  have hs : {S : ((i : Fin 3) → triAxis (Fin 3) B C i) → F | HasCPRankLe m S} ⊆
      {S | (phiTri S).rank ≤ 2*m} := fun S h => phiBound (T := S) h
  exact closure_minimal hs H h

theorem koszulPhi_rank_le_two_mul_borderRank
    (T : Fin 3 → B → C → F) : ((koszulPhi T).rank : ℕ∞) ≤ 2 * borderRank F (ofTri T) := by
  apply twiceBound
  intro m hm
  exact borderPhi (S := ofTri T) (borderRank_le_iff_hasBorderRankLe.mp hm)
end Phi

section NonGeneric
variable {F : Type*} [Field F] {R : ℕ}

def levelSlice (F : Type*) [Zero F] [One F] (N : ℕ) (L : Finset ℕ) (s : ℕ) : Matrix L L F :=
  .of fun i j => if i.val + j.val + s ≤ N then 1 else 0

def sliceLinComb (α : Fin (R+1) → F) : Matrix (levelSet 3 R) (levelSet 3 R) F :=
  ∑ r, α r • levelSlice F (R^2) (levelSet 3 R) (r.val^2)

private lemma smallRows (x : ℕ) (hx : x ≤ R^2) :
    (univ.filter fun l : levelSet 3 R => l.val ≤ x).card + gapCount x = x+1 := by
  let S := univ.filter fun l : levelSet 3 R => l.val ≤ x
  have he : S.image Subtype.val = range (x+1) \ gapSet x := by
    ext i
    simp only [S, mem_image, mem_filter, mem_univ, true_and, mem_sdiff, mem_range, mem_gapSet]
    constructor
    · rintro ⟨l,h,rfl⟩
      exact ⟨by omega,fun hg => (mem_sumSqSet_three_iff _).mp (mem_levelSet.mp l.property).2 hg.2⟩
    · intro h
      exact ⟨⟨i,mem_levelSet.mpr ⟨by omega,(mem_sumSqSet_three_iff _).mpr (fun hi => h.2 ⟨by omega,hi⟩)⟩⟩,by simp; omega,rfl⟩
  change S.card + _ = _
  rw [← card_image_of_injective S Subtype.val_injective, he, gapCount,
    card_sdiff_add_card_eq_card (show gapSet x ⊆ range (x+1) from filter_subset _ _), card_range]

theorem sliceLinComb_rank_le (α : Fin (R+1) → F) {x : ℕ} (hx : x < R^2) :
    (sliceLinComb α).rank ≤ (levelSet 3 R).card -
      (gapCount x + gapCount (R^2-x-1) - gapCount (R^2)) := by
  let A := sliceLinComb α
  let U : Matrix (levelSet 3 R) (levelSet 3 R) F := .of fun i j => if i.val ≤ x then A i j else 0
  have hu := U.rank_le_card_of_support_subset (univ.filter fun i => i.val ≤ x) (by
    rw [Function.support_subset_iff']; intro i hi; simp at hi; ext j; simp [U,not_le.mpr hi])
  have hv := (A-U)ᵀ.rank_le_card_of_support_subset (univ.filter fun j => j.val ≤ R^2-x-1) (by
    rw [Function.support_subset_iff']; intro j hj; simp at hj; ext i
    by_cases hi : i.val ≤ x
    · simp [U,hi]
    have hzero : A i j = 0 := by
      rw [show A = sliceLinComb α from rfl,sliceLinComb,Matrix.sum_apply]
      apply sum_eq_zero; intro r _
      simp [levelSlice,show ¬ i.val + j.val + r.val^2 ≤ R^2 by omega]
    simp [U,hzero])
  rw [rank_transpose] at hv
  have ha := kRankAdd U (A-U)
  rw [add_sub_cancel] at ha
  have hw := A.rank_le_card_width
  rw [Fintype.card_coe] at hw
  have h1 := smallRows x hx.le
  have h2 := smallRows (R := R) (R^2-x-1) (by omega)
  have h3 := card_levelSet_three R
  change A.rank ≤ _
  omega

theorem gapCount_71 : gapCount 448 = 74 ∧ gapCount 4592 = 764 ∧ gapCount 5041 = 837 := by
  simp only [gapCount_sum_formula]
  decide +kernel

theorem gapCount_71_scaled (k : ℕ) : gapCount (4^k*448) + gapCount (4^k*4593-1) =
    gapCount (4^k*5041) + 1 := by
  induction k with
  | zero => simpa using (show gapCount 448 + gapCount 4592 = gapCount 5041 + 1 by
      rw [gapCount_71.1,gapCount_71.2.1,gapCount_71.2.2])
  | succ k ih =>
    rw [pow_succ', mul_assoc, mul_assoc, mul_assoc, gapCount_four_mul _ (by exact Nat.succ_le_of_lt (by positivity)),
      gapCount_four_mul_sub_one _ (by exact Nat.succ_le_of_lt (by positivity)), gapCount_four_mul _ (by exact Nat.succ_le_of_lt (by positivity))]
    omega

theorem sliceLinComb_non_generic (k : ℕ) (α : Fin (71*2^k+1) → F) :
    (sliceLinComb α).rank < (levelSet 3 (71*2^k)).card := by
  have he : (71*2^k)^2 = 4^k*5041 := by rw [mul_pow, ← pow_mul, mul_comm k, pow_mul]; ring
  have hp : 0 < 4^k := by positivity
  have h := sliceLinComb_rank_le α (x := 4^k*448) (by rw [he]; omega)
  rw [he, show 4^k*5041-4^k*448 = 4^k*4593 by omega, gapCount_71_scaled] at h
  have hc := card_le_card (levelSet_mono (R := 71*2^k) (by decide : 1 ≤ 3))
  rw [card_levelSet_one] at hc
  omega
end NonGeneric

section Elimination
variable {F : Type*} [Field F]

private lemma kMinor {B C : Type} [Fintype B] [Fintype C] (A : Matrix B C F) :
    ∃ (f : Fin A.rank → B) (g : Fin A.rank → C), (A.submatrix f g).det ≠ 0 := by
  generalize he : A.rank = r
  cases r with
  | zero => exact ⟨Fin.elim0,Fin.elim0,by simp⟩
  | succ n =>
    have h : ¬ A.rank ≤ n := by omega
    rw [matrix_rank_le_iff_submatrix_det_eq_zero] at h
    push Not at h
    exact h

/-- Diagonal ranks add as a lower bound even for rectangular triangular blocks. -/
private lemma kCorner {I J B C D E : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] (A : Matrix I J F) (b : B → I) (c : C → J) (d : D → I) (e : E → J)
    (hz : ∀ x y, A (b x) (e y) = 0) :
    (A.submatrix b c).rank + (A.submatrix d e).rank ≤ A.rank := by
  obtain ⟨f,g,h⟩ := kMinor (A.submatrix b c)
  obtain ⟨u,v,k⟩ := kMinor (A.submatrix d e)
  let r := Sum.elim (b ∘ f) (d ∘ u)
  let s := Sum.elim (c ∘ g) (e ∘ v)
  have eq : A.submatrix r s = fromBlocks ((A.submatrix b c).submatrix f g) 0
      (A.submatrix (d ∘ u) (c ∘ g)) ((A.submatrix d e).submatrix u v) := by
    ext (i|i) (j|j) <;> simp [r,s,hz]
  have hd : (A.submatrix r s).det ≠ 0 := by
    rw [eq,det_fromBlocks_zero₁₂]; exact mul_ne_zero h k
  simpa [rank_of_det_ne_zero hd] using A.rank_submatrix_le r s

variable {N : ℕ} {L : Finset ℕ}

def reflectedGaps (N : ℕ) := (gapSet N).image (N - ·)

def gapCol (h : reflectedGaps N ⊆ L) (g : gapSet N) : L :=
  ⟨N-g.val,h (mem_image.mpr ⟨g.val,g.property,rfl⟩)⟩

def gapMatrix {K : Type*} [Neg K] (h : reflectedGaps N ⊆ L) (B C : Matrix L L K) :
    Matrix L (gapSet N × Fin 2) K :=
  .of fun l g => if g.2 = 0 then C l (gapCol h g.1) else -B l (gapCol h g.1)

def threeSlices (A B C : Matrix L L F) : Fin 3 → L → L → F := ![fun i j => A i j,fun i j => B i j,fun i j => C i j]

/-- The remaining levels are assumed to be in `[0,N]`, so truncated reflection is involutive. -/
theorem koszul_block_elim (h : reflectedGaps N ⊆ L) (hl : ∀ l ∈ L, l ≤ N ∧ ¬ IsGap l)
    (hm : ∀ l ∈ L \ reflectedGaps N, N-l ∈ L \ reflectedGaps N)
    (A B C : Matrix L L F) (ha : ∀ i j, A i j = if i.val + j.val = N then 1 else 0)
    (hb : ∀ i j, B i j = B j i) (hc : ∀ i j, C i j = C j i) :
    2 * (L \ reflectedGaps N).card + 2 * (gapMatrix h B C).rank ≤
      (koszulPhi (threeSlices A B C)).rank := by
  let M := L \ reflectedGaps N
  let D := koszulPhi (threeSlices A B C)
  let P := gapMatrix h B C
  let z : L → Fin 3 × L := fun l => (0,l)
  let t : gapSet N × Fin 2 → Fin 3 × L := fun g =>
    (if g.2 = 0 then 1 else 2,gapCol h g.1)
  let m : M → L := fun i => ⟨i.val,(mem_sdiff.mp i.property).1⟩
  let n : M → L := fun i => ⟨N-i.val,(mem_sdiff.mp (hm _ i.property)).1⟩
  let r : M ⊕ M → Fin 3 × L := Sum.elim (fun i => (1,m i)) (fun i => (2,m i))
  let s : M ⊕ M → Fin 3 × L := Sum.elim (fun i => (2,n i)) (fun i => (1,n i))
  have hmn (i j : M) : A (m i) (n j) = if i = j then 1 else 0 := by
    have hj := (hl _ (m j).property).1
    change j.val ≤ N at hj
    rw [ha]; simp only [m,n,Subtype.ext_iff]; split_ifs <;> first | rfl | omega
  have hag (i : L) (g : gapSet N) : A i (gapCol h g) = 0 ∧ A (gapCol h g) i = 0 := by
    obtain ⟨hg,hg'⟩ := mem_gapSet.mp g.property
    have hi : i.val ≠ g.val := fun he => (hl _ i.property).2 (he.symm ▸ hg')
    simp [ha,gapCol,show i.val + (N-g.val) ≠ N by omega,show N-g.val+i.val ≠ N by omega]
  have hp : D.submatrix z t = P := by
    ext i ⟨g,j⟩; fin_cases j <;> rfl
  have hpt : D.submatrix t z = -Pᵀ := by
    ext ⟨g,j⟩ i; fin_cases j <;>
      simp [D,t,z,koszulPhi,koszulSkew,threeSlices,P,gapMatrix,hb i,hc i]
  have hpr : (-Pᵀ).rank = P.rank := by
    have he : -Pᵀ = (-1 : F) • Pᵀ := by simp
    rw [he,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by simp)),rank_transpose]
  have hd : D.submatrix r s = fromBlocks 1 0 0 (-1 : Matrix M M F) := by
    ext (i|i) (j|j) <;> simp [D,r,s,koszulPhi,koszulSkew,threeSlices,hmn,one_apply]
  have hr : (D.submatrix r s).rank = 2 * M.card := by
    rw [rank_of_det_ne_zero (by rw [hd,det_fromBlocks_zero₁₂]; simp [det_neg]),
      Fintype.card_sum,Fintype.card_coe,two_mul]
  let u := Sum.elim r z
  let v := Sum.elim s t
  have h1 := kCorner D t z u v (by
    rintro ⟨g,j⟩ ((i|i)|⟨g',k⟩) <;> fin_cases j <;> try fin_cases k
    all_goals simp [D,t,v,s,koszulPhi,koszulSkew,threeSlices, fun i g => (hag i g).2])
  have h2 := kCorner (D.submatrix u v) Sum.inl Sum.inl Sum.inr Sum.inr (by
    rintro (i|i) ⟨g,j⟩ <;> fin_cases j <;>
      simp [D,u,v,r,t,koszulPhi,koszulSkew,threeSlices, fun i g => (hag i g).1])
  change (D.submatrix r s).rank + (D.submatrix z t).rank ≤ _ at h2
  rw [hr,hp] at h2
  rw [hpt,hpr] at h1
  change 2*M.card + 2*P.rank ≤ D.rank
  omega
end Elimination

/-- Boundedness is needed because natural subtraction truncates. The closure
condition then forces every level to avoid the gaps when `N` is a square. -/
theorem koszul_block_elim_of_bounded {F : Type*} [Field F] {R : ℕ} {L : Finset ℕ}
    (h : reflectedGaps (R^2) ⊆ L) (hl : ∀ l ∈ L, l ≤ R^2)
    (hm : ∀ l ∈ L \ reflectedGaps (R^2), R^2-l ∈ L \ reflectedGaps (R^2))
    (A B C : Matrix L L F) (ha : ∀ i j, A i j = if i.val + j.val = R^2 then 1 else 0)
    (hb : ∀ i j, B i j = B j i) (hc : ∀ i j, C i j = C j i) :
    2 * (L \ reflectedGaps (R^2)).card + 2 * (gapMatrix h B C).rank ≤
      (koszulPhi (threeSlices A B C)).rank := by
  refine koszul_block_elim h (fun l h' => ⟨hl l h',fun hg => ?_⟩) hm A B C ha hb hc
  by_cases hn : l ∈ reflectedGaps (R^2)
  · obtain ⟨g,hg',rfl⟩ := mem_image.mp hn
    exact (mem_sumSqSet_three_iff _).mp (mem_levelSet.mp (sub_gap_mem_levelSet_three hg')).2 hg
  · exact (mem_sdiff.mp (hm l (mem_sdiff.mpr ⟨h',hn⟩))).2
      (mem_image.mpr ⟨l,mem_gapSet.mpr ⟨hl l h',hg⟩,rfl⟩)

section Ceiling
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {F : Type*} [Field F]
    {a : ℕ}

abbrev wedgeIndex (a p : ℕ) := ↥((univ : Finset (Fin a)).powersetCard p)

def conciseB (T : A → B → C → F) : Matrix B (A × C) F := .of fun b ij => T ij.1 b ij.2
def conciseC (T : A → B → C → F) : Matrix C (A × B) F := .of fun c ij => T ij.1 ij.2 c

/-- Coordinates of exterior multiplication by the image of each basis vector. -/
def wedgeEntry (π : (A → F) →ₗ[F] (Fin a → F)) {p : ℕ}
    (u : wedgeIndex a (p+1)) (v : wedgeIndex a p) (i : A) : F := by
  classical
  exact ∑ j : Fin a, if j ∉ v.val ∧ insert j v.val = u.val then
    (-1 : F)^((v.val.filter (· < j)).card) * π (Pi.single i 1) j else 0

def koszulMap (T : A → B → C → F) (π : (A → F) →ₗ[F] (Fin a → F)) (p : ℕ) :
    Matrix (wedgeIndex a (p+1) × C) (wedgeIndex a p × B) F :=
  .of fun x y => ∑ i, wedgeEntry π x.1 y.1 i * T i y.2 x.2

private lemma kRows {I J : Type} [Fintype I] [Fintype J] (M : Matrix (I × C) J F)
    (h : ∀ i, (M.submatrix (fun c => (i,c)) id).rank ≤ r) : M.rank ≤ Fintype.card I * r := by
  classical
  let E : I → Matrix (I × C) C F := fun i => .of fun x c => if x = (i,c) then 1 else 0
  let D := fun i => M.submatrix (fun c => (i,c)) id
  have eq : M = ∑ i, E i * D i := by
    ext ⟨i,c⟩ j
    simp [Matrix.sum_apply,E,D,mul_apply,ite_and]
  rw [eq]
  refine (kRankSum _ _).trans ((sum_le_sum (g := fun _ => r) fun i _ =>
    (rank_mul_le_right _ _).trans (h i)).trans ?_)
  simp

private lemma kBoth (T : A → B → C → F) (π : (A → F) →ₗ[F] (Fin a → F)) (p : ℕ) :
    (koszulMap T π p).rank ≤ a.choose p * (conciseB T).rank ∧
    (koszulMap T π p).rank ≤ a.choose (p+1) * (conciseC T).rank := by
  classical
  have card (n : ℕ) : Fintype.card (wedgeIndex a n) = a.choose n := by
    simp [wedgeIndex]
  rw [← card p,← card (p+1)]
  constructor
  · rw [← rank_transpose]; apply kRows; intro i
    let W : Matrix (A × C) (wedgeIndex a (p+1) × C) F :=
      .of fun x y => if x.2 = y.2 then wedgeEntry π y.1 i x.1 else 0
    have eq : (koszulMap T π p)ᵀ.submatrix (fun b => (i,b)) id = conciseB T * W := by
      ext b ⟨u,c⟩; simp [koszulMap,conciseB,W,mul_apply,Fintype.sum_prod_type,mul_comm]
    rw [eq]; exact rank_mul_le_left _ _
  · apply kRows; intro i
    let W : Matrix (A × B) (wedgeIndex a p × B) F :=
      .of fun x y => if x.2 = y.2 then wedgeEntry π i y.1 x.1 else 0
    have eq : (koszulMap T π p).submatrix (fun c => (i,c)) id = conciseC T * W := by
      ext c ⟨u,b⟩; simp [koszulMap,conciseC,W,mul_apply,Fintype.sum_prod_type,mul_comm]
    rw [eq]; exact rank_mul_le_left _ _

theorem koszul_ceiling_nat (T : A → B → C → F) (π : (A → F) →ₗ[F] (Fin a → F))
    (ha : 2 ≤ a) {p : ℕ} (hp : p ≤ a-1) :
    (a+1) * (koszulMap T π p).rank ≤
      a * (a-1).choose p * ((conciseB T).rank + (conciseC T).rank) := by
  obtain ⟨h,k⟩ := kBoth T π p
  have h1 := Nat.choose_mul_succ_eq (a-1) p
  have h2 := Nat.add_one_mul_choose_eq (a-1) p
  rw [Nat.sub_add_cancel (by omega)] at h1 h2
  rw [mul_comm _ a] at h1
  calc
    _ = ((a-p)+(p+1)) * (koszulMap T π p).rank := by congr 1; omega
    _ ≤ (a-p) * (a.choose p * (conciseB T).rank) + (p+1) * (a.choose (p+1) * (conciseC T).rank) := by
      rw [add_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ k)
    _ = _ := by rw [← mul_assoc,← mul_assoc (p+1),mul_comm (a-p),mul_comm (p+1),← h1,← h2,mul_add]

theorem koszul_ceiling (T : A → B → C → F) (π : (A → F) →ₗ[F] (Fin a → F))
    (ha : 2 ≤ a) {p : ℕ} (hp : p ≤ a-1) :
    ⌈((koszulMap T π p).rank : ℚ) / (a-1).choose p⌉₊ ≤
      ⌈(a : ℚ) / (a+1) * ((conciseB T).rank + (conciseC T).rank)⌉₊ ∧
    ⌈(a : ℚ) / (a+1) * ((conciseB T).rank + (conciseC T).rank)⌉₊ ≤
      (conciseB T).rank + (conciseC T).rank := by
  have h := koszul_ceiling_nat T π ha hp
  have hpos : 0 < ((a-1).choose p : ℚ) := by exact_mod_cast Nat.choose_pos hp
  constructor
  · apply Nat.ceil_mono
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hpos (by positivity)]
    rw [mul_comm _ ((a : ℚ)+1),mul_right_comm (a : ℚ)]
    exact_mod_cast h
  · rw [Nat.ceil_le, Nat.cast_add]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
end Ceiling

section GapRows
variable {R N : ℕ}

private lemma kGapBounds {x : ℕ} (hx : x ∈ gapSet (R^2)) : 0 < x ∧ x < R^2 := by
  obtain ⟨hle,h⟩ := mem_gapSet.mp hx
  have hn : ¬ IsGap (R^2) := (mem_sumSqSet_three_iff _).mp
    ⟨![R,0,0],by simp [Fin.sum_univ_succ]⟩
  exact ⟨by obtain ⟨a,q,rfl⟩ := h; positivity,lt_of_le_of_ne hle (fun he => hn (he ▸ h))⟩

def interiorLevels (R : ℕ) := (levelSet 3 R).filter fun l => 0 < l ∧ l < R^2

lemma reflectedGaps_subset_interior (R : ℕ) : reflectedGaps (R^2) ⊆ interiorLevels R := by
  intro l hl
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hl
  have := kGapBounds hg
  exact mem_filter.mpr ⟨sub_gap_mem_levelSet_three hg,by omega⟩

lemma interiorLevels_subset (R : ℕ) : interiorLevels R ⊆ levelSet 3 R := filter_subset _ _

lemma card_reflectedGaps (N : ℕ) : (reflectedGaps N).card = gapCount N := by
  apply card_image_iff.mpr
  intro x hx y hy he
  have := (mem_gapSet.mp hx).1
  have := (mem_gapSet.mp hy).1
  dsimp at he; omega

lemma card_interiorLevels (R : ℕ) (hR : 1 ≤ R) :
    (interiorLevels R).card = R^2-1-gapCount (R^2) := by
  have hr : 0 < R^2 := by positivity
  have he : interiorLevels R = levelSet 3 R \ {0,R^2} := by
    ext l; simp [interiorLevels]; omega
  have hs : ({0,R^2} : Finset ℕ) ⊆ levelSet 3 R := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_levelSet]
    exact ⟨⟨by omega,⟨0,by simp⟩⟩,le_rfl,⟨![R,0,0],by simp [Fin.sum_univ_succ]⟩⟩
  rw [he,card_sdiff_of_subset hs,card_levelSet_three,card_pair hr.ne]; omega

private lemma kNotGap (a q : ℕ) : ¬IsGap (4^a * (8*q+6)) ∧ ¬IsGap (4^a * (8*q+3)) := by
  induction a with
  | zero =>
    simp only [pow_zero,one_mul]; constructor <;> intro h <;> have := h.mod_cases <;> omega
  | succ a ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    constructor <;> intro h <;> rcases isGap_cases h with h|⟨m,hm,he⟩
    · omega
    · exact ih.1 (by rwa [show 4^a*(8*q+6) = m by omega])
    · omega
    · exact ih.2 (by rwa [show 4^a*(8*q+3) = m by omega])

/-- The exponent selected by each of the two rows at a gap. -/
def gapStep (g : ℕ) (i : Fin 2) : ℕ := gapExp g + i.val

def gapStart (g : ℕ) (i : Fin 2) : ℕ := g - 4^gapStep g i

private lemma kStartEq (a q : ℕ) (i : Fin 2) :
    gapStart (4^a*(8*q+7)) i = 4^a * (if i = 0 then 8*q+6 else 8*q+3) := by
  simp only [gapStart,gapStep,gapExp_eq,pow_add,← Nat.mul_sub]
  fin_cases i <;> norm_num; congr 1

private lemma kStart {g : ℕ} (hg : g ∈ gapSet (R^2)) (i : Fin 2) :
    gapStart g i ∈ interiorLevels R ∧ gapStart g i + 4^gapStep g i = g := by
  have hlt := (kGapBounds hg).2
  obtain ⟨a,q,rfl⟩ := (mem_gapSet.mp hg).2
  have he : gapStart (4^a*(8*q+7)) i + 4^gapStep (4^a*(8*q+7)) i = 4^a*(8*q+7) := by
    rw [kStartEq,gapStep,gapExp_eq,pow_add,← mul_add]; fin_cases i <;> norm_num; ring
  refine ⟨?_,he⟩
  rw [interiorLevels,mem_filter,mem_levelSet,mem_sumSqSet_three_iff]
  have ht := lt_of_le_of_lt ((Nat.le_add_right _ _).trans he.le) hlt
  refine ⟨⟨ht.le,?_⟩,?_,ht⟩
  · rw [kStartEq]; split; exact (kNotGap a q).1; exact (kNotGap a q).2
  · rw [kStartEq]; split <;> positivity

private lemma kPowCases (k : ℕ) : 4^k = 1 ∨ 4^k = 4 ∨ 8 ∣ 4^k := by
  match k with
  | 0 => simp
  | 1 => simp
  | k+2 => right; right; rw [pow_add]; exact dvd_mul_of_dvd_right (by decide : 8 ∣ 4^2) _

private lemma kGapHit (a q b r k : ℕ) (i : Fin 2) (hb : b ≤ a)
    (h : 4^a * (if i = 0 then 8*q+6 else 8*q+3) + 4^k = 4^b*(8*r+7)) :
    a = b ∧ q = r ∧ k = a+i.val := by
  induction a generalizing b k with
  | zero =>
    have hb0 : b = 0 := by omega
    subst b
    simp only [pow_zero,one_mul] at h
    have : 4^k = 4^(0+i.val) := by
      fin_cases i
      · change 4^k = 1
        norm_num at h
        rcases kPowCases k with hk|hk|hk <;> omega
      · change 4^k = 4
        norm_num at h
        rcases kPowCases k with hk|hk|hk <;> omega
    rw [this] at h
    have hk := Nat.pow_right_injective (by decide : 2 ≤ 4) this
    exact ⟨rfl,by fin_cases i <;> norm_num at h <;> omega,hk⟩
  | succ a ih =>
    rw [pow_succ',mul_assoc] at h
    cases b with
    | zero => simp only [pow_zero,one_mul] at h; rcases kPowCases k with hk|hk|hk <;> omega
    | succ b =>
      rw [pow_succ' 4 b,mul_assoc] at h
      cases k with
      | zero => simp only [pow_zero] at h; omega
      | succ k =>
        rw [pow_succ' 4 k,← mul_add] at h
        have := ih b k (by omega) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h)
        omega

/-- A numerical key for the lexicographic order on `(gapExp g, g)` within `[0,N]`. -/
def gapKey (N g : ℕ) := gapExp g * (N+1) + g

private lemma kKey {g f : ℕ} (hg : g ≤ N) (_hf : f ≤ N) (h : gapKey N f ≤ gapKey N g) :
    gapExp f ≤ gapExp g ∧ (gapExp f = gapExp g → f ≤ g) := by
  unfold gapKey at h
  constructor
  · by_contra! hc
    have h' := Nat.mul_le_mul_right (N+1) hc
    rw [Nat.succ_mul] at h'; omega
  · intro he; rw [he] at h; omega

private lemma kGapInterval {g f x k : ℕ} (hg : g ∈ gapSet N) (hf : f ∈ gapSet N)
    (hle : gapKey N f ≤ gapKey N g) (i : Fin 2) (hx : gapStart g i ≤ x)
    (hs : gapStart g i < x → IsGap x) (hn : ∀ y, gapStart g i < y → y ≤ x → IsGap y)
    (he : x + 4^k = f) : f = g ∧ k = gapStep g i := by
  have hb := kKey (mem_gapSet.mp hg).1 (mem_gapSet.mp hf).1 hle
  obtain ⟨a,q,rfl⟩ := (mem_gapSet.mp hg).2
  obtain ⟨b,r,rfl⟩ := (mem_gapSet.mp hf).2
  rw [gapExp_eq,gapExp_eq] at hb
  rw [gapStep,gapExp_eq]
  rw [kStartEq] at hx hs hn
  rcases hx.eq_or_lt with eq|hlt
  · rw [← eq] at he
    obtain ⟨rfl,rfl,hk⟩ := kGapHit _ _ _ _ _ i hb.1 he
    exact ⟨rfl,hk⟩
  cases a with
  | succ a =>
    have hm := (hn _ (Nat.lt_succ_self _) hlt).mod_cases
    rw [pow_succ',mul_assoc] at hm; omega
  | zero =>
    have hb0 : b = 0 := by omega
    subst b
    have h := hb.2 rfl
    have hm := (hs hlt).mod_cases
    have hp : 0 < 4^k := by positivity
    fin_cases i <;> norm_num at hlt h he ⊢ <;> rcases kPowCases k with hk|hk|hk <;> omega

variable {L : Finset ℕ} {K : Type*} [CommRing K]

/-- The successor is taken in the full level set, including the terminal level. -/
def gapStop (R : ℕ) (g : gapSet (R^2)) (i : Fin 2) : ℕ :=
  ((levelSet 3 R).filter (gapStart g.val i < ·)).min' (by
    have h := (mem_filter.mp (kStart g.property i).1).2.2
    exact ⟨R^2,mem_filter.mpr ⟨mem_levelSet.mpr
      ⟨le_rfl,⟨![R,0,0],by simp [Fin.sum_univ_succ]⟩⟩,h⟩⟩)

private lemma kStop (g : gapSet (R^2)) (i : Fin 2) :
    gapStart g.val i < gapStop R g i ∧ gapStop R g i ∈ levelSet 3 R ∧
    ∀ y, gapStart g.val i < y → y < gapStop R g i → IsGap y := by
  have hm : gapStop R g i ∈ (levelSet 3 R).filter (gapStart g.val i < ·) := min'_mem _ _
  obtain ⟨hm,hlt⟩ := mem_filter.mp hm
  refine ⟨hlt,hm,fun y hy hy' => ?_⟩
  by_contra h
  have hle := (mem_levelSet.mp hm).1
  exact hy'.not_ge (min'_le _ _ (mem_filter.mpr
    ⟨mem_levelSet.mpr ⟨by omega,(mem_sumSqSet_three_iff _).mpr h⟩,hy⟩))

/-- If the successor is absent (the terminal level in the interior variant),
its indicator is identically zero. -/
def gapRows (K : Type*) [CommRing K] (R : ℕ) (L : Finset ℕ) : Matrix (gapSet (R^2) × Fin 2) L K :=
  .of fun gi l => (if l.val = gapStart gi.1.val gi.2 then 1 else 0) -
    (if l.val = gapStop R gi.1 gi.2 then 1 else 0)

def powerIndices (D : ℕ) := (range (D+1)).filter fun k => 4^k ≤ D

lemma mem_powerIndices {k D : ℕ} : k ∈ powerIndices D ↔ 4^k ≤ D := by
  simp only [powerIndices,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨by have := Nat.lt_pow_self (by decide : 1 < 4) (n := k); omega,h⟩⟩

def powerSlice (N D : ℕ) (L : Finset ℕ) (w : ℕ → K) : Matrix L L K :=
  ∑ k ∈ powerIndices D, w k • levelSlice K N L (4^k)

def gapP (K : Type*) [CommRing K] (D : ℕ) (h : reflectedGaps N ⊆ L) :=
  gapMatrix h (powerSlice N D L (fun _ => (1 : K))) (powerSlice N D L Nat.cast)

private def kWeight (K : Type*) [CommRing K] (j : Fin 2) (k : ℕ) : K := if j = 0 then k else -1

private def kEntry (D f l : ℕ) (w : ℕ → K) : K :=
  ∑ k ∈ powerIndices D, if l + 4^k ≤ f then w k else 0

private lemma kGapP_apply (D : ℕ) (h : reflectedGaps N ⊆ L) (l : L) (f : gapSet N) (j : Fin 2) :
    gapP K D h l (f,j) = kEntry D f.val l.val (kWeight K j) := by
  have hf := (mem_gapSet.mp f.property).1
  have he (k : ℕ) : l.val + (N - f.val) + 4^k ≤ N ↔ l.val + 4^k ≤ f.val := by omega
  fin_cases j <;> simp [gapP,gapMatrix,powerSlice,Matrix.sum_apply,levelSlice,gapCol,he,
    kEntry,kWeight]
  rw [← sum_filter]; simp

private lemma kExtract (L : Finset ℕ) (w : ℕ → K) (x : ℕ) (hx : x ∈ L ∨ w x = 0) :
    (∑ l : L, (if l.val = x then (1 : K) else 0) * w l.val) = w x := by
  by_cases h : x ∈ L
  · let z : L := ⟨x,h⟩
    rw [Fintype.sum_eq_single z]
    · simp [z]
    · intro y hy
      simp [show y.val ≠ x from fun e => hy (Subtype.ext e)]
  · rw [hx.resolve_left h]; apply sum_eq_zero
    intro l _; simp [show l.val ≠ x from fun e => h (e ▸ l.property)]

private lemma kRowDiff (D : ℕ) (h : reflectedGaps (R^2) ⊆ L) (hl : interiorLevels R ⊆ L)
    (g f : gapSet (R^2)) (i j : Fin 2) :
    (gapRows K R L * gapP K D h) (g,i) (f,j) =
      kEntry D f.val (gapStart g.val i) (kWeight K j) -
      kEntry D f.val (gapStop R g i) (kWeight K j) := by
  let w := fun l => kEntry D f.val l (kWeight K j)
  have hz : gapStop R g i ∈ L ∨ w (gapStop R g i) = 0 := by
    by_cases he : gapStop R g i < R^2
    · exact Or.inl (hl (mem_filter.mpr ⟨(kStop g i).2.1,by have := (kStop g i).1; omega⟩))
    · right; apply sum_eq_zero; intro k _
      have := (kGapBounds f.property).2
      exact if_neg (fun h => this.not_ge ((not_lt.mp he).trans ((Nat.le_add_right _ _).trans h)))
  simp only [mul_apply,gapRows,of_apply,kGapP_apply,sub_mul,sum_sub_distrib]
  exact congrArg₂ (· - ·) (kExtract L w _ (.inl (hl (kStart g.property i).1))) (kExtract L w _ hz)

private lemma kRowHit (g f : gapSet (R^2)) (i : Fin 2) (k : ℕ)
    (hle : gapKey (R^2) f.val ≤ gapKey (R^2) g.val) :
    (gapStart g.val i + 4^k ≤ f.val ∧ f.val < gapStop R g i + 4^k) ↔
      f = g ∧ k = gapStep g.val i := by
  constructor
  · intro h
    have hn : ∀ y, gapStart g.val i < y → y ≤ f.val-4^k → IsGap y :=
      fun y hy h' => (kStop g i).2.2 y hy (by omega)
    obtain ⟨he,hk⟩ := kGapInterval g.property f.property hle i
      (show gapStart g.val i ≤ f.val-4^k by omega) (fun hy => hn _ hy le_rfl) hn
      (show f.val-4^k+4^k = f.val by omega)
    exact ⟨Subtype.ext he,hk⟩
  · rintro ⟨rfl,rfl⟩
    have := (kStart f.property i).2
    have := (kStop f i).1
    omega

/-- `gapP` already has paired columns. `gapKey` supplies their block order. -/
theorem gapRows_mul_gapP {D : ℕ} (hd : R^2-1 ≤ D) (h : reflectedGaps (R^2) ⊆ L)
    (hl : interiorLevels R ⊆ L) (g f : gapSet (R^2)) (i j : Fin 2)
    (hle : gapKey (R^2) f.val ≤ gapKey (R^2) g.val) :
    (gapRows K R L * gapP K D h) (g,i) (f,j) =
      if f = g then (if j = 0 then (gapStep g.val i : K) else -1) else 0 := by
  rw [kRowDiff D h hl,kEntry,kEntry,← sum_sub_distrib]
  have ht := (kStop g i).1
  have hm : gapStep g.val i ∈ powerIndices D := by
    rw [mem_powerIndices]
    have := (kStart g.property i).2
    have := (kGapBounds g.property).2
    omega
  have hw (k : ℕ) : (if gapStart g.val i + 4^k ≤ f.val then kWeight K j k else 0) -
      (if gapStop R g i + 4^k ≤ f.val then kWeight K j k else 0) =
      if f = g ∧ k = gapStep g.val i then kWeight K j k else 0 := by
    simp only [← kRowHit g f i k hle]
    split_ifs <;> simp <;> omega
  simp_rw [hw]
  by_cases he : f = g <;> simp [he,hm,kWeight]

def gapOrder (N : ℕ) (x : gapSet N × Fin 2) := gapKey N x.1.val

theorem gapQ_triangular {D : ℕ} (hd : R^2-1 ≤ D) (h : reflectedGaps (R^2) ⊆ L)
    (hl : interiorLevels R ⊆ L) : (gapRows K R L * gapP K D h).BlockTriangular (gapOrder (R^2)) := by
  rintro ⟨g,i⟩ ⟨f,j⟩ hlt
  change gapKey _ f.val < gapKey _ g.val at hlt
  rw [gapRows_mul_gapP hd h hl g f i j hlt.le,if_neg (show f ≠ g by rintro rfl; omega)]

private def kBlock (g : gapSet N) : Fin 2 ≃ {x // gapOrder N x = gapKey N g.val} where
  toFun i := ⟨(g,i),rfl⟩
  invFun x := x.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨f,i⟩,he⟩
    change gapKey _ f.val = gapKey _ g.val at he
    have hg := (mem_gapSet.mp g.property).1
    have hf := (mem_gapSet.mp f.property).1
    have h1 := kKey hg hf he.le
    have h2 := kKey hf hg he.ge
    have hfg : f = g := Subtype.ext (le_antisymm (h1.2 (le_antisymm h1.1 h2.1))
      (h2.2 (le_antisymm h2.1 h1.1)))
    subst f; rfl

theorem gapQ_det {D : ℕ} (hd : R^2-1 ≤ D) (h : reflectedGaps (R^2) ⊆ L)
    (hl : interiorLevels R ⊆ L) : (gapRows K R L * gapP K D h).det = 1 := by
  rw [(gapQ_triangular (K := K) hd h hl).det]
  apply prod_eq_one
  intro x hx
  obtain ⟨⟨g,i⟩,_,rfl⟩ := mem_image.mp hx
  change ((gapRows K R L * gapP K D h).toSquareBlock (gapOrder (R^2)) (gapKey (R^2) g.val)).det = 1
  refine (det_submatrix_equiv_self (kBlock g) _).symm.trans ?_
  rw [det_fin_two]
  have he (u v : Fin 2) : ((gapRows K R L * gapP K D h).toSquareBlock (gapOrder (R^2))
      (gapKey (R^2) g.val)).submatrix (kBlock g) (kBlock g) u v =
      if v = 0 then (gapStep g.val u : K) else -1 := by
    exact (gapRows_mul_gapP hd h hl g g u v le_rfl).trans (if_pos rfl)
  simp only [he]
  simp [gapStep]

def gapLeftInverse (K : Type*) [CommRing K] (R D : ℕ) (h : reflectedGaps (R^2) ⊆ L) :=
  (gapRows K R L * gapP K D h)⁻¹ * gapRows K R L

theorem gapLeftInverse_mul {D : ℕ} (hd : R^2-1 ≤ D) (h : reflectedGaps (R^2) ⊆ L)
    (hl : interiorLevels R ⊆ L) : gapLeftInverse K R D h * gapP K D h = 1 := by
  rw [gapLeftInverse,Matrix.mul_assoc,nonsing_inv_mul _ (by rw [gapQ_det hd h hl]; exact isUnit_one)]

theorem gapP_rank (F : Type*) [Field F] {D : ℕ} (hd : R^2-1 ≤ D) (h : reflectedGaps (R^2) ⊆ L)
    (hl : interiorLevels R ⊆ L) : (gapP F D h).rank = 2 * gapCount (R^2) := by
  have hu := (gapP F D h).rank_le_card_width
  have hlow := rank_mul_le_right (gapLeftInverse F R D h) (gapP F D h)
  rw [gapLeftInverse_mul hd h hl,rank_one] at hlow
  simpa [gapCount,mul_comm] using le_antisymm hu hlow

/-- The paper's original column layout, with the entire `C` block before `-B`. -/
def gapPBlocks (K : Type*) [CommRing K] (D : ℕ) (h : reflectedGaps N ⊆ L) :=
  (gapP K D h).submatrix id (Prod.swap : Fin 2 × gapSet N → gapSet N × Fin 2)

/-- Interleave the two column blocks. The target has block order `gapOrder`. -/
def gapPermutation (K : Type*) [CommRing K] (N : ℕ) :
    Matrix (Fin 2 × gapSet N) (gapSet N × Fin 2) K :=
  .of fun i j => if i = j.swap then 1 else 0

theorem gapPBlocks_mul_permutation (D : ℕ) (h : reflectedGaps N ⊆ L) :
    gapPBlocks K D h * gapPermutation K N = gapP K D h := by
  ext l j; simp [gapPBlocks,gapPermutation,mul_apply]

theorem gapPBlocks_leftInverse {D : ℕ} (hd : R^2-1 ≤ D) (h : reflectedGaps (R^2) ⊆ L)
    (hl : interiorLevels R ⊆ L) :
    (gapPermutation K (R^2) * gapLeftInverse K R D h) * gapPBlocks K D h = 1 := by
  rw [Matrix.mul_assoc]
  have he : gapLeftInverse K R D h * gapPBlocks K D h =
      (1 : Matrix (gapSet (R^2) × Fin 2) _ K).submatrix id Prod.swap := by
    rw [← gapLeftInverse_mul hd h hl]; rfl
  rw [he]
  ext i j
  simp [mul_apply,gapPermutation,one_apply]

end GapRows

section Seven
variable {R N D : ℕ} {L : Finset ℕ} {F : Type*} [Field F]

def koszulSlices (F : Type*) [Field F] (N D : ℕ) (L : Finset ℕ) :=
  threeSlices (levelSlice F N L 0 - levelSlice F N L 1)
    (powerSlice N D L (fun _ => (1 : F))) (powerSlice N D L Nat.cast)

def d7SliceTensor (F : Type*) [Field F] (R : ℕ) := koszulSlices F (R^2) (R^2) (levelSet 3 R)

def d7InteriorSlices (F : Type*) [Field F] (R : ℕ) :=
  koszulSlices F (R^2) (R^2-1) (interiorLevels R)

private lemma kSym (w : ℕ → F) (i j : L) :
    powerSlice N D L w i j = powerSlice N D L w j i := by
  simp [powerSlice,Matrix.sum_apply,levelSlice,add_comm i.val j.val]

private lemma kReflect {x : ℕ} (hx : x ∈ levelSet 3 R) (hn : x ∉ reflectedGaps (R^2)) :
    R^2-x ∈ levelSet 3 R ∧ R^2-x ∉ reflectedGaps (R^2) := by
  rw [mem_levelSet,mem_sumSqSet_three_iff] at hx ⊢
  refine ⟨⟨Nat.sub_le _ _,fun h => hn (mem_image.mpr
    ⟨_,mem_gapSet.mpr ⟨Nat.sub_le _ _,h⟩,by omega⟩)⟩,?_⟩
  intro h
  obtain ⟨g,hg,he⟩ := mem_image.mp h
  obtain ⟨hg,hgap⟩ := mem_gapSet.mp hg
  exact hx.2 (by rwa [show x = g by omega])

theorem koszulSlices_block_elim (F : Type*) [Field F] (D : ℕ)
    (h : reflectedGaps (R^2) ⊆ L) (hl : L ⊆ levelSet 3 R)
    (hm : ∀ x ∈ L \ reflectedGaps (R^2), R^2-x ∈ L \ reflectedGaps (R^2)) :
    2 * (L.card-gapCount (R^2)) + 2 * (gapP F D h).rank ≤
      (koszulPhi (koszulSlices F (R^2) D L)).rank := by
  rw [← card_reflectedGaps,← card_sdiff_of_subset h]
  refine koszul_block_elim h (fun l h' => ?_) hm _ _ _ ?_ (kSym _) (kSym _)
  · simpa [mem_sumSqSet_three_iff] using hl h'
  · intro i j
    simp only [Matrix.sub_apply,levelSlice,of_apply,add_zero]
    split_ifs <;> simp <;> omega

def d7GapP (F : Type*) [Field F] (R : ℕ) := gapP F (R^2)
  ((reflectedGaps_subset_interior R).trans (interiorLevels_subset R))

def d7InteriorGapP (F : Type*) [Field F] (R : ℕ) :=
  gapP F (R^2-1) (reflectedGaps_subset_interior R)

theorem d7GapP_rank (F : Type*) [Field F] (R : ℕ) :
    (d7GapP F R).rank = 2*gapCount (R^2) :=
  gapP_rank F (Nat.sub_le _ _) _ (interiorLevels_subset R)

theorem d7InteriorGapP_rank (F : Type*) [Field F] (R : ℕ) :
    (d7InteriorGapP F R).rank = 2*gapCount (R^2) :=
  gapP_rank F le_rfl (reflectedGaps_subset_interior R) (Finset.Subset.refl _)

theorem d7_block_elim (F : Type*) [Field F] (R : ℕ) :
    2*(R^2+1-2*gapCount (R^2)) + 2*(d7GapP F R).rank ≤
      (koszulPhi (d7SliceTensor F R)).rank := by
  have h := (reflectedGaps_subset_interior R).trans (interiorLevels_subset R)
  have he := koszulSlices_block_elim F (R^2) h (Finset.Subset.refl _) (by
    intro x hx; exact mem_sdiff.mpr (kReflect (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2))
  rw [card_levelSet_three,Nat.sub_sub,← two_mul] at he
  exact he

theorem d7_interior_block_elim (F : Type*) [Field F] (R : ℕ) (hR : 1 ≤ R) :
    2*(R^2-1-2*gapCount (R^2)) + 2*(d7InteriorGapP F R).rank ≤
      (koszulPhi (d7InteriorSlices F R)).rank := by
  have h := reflectedGaps_subset_interior R
  have he := koszulSlices_block_elim F (R^2-1) h (interiorLevels_subset R) (by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hu,hv⟩ := kReflect hx hn
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu,by omega⟩,hv⟩)
  rw [card_interiorLevels R hR,Nat.sub_sub (R^2-1),← two_mul] at he
  exact he

theorem d7_koszul_rank_ge (F : Type*) [Field F] (R : ℕ) (_hR : 1 ≤ R) :
    2 * (R^2+1) ≤ (koszulPhi (d7SliceTensor F R)).rank := by
  have he := d7_block_elim F R
  rw [d7GapP_rank] at he
  exact le_trans (by omega) he

theorem d7_interior_koszul_rank_ge (F : Type*) [Field F] (R : ℕ) (hR : 1 ≤ R) :
    2 * (R^2-1) ≤ (koszulPhi (d7InteriorSlices F R)).rank := by
  have he := d7_interior_block_elim F R hR
  rw [d7InteriorGapP_rank] at he
  exact le_trans (by omega) he

private lemma kRepExists (i : levelSet 3 R) :
    ∃ x : Fin 3 → Fin (R+1), ∑ j, (x j).val^2 = i.val := by
  obtain ⟨hle,x,hx⟩ := mem_levelSet.mp i.property
  have h (j : Fin 3) : x j < R+1 := by
    have hb := single_le_sum (s := univ) (f := fun t => x t ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [hx] at hb
    nlinarith
  exact ⟨fun j => ⟨x j,h j⟩,hx⟩

private def kRep (i : levelSet 3 R) := (kRepExists i).choose

private def kPower (R k : ℕ) : Fin (R+1) := ⟨min (2^k) R,by omega⟩

private lemma kPowerEq {k : ℕ} (hk : k ∈ powerIndices (R^2)) : (kPower R k).val^2 = 4^k := by
  have he : (2^k)^2 = 4^k := by rw [← pow_mul,mul_comm,pow_mul]; rfl
  have h := mem_powerIndices.mp hk
  simp [kPower,min_eq_left (show 2^k ≤ R by nlinarith),he]

private def kProject (hR : 1 ≤ R) (u : Fin (R+1) → F) : Fin 3 → F :=
  ![u 0 - u ⟨1,by omega⟩,∑ k ∈ powerIndices (R^2), u (kPower R k),
    ∑ k ∈ powerIndices (R^2), (k : F) * u (kPower R k)]

private lemma kProject_sum (hR : 1 ≤ R) {r : ℕ} (v : Fin r → Fin (R+1) → F) (w : Fin r → F)
    (a : Fin 3) : kProject hR (fun t => ∑ s, v s t * w s) a =
    ∑ s, kProject hR (v s) a * w s := by
  fin_cases a <;> simp [kProject,sub_mul,sum_sub_distrib,mul_sum,sum_mul,mul_assoc]
  all_goals exact sum_comm

private def kPoint (t : Fin (R+1)) (i j : levelSet 3 R) :=
  combine3 (a := 1) (b := 3) (c := 3) (d := 7) rfl (fun _ => t) (kRep i) (kRep j)

private lemma kPoint_ball (F : Type*) [Field F] (t : Fin (R+1)) (i j : levelSet 3 R) :
    redBallTensor F 7 R (kPoint t i j) = levelSlice F (R^2) (levelSet 3 R) (t.val^2) i j := by
  have hi : ∑ a, (kRep i a).val^2 = i.val := (kRepExists i).choose_spec
  have hj : ∑ a, (kRep j a).val^2 = j.val := (kRepExists j).choose_spec
  have he : ∑ a, (kPoint t i j a).val^2 = i.val + j.val + t.val^2 := by
    rw [← hi,← hj]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change t.val^2 + ((kRep i 0).val^2 + ((kRep i 1).val^2 + ((kRep i 2).val^2 +
      ((kRep j 0).val^2 + ((kRep j 1).val^2 + (kRep j 2).val^2))))) = _
    rw [add_comm _ (t.val^2)]
    simp only [add_assoc]
    rfl
  simp [redBallTensor,levelSlice,he]

private def kSeven (hR : 1 ≤ R) (T : (Fin 7 → Fin (R+1)) → F) (a : Fin 3)
    (i j : levelSet 3 R) := kProject hR (fun t => T (kPoint t i j)) a

private lemma kSeven_ball (F : Type*) [Field F] (hR : 1 ≤ R) :
    kSeven hR (redBallTensor F 7 R) = d7SliceTensor F R := by
  funext a i j
  fin_cases a <;> simp [kSeven,kPoint_ball,kProject,d7SliceTensor,koszulSlices,threeSlices,
    powerSlice,Matrix.sum_apply]
  all_goals apply sum_congr rfl; intro k hk; rw [kPowerEq hk]

private lemma kSeven_cp (hR : 1 ≤ R) {T : (Fin 7 → Fin (R+1)) → F} {r : ℕ}
    (h : HasCPRankLe r T) : HasCPRankLe r (ofTri (kSeven hR T)) := by
  obtain ⟨v,hv⟩ := (hasCPRankLe_iff_unweighted (by decide : 0 < 7)).mp h
  let b := fun (s : Fin r) (i : levelSet 3 R) => v s 1 (kRep i 0) * (v s 2 (kRep i 1) * v s 3 (kRep i 2))
  let c := fun (s : Fin r) (j : levelSet 3 R) => v s 4 (kRep j 0) * (v s 5 (kRep j 1) * v s 6 (kRep j 2))
  let u (s : Fin r) : (a : Fin 3) → triAxis (Fin 3) (levelSet 3 R) (levelSet 3 R) a → F
    | 0 => kProject hR (v s 0)
    | 1 => b s
    | 2 => c s
  have he (i j : levelSet 3 R) : (fun t => T (kPoint t i j)) =
      fun t => ∑ s, v s 0 t * (b s i * c s j) := by
    funext t; rw [hv]; apply sum_congr rfl; intro s _
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,b,c,mul_assoc]
    rfl
  refine (hasCPRankLe_iff_unweighted (by decide : 0 < 3)).mpr ⟨u,fun x => ?_⟩
  simp only [ofTri,kSeven,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rw [he (x 1) (x 2)]
  exact kProject_sum hR (fun s => v s 0) (fun s => b s (x 1) * c s (x 2)) (x 0)

theorem d7_cpRank_ge (F : Type*) [Field F] (R : ℕ) (hR : 1 ≤ R) :
    (R^2+1 : ℕ∞) ≤ cpRank F (ballTensor F 7 R) := by
  rw [cpRank_ballTensor_eq_redBallTensor]
  refine le_iInf fun r => le_iInf fun hr => ?_
  have hb := kSeven_cp hR hr
  rw [kSeven_ball] at hb
  have hu : (koszulPhi (d7SliceTensor F R)).rank ≤ 2*r :=
    phiBound (T := ofTri (d7SliceTensor F R)) hb
  have hl := d7_koszul_rank_ge F R hR
  exact_mod_cast (show R^2+1 ≤ r by omega)

private lemma kSeven_continuous [TopologicalSpace F] [IsTopologicalRing F] (hR : 1 ≤ R) :
    Continuous (fun T : (Fin 7 → Fin (R+1)) → F => ofTri (kSeven hR T)) := by
  have hc (a : Fin 3) (i j : levelSet 3 R) :
      Continuous (fun T : (Fin 7 → Fin (R+1)) → F => kSeven hR T a i j) := by
    fin_cases a <;> simp [kSeven,kProject] <;> fun_prop
  exact continuous_pi fun x => hc (x 0) (x 1) (x 2)

theorem d7_borderRank_ge_field (F : Type*) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [T1Space F] (R : ℕ) (hR : 1 ≤ R) : (R^2+1 : ℕ∞) ≤ borderRank F (ballTensor F 7 R) := by
  rw [borderRank_ballTensor_eq_redBallTensor]
  refine le_iInf fun r => le_iInf fun hr => ?_
  have hb : HasBorderRankLe r (ofTri (kSeven hR (redBallTensor F 7 R))) := by
    refine closure_mono ?_ (image_closure_subset_closure_image (kSeven_continuous (F := F) hR)
      ⟨_,hr,rfl⟩)
    rintro _ ⟨T,hT,rfl⟩
    exact kSeven_cp hR hT
  rw [kSeven_ball] at hb
  have hu : (koszulPhi (d7SliceTensor F R)).rank ≤ 2*r :=
    borderPhi (S := ofTri (d7SliceTensor F R)) hb
  have hl := d7_koszul_rank_ge F R hR
  exact_mod_cast (show R^2+1 ≤ r by omega)

theorem d7_borderRank_ge (R : ℕ) (hR : 1 ≤ R) :
    (R^2+1 : ℕ∞) ≤ borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 7 R) := by
  have he : Complex.ofReal ∘ ballTensor ℝ 7 R = ballTensor ℂ 7 R := by
    funext x; simp [ballTensor,apply_ite Complex.ofReal]
  rw [he]; exact d7_borderRank_ge_field ℂ R hR
end Seven

section Barriers
private theorem kSqMod (x : ℕ) :
    (x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4) ∧ (4 ∣ x^2 → 2 ∣ x) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_mod, Nat.pow_mod x 2 4]
  have := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases hx : x % 8 <;> rw [show x % 4 = x % 8 % 4 by omega, hx] <;> norm_num <;> omega

private lemma kNotTwo (a q x y : ℕ) : x^2+y^2 ≠ 4^a*(8*q+3) := by
  induction a generalizing x y with
  | zero => simp only [pow_zero,one_mul]; have := kSqMod x; have := kSqMod y; omega
  | succ a ih =>
    rw [pow_succ' 4 a,mul_assoc]; intro h
    obtain ⟨hx,hx'⟩ := kSqMod x
    obtain ⟨hy,hy'⟩ := kSqMod y
    obtain ⟨u,rfl⟩ := hx' (by omega)
    obtain ⟨v,rfl⟩ := hy' (by omega)
    apply ih u v; linarith

private lemma kThreeUnique (a q b r : ℕ) (he : 4^a*(8*q+3) = 4^b*(8*r+3)) :
    a = b ∧ q = r := by
  induction a generalizing b with
  | zero => cases b <;> simp only [pow_zero,one_mul,pow_succ',mul_assoc] at he <;> omega
  | succ a ih =>
    cases b with
    | zero => rw [pow_zero,one_mul,pow_succ',mul_assoc] at he; omega
    | succ b =>
      rw [pow_succ',pow_succ' 4 b,mul_assoc,mul_assoc] at he
      have := ih b (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) he); omega

/-- The companion `4^a(8q+3)` of each gap belongs to the three-square levels
and misses the two-square levels. This removes the asymptotic threshold. -/
theorem card_levelSet_two_le_three_core (R : ℕ) :
    (levelSet 2 R).card ≤ R^2+1-2*gapCount (R^2) := by
  let S := (levelSet 3 R) \ levelSet 2 R
  have h : gapCount (R^2) ≤ S.card := by
    refine card_le_card_of_injOn (fun g => gapStart g 1) ?_ ?_
    · intro g hg
      refine mem_sdiff.mpr ⟨interiorLevels_subset R (kStart hg 1).1,?_⟩
      obtain ⟨a,q,rfl⟩ := (mem_gapSet.mp hg).2
      simp only [kStartEq,if_neg (by decide : (1 : Fin 2) ≠ 0)]
      intro h
      obtain ⟨x,hx⟩ := (mem_levelSet.mp h).2
      exact kNotTwo a q (x 0) (x 1) (by simpa [Fin.sum_univ_succ] using hx)
    · intro g hg f hf he
      obtain ⟨a,q,rfl⟩ := (mem_gapSet.mp hg).2
      obtain ⟨b,r,rfl⟩ := (mem_gapSet.mp hf).2
      simp [kStartEq] at he
      obtain ⟨rfl,rfl⟩ := kThreeUnique _ _ _ _ he; rfl
  have he : S.card + (levelSet 2 R).card = (levelSet 3 R).card :=
    card_sdiff_add_card_eq_card (levelSet_mono (by decide))
  rw [card_levelSet_three] at he; omega

private lemma kRowCore (R x : ℕ) (hx : x ∈ levelSet 3 R) :
    ∃ m ∈ levelSet 3 R \ reflectedGaps (R^2),
      ∀ y ∈ sumSqSet 3, x+y ≤ R^2 ↔ m+y ≤ R^2 := by
  by_cases hn : x ∈ reflectedGaps (R^2)
  · obtain ⟨g,hg,he⟩ := mem_image.mp hn
    have hr := kGapBounds hg
    have hg' := (mem_gapSet.mp hg).2
    have hx' : x+1 ∈ levelSet 3 R := by
      rw [mem_levelSet,mem_sumSqSet_three_iff]
      refine ⟨by omega,fun h => ?_⟩
      have := h.mod_cases; have := hg'.mod_cases; have := (kSqMod R).1; omega
    obtain ⟨m,hm,h⟩ := kRowCore R (x+1) hx'
    refine ⟨m,hm,fun y hy => ?_⟩
    rw [← h y hy]
    have : y ≠ g := by rintro rfl; exact (mem_sumSqSet_three_iff _).mp hy hg'
    omega
  · exact ⟨x,mem_sdiff.mpr ⟨hx,hn⟩,fun _ _ => Iff.rfl⟩
termination_by R^2-x
decreasing_by omega

variable {F : Type*} [Field F] {I J : Type} [Fintype I] [Fintype J] {R : ℕ}

omit [Fintype I] in
private lemma kThresholdRank (M : Matrix I J F) (x : I → ℕ) (y : J → ℕ)
    (hm : ∀ i j, M i j = if x i + y j ≤ R^2 then 1 else 0) (S : Finset ℕ)
    (hs : ∀ i, x i ≤ R^2 → ∃ m ∈ S, ∀ j, x i + y j ≤ R^2 ↔ m+y j ≤ R^2) :
    M.rank ≤ S.card := by
  classical
  choose! m hm' hprop using hs
  let U : Matrix I S F := .of fun i l => if x i ≤ R^2 ∧ m i = l.val then 1 else 0
  let V : Matrix S J F := .of fun l j => if l.val+y j ≤ R^2 then 1 else 0
  have eq : M = U * V := by
    ext i j; rw [hm,mul_apply]
    by_cases hi : x i ≤ R^2
    · let l : S := ⟨m i, hm' i hi⟩
      rw [Fintype.sum_eq_single l]
      · simp [l,U,V,hi,hprop i hi j]
      · intro z hz; simp [U,show m i ≠ z.val from fun he => hz (Subtype.ext he.symm)]
    · simp [U,hi,show ¬x i + y j ≤ R^2 by omega]
  rw [eq]; simpa using (rank_mul_le_left U V).trans U.rank_le_card_width

private def kCutBound (R b c : ℕ) := if b = 3 ∧ c = 3 then R^2+1-2*gapCount (R^2)
  else if b = 1 ∨ c = 1 then R+1 else (levelSet 2 R).card

private lemma kSplitRank {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : b+c ≤ 6)
    (M : Matrix I J F) (x : I → ℕ) (y : J → ℕ)
    (hx : ∀ i, x i ∈ sumSqSet b) (hy : ∀ j, y j ∈ sumSqSet c)
    (hm : ∀ i j, M i j = if x i + y j ≤ R^2 then 1 else 0) :
    M.rank ≤ kCutBound R b c := by
  have hu : M.rank ≤ (levelSet b R).card := kThresholdRank M x y hm _
    (fun i h => ⟨_,mem_levelSet.mpr ⟨h,hx i⟩,fun _ => Iff.rfl⟩)
  have hv : M.rank ≤ (levelSet c R).card := by
    rw [← rank_transpose]
    exact kThresholdRank Mᵀ y x (R := R) (fun j i => by simp [hm,add_comm]) _
      (fun j h => ⟨_,mem_levelSet.mpr ⟨h,hy j⟩,fun _ => Iff.rfl⟩)
  unfold kCutBound; split_ifs with h h'
  · obtain ⟨rfl,rfl⟩ := h
    have hr := kThresholdRank M x y hm (levelSet 3 R \ reflectedGaps (R^2)) (by
      intro i hi
      obtain ⟨m,h1,h2⟩ := kRowCore R _ (mem_levelSet.mpr ⟨hi,hx i⟩)
      exact ⟨m,h1,fun j => h2 _ (hy j)⟩)
    rw [card_sdiff_of_subset ((reflectedGaps_subset_interior R).trans (interiorLevels_subset R)),
      card_reflectedGaps,card_levelSet_three] at hr; omega
  · rcases h' with rfl|rfl
    · simpa [card_levelSet_one] using hu
    · simpa [card_levelSet_one] using hv
  · rcases (show b = 2 ∨ c = 2 by omega) with rfl|rfl <;> assumption

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {d a p : ℕ}

/-- A bijection assigns the three disjoint groups of axes to the original `d` axes. -/
def groupedBall (F : Type*) [Field F] (R : ℕ) (e : (A ⊕ B ⊕ C) ≃ Fin d)
    (x : A → Box R) (y : B → Box R) (z : C → Box R) : F :=
  ballTensor F d R (Sum.elim x (Sum.elim y z) ∘ e.symm)

private def kNorm (x : A → Box R) := ∑ i, (Box.absFin (x i)).val^2

omit [Fintype B] [Fintype C] in
private lemma kNorm_mem (x : A → Box R) : kNorm x ∈ sumSqSet (Fintype.card A) := by
  let e := (Fintype.equivFin A).symm
  exact ⟨fun i => (Box.absFin (x (e i))).val,e.sum_comp (fun i => (Box.absFin (x i)).val^2)⟩

omit [Fintype C] in
private lemma kNorm_add (x : A → Box R) (y : B → Box R) :
    kNorm x + kNorm y ∈ sumSqSet (Fintype.card A + Fintype.card B) := by
  simpa [kNorm,Fintype.card_sum,Fintype.sum_sum_type] using kNorm_mem (Sum.elim x y)

private lemma kGroupedBall (e : (A ⊕ B ⊕ C) ≃ Fin d) (x : A → Box R) (y : B → Box R) (z : C → Box R) :
    groupedBall F R e x y z = if kNorm x + kNorm y + kNorm z ≤ R^2 then 1 else 0 := by
  have he : ∑ i, ((Sum.elim x (Sum.elim y z) ∘ e.symm) i).val^2 =
      ((kNorm x + kNorm y + kNorm z : ℕ) : ℤ) := by
    rw [← e.sum_comp]
    simp [kNorm,Fintype.sum_sum_type,add_assoc]
  rw [groupedBall,ballTensor,he,← Nat.cast_pow]
  simp only [Nat.cast_le]

def koszulBarrier (d R : ℕ) := if d = 3 then 2*(R+1) else if d = 4 then
  (levelSet 2 R).card + R + 1 else if d = 5 then 2*(levelSet 2 R).card else
  (R^2+1-2*gapCount (R^2)) + (levelSet 2 R).card

private lemma kSumBound {u b c : ℕ} (hu : 1 ≤ u) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : u+(b+c) = d) (_hd : d ≤ 6) :
    kCutBound R b (u+c) + kCutBound R c (u+b) ≤ koszulBarrier d R := by
  have h1 := card_le_card (levelSet_mono (R := R) (by decide : 1 ≤ 2))
  rw [card_levelSet_one] at h1
  have h2 := card_levelSet_two_le_three_core R
  unfold kCutBound koszulBarrier; split_ifs <;> omega

theorem koszul_barriers [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty B] [Nonempty C]
    (e : (A ⊕ B ⊕ C) ≃ Fin d) (hd : d ≤ 6) (R : ℕ)
    (π : ((A → Box R) → F) →ₗ[F] (Fin a → F)) (ha : 2 ≤ a) (hp : p ≤ a-1) :
    ⌈((koszulMap (groupedBall F R e) π p).rank : ℚ) / (a-1).choose p⌉₊ ≤ koszulBarrier d R := by
  classical
  have he := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin] at he
  have hu : 1 ≤ Fintype.card A := Fintype.card_pos
  have hb : 1 ≤ Fintype.card B := Fintype.card_pos
  have hc : 1 ≤ Fintype.card C := Fintype.card_pos
  obtain ⟨h,k⟩ := koszul_ceiling (groupedBall F R e) π ha hp
  refine (h.trans k).trans (le_trans (Nat.add_le_add ?_ ?_) (kSumBound hu hb hc he hd))
  · refine kSplitRank hb (by omega) (by omega) _ kNorm (fun j => kNorm j.1 + kNorm j.2)
      kNorm_mem (fun j => kNorm_add _ _) ?_
    intro i j; simp [conciseB,kGroupedBall,add_assoc,add_left_comm]
  · refine kSplitRank hc (by omega) (by omega) _ kNorm (fun j => kNorm j.1 + kNorm j.2)
      kNorm_mem (fun j => kNorm_add _ _) ?_
    intro i j; simp [conciseC,kGroupedBall,add_comm]
end Barriers
end LatticeBall
