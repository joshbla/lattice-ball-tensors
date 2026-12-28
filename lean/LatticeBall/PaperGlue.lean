import LatticeBall.LowDimBorder
import LatticeBall.JointScaling
import LatticeBall.FiniteCerts

/-! # Border-rank tables and strict separations in `paper/tensor.tex` -/

namespace LatticeBall

variable {d R n m : ℕ}

/-- Exact rows give both ordinary and symmetric border ranks over both fields. -/
abbrev BallBorderEq (d R n : ℕ) : Prop :=
  borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ d R) = (n : ℕ∞) ∧
  borderRank ℝ (ballTensor ℝ d R) = (n : ℕ∞) ∧
  symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ d R) = (n : ℕ∞) ∧
  symBorderRank ℝ (ballTensor ℝ d R) = (n : ℕ∞)

/-- The two extremes of `border_chain` bound all four ranks. -/
abbrev BallBorderBounds (d R n m : ℕ) : Prop :=
  (n : ℕ∞) ≤ borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ d R) ∧
  symBorderRank ℝ (ballTensor ℝ d R) ≤ (m : ℕ∞)

private lemma endpoints (h : borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ d R) = (n : ℕ∞) ∧
    symBorderRank ℝ (ballTensor ℝ d R) = (n : ℕ∞)) : BallBorderEq d R n :=
  border_chain_eq h.1.ge h.2.le

private lemma radiusOne (hd : 3 ≤ d) : BallBorderEq d 1 2 := by
  unfold BallBorderEq
  rw [ofReal_comp_ballTensor]
  exact r1_border hd

private lemma bracket (lo : (n : ℕ∞) ≤ borderRank ℂ (ballTensor ℂ d R))
    (hi : symBorderRank ℝ (ballTensor ℝ d R) ≤ (m : ℕ∞)) : BallBorderBounds d R n m :=
  ⟨by rw [ofReal_comp_ballTensor]; exact lo, hi⟩

private lemma sharp (lo : (n : ℕ∞) ≤ borderRank ℂ (ballTensor ℂ d R))
    (hi : symBorderRank ℝ (ballTensor ℝ d R) ≤ (n : ℕ∞)) : BallBorderEq d R n :=
  border_chain_eq (bracket lo hi).1 hi

theorem tab_d6_border_complete :
    BallBorderEq 6 1 2 ∧ BallBorderEq 6 2 5 ∧ BallBorderEq 6 3 8 ∧
    BallBorderEq 6 4 13 ∧ BallBorderEq 6 5 20 ∧ BallBorderEq 6 6 27 ∧
    BallBorderBounds 6 7 36 38 ∧ BallBorderEq 6 8 45 ∧ BallBorderBounds 6 9 58 62 ∧
    BallBorderEq 6 10 71 ∧ BallBorderEq 6 16 173 := by
  obtain ⟨a,b,c,e,f,g,h,i,j⟩ := d6_small_exact
  exact ⟨endpoints a, endpoints b, endpoints c, endpoints e, endpoints f, endpoints g,
    d6_seven_bounds, endpoints h, d6_nine_bounds, endpoints i, endpoints j⟩

theorem tab_d5_border_complete :
    BallBorderEq 5 1 2 ∧ BallBorderEq 5 2 4 ∧ BallBorderEq 5 3 8 ∧ BallBorderEq 5 4 8 ∧
    BallBorderBounds 5 5 17 20 ∧ BallBorderEq 5 6 20 ∧ BallBorderBounds 5 7 30 38 ∧
    BallBorderEq 5 8 24 ∧ BallBorderBounds 5 9 49 62 ∧ BallBorderBounds 5 10 49 52 := by
  obtain ⟨_,a,b,c,e,f,g,h,i⟩ := d5_koszul3_table
  obtain ⟨_,_,ev,od,p⟩ := d5_borderRank_ub
  exact ⟨radiusOne (by decide), r2_borderRank_eq (by decide : 1 ≤ 5),
    sharp a.2 (od 3 (by decide) ⟨1,rfl⟩), sharp b.2 (p 2 (by decide)).2,
    bracket c.2 (od 5 (by decide) ⟨2,rfl⟩), sharp e.2 (ev 6 (by decide) rfl),
    bracket f.2 (od 7 (by decide) ⟨3,rfl⟩), sharp g.2 (p 3 (by decide)).2,
    bracket h.2 (od 9 (by decide) ⟨4,rfl⟩), bracket i.2 (ev 10 (by decide) rfl)⟩

private lemma flatFour (h : cutFlatteningRank ℂ (by decide : 2 ≤ 4) (ballTensor ℂ 4 R) = n) :
    (n : ℕ∞) ≤ borderRank ℂ (ballTensor ℂ 4 R) := by
  rw [← h]
  exact cutFlatteningRank_le_borderRank ℂ _ _

theorem tab_d4_border_complete :
    BallBorderEq 4 1 2 ∧ BallBorderEq 4 2 3 ∧ BallBorderBounds 4 3 6 8 ∧ BallBorderEq 4 4 7 ∧
    BallBorderBounds 4 5 10 20 ∧ BallBorderBounds 4 6 13 15 ∧ BallBorderBounds 4 7 16 38 ∧
    BallBorderEq 4 8 19 ∧ BallBorderBounds 4 9 28 62 ∧ BallBorderBounds 4 10 27 39 := by
  have t := d345_flattening_table ℂ
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at t
  obtain ⟨_,_,a,b,c,e,f,g,h,i⟩ := t
  obtain ⟨_,ev,od,p⟩ := d4_borderRank_ub
  exact ⟨radiusOne (by decide), r2_borderRank_eq (by decide : 1 ≤ 4),
    bracket (flatFour a.2.1) (od 3 (by decide) ⟨1,rfl⟩), sharp (flatFour b.2.1) (p 2 (by decide)),
    bracket (flatFour c.2.1) (od 5 (by decide) ⟨2,rfl⟩), bracket (flatFour e.2.1) (ev 6 (by decide) rfl),
    bracket (flatFour f.2.1) (od 7 (by decide) ⟨3,rfl⟩), sharp (flatFour g.2.1) (p 3 (by decide)),
    bracket (flatFour h.2.1) (od 9 (by decide) ⟨4,rfl⟩), bracket (flatFour i.2.1) (ev 10 (by decide) rfl)⟩

theorem tab_d3_border_complete :
    BallBorderEq 3 1 2 ∧ BallBorderEq 3 2 3 ∧ BallBorderEq 3 3 4 ∧ BallBorderEq 3 4 6 ∧
    BallBorderBounds 3 5 6 20 ∧ BallBorderBounds 3 6 9 15 ∧ BallBorderBounds 3 7 9 38 ∧
    BallBorderBounds 3 8 12 18 ∧ BallBorderBounds 3 9 15 62 ∧ BallBorderBounds 3 10 16 39 := by
  obtain ⟨a,b,c,e,f,g,h⟩ := d3_koszul5_table
  obtain ⟨p,ev⟩ := d3_mod4_ub
  have od (r : ℕ) (hr : 3 ≤ r) := (sharpness_d7 (le_refl 3) (by decide) hr).2.2
  exact ⟨radiusOne (by decide), r2_borderRank_eq (by decide : 1 ≤ 3), d3_r3_borderRank_eq,
    sharp a.2 (p 2 (by decide)), bracket b.2 (od 5 (by decide) ⟨2,rfl⟩),
    bracket c.2 (ev 6 (by decide) rfl), bracket e.2 (od 7 (by decide) ⟨3,rfl⟩),
    bracket f.2 (p 3 (by decide)), bracket g.2 (od 9 (by decide) ⟨4,rfl⟩),
    bracket h.2 (ev 10 (by decide) rfl)⟩

private lemma r3_disk_lower : (3 : ℕ) ≤ cutFlatteningRank ℂ (by decide : 1 ≤ 2)
    (ballTensor ℂ 2 3) := by
  rw [nested_flatteningRank]
  have h9 : 9 ∈ levelSet 1 3 := sq_mem_levelSet_of_pos (by decide) 3
  have h4 : 4 ∈ levelSet 1 3 := mem_levelSet.mpr
    ⟨by decide, (mem_levelSet.mp (sq_mem_levelSet_of_pos (by decide : 1 ≤ 1) 2)).2⟩
  let t := nestedThreshold 1 3
  have a : 9 ≤ t 0 := le_nestedThreshold h9 (by decide)
  have b : 4 ≤ t 4 := le_nestedThreshold h4 (by decide)
  have c : t 4 ≤ 5 := nestedThreshold_le 1 3 4
  have e : t 9 ≤ 0 := nestedThreshold_le 1 3 9
  refine le_trans ?_ (Finset.card_le_card (s := {t 0,t 4,t 9}) ?_)
  · simp [show t 0 ≠ t 4 by omega, show t 0 ≠ t 9 by omega, show t 4 ≠ t 9 by omega]
  · exact Finset.insert_subset (Finset.mem_image_of_mem _ (zero_mem_levelSet 1 3))
      (Finset.insert_subset (Finset.mem_image_of_mem _ h4)
        (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ h9)))

theorem tab_r3_border_ranks :
    BallBorderEq 1 3 1 ∧ BallBorderEq 2 3 3 ∧ BallBorderEq 3 3 4 ∧ BallBorderBounds 4 3 6 8 ∧
    BallBorderEq 5 3 8 ∧ BallBorderEq 6 3 8 ∧ ∀ d : ℕ, 7 ≤ d → BallBorderEq d 3 10 := by
  refine ⟨sharp ?_ ((symBorderRank_le_waringRank ℝ _).trans (r3_exact_one ℝ).2.le),
    sharp ?_ ((symBorderRank_le_waringRank ℝ _).trans (r3_exact_two ℝ).2.le),
    d3_r3_borderRank_eq, tab_d4_border_complete.2.2.1, tab_d5_border_complete.2.2.1,
    tab_d6_border_complete.2.2.1, ?_⟩
  · refine le_trans ?_ (cutFlatteningRank_le_borderRank ℂ (le_refl 1) _)
    rw [nested_flatteningRank, Nat.cast_le]
    exact Finset.card_pos.mpr ((levelSet_nonempty 1 3).image _)
  · exact le_trans (Nat.cast_le.mpr r3_disk_lower) (cutFlatteningRank_le_borderRank ℂ _ _)
  · intro d hd
    rcases hd.eq_or_lt with rfl | h
    · exact d7_borderRank_eq 3 (by decide)
    · exact d8_borderRank_eq h 3

theorem r3_exact_d3_with_border (F : Type*) [Field F] [CharZero F] :
    cpRank F (ballTensor F 3 3) = 5 ∧ waringRank F (ballTensor F 3 3) = 5 ∧
    BallBorderEq 3 3 4 ∧ symBorderRank ℝ (ballTensor ℝ 3 3) < 5 := by
  exact ⟨(r3_exact_three F).1, (r3_exact_three F).2, d3_r3_borderRank_eq,
    by rw [d3_r3_borderRank_eq.2.2.2]; norm_num⟩

theorem r3_exact_d6_factor_two :
    cpRank ℂ (ballTensor ℂ 6 3) = 16 ∧ waringRank ℂ (ballTensor ℂ 6 3) = 16 ∧
    BallBorderEq 6 3 8 ∧ 16 = 2 * borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 3) ∧
    16 = 2 * symBorderRank ℝ (ballTensor ℝ 6 3) := by
  have h := tab_d6_border_complete.2.2.1
  exact ⟨r3_exact_six.1, r3_exact_six.2, h, by rw [h.1]; norm_num, by rw [h.2.2.2]; norm_num⟩

/-- Part (b) of `thm:lowdim-gaps`, including arbitrary-field fillings. -/
theorem r2_strict_gaps (hd : 3 ≤ d) :
    symBorderRank ℝ (ballTensor ℝ d 2) < (r2Rank d : ℕ∞) ∧
    (∀ (F : Type*) [Field F] [CharZero F],
      symBorderRank ℝ (ballTensor ℝ d 2) < cpRank F (ballTensor F d 2) ∧
      symBorderRank ℝ (ballTensor ℝ d 2) < waringRank F (ballTensor F d 2)) ∧
    (∀ (F : Type*) [Field F] (A : (Fin d → Box 2) → F),
      (if d = 3 then IsFullSupport A else IsBoundaryNonzero A) →
      (r2Rank d : ℕ∞) ≤ cpRank F A) := by
  have h : symBorderRank ℝ (ballTensor ℝ d 2) < (r2Rank d : ℕ∞) := by
    rw [(r2_borderRank_eq (by omega : 1 ≤ d)).2.2.2, Nat.cast_lt]
    unfold r2BorderRankValue r2Rank
    split_ifs <;> omega
  refine ⟨h, ?_, ?_⟩
  · intro F _ _
    obtain ⟨a,b⟩ := r2_exact_cp_waring F (by omega : 1 ≤ d)
    rw [a,b]
    exact ⟨h,h⟩
  · intro F _ A hA
    split at hA
    · subst d
      exact r2_fullSupport_lb (Or.inr rfl) hA
    · simp only [r2Rank, if_neg (show d ≠ 1 by omega), if_neg (show d ≠ 2 by omega),
        if_neg (show d ≠ 3 by omega)]
      exact r2_boundaryNonzero_lb (by omega) hA

variable {F : Type*} [Field F]

/-- The exact separation in part (c) of `thm:lowdim-gaps` at powers of two. -/
theorem d6_strict_gaps_dyadic {k : ℕ} (hk : 1 ≤ k) {A : (Fin 6 → Box (2^k)) → F}
    (hA : IsBoundaryNonzero A) :
    symBorderRank ℝ (ballTensor ℝ 6 (2^k)) < (E6 (2^k) : ℕ∞) ∧
    (E6 (2^k) : ℕ∞) ≤ cpRank F A ∧
    (E6 (2^k) : ℕ∞) = symBorderRank ℝ (ballTensor ℝ 6 (2^k)) +
      ((4 + 2 * (2 * 2^k - 2 - u2 (2^k) - u3 (2^k)) : ℕ) : ℕ∞) := by
  have hr : 2 ≤ 2^k := Nat.le_self_pow (by omega) 2
  obtain ⟨_,hv,_,_,_,hs⟩ := d6_dyadic_borderRank_eq k hk
  obtain ⟨he,hg⟩ := E6_dyadic_difference k hk
  have hp : (2^k)^2 = (4:ℕ)^k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hp] at he hg
  rw [hs, Nat.cast_lt, ← Nat.cast_add, Nat.cast_inj]
  exact ⟨by omega, (post_six hr).apply hr hA, by omega⟩

private lemma tailGap (h : (R = 8 ∧ n = 45) ∨ (R = 9 ∧ n = 62) ∨ (R = 10 ∧ n = 71)) :
    n < E6 R := by
  have hd : deltaPow2 R ≤ 1 := by unfold deltaPow2; split <;> decide
  unfold E6
  rw [gapCount_sum_formula]
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
    apply lt_of_lt_of_le _ (Nat.add_le_add_left (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hd) _) _) <;>
    decide +kernel

theorem d6_strict_gaps_small (hR : R ∈ Finset.Icc 2 10) {A : (Fin 6 → Box R) → F}
    (hA : IsBoundaryNonzero A) :
    symBorderRank ℝ (ballTensor ℝ 6 R) < (E6 R : ℕ∞) ∧ (E6 R : ℕ∞) ≤ cpRank F A := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hR
  refine ⟨?_, (post_six lo).apply lo hA⟩
  by_cases h : R ≤ 6
  · exact lt_of_le_of_lt (symBorderRank_ballTensor_le 6 R).2.2 (Nat.cast_lt.mpr (E6_small_gt lo h))
  obtain ⟨_,_,_,_,_,_,a,b,c,e,_⟩ := tab_d6_border_complete
  interval_cases R
  · refine lt_of_le_of_lt a.2 (Nat.cast_lt.mpr ?_)
    rw [E6_seven]; decide
  · exact lt_of_le_of_lt b.2.2.2.le (Nat.cast_lt.mpr (tailGap (by simp)))
  · exact lt_of_le_of_lt c.2 (Nat.cast_lt.mpr (tailGap (by simp)))
  · exact lt_of_le_of_lt e.2.2.2.le (Nat.cast_lt.mpr (tailGap (by simp)))

theorem diskSliceSum_eq (R : ℕ) : diskSliceSum R =
    ∑ k : Fin (R + 1), diskRankOrigin (Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2)) := by
  rw [diskSliceSum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  have hk : k.val ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (Nat.lt_succ_iff.mp k.isLt) 2
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub hk, diskRankOrigin_sqrt]

theorem d3_slice_cpRank_le_diskSliceSum (R : ℕ) (_hR : 1 ≤ R) :
    cpRank ℝ (ballTensor ℝ 3 R) ≤ (diskSliceSum R : ℕ∞) := by
  rw [diskSliceSum_eq]
  exact (d3_slice_cpRank_ub R).2

private lemma table_row (f : ℕ → ℕ) (l : List ℕ)
    (h : [1,2,3,4,5,6,7,8,9,10].map f = l) (i : Fin 10) (hi : i.val < l.length) :
    f (i.val + 1) = l[i.val] := by
  have he := congrArg (fun t : List ℕ => t[i.val]?) h
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem hi,
    Option.map_some, Option.some.injEq] at he
  have e : [1,2,3,4,5,6,7,8,9,10][i.val] = i.val + 1 := by fin_cases i <;> rfl
  rwa [e] at he

theorem tab_d3_sliceCP_complete :
    (∀ i : Fin 10, cpRank ℝ (ballTensor ℝ 3 (i.val + 1)) ≤
      (([3,5,7,12,18,22,28,36,45,56][i.val] : ℕ) : ℕ∞)) ∧
    cpRank ℝ (ballTensor ℝ 3 100) ≤ 4688 := by
  constructor
  · intro i
    rw [← table_row _ _ diskSliceSum_table.1 i i.isLt]
    exact d3_slice_cpRank_le_diskSliceSum _ (by omega)
  · have h := d3_slice_cpRank_le_diskSliceSum 100 (by decide)
    rw [diskSliceSum_table.2] at h
    exact_mod_cast h

theorem cubicAH_eq_ceil (R : ℕ) (h4 : R ≠ 4) (_h5 : R ≠ 5) :
    cubicAH R = Nat.ceil (((R + 2) * (R + 3) : ℝ) / 6) := by
  rw [cubicAH, if_neg h4]
  apply eq_of_forall_ge_iff
  intro n
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
  norm_cast
  omega

theorem tab_d3_ah_conditional_complete :
    (∀ i : Fin 10, let r : ℕ := [2,4,5,8,10,12,15,19,22,26][i.val]
      CubicSecantFills (i.val + 1 + 1) r →
        borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 (i.val + 1)) ≤
          symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 (i.val + 1)) ∧
        symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 (i.val + 1)) ≤ (r : ℕ∞)) ∧
    (CubicSecantFills 5 8 →
      symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 4) ≤ 8 ∧
      symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 5) ≤ 8) := by
  refine ⟨?_, d3_ah_conditional_ub.2⟩
  intro i
  rw [← table_row _ _ cubicAH_table.1 i i.isLt]
  exact d3_ah_conditional_ub.1 _ _

end LatticeBall
