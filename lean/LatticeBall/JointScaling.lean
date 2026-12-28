import Mathlib.Tactic.NormNum.NatSqrt
import LatticeBall.Flattenings
import LatticeBall.BlockLB
import LatticeBall.Koszul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Finset Filter Topology
namespace LatticeBall
variable {F : Type*} [Field F] {R d r m : ℕ}

private lemma intRepExists (i : interiorLevels R) :
    ∃ x : Fin 3 → Fin (R-1+1), ∑ j, (x j).val^2 = i.val :=
  realizes_interior (mem_filter.mp i.property).2.2
    (mem_levelSet.mp (mem_filter.mp i.property).1).2

private def intRep (i : interiorLevels R) := (intRepExists i).choose

private def intPower (R k : ℕ) : Fin (R-1+1) := ⟨min (2^k) (R-1),by omega⟩

private lemma intPowerEq (hR : 2 ≤ R) {k : ℕ} (hk : k ∈ powerIndices (R^2-1)) : (intPower R k).val^2 = 4^k := by
  have he : (2^k)^2 = 4^k := by rw [← pow_mul,mul_comm,pow_mul]; rfl
  have h := mem_powerIndices.mp hk
  have : 4^k < R^2 := by
    have hpos : 0 < R^2 := by positivity
    omega
  simp [intPower,min_eq_left (show 2^k ≤ R-1 from Nat.le_sub_one_of_lt (by nlinarith)),he]

private def intProject (hR : 2 ≤ R) (u : Fin (R-1+1) → F) : Fin 3 → F :=
  ![u 0 - u ⟨1,by omega⟩,∑ k ∈ powerIndices (R^2-1), u (intPower R k),
    ∑ k ∈ powerIndices (R^2-1), (k : F) * u (intPower R k)]

private lemma intProject_sum (hR : 2 ≤ R) {r : ℕ} (v : Fin r → Fin (R-1+1) → F) (w : Fin r → F)
    (a : Fin 3) : intProject hR (fun t => ∑ s, v s t * w s) a =
    ∑ s, intProject hR (v s) a * w s := by
  fin_cases a <;> simp [intProject,sub_mul,sum_sub_distrib,mul_sum,sum_mul,mul_assoc]
  all_goals exact sum_comm

private def intPoint (t : Fin (R-1+1)) (i j : interiorLevels R) :=
  combine3 (a := 1) (b := 3) (c := 3) (d := 7) rfl (fun _ => t) (intRep i) (intRep j)

private def Untouched (R d : ℕ) (B : (Fin d → Fin (R-1+1)) → F) :=
  ∀ x, 2 ≤ (univ.filter fun j => (x j).val ≠ 0).card →
    B x = if ∑ j, (x j).val ^ 2 ≤ R^2 then 1 else 0

private lemma ball_after_tips (F : Type*) [Field F] (d : ℕ) (hR : 1 ≤ R) :
    ∃ B : (Fin d → Fin (R-1+1)) → F, Untouched R d B ∧
      (↑d : ℕ∞) + cpRank F B ≤ cpRank F (ballTensor F d R) := by
  obtain ⟨B,_,hc,he⟩ := eliminate_tips (ballTensor_isBoundaryNonzero F d R) hR
  refine ⟨B,fun x hx => ?_,hc⟩
  rw [he x hx,ballTensor]
  simp only [Box.ofFin]
  norm_cast

private lemma intPoint_ball {T : (Fin 7 → Fin (R-1+1)) → F} (ht : Untouched R 7 T) (t : Fin (R-1+1)) (i j : interiorLevels R) :
    T (intPoint t i j) = levelSlice F (R^2) (interiorLevels R) (t.val^2) i j := by
  have hi : ∑ a, (intRep i a).val^2 = i.val := (intRepExists i).choose_spec
  have hj : ∑ a, (intRep j a).val^2 = j.val := (intRepExists j).choose_spec
  have he : ∑ a, (intPoint t i j a).val^2 = i.val + j.val + t.val^2 := by
    rw [← hi,← hj]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change t.val^2 + ((intRep i 0).val^2 + ((intRep i 1).val^2 + ((intRep i 2).val^2 +
      ((intRep j 0).val^2 + ((intRep j 1).val^2 + (intRep j 2).val^2))))) = _
    rw [add_comm _ (t.val^2)]
    simp only [add_assoc]
    rfl
  rw [ht,he]; rfl
  have nz (l : interiorLevels R) : ∃ a, (intRep l a).val ≠ 0 := by
    by_contra! h
    have h' : ∑ a, (intRep l a).val^2 = l.val := (intRepExists l).choose_spec
    simp [h] at h'
    exact (mem_filter.mp l.property).2.1.ne h'
  obtain ⟨a,ha⟩ := nz i
  obtain ⟨b,hb⟩ := nz j
  refine one_lt_card.mpr ⟨⟨a.val+1,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,
    ⟨b.val+4,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp; omega⟩
  · fin_cases a <;> exact ha
  · fin_cases b <;> exact hb

private def intSeven (hR : 2 ≤ R) (T : (Fin 7 → Fin (R-1+1)) → F) (a : Fin 3)
    (i j : interiorLevels R) := intProject hR (fun t => T (intPoint t i j)) a

private lemma intSeven_ball (hR : 2 ≤ R) {T : (Fin 7 → Fin (R-1+1)) → F} (ht : Untouched R 7 T) :
    intSeven hR T = d7InteriorSlices F R := by
  funext a i j
  fin_cases a <;> simp [intSeven,intPoint_ball ht,intProject,d7InteriorSlices,koszulSlices,threeSlices,
    powerSlice,Matrix.sum_apply]
  all_goals apply sum_congr rfl; intro k hk; rw [intPowerEq hR hk]

private lemma intSeven_cp (hR : 2 ≤ R) {T : (Fin 7 → Fin (R-1+1)) → F} {r : ℕ}
    (h : HasCPRankLe r T) : HasCPRankLe r (ofTri (intSeven hR T)) := by
  obtain ⟨v,hv⟩ := (hasCPRankLe_iff_unweighted (by decide : 0 < 7)).mp h
  let b := fun (s : Fin r) (i : interiorLevels R) => v s 1 (intRep i 0) * (v s 2 (intRep i 1) * v s 3 (intRep i 2))
  let c := fun (s : Fin r) (j : interiorLevels R) => v s 4 (intRep j 0) * (v s 5 (intRep j 1) * v s 6 (intRep j 2))
  let u (s : Fin r) : (a : Fin 3) → triAxis (Fin 3) (interiorLevels R) (interiorLevels R) a → F
    | 0 => intProject hR (v s 0)
    | 1 => b s
    | 2 => c s
  have he (i j : interiorLevels R) : (fun t => T (intPoint t i j)) =
      fun t => ∑ s, v s 0 t * (b s i * c s j) := by
    funext t; rw [hv]; apply sum_congr rfl; intro s _
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,b,c,mul_assoc]
    rfl
  refine (hasCPRankLe_iff_unweighted (by decide : 0 < 3)).mpr ⟨u,fun x => ?_⟩
  simp only [ofTri,intSeven,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rw [he (x 1) (x 2)]
  exact intProject_sum hR (fun s => v s 0) (fun s => b s (x 1) * c s (x 2)) (x 0)

theorem d7_gap (F : Type*) [Field F] (hR : 2 ≤ R) :
    (R^2+6 : ℕ∞) ≤ cpRank F (ballTensor F 7 R) := by
  obtain ⟨B,he,hc⟩ := ball_after_tips F 7 (show 1 ≤ R by omega)
  have hl : (↑(R^2-1 : ℕ) : ℕ∞) ≤ cpRank F B := by
    refine le_iInf fun n => le_iInf fun hn => ?_
    have hu := intSeven_cp hR hn
    rw [intSeven_ball hR he] at hu
    have h := (koszulPhi_rank_le_two_mul_cpRank (d7InteriorSlices F R)).trans
      (mul_le_mul_right hu.cpRank_le 2)
    have hh : (koszulPhi (d7InteriorSlices F R)).rank ≤ 2*n := by exact_mod_cast h
    have := d7_interior_koszul_rank_ge F R (by omega)
    exact_mod_cast (show R^2-1 ≤ n by omega)
  refine le_trans ?_ ((add_le_add le_rfl hl).trans hc)
  exact_mod_cast (show R^2+6 ≤ 7+(R^2-1) by nlinarith [Nat.sub_add_cancel (show 1 ≤ R^2 by nlinarith)])

lemma supported_tipForm_general [CharZero F] (hd : 2 ≤ d) {T : (Fin d → Fin (R+1)) → F} (hs : IsSymmetric T)
    (hz : ∀ x, 2 ≤ (univ.filter fun j => x j ≠ 0).card → T x = 0) :
    ∃ l : Fin (R+1) → F, T = tipForm (R := R) d l := by
  let a : Fin d := ⟨0,by omega⟩
  let l (z : Fin (R+1)) := if z = 0 then T 0 else (d:F) * T (fun j => if j = a then z else 0)
  have dn : (d:F) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  refine ⟨l, ?_⟩; funext x
  by_cases h : x = 0
  · subst x; simp [tipForm,l,dn]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by by_contra! he; exact h (funext he)
  unfold tipForm
  rw [sum_eq_single i]
  · by_cases hall : ∀ j, j ≠ i → x j = 0
    · have he : x ∘ Equiv.swap a i = fun j => if j = a then x i else 0 := by
        ext j; by_cases hj : j = a
        · simp [hj]
        · have ne : Equiv.swap a i j ≠ i := by simpa using (Equiv.swap a i).injective.ne hj
          simp [hj, hall _ ne]
      have e := hs (Equiv.swap a i) x
      rw [he] at e
      have p : ∏ j ∈ univ.erase i, (if x j = 0 then (1:F) else 0) = 1 :=
        prod_eq_one fun j hj => if_pos (hall j (mem_erase.mp hj).1)
      rw [p,mul_one, show l (x i) = (d:F) * T x by simp [l,hi,e],inv_mul_cancel_left₀ dn]
    · push Not at hall; obtain ⟨j,hj,hx⟩ := hall
      have hh : ({i,j} : Finset (Fin d)) ⊆ univ.filter (fun k => x k ≠ 0) := by
        intro k hk; simp at hk; rcases hk with rfl|rfl <;> simp [*]
      rw [hz x (by simpa [hj.symm] using card_le_card hh), prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) (if_neg hx)]
      simp
  · intro j _ hj; rw [prod_eq_zero (mem_erase.mpr ⟨hj.symm, mem_univ i⟩) (if_neg hi),mul_zero]
  · simp


theorem d7_strict_gap (hR : 2 ≤ R) :
    (R^2+1 : ℕ∞)+5 ≤ cpRank ℝ (ballTensor ℝ 7 R) ∧
    (R^2+1 : ℕ∞)+5 ≤ cpRank ℂ (ballTensor ℂ 7 R) ∧
    symBorderRank ℝ (ballTensor ℝ 7 R) ≤ (R^2+1 : ℕ∞) := by
  rw [add_assoc,show (1:ℕ∞)+5 = 6 by norm_num]
  exact ⟨d7_gap ℝ hR,d7_gap ℂ hR,by exact_mod_cast (symBorderRank_ballTensor_le 7 R).2.2⟩

theorem d7_strict_gap_eq (hR : 2 ≤ R) :
    borderRank ℝ (ballTensor ℝ 7 R) = ((R ^ 2 + 1 : ℕ) : ℕ∞) ∧
    borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 7 R) = ((R ^ 2 + 1 : ℕ) : ℕ∞) ∧
    borderRank ℝ (ballTensor ℝ 7 R) + 5 ≤ cpRank ℝ (ballTensor ℝ 7 R) ∧
    borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 7 R) + 5 ≤ cpRank ℂ (ballTensor ℂ 7 R) := by
  obtain ⟨hr, hc, hu⟩ := d7_strict_gap hR
  obtain ⟨ec, er, _⟩ := border_chain_eq (d7_borderRank_ge R (by omega)) hu
  rw [ec, er]
  exact ⟨by simp, by simp, hr, hc⟩

private lemma gap_quarter (n : ℕ) : 4*gapCount n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n = 0
    · simp [h]
    rw [gapCount_rec]; have := ih (n/4) (by omega); omega

theorem joint_theta_lower (hd : 7 ≤ d) (hR : 3 ≤ R) {A : (Fin d → Box R) → F}
    (hA : IsBoundaryNonzero A) : (R^2*d : ℕ∞) ≤ 18 * cpRank F A := by
  have hk : R^2 ≤ 2*K3 R := by
    obtain ⟨_,h,h'⟩ := thresholds (show 2 ≤ R by omega)
    have := gap_quarter (R^2)
    unfold K3 deltaPow2; split <;> omega
  refine le_trans ?_ (mul_le_mul_right (block_lb (by omega) (by omega) hA) 18)
  have hh := Nat.mul_le_mul hk (show d ≤ 9*((d-4)/3) by omega)
  exact_mod_cast (show R^2*d ≤ 18*(((d-4)/3)*K3 R + endgame (d-3*((d-4)/3)) R) by nlinarith)

theorem E6_dyadic_difference (k : ℕ) (hk : 1 ≤ k) :
    let R := 2^k
    E6 R - (R^2+1-2*gapCount (R^2)) = 4+2*(2*R-2-u2 R-u3 R) ∧
    4 ≤ E6 R - (R^2+1-2*gapCount (R^2)) := by
  intro R
  have h : deltaPow2 R = 1 := if_pos ⟨k,rfl⟩
  have hR : 2 ≤ R := Nat.one_lt_two_pow (by omega)
  have := gap_quarter (R^2)
  have : 4 ≤ R^2 := by nlinarith
  unfold E6; rw [h]; omega


theorem E6_small_gt (h : 2 ≤ R) (h' : R ≤ 6) : R^2+1 < E6 R := by
  by_cases he : R = 6
  · subst R
    have hd : deltaPow2 6 = 0 := by
      apply if_neg
      rintro ⟨n,hn⟩
      by_cases h : n ≤ 2
      · have := Nat.pow_le_pow_right (n := 2) (by decide) h; omega
      · have := Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ n by omega); omega
    unfold E6 u2 u3; rw [hd]
    iterate 4 (rw [gapCount_rec]; norm_num -failIfUnchanged only [Nat.reduceDiv,Nat.reducePow,Nat.reduceAdd])
    norm_num
  have h' : R ≤ 5 := by omega
  have hd : deltaPow2 R ≤ 1 := by unfold deltaPow2; split <;> omega
  have hle : 6 + 2*(2*R-2-u2 R-u3 R) + (R^2+1-2*gapCount (R^2)-2) ≤ E6 R := by unfold E6; omega
  apply lt_of_lt_of_le _ hle
  clear hle hd
  unfold u2 u3
  interval_cases R <;> (iterate 4 (rw [gapCount_rec]; norm_num -failIfUnchanged only [Nat.reduceDiv,Nat.reducePow,Nat.reduceAdd])) <;> norm_num [gapCount_zero]

private theorem delta_nonpower {k : ℕ} (h : 2^k < R) (h' : R < 2^(k+1)) : deltaPow2 R = 0 := by
  apply if_neg
  rintro ⟨n,rfl⟩
  have : k < n := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h
  exact h'.not_ge (Nat.pow_le_pow_right (by decide) this)

theorem E6_seven : E6 7 = 7^2+1 := by
  unfold E6 u2 u3
  rw [delta_nonpower (k := 2) (by decide) (by decide)]
  (iterate 4 (rw [gapCount_rec]; norm_num -failIfUnchanged only [Nat.reduceDiv,Nat.reducePow,Nat.reduceAdd])); norm_num [gapCount_zero]

theorem E6_large_lt (hR : 8 ≤ R) : E6 R < R^2+1 := by
  have a : 2*R/3 ≤ u2 R := Nat.le_sqrt.mpr (by
    have := Nat.mul_self_le_mul_self (show 3*(2*R/3) ≤ 2*R by omega)
    nlinarith [Nat.div_add_mod (R^2) 2, Nat.mod_lt (R^2) (by decide : 0 < 2)])
  have b : R/2 ≤ u3 R := (thresholds (show 2 ≤ R by omega)).1
  have c := gapCount_rec (R^2)
  have f : 10*R + 36 < 12 * gapCount (R^2) := by
    by_cases h : R < 12
    · interval_cases R <;> (iterate 4 (rw [gapCount_rec]; norm_num -failIfUnchanged only [Nat.reduceDiv,Nat.reducePow,Nat.reduceAdd])) <;> norm_num [gapCount_zero]
    have : 20*R+90 < 3*R^2 := by nlinarith
    omega
  have : 8*R ≤ R^2 := by nlinarith
  have : 2*R-2-u2 R-u3 R ≤ 2*R-2-(2*R/3)-R/2 := by omega
  unfold E6; omega

theorem reciprocal_node_obstruction (hm : 2 ≤ m) (u : Fin m → ℝ) (hn : ∀ i, u i ≠ 0)
    (_h₁ : ∑ i, u i = 1) (h₂ : ∑ i, u i^2 = 1) (h₃ : ∑ i, u i^3 = 1) : False := by
  have hp (i : Fin m) (_ : i ∈ univ) : 0 ≤ u i^2 - u i^3 := by
    have h := single_le_sum (s := univ) (f := fun j => u j^2) (fun j _ => sq_nonneg _) (mem_univ i)
    rw [h₂] at h
    nlinarith [mul_nonneg (sq_nonneg (u i)) (show 0 ≤ 1-u i by nlinarith)]
  have he := (sum_eq_zero_iff_of_nonneg hp).mp (by rw [sum_sub_distrib,h₂,h₃,sub_self])
  have ho (i : Fin m) : u i = 1 := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show u i^2 * (u i-1) = 0 by linarith [he i (mem_univ _)])).resolve_left
      (pow_ne_zero _ (hn i))
  simp [ho] at h₂
  omega



private lemma node_newton (u : Fin m → ℝ) (s : Finset (Fin m)) :
    (∑ i ∈ s, u i ^ 2) = (∑ i ∈ s, u i) ^ 2 - 2 * (∑ i ∈ s, ∑ j ∈ s with i < j, u i * u j) ∧
    (∑ i ∈ s, u i ^ 3) = (∑ i ∈ s, u i) * (∑ i ∈ s, u i ^ 2) -
      (∑ i ∈ s, ∑ j ∈ s with i < j, u i * u j) * (∑ i ∈ s, u i) +
      3 * (∑ i ∈ s, ∑ j ∈ s with i < j, ∑ k ∈ s with j < k, u i * u j * u k) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl a (ha a h)
    have tail (i) (hi : i ∈ s) : (insert a s).filter (i < ·) = s.filter (i < ·) := by
      simp [filter_insert, not_lt.mpr (ha i hi).le]
    have first : (insert a s).filter (a < ·) = s := by
      simp [filter_insert, filter_true_of_mem ha]
    have pair : (∑ i ∈ insert a s, ∑ j ∈ insert a s with i < j, u i * u j) =
        u a * (∑ i ∈ s, u i) + (∑ i ∈ s, ∑ j ∈ s with i < j, u i * u j) := by
      rw [sum_insert hn, first, mul_sum]
      exact congrArg (_ + ·) (sum_congr rfl fun i hi => by rw [tail i hi])
    have triple : (∑ i ∈ insert a s, ∑ j ∈ insert a s with i < j,
        ∑ k ∈ insert a s with j < k, u i * u j * u k) =
        u a * (∑ i ∈ s, ∑ j ∈ s with i < j, u i * u j) +
        (∑ i ∈ s, ∑ j ∈ s with i < j, ∑ k ∈ s with j < k, u i * u j * u k) := by
      rw [sum_insert hn, first, mul_sum]
      congr 1
      · apply sum_congr rfl; intro j hj; rw [tail j hj, mul_sum]; simp only [mul_assoc]
      · apply sum_congr rfl; intro i hi; rw [tail i hi]
        apply sum_congr rfl; intro j hj; rw [tail j (mem_filter.mp hj).1]
    rw [pair, triple]
    simp only [sum_insert hn, ih.2, ih.1]
    constructor <;> ring

theorem reciprocal_node_obstruction_symm (hm : 2 ≤ m) (u : Fin m → ℝ)
    (_hinj : Function.Injective u) (hn : ∀ i, u i ≠ 0) (h₁ : ∑ i, u i = 1)
    (h₂ : ∑ i, ∑ j with i < j, u i * u j = 0)
    (h₃ : ∑ i, ∑ j with i < j, ∑ k with j < k, u i * u j * u k = 0) : False := by
  obtain ⟨p₂, p₃⟩ := node_newton u univ
  simp only [h₁, h₂, h₃, one_pow, mul_zero, sub_zero, zero_mul, one_mul, add_zero] at p₂ p₃
  exact reciprocal_node_obstruction hm u hn h₁ p₂ (p₃.trans p₂)

/- A Rolle step after dividing out the lowest power. -/
private lemma sparse_zero {n : ℕ} (t : Fin n → ℝ) (e : Fin n → ℕ)
    (ht : StrictMono t) (hp : ∀ i, 0 < t i) (he : StrictMono e)
    (c : Fin n → ℝ) (hc : ∀ i, ∑ j, t i ^ e j * c j = 0) : ∀ j, c j = 0 := by
  induction n with
  | zero => exact fun j => Fin.elim0 j
  | succ n ih =>
    let k (j : Fin n) := e j.succ - e 0
    have hk (j : Fin n) : 0 < k j := Nat.sub_pos_of_lt (he (Fin.succ_pos j))
    let f (x : ℝ) := c 0 + ∑ j : Fin n, x ^ k j * c j.succ
    have hz (i) : f (t i) = 0 := by
      apply (mul_eq_zero.mp (show t i ^ e 0 * f (t i) = 0 from ?_)).resolve_left (pow_ne_zero _ (hp i).ne')
      rw [← hc i,Fin.sum_univ_succ]
      simp only [f,mul_add,mul_sum]
      congr 1
      apply sum_congr rfl; intro j _
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (he (Fin.succ_pos j)).le]
    let g (x : ℝ) := ∑ j : Fin n, x ^ (k j - 1) * (k j * c j.succ)
    have hd (x : ℝ) : HasDerivAt f (g x) x := by
      have hh (j : Fin n) (_ : j ∈ univ) : HasDerivAt (fun y : ℝ => y ^ k j * c j.succ)
          (x ^ (k j - 1) * (k j * c j.succ)) x := by
        convert ((hasDerivAt_id' x).pow (k j)).mul_const (c j.succ) using 1 <;> first | rfl | ring
      exact (HasDerivAt.fun_sum hh).const_add _
    have hrolle (i : Fin n) := exists_hasDerivAt_eq_zero (f := f) (f' := g)
      (ht (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      ((hz _).trans (hz _).symm) (fun x _ => hd x)
    choose u hu hgu using hrolle
    have hmono : StrictMono u := by
      intro i j hij
      exact (hu i).2.trans_le ((ht.monotone (show i.succ ≤ j.castSucc from hij)).trans (hu j).1.le)
    have hm : StrictMono (fun j => k j - 1) := by
      intro i j hij
      have := he (Fin.succ_lt_succ_iff.mpr hij)
      have := hk i; dsimp; unfold k at *; omega
    have htail (j : Fin n) : c j.succ = 0 := by
      have := ih u _ hmono (fun i => (hp _).trans (hu i).1) hm (fun i => k i * c i.succ) hgu j
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast (hk j).ne')
    refine Fin.cases ?_ htail
    simpa [f,htail] using hz 0

theorem generalized_vandermonde_ne_zero (t : Fin m → ℚ) (e : Fin m → ℕ)
    (ht : StrictMono t) (hp : ∀ i, 0 < t i) (he : StrictMono e) :
    (Matrix.of fun i j => t i ^ e j).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro a b h
  have hh (i : Fin m) : ∑ j, (t i : ℝ) ^ e j * ((a j - b j : ℚ) : ℝ) = 0 := by
    have h' := congrFun h i
    simp only [Matrix.mulVec,dotProduct,Matrix.of_apply] at h'
    exact_mod_cast (show ∑ j, t i ^ e j * (a j - b j) = 0 by simp [mul_sub,sum_sub_distrib,h'])
  funext j
  have := sparse_zero (fun i => (t i : ℝ)) e (fun i j h => by dsimp; exact_mod_cast ht h)
    (fun i => by exact_mod_cast hp i) he _ hh j
  exact sub_eq_zero.mp (by exact_mod_cast this)

/- Attainable weights and the numerical semigroup of their complements. -/
def weightSet (d r : ℕ) := univ.image fun x : Fin d → Fin (r+1) => ∑ i, (x i).val^2

def compSemigroup (r : ℕ) : Set ℕ :=
  ↑(AddSubmonoid.closure {n | ∃ j : ℕ, j < r ∧ r^2-j^2 = n})

open scoped Classical in
def semigroupGapSet (r : ℕ) := (range (r^2*r^2)).filter fun n => n ∉ compSemigroup r

def semigroupGapCount (r : ℕ) := (semigroupGapSet r).card

def frobeniusNum (r : ℕ) := (semigroupGapSet r).sup id

private lemma consecutive (hr : 2 ≤ r) : r^2 ∈ compSemigroup r ∧ r^2-1 ∈ compSemigroup r :=
  ⟨AddSubmonoid.subset_closure ⟨0,by omega,by simp⟩, AddSubmonoid.subset_closure ⟨1,by omega,by simp⟩⟩

private lemma comp_add {a b : ℕ} (ha : a ∈ compSemigroup r) (hb : b ∈ compSemigroup r) :
    a+b ∈ compSemigroup r := AddSubmonoid.add_mem _ ha hb

private lemma comp_mul {a : ℕ} (ha : a ∈ compSemigroup r) (n : ℕ) :
    n*a ∈ compSemigroup r := by
  induction n with
  | zero => rw [zero_mul]; exact AddSubmonoid.zero_mem _
  | succ n ih => rw [Nat.succ_mul]; exact comp_add ih ha

theorem mem_semigroupGapSet (hr : 2 ≤ r) (n : ℕ) : n ∈ semigroupGapSet r ↔ n ∉ compSemigroup r := by
  classical
  rw [semigroupGapSet,mem_filter,mem_range,and_iff_right_of_imp]
  intro hn
  by_contra! h
  apply hn
  have hm : 0 < r^2-1 := by have : 4 ≤ r^2 := by nlinarith
                            omega
  let q := n / (r^2-1)
  let b := n % (r^2-1)
  have hb : b ≤ q := (Nat.le_div_iff_mul_le hm).mpr
    ((Nat.mul_le_mul ((Nat.mod_lt n hm).le.trans (Nat.sub_le _ _)) (Nat.sub_le _ _)).trans h)
  have he : (q-b)*(r^2-1) + b*r^2 = n := by
    rw [Nat.sub_mul]
    have := Nat.div_add_mod n (r^2-1)
    have h₁ : b*r^2 = b*(r^2-1)+b := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    have h₂ := Nat.mul_le_mul_right (r^2-1) hb
    rw [h₁]; unfold q b at *; rw [mul_comm (n / _)] at *; omega
  rw [← he]; exact comp_add (comp_mul (consecutive hr).2 _) (comp_mul (consecutive hr).1 _)

private lemma comp_large (hr : 2 ≤ r) {n : ℕ} (h : n ∈ compSemigroup r) : n = 0 ∨ 3 ≤ n := by
  unfold compSemigroup at h
  change n ∈ AddSubmonoid.closure _ at h
  induction h using AddSubmonoid.closure_induction with
  | mem x h =>
    obtain ⟨j,hj,rfl⟩ := h
    right; have : j^2+3 ≤ r^2 := by nlinarith
    omega
  | zero => simp
  | add => omega

theorem frobeniusNum_gap (hr : 2 ≤ r) : frobeniusNum r ∉ compSemigroup r := by
  have h : 1 ∈ semigroupGapSet r := (mem_semigroupGapSet hr _).mpr fun hn => by
    have := comp_large hr hn; omega
  obtain ⟨a,ha,e⟩ := exists_mem_eq_sup (s := semigroupGapSet r) ⟨1,h⟩ id
  unfold frobeniusNum; rw [e]; exact (mem_semigroupGapSet hr _).mp ha

theorem mem_compSemigroup_of_gt (hr : 2 ≤ r) {n : ℕ} (hn : frobeniusNum r < n) :
    n ∈ compSemigroup r := by
  by_contra h
  exact hn.not_ge (le_sup (f := id) ((mem_semigroupGapSet hr n).mpr h))

theorem semigroupGapSet_one : semigroupGapSet 1 = ∅ := by
  ext x; simp [semigroupGapSet]
  rintro rfl; exact AddSubmonoid.zero_mem _

theorem semigroupGapSet_two : semigroupGapSet 2 = {1,2,5} := by
  have h3 : 3 ∈ compSemigroup 2 := (consecutive (r := 2) (by decide)).2
  have h4 : 4 ∈ compSemigroup 2 := (consecutive (r := 2) (by decide)).1
  have large (n : ℕ) (hn : 6 ≤ n) : n ∈ compSemigroup 2 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h : n < 9
      · interval_cases n
        · exact comp_add h3 h3
        · exact comp_add h3 h4
        · exact comp_add h4 h4
      rw [show n = n-3+3 by omega]; exact comp_add (ih _ (by omega) (by omega)) h3
  have small (n : ℕ) (hn : n ∈ compSemigroup 2) : n=0 ∨ n=3 ∨ n=4 ∨ 6 ≤ n := by
    unfold compSemigroup at hn; change n ∈ AddSubmonoid.closure _ at hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x h => obtain ⟨j,hj,rfl⟩ := h; interval_cases j <;> decide
    | zero => simp
    | add => omega
  ext n; rw [mem_semigroupGapSet (by decide)]; simp only [mem_insert,mem_singleton]
  constructor
  · intro h; have : n < 6 := lt_of_not_ge fun hn => h (large _ hn)
    have h0 : 0 ∈ compSemigroup 2 := AddSubmonoid.zero_mem _
    interval_cases n <;> simp_all
  · intro h hn; have := small n hn; omega

theorem semigroupGapCount_two : semigroupGapCount 2 = 3 := by simp [semigroupGapCount,semigroupGapSet_two]
theorem frobeniusNum_two : frobeniusNum 2 = 5 := by simp [frobeniusNum,semigroupGapSet_two]

theorem weightSet_complement {w : ℕ} (hw : w ∈ weightSet d r) :
    w ≤ d*r^2 ∧ d*r^2-w ∈ compSemigroup r := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hw
  have hx (i : Fin d) (_ : i ∈ univ) : (x i).val^2 ≤ r^2 := Nat.pow_le_pow_left (Nat.le_of_lt_succ (x i).isLt) _
  constructor
  · simpa using sum_le_sum hx
  · have he : d*r^2 = ∑ _ : Fin d, r^2 := by simp
    rw [he,← sum_tsub_distrib _ hx]
    change _ ∈ AddSubmonoid.closure _
    apply AddSubmonoid.sum_mem
    intro i _
    by_cases h : (x i).val = r
    · rw [h,tsub_self]; exact AddSubmonoid.zero_mem _
    exact AddSubmonoid.subset_closure ⟨(x i).val,by omega,rfl⟩

theorem weightSet_card (d r : ℕ) : (weightSet d r).card ≤ d*r^2+1 := by
  rw [← card_range (d*r^2+1)]
  exact card_le_card fun _ hw => mem_range.mpr (Nat.lt_succ_of_le (weightSet_complement hw).1)

theorem weightSet_card_gap (hr : 2 ≤ r) (h : frobeniusNum r ≤ d*r^2) :
    (weightSet d r).card ≤ d*r^2+1-semigroupGapCount r := by
  let f (x : ℕ) := d*r^2-x
  have hb (x) (hx : x ∈ semigroupGapSet r) : x ≤ d*r^2 := (le_sup (f := id) hx).trans h
  have hi : Set.InjOn f (semigroupGapSet r) := by
    intro x hx y hy e; have := hb x hx; have := hb y hy; unfold f at e; omega
  have hd : Disjoint (weightSet d r) ((semigroupGapSet r).image f) := by
    rw [disjoint_left]
    rintro x hx hf
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    have := (weightSet_complement hx).2
    unfold f at this; rw [Nat.sub_sub_self (hb y hy)] at this
    exact (mem_semigroupGapSet hr _).mp hy this
  have sub : weightSet d r ∪ (semigroupGapSet r).image f ⊆ range (d*r^2+1) := by
    intro x hx; rw [mem_range]; rcases mem_union.mp hx with h|h
    · exact Nat.lt_succ_of_le (weightSet_complement h).1
    · obtain ⟨y,_,rfl⟩ := mem_image.mp h; unfold f; omega
  have hc := card_le_card sub
  rw [card_union_of_disjoint hd,card_image_of_injOn hi,card_range] at hc
  unfold semigroupGapCount; omega

private lemma absorb_waring [CharZero F] (hd : 2 ≤ d) {H : (Fin d → Fin (R+1)) → F}
    (hw : HasWaringRankLe m H) (he : ∀ x, 2 ≤ (univ.filter fun i => x i ≠ 0).card →
      redBallTensor F d R x = H x) : waringRank F (ballTensor F d R) ≤ ↑(d+m) := by
  obtain ⟨l,hl⟩ := supported_tipForm_general hd (T := redBallTensor F d R - H)
    (fun σ x => by simp only [Pi.sub_apply,redBallTensor_isSymmetric F d R σ x,hw.isSymmetric σ x])
    (fun x hx => sub_eq_zero.mpr (he x hx))
  rw [waringRank_ballTensor_eq_redBallTensor,sub_eq_iff_eq_add.mp hl]
  exact ((tipForm_waring hd l).add hw).waringRank_le

private lemma two_weight {x : Fin d → Fin (R+1)}
    (hx : 2 ≤ (univ.filter fun i => x i ≠ 0).card) : 2 ≤ ∑ i, (x i).val^2 := by
  calc
    _ ≤ _ := hx
    _ = ∑ i ∈ univ.filter (fun i => x i ≠ 0), 1 := by simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      |>.trans' (sum_le_sum (fun i hi => Nat.one_le_pow _ _ (Fin.pos_of_ne_zero (mem_filter.mp hi).2)))

private lemma tip_outside {x : Fin d → Fin (R+1)} (hx : 2 ≤ (univ.filter fun i => x i ≠ 0).card)
    (h : ¬ ∀ i, (x i).val < R) : redBallTensor F d R x = 0 := by
  push Not at h; obtain ⟨i,hi⟩ := h
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hx
  obtain ⟨j,hj,hji⟩ : ∃ j, x j ≠ 0 ∧ j ≠ i := by
    by_cases e : a = i
    · exact ⟨b,(mem_filter.mp hb).2,e ▸ hab.symm⟩
    exact ⟨a,(mem_filter.mp ha).2,e⟩
  unfold redBallTensor; apply if_neg
  have he := single_le_sum (s := univ.erase i) (f := fun j => (x j).val^2)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hji,mem_univ j⟩)
  rw [← add_sum_erase _ _ (mem_univ i)]
  have := Nat.pow_le_pow_left hi 2
  have : 0 < (x j).val := Fin.pos_of_ne_zero hj
  nlinarith

private lemma quadrature_waring [CharZero F] (hd : 2 ≤ d) (t c : Fin m → F)
    (h : ∀ w ∈ weightSet d (R-1), 2 ≤ w → ∑ i, c i * t i ^ w = if w ≤ R^2 then 1 else 0) :
    waringRank F (ballTensor F d R) ≤ ↑(d+m) := by
  let v (i : Fin m) (z : Fin (R+1)) := if z.val < R then t i ^ (z.val^2) else 0
  refine absorb_waring hd (H := fun x => ∑ i, c i * ∏ j, v i (x j)) ⟨c,v,fun _ => rfl⟩ ?_
  intro x hx
  by_cases hall : ∀ j, (x j).val < R
  · have hw : (∑ j, (x j).val^2) ∈ weightSet d (R-1) := mem_image.mpr
      ⟨fun j => ⟨(x j).val,by have := hall j; omega⟩,mem_univ _,rfl⟩
    simpa [v,hall,← prod_pow_eq_pow_sum,redBallTensor] using (h _ hw (two_weight hx)).symm
  rw [tip_outside hx hall]
  push Not at hall; obtain ⟨j,hj⟩ := hall
  symm; apply sum_eq_zero; intro i _
  rw [prod_eq_zero (mem_univ j) (show v i (x j) = 0 from if_neg hj.not_gt),mul_zero]

theorem curve_ub_rat (hd : 2 ≤ d) (hR : 2 ≤ R) : waringRank ℚ (ballTensor ℚ d R) ≤
    ↑(d+(weightSet d (R-1)).card-2 : ℕ) := by
  let W := weightSet d (R-1)
  let S := (W.erase 0).erase 1
  have h0 : 0 ∈ W := mem_image.mpr ⟨fun _ => 0,mem_univ _,by simp⟩
  let a : Fin d := ⟨0,by omega⟩
  have h1 : 1 ∈ W := mem_image.mpr ⟨fun j => if j = a then ⟨1,by omega⟩ else 0,mem_univ _,by
    rw [sum_eq_single a] <;> simp_all⟩
  have hS : S.card = W.card-2 := by
    unfold S; rw [card_erase_of_mem (mem_erase.mpr ⟨by decide,h1⟩),card_erase_of_mem h0]; omega
  have hc : 2 ≤ W.card := one_lt_card.mpr ⟨0,h0,1,h1,by decide⟩
  let e := S.orderEmbOfFin rfl
  let t (i : Fin S.card) := (i.val : ℚ)+1
  have ht : StrictMono t := by intro i j hij; unfold t; exact add_lt_add_left (by exact_mod_cast hij) _
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (generalized_vandermonde_ne_zero t e ht (fun i => by unfold t; positivity) e.strictMono))
  obtain ⟨c,he⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu (fun j => if e j ≤ R^2 then 1 else 0)
  rw [show d+(weightSet d (R-1)).card-2 = d+S.card by change d+W.card-2 = _; omega]
  apply quadrature_waring hd t c
  intro w hw hw'
  have hm : w ∈ Set.range e := by
    rw [show Set.range e = ↑S from S.range_orderEmbOfFin rfl]
    exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hw⟩⟩
  obtain ⟨j,rfl⟩ := hm
  exact congrFun he j

theorem curve_ub_charZero (F : Type*) [Field F] [CharZero F] (d R : ℕ) :
    waringRank F (ballTensor F d R) ≤ waringRank ℚ (ballTensor ℚ d R) := by
  have h := waringRank_map_le (algebraMap ℚ F) (ballTensor ℚ d R)
  rw [show (algebraMap ℚ F) ∘ ballTensor ℚ d R = ballTensor F d R by funext x; simp [ballTensor,apply_ite]] at h
  exact h

theorem curve_ub (hd : 2 ≤ d) (hR : 2 ≤ R) :
    waringRank ℂ (ballTensor ℂ d R) ≤ waringRank ℝ (ballTensor ℝ d R) ∧
    waringRank ℝ (ballTensor ℝ d R) ≤ waringRank ℚ (ballTensor ℚ d R) ∧
    waringRank ℚ (ballTensor ℚ d R) ≤ ↑(d+(weightSet d (R-1)).card-2 : ℕ) ∧
    (↑(d+(weightSet d (R-1)).card-2 : ℕ) : ℕ∞) ≤ ↑(((R-1)^2+1)*d-1 : ℕ) := by
  refine ⟨?_,curve_ub_charZero ℝ d R,curve_ub_rat hd hR,?_⟩
  · rw [← ofReal_comp_ballTensor]; exact waringRank_map_le Complex.ofRealHom (ballTensor ℝ d R)
  · rw [add_mul,one_mul,mul_comm _ d]
    exact_mod_cast (show d+(weightSet d (R-1)).card-2 ≤ d*(R-1)^2+d-1 by have := weightSet_card d (R-1); omega)

theorem joint_theta_upper (F : Type*) [Field F] [CharZero F] (hd : 2 ≤ d) (hR : 2 ≤ R) :
    cpRank F (ballTensor F d R) ≤ waringRank F (ballTensor F d R) ∧
    waringRank F (ballTensor F d R) ≤ ↑(((R-1)^2+1)*d-1 : ℕ) :=
  ⟨cpRank_le_waringRank _ _,(curve_ub_charZero F d R).trans
    ((curve_ub_rat hd hR).trans (curve_ub hd hR).2.2.2)⟩

theorem curve_ub_gap (hd : 2 ≤ d) (hR : 3 ≤ R) (h : frobeniusNum (R-1) ≤ d*(R-1)^2) :
    waringRank ℚ (ballTensor ℚ d R) ≤ ↑(((R-1)^2+1)*d-1-semigroupGapCount (R-1) : ℕ) := by
  refine (curve_ub_rat hd (by omega)).trans ?_
  rw [add_mul,one_mul,mul_comm _ d]
  have := weightSet_card_gap (by omega) h
  have h0 : 0 ∈ weightSet d (R-1) := mem_image.mpr ⟨fun _ => 0,mem_univ _,by simp⟩
  have := card_pos.mpr ⟨_,h0⟩
  exact_mod_cast (show d+(weightSet d (R-1)).card-2 ≤ d*(R-1)^2+d-1-semigroupGapCount (R-1) by omega)

open Polynomial in
theorem complex_curve_roots (hm : 2 ≤ m) :
    ∃ t : Fin m → ℂ, Function.Injective t ∧ (∀ i, t i ≠ 0) ∧ ∀ i, 1 - t i + t i ^ m = 0 := by
  classical
  let p := (1-X+X^m : ℂ[X])
  have hd : p.natDegree = m := by
    have h : (1-X : ℂ[X]).natDegree ≤ 1 := natDegree_sub_le _ _ |>.trans (by simp)
    rw [show p = 1-X+X^m from rfl,natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_X_pow]; omega),natDegree_X_pow]
  have hn : p ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; omega
  have hs : p.Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro a
    by_contra! h
    obtain ⟨h,h'⟩ := h
    simp [p,derivative_X_pow] at h h'
    have he : a * ((m:ℂ)-1) = m := by
      have e : a^(m-1)*a = a^m := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      linear_combination a*h' - (m:ℂ)*h - (m:ℂ)*e
    have e : (m:ℂ)*a^(m-1) = 1 := by linear_combination h'
    have ha : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    replace he := congrArg norm he
    replace e := congrArg norm e
    rw [norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ha),Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity)] at he
    rw [norm_mul,norm_pow,Complex.norm_natCast,norm_one] at e
    have : 1 ≤ ‖a‖ := by nlinarith
    nlinarith [one_le_pow₀ this (n := m-1)]
  have sp := IsAlgClosed.splits p
  have hc : p.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup ((nodup_roots_iff_of_splits hn sp).mpr hs),← sp.natDegree_eq_card_roots,hd]
  let t := (p.roots.toFinset.equivFinOfCardEq hc).symm
  have he (i) : 1 - (t i).val + (t i).val^m = 0 := by
    have h := (mem_roots hn).mp (Multiset.mem_toFinset.mp (t i).property)
    simpa [IsRoot,p] using h
  refine ⟨fun i => (t i).val,Subtype.val_injective.comp t.injective,fun i hi => ?_,he⟩
  have h := he i; simp [hi,zero_pow (show m ≠ 0 by omega)] at h

private lemma moment_rule {N q s : ℕ} (hm : 2 ≤ m) (hs : s ≤ N) (hn : N < m+s)
    (hq : q+2 ≤ m) : ∃ t c : Fin m → ℂ, ∀ w : ℕ, s ≤ w → w ≤ m+N+q → w ≠ m+N →
      ∑ i, c i * t i ^ w = if w ≤ N then 1 else 0 := by
  obtain ⟨t,ht,hne,ht'⟩ := complex_curve_roots hm
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr ht))
  obtain ⟨b,hb⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu (fun j => if s+j.val ≤ N then 1 else 0)
  let c (i) := b i / t i ^ s
  let μ (w : ℕ) := ∑ i, c i * t i^w
  have base (k : ℕ) (hl : s ≤ k) (hk : k < m+s) : μ k = if k ≤ N then 1 else 0 := by
    let j : Fin m := ⟨k-s,by omega⟩
    have e : k = s+j.val := by unfold j; simp; omega
    rw [e]; refine Eq.trans ?_ (congrFun hb j)
    apply sum_congr rfl; intro i _
    change (b i / t i^s) * _ = b i * Matrix.vandermonde t i j
    rw [Matrix.vandermonde_apply,pow_add,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (hne i))]
  have recu (j : ℕ) : μ (m+j) = μ (j+1) - μ j := by
    unfold μ; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [pow_add,pow_succ,show t i^m = t i-1 by linear_combination ht' i]; ring
  have first (k : ℕ) (hl : s ≤ k) (hk : k < m+N) : μ k = if k ≤ N then 1 else 0 := by
    by_cases h : k < m+s
    · exact base k hl h
    rw [show k = m+(k-m) by omega,recu,base _ (by omega) (by omega),base _ (by omega) (by omega),
      if_pos (by omega),if_pos (by omega),if_neg (by omega),sub_self]
  refine ⟨t,c,fun w hw hw' hw'' => ?_⟩
  change μ w = _
  by_cases h : w < m+N
  · exact first w hw h
  rw [show w = m+(w-m) by omega,recu,first _ (by omega) (by omega),first _ (by omega) (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),sub_self]

theorem curve_ub_complex (hR : 3 ≤ R)
    (hm : max (R^2+1) (frobeniusNum (R-1)+2) ≤ d*(R-1)^2-R^2-frobeniusNum (R-1)) :
    waringRank ℂ (ballTensor ℂ d R) ≤ ↑(((R-1)^2+1)*d-R^2-frobeniusNum (R-1) : ℕ) := by
  let M := d*(R-1)^2-R^2-frobeniusNum (R-1)
  have he : d*(R-1)^2 = M+R^2+frobeniusNum (R-1) := by unfold M; omega
  have hd : 2 ≤ d := by
    by_contra! h
    have := Nat.mul_le_mul (show d ≤ 1 by omega) (Nat.pow_le_pow_left (Nat.sub_le R 1) 2)
    omega
  obtain ⟨t,c,h⟩ := moment_rule (m := M) (N := R^2) (q := frobeniusNum (R-1)) (s := 0)
    (by unfold M; omega) (by omega) (by unfold M; omega) (by unfold M; omega)
  rw [add_mul,one_mul,mul_comm _ d,show d*(R-1)^2+d-R^2-frobeniusNum (R-1) = d+M by omega]
  apply quadrature_waring hd t c
  intro w hw _
  obtain ⟨hle,hg⟩ := weightSet_complement hw
  apply h _ (by omega) (by omega)
  intro e; rw [show d*(R-1)^2-w = frobeniusNum (R-1) by omega] at hg
  exact frobeniusNum_gap (by omega) hg

theorem r3_complex_five : waringRank ℂ (ballTensor ℂ 5 3) ≤ 14 := by
  obtain ⟨t,c,h⟩ := moment_rule (m := 9) (N := 9) (q := 2) (s := 2) (by decide) (by decide) (by decide) (by decide)
  refine (quadrature_waring (R := 3) (d := 5) (by decide) t c ?_).trans (by norm_num)
  intro w hw h2
  obtain ⟨hle,hg⟩ := weightSet_complement hw
  apply h _ h2 hle
  intro e; subst w; have := comp_large (by decide) hg; norm_num at this

theorem r3_complex_upper (hd : 6 ≤ d) : waringRank ℂ (ballTensor ℂ d 3) ≤ ↑(5*d-14 : ℕ) := by
  have h := curve_ub_complex (d := d) (R := 3) (by decide)
  norm_num [frobeniusNum_two] at h
  refine (h (by omega)).trans ?_
  norm_cast

theorem r3_rational_upper (hd : 3 ≤ d) : waringRank ℚ (ballTensor ℚ d 3) ≤ ↑(5*d-4 : ℕ) := by
  have h := curve_ub_gap (d := d) (R := 3) (by omega) (by decide)
  norm_num [frobeniusNum_two,semigroupGapCount_two] at h
  refine (h (by omega)).trans ?_
  norm_cast

private lemma positive_no_root (hm : 4 ≤ m) {x : ℝ} (hx : 0 ≤ x) : 0 < 1-x+x^m := by
  by_cases h : x < 1
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (pow_nonneg hx _)
  · have := pow_le_pow_right₀ (le_of_not_gt h) (show 1 ≤ m by omega)
    rw [pow_one] at this; linarith

theorem real_curve_even (hm : 4 ≤ m) (he : Even m) (x : ℝ) : 1-x+x^m ≠ 0 := by
  rcases le_total 0 x with h|h
  · exact (positive_no_root hm h).ne'
  linarith [he.pow_nonneg x]

theorem real_curve_odd (hm : 4 ≤ m) (ho : Odd m) :
    ∃ x : ℝ, x < 0 ∧ 1-x+x^m = 0 ∧ ∀ y : ℝ, 1-y+y^m = 0 → y = x := by
  have hi : (0:ℝ) ∈ Set.Icc (1-(-2)+(-2)^m) (1-(-1)+(-1)^m) := by
    rw [ho.neg_pow,ho.neg_pow,one_pow]; constructor
    · have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ m by omega); linarith
    · norm_num
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (f := fun y : ℝ => 1-y+y^m)
    (by norm_num : (-2:ℝ) ≤ -1) (by fun_prop) hi
  have hneg (y : ℝ) (hy : 1-y+y^m = 0) : 1 < -y := by
    have h : 0 < -y := neg_pos.mpr (lt_of_not_ge fun h => (positive_no_root hm h).ne' hy)
    by_contra! hh
    have := pow_le_one₀ h.le hh (n := m)
    rw [ho.neg_pow] at this; linarith
  have unique (a b : ℝ) (ha : 1-a+a^m = 0) (hb : 1-b+b^m = 0) : ¬ a < b := by
    intro hab
    have h := pow_le_pow_left₀ (show 0 ≤ -b by linarith [hneg b hb]) (neg_le_neg hab.le) (m-1)
    have h' := pow_lt_pow_right₀ (hneg b hb) (show 0 < m-1 by omega)
    rw [pow_zero] at h'
    have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ -a by linarith [hneg a ha])
    have h2 := mul_lt_mul_of_pos_left h' (show 0 < -a - -b by linarith)
    have e (z : ℝ) : -z * (-z)^(m-1) = -z^m := by rw [← pow_succ',Nat.sub_add_cancel (by omega),ho.neg_pow]
    linarith [e a,e b]
  exact ⟨x,by linarith [hx.2],he,fun y hy => le_antisymm (le_of_not_gt (unique x y he hy)) (le_of_not_gt (unique y x hy he))⟩

/- Normalize both slopes by the square of the radius. -/
theorem joint_slope_ratio : Tendsto (fun R : ℕ => (((R:ℝ)-1)^2+1) / ((K3 R : ℝ)/3))
    atTop (𝓝 (18/5 : ℝ)) := by
  have ht : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun R : ℕ => (R:ℝ)⁻¹) atTop (𝓝 0) := ht.inv_tendsto_atTop
  have he := (K3_slope_asymptotic.trans_isLittleO
    (Real.isLittleO_log_id_atTop.comp_tendsto ht)).tendsto_div_nhds_zero
  let a := (2-1/Real.sqrt 2-1/Real.sqrt 3)/3
  have hn : Tendsto (fun R : ℕ => (((R:ℝ)-1)^2+1)/(R:ℝ)^2) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hi).pow 2 |>.add (hi.pow 2)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    field_simp
  have hd : Tendsto (fun R : ℕ => ((K3 R:ℝ)/3)/(R:ℝ)^2) atTop (𝓝 (5/18)) := by
    have h := ((he.mul hi).add (tendsto_const_nhds (x := 5/18))).add
      (hi.const_mul a)
    simp only [zero_add,mul_zero,add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [Function.comp_apply,id_eq,a]; field_simp; ring
  have h := hn.div hd (by norm_num)
  rw [show (1:ℝ)/(5/18) = 18/5 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact div_div_div_cancel_right₀ (by positivity : (R:ℝ)^2 ≠ 0) _ _

theorem tip_lower (hR : 1 ≤ R) {A : (Fin d → Box R) → F} (hA : IsBoundaryNonzero A) :
    (↑d : ℕ∞) ≤ cpRank F A := by
  obtain ⟨_,_,hc,_⟩ := eliminate_tips hA hR
  exact le_trans le_self_add hc

theorem r1_waring (hd : 3 ≤ d) : waringRank ℚ (ballTensor ℚ d 1) = ↑d := by
  refine le_antisymm ?_ ((tip_lower (by decide) (ballTensor_isBoundaryNonzero ℚ d 1)).trans
    (cpRank_le_waringRank _ _))
  obtain ⟨l,hl⟩ := supported_tipForm_general (by omega : 2 ≤ d) (redBallTensor_isSymmetric ℚ d 1)
    (fun x hx => if_neg (by have := two_weight hx; norm_num; omega))
  rw [waringRank_ballTensor_eq_redBallTensor,hl]
  exact (tipForm_waring (by omega) l).waringRank_le

theorem r1_cp (F : Type*) [Field F] (hd : 3 ≤ d) : cpRank F (ballTensor F d 1) = ↑d := by
  refine le_antisymm ?_ (tip_lower (by decide) (ballTensor_isBoundaryNonzero F d 1))
  rw [cpRank_ballTensor_eq_redBallTensor,cpRank_le_iff_hasCPRankLe]
  let a : Fin d := ⟨0,by omega⟩
  let v (i j : Fin d) (z : Fin 2) : F :=
    if (j = i ∧ (i = a ∨ z ≠ 0)) ∨ (j ≠ i ∧ z = 0) then 1 else 0
  refine ⟨fun _ => 1,v,fun x => ?_⟩
  by_cases hx : x = 0
  · subst x; rw [sum_eq_single a]
    · simp [redBallTensor,v,em]
    · intro i _ hi; rw [prod_eq_zero (mem_univ i) (by simp [v,hi]),mul_zero]
    · simp
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by by_contra! h; exact hx (funext h)
  rw [sum_eq_single i]
  · by_cases h : ∀ j, j ≠ i → x j = 0
    · rw [show redBallTensor F d 1 x = 1 from if_pos (by
        rw [sum_eq_single i]
        · have : (x i).val ≤ 1 := by omega
          exact Nat.pow_le_pow_left this 2
        · intro j _ hj; simp [h j hj]
        · simp),one_mul]
      symm; apply prod_eq_one; intro j _; by_cases hj : j = i
      · subst j; simp [v,hi]
      simp [v,hj,h j hj]
    · push Not at h; obtain ⟨j,hj,hxj⟩ := h
      have hw := two_weight (x := x) (one_lt_card.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,j,mem_filter.mpr ⟨mem_univ _,hxj⟩,hj.symm⟩)
      rw [prod_eq_zero (mem_univ j) (by simp [v,hj,hxj]),mul_zero]
      exact if_neg (by norm_num; omega)
  · intro j _ hj; rw [prod_eq_zero (mem_univ i) (by simp [v,hj.symm,hi]),mul_zero]
  · simp

theorem r1_border (hd : 3 ≤ d) :
    borderRank ℂ (ballTensor ℂ d 1) = 2 ∧ borderRank ℝ (ballTensor ℝ d 1) = 2 ∧
    symBorderRank ℂ (ballTensor ℂ d 1) = 2 ∧ symBorderRank ℝ (ballTensor ℝ d 1) = 2 := by
  rw [← ofReal_comp_ballTensor]
  apply border_chain_eq _ (by simpa using (symBorderRank_ballTensor_le d 1).2.2)
  rw [ofReal_comp_ballTensor]
  refine le_trans ?_ (cutFlatteningRank_le_borderRank ℂ (by omega : 1 ≤ d) (ballTensor ℂ d 1))
  rw [nested_flatteningRank]
  have h0 := zero_mem_levelSet 1 1
  have h1 : 1 ∈ levelSet 1 1 := sq_mem_levelSet_of_pos (by decide) 1
  have t0 := nestedThreshold_eq_sub (l := d-1) (R := 1) (α := 0)
    (by simpa using sq_mem_levelSet_of_pos (by omega : 1 ≤ d-1) 1)
  have t1 := nestedThreshold_eq_sub (l := d-1) (R := 1) (α := 1) (zero_mem_levelSet _ _)
  norm_cast
  exact one_lt_card.mpr ⟨_,mem_image_of_mem _ h0,_,mem_image_of_mem _ h1,by rw [t0,t1]; decide⟩

/- A 1:2 cut after the three tip eliminations. -/
def d3Thresholds (R : ℕ) := (Icc 1 (R-1)).image (fun j => nestedThreshold 2 R (j^2))

theorem d3Threshold_max {j : ℕ} (hj : j ∈ Icc 1 (R-1)) :
    ∃ h : ((Icc 1 (R^2-j^2)).filter (· ∈ sumSqSet 2)).Nonempty,
      nestedThreshold 2 R (j^2) = ((Icc 1 (R^2-j^2)).filter (· ∈ sumSqSet 2)).max' h := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have h : j^2 < R^2 := by nlinarith [show j < R by omega]
  have hm : 1 ∈ sumSqSet 2 := ⟨![1,0],by simp [Fin.sum_univ_succ]⟩
  have hn : 1 ∈ ((Icc 1 (R^2-j^2)).filter (· ∈ sumSqSet 2)) := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,hm⟩
  refine ⟨⟨1,hn⟩,le_antisymm (le_max' _ _ ?_) ?_⟩
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_nestedThreshold (mem_levelSet.mpr ⟨by omega,hm⟩) (by omega),
      nestedThreshold_le _ _ _⟩,(mem_levelSet.mp (nestedThreshold_mem _ _ _)).2⟩
  · obtain ⟨hx,hm⟩ := mem_filter.mp (max'_mem _ ⟨1,hn⟩)
    exact le_nestedThreshold (mem_levelSet.mpr ⟨(mem_Icc.mp hx).2.trans (Nat.sub_le _ _),hm⟩) (mem_Icc.mp hx).2

theorem d3_lower (F : Type*) [Field F] (hR : 2 ≤ R) :
    (3+(d3Thresholds R).card : ℕ∞) ≤ cpRank F (ballTensor F 3 R) := by
  obtain ⟨B,he,hc⟩ := ball_after_tips F 3 (show 1 ≤ R by omega)
  refine le_trans (add_le_add (by norm_num : (3:ℕ∞) ≤ ↑(3:ℕ)) ?_) hc
  let P := d3Thresholds R
  have hp (a : ℕ) (ha : a ∈ P) : ∃ j : Fin (R-1+1),
      0 < j.val ∧ a = nestedThreshold 2 R (j.val^2) ∧ 0 < a ∧ a < R^2 ∧ a ∈ levelSet 2 R := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨hn,hm⟩ := d3Threshold_max hj
    have hh := (mem_Icc.mp (mem_filter.mp (max'_mem _ hn)).1)
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    refine ⟨⟨j,by omega⟩,h1,rfl,by omega,?_,nestedThreshold_mem _ _ _⟩
    have : 1 ≤ j^2 := by nlinarith
    omega
  obtain ⟨r,hr,w,v,hv⟩ := optimalCP B
  let U := Fin 2 → Fin (R-1+1)
  let row (a : ℕ) : Fin (R-1+1) := if h : a ∈ P then (hp a h).choose else 0
  let f (l : Fin r) (x : U) := v l 1 (x 0) * v l 2 (x 1)
  let g (l : Fin r) (a : ℕ) := w l * v l 0 (row a)
  let n (x : U) := (x 0).val^2+(x 1).val^2
  let m (a : ℕ) := if a = 0 then 0 else R^2-a
  have hm (a) (ha : a ∈ P) : m a = R^2-a := if_neg (hp a ha).choose_spec.2.2.1.ne'
  have hinj : Set.InjOn m P := by
    intro a ha b hb h
    rw [hm a ha,hm b hb] at h
    have := (hp a ha).choose_spec.2.2.2.1
    have := (hp b hb).choose_spec.2.2.2.1
    omega
  obtain ⟨T,_,hcard,_⟩ := pivot_levels (R^2) n m 0 (by simp [m]) P
    (fun a ha => by rw [hm a ha]; exact Nat.sub_pos_of_lt (hp a ha).choose_spec.2.2.2.1) hinj (by
      intro a ha
      obtain ⟨_,_,hpos,hlt,hmem⟩ := (hp a ha).choose_spec
      obtain ⟨x,hx⟩ := realizes_interior hlt (mem_levelSet.mp hmem).2
      simp only [gridNorm,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hx
      change (x 0).val^2 + (x 1).val^2 = a at hx
      exact ⟨x,by simp only [n,hx,hm a ha]; omega⟩) univ f g (by
    intro a ha x hle
    have hrow : 0 < (row a).val ∧ a = nestedThreshold 2 R ((row a).val^2) := by
      rw [show row a = _ from dif_pos ha]; exact ⟨(hp a ha).choose_spec.1,(hp a ha).choose_spec.2.1⟩
    obtain ⟨_,_,ha0,haR,haL⟩ := (hp a ha).choose_spec
    let z := ![row a,x 0,x 1]
    have eq : B z = ∑ l, g l a * f l x := by
      rw [hv]; simp [Fin.prod_univ_succ,g,f,z,mul_assoc]
    simp only [n,hm a ha] at hle ⊢
    have hpos : 0 < (x 0).val^2+(x 1).val^2 := by omega
    have hs : 2 ≤ (univ.filter fun j => (z j).val ≠ 0).card := by
      have h₁ : (z 0).val ≠ 0 := hrow.1.ne'
      by_cases h₂ : (x 0).val = 0
      · have h₃ : (z 2).val ≠ 0 := by change (x 1).val ≠ 0; intro e; simp [h₂,e] at hpos
        exact one_lt_card.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,h₁⟩,2,mem_filter.mpr ⟨mem_univ _,h₃⟩,by decide⟩
      exact one_lt_card.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,h₁⟩,1,mem_filter.mpr ⟨mem_univ _,h₂⟩,by decide⟩
    rw [← eq,he z hs]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    simp [z]
    change (if (row a).val^2 + ((x 0).val^2+(x 1).val^2) ≤ R^2 then (1:F) else 0) ≠ 0 ↔ _
    have hh : (row a).val^2 ≤ R^2 := Nat.pow_le_pow_left (by omega) _
    have iff : (row a).val^2 + ((x 0).val^2+(x 1).val^2) ≤ R^2 ↔ (x 0).val^2+(x 1).val^2 ≤ a := by
      by_cases h : (x 0).val^2+(x 1).val^2 ≤ R^2
      · have e := add_le_sq_iff_le_nestedThreshold (l := 2) hh (mem_levelSet.mpr
            ⟨h,fun j => (x j).val,by simp [Fin.sum_univ_succ]⟩)
        rw [← hrow.2] at e; exact e
      omega
    have nonzero (p : Prop) [Decidable p] : ((if p then (1:F) else 0) ≠ 0) ↔ p := by split <;> simp [*]
    exact (nonzero _).trans (iff.trans (by omega)))
  rw [card_univ,Fintype.card_fin] at hcard
  rw [hr]; exact_mod_cast (show P.card ≤ r by omega)

theorem r3_tipOnly_tight (F : Type*) [Field F] :
    ∃ A : (Fin 2 → Box 3) → F, IsBoundaryNonzero A ∧ cpRank F A = 2 := by
  let A (x : Fin 2 → Box 3) := tipTensor F 2 3 (Box.absFin ∘ x)
  have same (x : Fin 2 → Box 3) (h : (3:ℤ)^2 ≤ ∑ j, (x j).val ^ 2) : A x = ballTensor F 2 3 x := by
    have bad : ¬ ∀ i, (Box.absFin (x i)).val < 3 := by
      intro h'
      have hh : ∑ j, (x j).val ^ 2 ≤ ∑ _ : Fin 2, (4:ℤ) := by
        apply sum_le_sum; intro i _; rw [← Box.absFin_sq_cast]; have := h' i; nlinarith
      simp at hh h; omega
    rw [← restrictSymAxes_absFin_redBallTensor, tip_split F (by decide : 1 ≤ 3)]
    simp only [restrictSymAxes, Pi.add_apply, redBallInterior, Function.comp_apply, bad, false_and, if_false, zero_add]; rfl
  have hb := ballTensor_isBoundaryNonzero F 2 3
  refine ⟨A, ⟨fun x h => (same x h.ge).symm ▸ hb.1 x h, fun x h => (same x h.le).trans (hb.2 x h)⟩, ?_⟩
  apply le_antisymm
  · change cpRank F A ≤ ↑(2:ℕ)
    apply cpRank_le_iff_hasCPRankLe.mpr
    refine ⟨fun _ => 1, fun i j z => if (Box.absFin z).val = (if j = i then 3 else 0) then 1 else 0, ?_⟩
    intro x; apply sum_congr rfl; intro i _
    simp only [one_mul, Function.comp_apply]
    by_cases h : ∀ j, (Box.absFin (x j)).val = (if j = i then 3 else 0)
    · simp only [h, if_true, prod_const_one]; simp
    · have hn : ¬ ((Box.absFin (x i)).val = 3 ∧ ∀ j, j ≠ i → (Box.absFin (x j)).val = 0) := by
        rintro ⟨a,b⟩; apply h; intro j; split; subst j; exact a; exact b j ‹_›
      push Not at h; obtain ⟨j,hj⟩ := h
      rw [if_neg hn, prod_eq_zero (mem_univ j) (if_neg hj)]
  exact tip_lower (by decide : 1 ≤ 3) (A := A) ⟨fun x h => (same x h.ge).symm ▸ hb.1 x h, fun x h => (same x h.le).trans (hb.2 x h)⟩

theorem r3_boundary_two {A : (Fin 2 → Box 3) → F} (hA : IsBoundaryNonzero A) :
    2 ≤ cpRank F A := by simpa using tip_lower (by decide) hA

theorem r3_full_two {A : (Fin 2 → Box 3) → F} (hA : IsFullSupport A) : 3 ≤ cpRank F A := by
  obtain ⟨B,_,hc,he⟩ := eliminate_tips hA.isBoundaryNonzero (by decide)
  let x : Grid (fun _ : Fin 2 => 3-1) := fun _ => 1
  have hn : B x ≠ 0 := by
    rw [he x (by simp [x])]
    apply hA.1; norm_num [x]
  exact le_trans (by norm_num) ((add_le_add le_rfl (cpRank_one_of_entry hn)).trans hc)

theorem r3_boundary_three {A : (Fin 3 → Box 3) → F} (hA : IsBoundaryNonzero A) :
    5 ≤ cpRank F A := by
  obtain ⟨B,hB,hc,_⟩ := eliminate_tips hA (by decide)
  have h := matched_levels (d := 1) (b := 2) hB {1,4} (by
    intro a ha; simp at ha; rcases ha with rfl|rfl
    · exact ⟨by decide,⟨fun _ => 1,by simp [gridNorm]⟩,⟨fun _ => 2,by simp [gridNorm]⟩⟩
    · exact ⟨by decide,⟨fun _ => 2,by simp [gridNorm]⟩,
        ⟨fun j => if j = 0 then 1 else 2,by norm_num [gridNorm,Fin.sum_univ_succ]⟩⟩)
  exact le_trans (by norm_num) ((add_le_add le_rfl h).trans hc)

private lemma r3_constants : K3 3 = 12 ∧ 8 ≤ E4 3 ∧ 11 ≤ E5 3 ∧ E6 3 = 16 := by
  have hd := delta_nonpower (R := 3) (k := 1) (by decide) (by decide)
  have hg : gapCount (3^2) = 1 := by rw [gapCount_rec,gapCount_rec (3^2/4),show 3^2/4/4 = (0:ℕ) by decide,gapCount_zero]; decide
  have hs : ∀ a ∈ ({0,1,4,5,8,9} : Finset ℕ), a ∈ sumSqSet 2 := by
    intro a ha; simp at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    · exact zero_mem_sumSqSet _
    · exact ⟨![1,0],by simp [Fin.sum_univ_succ]⟩
    · exact ⟨![2,0],by simp [Fin.sum_univ_succ]⟩
    · exact ⟨![2,1],by simp [Fin.sum_univ_succ]⟩
    · exact ⟨![2,2],by simp [Fin.sum_univ_succ]⟩
    · exact ⟨![3,0],by simp [Fin.sum_univ_succ]⟩
  have h4 : {1,4,5,8} ⊆ pairs4 3 := by
    intro a ha; simp at ha; rcases ha with rfl|rfl|rfl|rfl <;>
      exact mem_filter.mpr ⟨mem_levelSet.mpr ⟨by decide,hs _ (by decide)⟩,by decide,by decide,hs _ (by decide)⟩
  have h5 : {0,1,4,5,8} ⊆ pairs5 3 := by
    intro a ha; simp at ha; rcases ha with rfl|rfl|rfl|rfl|rfl <;>
      exact mem_filter.mpr ⟨mem_levelSet.mpr ⟨by decide,hs _ (by decide)⟩,by decide,
        mem_filter.mpr ⟨mem_levelSet.mpr ⟨by decide,sumSqSet_mono (by decide : 2 ≤ 3) (hs _ (by decide))⟩,by rw [hd] <;> decide⟩⟩
  have h₄ := card_le_card h4; have h₅ := card_le_card h5
  unfold K3 E4 E5 E6 u2 u3; rw [hg,hd]; norm_num at h₄ h₅ ⊢; omega

theorem r3_block_lower (hd : 4 ≤ d) {A : (Fin d → Box 3) → F} (hA : IsBoundaryNonzero A) :
    (↑(4*d-(if d%3 = 2 then 9 else 8) : ℕ) : ℕ∞) ≤ cpRank F A := by
  refine le_trans ?_ (block_lb hd (by decide) hA)
  obtain ⟨h,h4,h5,h6⟩ := r3_constants
  rw [h]; norm_cast
  have : d-3*((d-4)/3) = 4 ∨ d-3*((d-4)/3) = 5 ∨ d-3*((d-4)/3) = 6 := by omega
  rcases this with he|he|he <;> rw [he] <;> norm_num [endgame] <;> split <;> omega

theorem r3_lower (hd : 6 ≤ d) {A : (Fin d → Box 3) → F} (hA : IsBoundaryNonzero A) :
    (↑(4*d-9 : ℕ) : ℕ∞) ≤ cpRank F A := by
  refine le_trans ?_ (r3_block_lower (by omega) hA); norm_cast; split <;> omega

theorem r3_lower_refined (hd : 6 ≤ d) (hm : d%3 = 0 ∨ d%3 = 1)
    {A : (Fin d → Box 3) → F} (hA : IsBoundaryNonzero A) :
    (↑(4*d-8 : ℕ) : ℕ∞) ≤ cpRank F A := by
  simpa [show d%3 ≠ 2 by omega] using r3_block_lower (by omega) hA

/- Interior entries indexed by the number n of nonzero coordinates and the
   number k of twos. Thus the weight is n + 3k. -/
private lemma r3_formula [CharZero F] (hd : 2 ≤ d) (c p q t : Fin m → F)
    (h : ∀ n k : ℕ, n ≤ d → k ≤ n → ∑ i, c i * (p i ^ (d-n) * q i ^ (n-k) * t i ^ k) =
      if n+3*k ≤ 9 then 1 else 0) : waringRank F (ballTensor F d 3) ≤ ↑(d+m) := by
  let v (i : Fin m) (z : Fin (3+1)) := if z.val < 3 then
    p i ^ (if z = 0 then 1 else 0 : ℕ) * q i ^ (if z = 1 then 1 else 0 : ℕ) *
      t i ^ (if z = 2 then 1 else 0 : ℕ) else 0
  refine absorb_waring hd (H := fun x => ∑ i, c i * ∏ j, v i (x j)) ⟨c,v,fun _ => rfl⟩ ?_
  intro x hx
  by_cases hall : ∀ j, (x j).val < 3
  · let a (z : Fin 4) : ℕ := ∑ j, if x j = z then 1 else 0
    have he : a 0 + a 1 + a 2 = d := by
      unfold a; rw [← sum_add_distrib,← sum_add_distrib]
      have h1 (j) : x j = 0 ∨ x j = 1 ∨ x j = 2 := by have := hall j; apply (show ∀ z : Fin 4, z.val < 3 → z = 0 ∨ z = 1 ∨ z = 2 by decide) _ this
      calc
        _ = ∑ _ : Fin d, 1 := sum_congr rfl (fun j _ => by rcases h1 j with h|h|h <;> rw [h] <;> decide)
        _ = d := by simp
    have hw : ∑ j, (x j).val^2 = a 1 + a 2 + 3*a 2 := by
      unfold a; rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl; intro j _
      have h1 : x j = 0 ∨ x j = 1 ∨ x j = 2 := by have := hall j; apply (show ∀ z : Fin 4, z.val < 3 → z = 0 ∨ z = 1 ∨ z = 2 by decide) _ this
      rcases h1 with h|h|h <;> rw [h] <;> decide
    have hh := h (a 1+a 2) (a 2) (by omega) (by omega)
    rw [show d-(a 1+a 2) = a 0 by omega,Nat.add_sub_cancel] at hh
    unfold redBallTensor; rw [hw]; symm
    refine Eq.trans ?_ hh
    apply sum_congr rfl; intro i _
    simp only [v,hall,if_true,prod_mul_distrib,prod_pow_eq_pow_sum,a]
  rw [tip_outside hx hall]
  push Not at hall; obtain ⟨j,hj⟩ := hall
  symm; apply sum_eq_zero; intro i _
  rw [prod_eq_zero (mem_univ j) (show v i (x j) = 0 from if_neg hj.not_gt),mul_zero]

private lemma r3_rat_two : waringRank ℚ (ballTensor ℚ 2 3) ≤ 3 := by
  refine (r3_formula (d := 2) (by decide) ![1] ![1] ![1] ![1] ?_).trans (by norm_num)
  intro n k hn hk; simp [show n+3*k ≤ 9 by omega]

private lemma r3_rat_three : waringRank ℚ (ballTensor ℚ 3 3) ≤ 5 := by
  refine (r3_formula (d := 3) (by decide) ![1,-1] ![1,0] ![1,0] ![1,1] ?_).trans (by norm_num)
  intro n k hn hk; interval_cases n <;> interval_cases k <;> norm_num [Fin.sum_univ_succ]

set_option maxHeartbeats 800000 in
theorem r3_rational_four : waringRank ℚ (ballTensor ℚ 4 3) ≤ 11 := by
  refine (r3_formula (d := 4) (by decide) ![2/9,-1/9,8/9,-1/2,-1/2,1,11/2]
    ![1,1,1,0,0,0,0] ![1,1,1,1,1,1,0] ![0,3,3/2,1,-1,0,1] ?_).trans (by norm_num)
  intro n k hn hk; interval_cases n <;> interval_cases k <;> norm_num [Fin.sum_univ_succ]


private lemma cube_moments : ∃ t c : Fin 3 → ℂ, ∀ k : ℕ, k ≤ 4 →
    ∑ i, c i * t i ^ k = if k = 2 then -1 else 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (↑(3:ℕ) : ℂ))
  have hz : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp _ (by decide)
  let t (i : Fin 3) := z ^ i.val
  have ht : Function.Injective t := fun i j h => Fin.ext (hz.pow_inj i.isLt j.isLt h)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr ht))
  obtain ⟨c,hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu (fun j => if j.val = 2 then -1 else 0)
  have h (k : ℕ) (hk : k < 3) : ∑ i, c i * t i^k = if k = 2 then -1 else 0 := congrFun hc ⟨k,hk⟩
  refine ⟨t,c,fun k hk => ?_⟩
  by_cases hl : k < 3
  · exact h k hl
  have he (i) : t i^k = t i^(k-3) := by
    have h3 : t i ^ 3 = 1 := by unfold t; rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    calc
      _ = t i^(k-3+3) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [pow_add,h3,mul_one]
  simp only [he]; rw [h _ (by omega),if_neg (by omega),if_neg (by omega)]

theorem r3_complex_four : waringRank ℂ (ballTensor ℂ 4 3) ≤ 10 := by
  obtain ⟨t,c,h⟩ := moment_rule (m := 3) (N := 2) (q := 0) (s := 0) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u,b,hb⟩ := cube_moments
  refine (r3_formula (d := 4) (by decide) (Fin.append c b)
    (Fin.append (fun _ : Fin 3 => 1) (fun _ : Fin 3 => 0)) (fun _ => 1) (Fin.append t u) ?_).trans (by norm_num)
  intro n k hn hk
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,one_pow,mul_one,one_mul]
  have e : ∑ i, b i * (0^(4-n) * u i^k) = (0:ℂ)^(4-n) * ∑ i, b i * u i^k := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [e,h _ (by omega) (by omega) (by omega),hb _ (by omega)]
  interval_cases n <;> interval_cases k <;> norm_num

private lemma exact_ranks {r : ℕ∞} (hl : r ≤ cpRank F (ballTensor F d R))
    (hu : waringRank F (ballTensor F d R) ≤ r) :
    cpRank F (ballTensor F d R) = r ∧ waringRank F (ballTensor F d R) = r := by
  have h := cpRank_le_waringRank F (ballTensor F d R)
  exact ⟨le_antisymm (h.trans hu) hl,le_antisymm hu (hl.trans h)⟩

theorem r3_exact_one (F : Type*) [Field F] :
    cpRank F (ballTensor F 1 3) = 1 ∧ waringRank F (ballTensor F 1 3) = 1 := by
  apply exact_ranks (by simpa using tip_lower (by decide) (ballTensor_isBoundaryNonzero F 1 3))
  rw [← Nat.cast_one (R := ℕ∞)]
  apply waringRank_le_iff_hasWaringRankLe.mpr
  exact ⟨fun _ => 1,fun _ z => ballTensor F 1 3 (fun _ => z),fun x => by
    simp only [Fin.sum_univ_one,Fin.prod_univ_one,one_mul]; congr 1; funext j; fin_cases j; rfl⟩

theorem r3_exact_two (F : Type*) [Field F] [CharZero F] :
    cpRank F (ballTensor F 2 3) = 3 ∧ waringRank F (ballTensor F 2 3) = 3 :=
  exact_ranks (r3_full_two (ballTensor_isFullSupport F 2 3)) ((curve_ub_charZero F 2 3).trans r3_rat_two)

theorem r3_exact_three (F : Type*) [Field F] [CharZero F] :
    cpRank F (ballTensor F 3 3) = 5 ∧ waringRank F (ballTensor F 3 3) = 5 :=
  exact_ranks (r3_boundary_three (ballTensor_isBoundaryNonzero F 3 3))
    ((curve_ub_charZero F 3 3).trans r3_rat_three)

theorem r3_boundary_four {A : (Fin 4 → Box 3) → F} (hA : IsBoundaryNonzero A) : 8 ≤ cpRank F A := by
  simpa using r3_block_lower (by decide) hA

theorem r3_boundary_five {A : (Fin 5 → Box 3) → F} (hA : IsBoundaryNonzero A) : 11 ≤ cpRank F A := by
  simpa using r3_block_lower (by decide) hA

theorem r3_boundary_six {A : (Fin 6 → Box 3) → F} (hA : IsBoundaryNonzero A) : 16 ≤ cpRank F A := by
  simpa using r3_block_lower (by decide) hA

theorem r3_boundary_seven {A : (Fin 7 → Box 3) → F} (hA : IsBoundaryNonzero A) : 20 ≤ cpRank F A := by
  simpa using r3_block_lower (by decide) hA

theorem r3_exact_six :
    cpRank ℂ (ballTensor ℂ 6 3) = 16 ∧ waringRank ℂ (ballTensor ℂ 6 3) = 16 :=
  exact_ranks (r3_boundary_six (ballTensor_isBoundaryNonzero ℂ 6 3))
    (by simpa using r3_complex_upper (d := 6) (by decide))

theorem r3_seven : 20 ≤ cpRank ℂ (ballTensor ℂ 7 3) ∧
    cpRank ℂ (ballTensor ℂ 7 3) ≤ waringRank ℂ (ballTensor ℂ 7 3) ∧
    waringRank ℂ (ballTensor ℂ 7 3) ≤ 21 :=
  ⟨r3_boundary_seven (ballTensor_isBoundaryNonzero ℂ 7 3),cpRank_le_waringRank _ _,
    by simpa using r3_complex_upper (d := 7) (by decide)⟩

theorem r3_rational_table : waringRank ℚ (ballTensor ℚ 5 3) ≤ 21 ∧
    waringRank ℚ (ballTensor ℚ 6 3) ≤ 26 ∧ waringRank ℚ (ballTensor ℚ 7 3) ≤ 31 :=
  ⟨by simpa using r3_rational_upper (d := 5) (by decide),
   by simpa using r3_rational_upper (d := 6) (by decide),
   by simpa using r3_rational_upper (d := 7) (by decide)⟩

/- Concrete field specializations for the first three rows. -/
theorem r3_first_three (F : Type*) [Field F] [CharZero F] :
    (cpRank F (ballTensor F 1 3) = 1 ∧ waringRank F (ballTensor F 1 3) = 1) ∧
    (cpRank F (ballTensor F 2 3) = 3 ∧ waringRank F (ballTensor F 2 3) = 3) ∧
    (cpRank F (ballTensor F 3 3) = 5 ∧ waringRank F (ballTensor F 3 3) = 5) :=
  ⟨r3_exact_one F,r3_exact_two F,r3_exact_three F⟩

theorem r3_first_three_rat :
    (cpRank ℚ (ballTensor ℚ 1 3) = 1 ∧ waringRank ℚ (ballTensor ℚ 1 3) = 1) ∧
    (cpRank ℚ (ballTensor ℚ 2 3) = 3 ∧ waringRank ℚ (ballTensor ℚ 2 3) = 3) ∧
    (cpRank ℚ (ballTensor ℚ 3 3) = 5 ∧ waringRank ℚ (ballTensor ℚ 3 3) = 5) :=
  r3_first_three ℚ

theorem r3_first_three_real :
    (cpRank ℝ (ballTensor ℝ 1 3) = 1 ∧ waringRank ℝ (ballTensor ℝ 1 3) = 1) ∧
    (cpRank ℝ (ballTensor ℝ 2 3) = 3 ∧ waringRank ℝ (ballTensor ℝ 2 3) = 3) ∧
    (cpRank ℝ (ballTensor ℝ 3 3) = 5 ∧ waringRank ℝ (ballTensor ℝ 3 3) = 5) :=
  r3_first_three ℝ

theorem r3_first_three_complex :
    (cpRank ℂ (ballTensor ℂ 1 3) = 1 ∧ waringRank ℂ (ballTensor ℂ 1 3) = 1) ∧
    (cpRank ℂ (ballTensor ℂ 2 3) = 3 ∧ waringRank ℂ (ballTensor ℂ 2 3) = 3) ∧
    (cpRank ℂ (ballTensor ℂ 3 3) = 5 ∧ waringRank ℂ (ballTensor ℂ 3 3) = 5) :=
  r3_first_three ℂ

theorem joint_upper_constant (F : Type*) [Field F] [CharZero F] (hd : 7 ≤ d) (hR : 3 ≤ R) :
    waringRank F (ballTensor F d R) ≤ (R^2*d : ℕ∞) := by
  refine (joint_theta_upper F (by omega : 2 ≤ d) (by omega : 2 ≤ R)).2.trans ?_
  have h : (R-1)^2+1 ≤ R^2 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ R by omega)]
  exact_mod_cast ((Nat.sub_le (((R-1)^2+1)*d) 1).trans (Nat.mul_le_mul_right d h))

theorem r1_boundary (hd : 3 ≤ d) {A : (Fin d → Box 1) → F} (hA : IsBoundaryNonzero A) :
    (2:ℕ∞) < d ∧ (↑d : ℕ∞) ≤ cpRank F A :=
  ⟨by exact_mod_cast (show 2 < d by omega),tip_lower (by decide) hA⟩

end LatticeBall
