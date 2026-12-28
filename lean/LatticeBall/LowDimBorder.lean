import LatticeBall.Basic
import LatticeBall.Squares
import LatticeBall.Flattenings
import LatticeBall.Koszul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.ZMod.Basic

/-!
# Dimension-Seven Border Rank and Low-Dimensional Border-Rank Bounds

Formalisation of `thm:d7-border` and Sections 4.1–4.4 of `paper/tensor.tex`:

* Theorem `thm:d7-border` (`d7_borderRank_eq`): exact border rank `R^2 + 1` in `d = 7`.
* Lemma `lem:primitives` (`primitive_a_le`, `primitive_a_eq`, `primitive_b_sum`,
  `primitive_b_deriv`, `primitive_c`, `primitive_d`): extraction and differential primitives.
* Theorem `thm:r2-border` and Table `tab:r2-border` (`r2_borderRank_eq`): complete border-rank
  table at `R = 2`.
* Lemma `lem:mod4-ball`: mod-4 ball identities in `d ∈ {3, 4, 5, 6}`.
* Lemma `lem:mod8-sphere`: mod-8 sphere recursions for `sphereBorderRank d M`.
* Theorem `thm:sharpness-d7`: sharpness of the `d = 7` threshold.
* Theorem `thm:d6-dyadic` and Remark `rem:d6-small`: exact dyadic border ranks, dyadic-tower
  bound, and small-radius equalities/brackets in `d = 6`.
* Generalized Vandermonde nonvanishing (`genVandermonde_det_ne_zero`).
* Theorem `thm:d345-ub`: border-rank upper bounds in `d = 3, 4, 5` (mod-4/mod-8, missing-levels
  Vandermonde, slice-by-slice 2D disks with asymptotic limit, and Alexander–Hirschowitz pieces).
* Theorem `thm:nonmonotone` (`d5_nonmonotone`): certified strict non-monotonicity `bR_ℂ(T_{5,7}) ≥ 30 > 24 = bR(T_{5,8})`.
-/

namespace LatticeBall

open Finset Filter Topology Matrix Polynomial

/-! ## Section 3.4: Theorem `thm:d7-border` -/

section D7Border

/-- Theorem `thm:d7-border`: for every integer `R ≥ 1`, all four border ranks of `T_{7,R}` equal
`R^2 + 1`. -/
theorem d7_borderRank_eq (R : ℕ) (hR : 1 ≤ R) :
    borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 7 R) = ((R ^ 2 + 1 : ℕ) : ℕ∞) ∧
    borderRank ℝ (ballTensor ℝ 7 R) = ((R ^ 2 + 1 : ℕ) : ℕ∞) ∧
    symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 7 R) = ((R ^ 2 + 1 : ℕ) : ℕ∞) ∧
    symBorderRank ℝ (ballTensor ℝ 7 R) = ((R ^ 2 + 1 : ℕ) : ℕ∞) := by
  refine border_chain_eq ?_ (symBorderRank_ballTensor_le 7 R).2.2
  have h := d7_borderRank_ge R hR
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h

end D7Border

/-! ## Section 4.1: Extraction and differential primitives (`lem:primitives`) -/

section Primitives

/-- Symmetric tensor `[t^{≤ M}] U(t)^d` on `(Fin d → α) → ℝ`. -/
noncomputable def polyPowerCoeffLe {α : Type*} (d M : ℕ) (U : α → Polynomial ℝ) :
    (Fin d → α) → ℝ :=
  fun x => ∑ n : Fin (M + 1), (∏ i : Fin d, U (x i)).coeff n.val

/-- Symmetric tensor `[t^{< M}] U(t)^d` on `(Fin d → α) → ℝ`, matching the paper's
`[t^{≤ M - 1}]` convention with `[t^{≤ -1}] = 0` at `M = 0`. -/
noncomputable def polyPowerCoeffLt {α : Type*} (d M : ℕ) (U : α → Polynomial ℝ) :
    (Fin d → α) → ℝ :=
  fun x => ∑ n ∈ Finset.range M, (∏ i : Fin d, U (x i)).coeff n

lemma polyPowerCoeffLt_zero {α : Type*} (d : ℕ) (U : α → Polynomial ℝ) :
    polyPowerCoeffLt d 0 U = 0 := by
  funext x; simp [polyPowerCoeffLt]

lemma polyPowerCoeffLt_eq_le {α : Type*} (d M : ℕ) (hM : 1 ≤ M) (U : α → Polynomial ℝ) :
    polyPowerCoeffLt d M U = polyPowerCoeffLe d (M - 1) U := by
  funext x
  simp only [polyPowerCoeffLt, polyPowerCoeffLe]
  have hsub : M - 1 + 1 = M := Nat.sub_add_cancel hM
  rw [Fin.sum_univ_eq_sum_range (fun n => (∏ i : Fin d, U (x i)).coeff n), hsub]

/-- Symmetric tensor `[t^M] U(t)^d` on `(Fin d → α) → ℝ`. -/
noncomputable def polyPowerCoeff {α : Type*} (d M : ℕ) (U : α → Polynomial ℝ) :
    (Fin d → α) → ℝ :=
  fun x => (∏ i : Fin d, U (x i)).coeff M

/-- Symmetric tensor `[t^M] (d U(t)^{d-1} V(t))` on `(Fin d → α) → ℝ`. -/
noncomputable def polyDerivCoeff {α : Type*} (d M : ℕ) (U V : α → Polynomial ℝ) :
    (Fin d → α) → ℝ :=
  fun x => (∑ i : Fin d, V (x i) * ∏ j ∈ univ.erase i, U (x j)).coeff M

/-- Symmetric tensor `[t^M] (U(t)^d + d U(t)^{d-1} V(t))` on `(Fin d → α) → ℝ`. -/
noncomputable def polySumDerivCoeff {α : Type*} (d M : ℕ) (U V : α → Polynomial ℝ) :
    (Fin d → α) → ℝ :=
  fun x => ((∏ i : Fin d, U (x i)) + ∑ i : Fin d, V (x i) * ∏ j ∈ univ.erase i, U (x j)).coeff M

/-- Symmetric tensor `[t^M] (d(d-1) U(t)^{d-2} V(t) W(t))` on `(Fin d → α) → ℝ`. -/
noncomputable def polyBilinDerivCoeff {α : Type*} (d M : ℕ) (U V W : α → Polynomial ℝ) :
    (Fin d → α) → ℝ :=
  fun x =>
    (∑ i : Fin d, ∑ j ∈ univ.erase i,
      V (x i) * W (x j) * ∏ k ∈ (univ.erase i).erase j, U (x k)).coeff M

/-- Symmetric tensor `[t^M] (C(d, 2) U(t)^{d-2} V(t)^2)` on `(Fin d → α) → ℝ`. -/
noncomputable def polyQuadDerivCoeff {α : Type*} (d M : ℕ) (U V : α → Polynomial ℝ) :
    (Fin d → α) → ℝ :=
  fun x =>
    (∑ S ∈ (univ : Finset (Fin d)).powersetCard 2,
      (∏ i ∈ S, V (x i)) * ∏ k ∈ univ \ S, U (x k)).coeff M

private lemma vandermonde_extract_tendsto {M : ℕ} {c : Fin (M + 1) → ℝ}
    {μ : Fin (M + 1) → Fin (M + 1) → ℝ}
    (hμ : ∀ n r : Fin (M + 1), ∑ j : Fin (M + 1), μ n j * c j ^ r.val = if n = r then 1 else 0)
    (P : Polynomial ℝ) :
    Tendsto
      (fun ε : ℝ => (ε ^ M)⁻¹ * ∑ j : Fin (M + 1), μ ⟨M, Nat.lt_succ_self M⟩ j * P.eval (ε * c j))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (P.coeff M)) := by
  let D : ℕ := max (M + 1) (P.natDegree + 1)
  have hMD : M + 1 ≤ D := le_max_left _ _
  have hdegD : P.natDegree < D := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  let tail : ℝ → ℝ := fun ε =>
    ∑ k ∈ Ico (M + 1) D, P.coeff k *
      (∑ j : Fin (M + 1), μ ⟨M, Nat.lt_succ_self M⟩ j * c j ^ k) * ε ^ (k - M)
  have heq : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0,
      (ε ^ M)⁻¹ * ∑ j : Fin (M + 1), μ ⟨M, Nat.lt_succ_self M⟩ j * P.eval (ε * c j) =
        P.coeff M + tail ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have heval : ∀ j : Fin (M + 1), P.eval (ε * c j) = ∑ k ∈ range D, P.coeff k * (ε * c j) ^ k :=
      fun j => Polynomial.eval_eq_sum_range' hdegD (ε * c j)
    have hrew : (ε ^ M)⁻¹ * ∑ j : Fin (M + 1), μ ⟨M, Nat.lt_succ_self M⟩ j * P.eval (ε * c j) =
        ∑ k ∈ range D, P.coeff k *
          (∑ j : Fin (M + 1), μ ⟨M, Nat.lt_succ_self M⟩ j * c j ^ k) * ((ε ^ M)⁻¹ * ε ^ k) := by
      simp_rw [heval]
      calc (ε ^ M)⁻¹ * ∑ j : Fin (M + 1), μ ⟨M, Nat.lt_succ_self M⟩ j *
              ∑ k ∈ range D, P.coeff k * (ε * c j) ^ k
          = ∑ j : Fin (M + 1), ∑ k ∈ range D,
              P.coeff k * (μ ⟨M, Nat.lt_succ_self M⟩ j * c j ^ k) * ((ε ^ M)⁻¹ * ε ^ k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_pow]; ring
        _ = ∑ k ∈ range D, P.coeff k *
              (∑ j : Fin (M + 1), μ ⟨M, Nat.lt_succ_self M⟩ j * c j ^ k) * ((ε ^ M)⁻¹ * ε ^ k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hrew, ← Finset.sum_range_add_sum_Ico _ hMD]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      rw [Finset.sum_eq_single (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1))]
      · rw [hμ ⟨M, Nat.lt_succ_self M⟩ ⟨M, Nat.lt_succ_self M⟩, if_pos rfl,
          inv_mul_cancel₀ (pow_ne_zero M hε0), mul_one, mul_one]
      · intro r _ hr
        rw [hμ ⟨M, Nat.lt_succ_self M⟩ r, if_neg (Ne.symm hr), mul_zero, zero_mul]
      · intro h; exact (h (mem_univ _)).elim
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hMk : M ≤ k := by have := (mem_Ico.mp hk).1; omega
      have hpow : (ε ^ M)⁻¹ * ε ^ k = ε ^ (k - M) := by
        have hsplit : ε ^ k = ε ^ M * ε ^ (k - M) := by rw [← pow_add, Nat.add_sub_of_le hMk]
        rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero M hε0), one_mul]
      rw [hpow]
  have htail : Tendsto tail (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    have hcont : Continuous tail :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow (k - M))
    have h0 : tail 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : k - M ≠ 0 := by have := (mem_Ico.mp hk).1; omega
      simp [zero_pow hk1]
    have htend : Tendsto tail (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (tail 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at htend
  exact (by simpa only [add_zero] using tendsto_const_nhds.add htail :
      Tendsto (fun ε => P.coeff M + tail ε) _ _).congr' (heq.mono fun _ h => h.symm)

private lemma vandermonde_higher_tendsto {M k : ℕ} (hk : 1 ≤ k)
    (c w : Fin (M + 1) → ℝ) (P : Polynomial ℝ) :
    Tendsto
      (fun ε : ℝ => ε ^ k * ∑ j : Fin (M + 1), w j * P.eval (ε * c j))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  let f : ℝ → ℝ := fun ε => ε ^ k * ∑ j : Fin (M + 1), w j * P.eval (ε * c j)
  have hcont : Continuous f := by
    refine (continuous_pow k).mul (continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
    exact P.continuous.comp (continuous_id.mul continuous_const)
  have h0 : f 0 = 0 := by
    simp only [f, zero_pow (by omega : k ≠ 0), zero_mul]
  have htend : Tendsto f (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (f 0)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rwa [h0] at htend

/-- Lemma `lem:primitives`(a), cumulative form: `[t^{≤ M}] U(t)^d` has real symmetric border rank
at most `M + 1`. -/
theorem primitive_a_le {α : Type*} (d M : ℕ) (U : α → Polynomial ℝ) :
    symBorderRank ℝ (polyPowerCoeffLe d M U) ≤ ((M + 1 : ℕ) : ℕ∞) :=
  (hasSymBorderRankLe_poly_le (d := d) (M := M) U).symBorderRank_le

/-- Lemma `lem:primitives`(a), homogeneous form: `[t^M] U(t)^d` has real symmetric border rank
at most `M + 1`. -/
theorem primitive_a_eq {α : Type*} (d M : ℕ) (U : α → Polynomial ℝ) :
    symBorderRank ℝ (polyPowerCoeff d M U) ≤ ((M + 1 : ℕ) : ℕ∞) :=
  (hasSymBorderRankLe_poly_eq (d := d) (M := M) U).symBorderRank_le

private lemma prod_add_scaled {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) (δ : ℝ) :
    ∏ i ∈ s, (a i + δ * b i) =
      ∑ t ∈ s.powerset, δ ^ t.card * (∏ i ∈ t, b i) * (∏ i ∈ s \ t, a i) := by
  have h := Finset.prod_add (fun i => δ * b i) a s
  rw [show (∏ i ∈ s, (a i + δ * b i)) = ∏ i ∈ s, (δ * b i + a i) by
    refine Finset.prod_congr rfl fun i _ => add_comm _ _, h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]

private lemma sum_powerset_card_one {α : Type*} [AddCommMonoid α] {d : ℕ}
    (f : Finset (Fin d) → α) :
    ∑ t ∈ (univ : Finset (Fin d)).powerset.filter (fun t => t.card = 1), f t =
      ∑ i : Fin d, f {i} := by
  refine Finset.sum_bij (fun t ht => ((Finset.card_eq_one.mp (mem_filter.mp ht).2).choose))
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro t₁ ht₁ t₂ ht₂ hEq
    have h1 := (Finset.card_eq_one.mp (mem_filter.mp ht₁).2).choose_spec
    have h2 := (Finset.card_eq_one.mp (mem_filter.mp ht₂).2).choose_spec
    rw [h1, h2, hEq]
  · intro i _
    refine ⟨{i}, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), card_singleton i⟩, ?_⟩
    have h := (Finset.card_eq_one.mp (card_singleton i)).choose_spec
    exact (Finset.singleton_injective h).symm
  · intro t ht
    have h := (Finset.card_eq_one.mp (mem_filter.mp ht).2).choose_spec
    conv_lhs => rw [h]

private lemma primitive_b_aux {α : Type*} (d M : ℕ) (U V : α → Polynomial ℝ) (γ : ℝ) :
    HasSymBorderRankLe (2 * (M + 1))
      (fun x : Fin d → α =>
        (γ • (∏ i : Fin d, U (x i)) + ∑ i : Fin d, V (x i) * ∏ j ∈ univ.erase i, U (x j)).coeff M) := by
  obtain ⟨c, μ, hμ⟩ := exists_vandermonde_weights M
  let wM : Fin (M + 1) → ℝ := fun j => μ ⟨M, Nat.lt_succ_self M⟩ j
  let A : ℝ → (Fin d → α) → ℝ := fun ε x =>
    ∑ j : Fin (M + 1),
      ((ε ^ M)⁻¹ * (ε ^ (M + 1))⁻¹ * wM j) *
        ∏ i : Fin d, ((U (x i)).eval (ε * c j) + ε ^ (M + 1) * (V (x i)).eval (ε * c j)) +
    ∑ j : Fin (M + 1),
      ((ε ^ M)⁻¹ * (ε ^ (M + 1))⁻¹ * wM j * -(1 - γ * ε ^ (M + 1))) *
        ∏ i : Fin d, (U (x i)).eval (ε * c j)
  have hWaring : ∀ ε : ℝ, HasWaringRankLe (2 * (M + 1)) (A ε) := by
    intro ε
    have h1 : HasWaringRankLe (M + 1) (fun x : Fin d → α =>
        ∑ j : Fin (M + 1), ((ε ^ M)⁻¹ * (ε ^ (M + 1))⁻¹ * wM j) *
          ∏ i : Fin d, ((U (x i)).eval (ε * c j) + ε ^ (M + 1) * (V (x i)).eval (ε * c j))) :=
      ⟨fun j => (ε ^ M)⁻¹ * (ε ^ (M + 1))⁻¹ * wM j,
       fun j a => (U a).eval (ε * c j) + ε ^ (M + 1) * (V a).eval (ε * c j),
       fun _ => rfl⟩
    have h2 : HasWaringRankLe (M + 1) (fun x : Fin d → α =>
        ∑ j : Fin (M + 1), ((ε ^ M)⁻¹ * (ε ^ (M + 1))⁻¹ * wM j * -(1 - γ * ε ^ (M + 1))) *
          ∏ i : Fin d, (U (x i)).eval (ε * c j)) :=
      ⟨fun j => (ε ^ M)⁻¹ * (ε ^ (M + 1))⁻¹ * wM j * -(1 - γ * ε ^ (M + 1)),
       fun j a => (U a).eval (ε * c j),
       fun _ => rfl⟩
    have hadd := h1.add h2
    rwa [← two_mul] at hadd
  have hne : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  refine tendsto_hasSymBorderRankLe (l := 𝓝[Set.Ioi (0 : ℝ)] 0)
    (Eventually.of_forall hWaring) ?_
  rw [tendsto_pi_nhds]
  intro x
  let P0 : Polynomial ℝ := ∏ i : Fin d, U (x i)
  let P1 : Polynomial ℝ := ∑ i : Fin d, V (x i) * ∏ j ∈ univ.erase i, U (x j)
  let P_t : Finset (Fin d) → Polynomial ℝ := fun t =>
    (∏ i ∈ t, V (x i)) * ∏ i ∈ univ \ t, U (x i)
  let Sge2 : Finset (Finset (Fin d)) := (univ : Finset (Fin d)).powerset.filter (fun t => 2 ≤ t.card)
  have heq : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0,
      A ε x =
        (ε ^ M)⁻¹ * ∑ j : Fin (M + 1), wM j * (γ • P0 + P1).eval (ε * c j) +
        ∑ t ∈ Sge2, ε ^ ((M + 1) * (t.card - 1) - M) *
          ∑ j : Fin (M + 1), wM j * (P_t t).eval (ε * c j) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε
    let δ : ℝ := ε ^ (M + 1)
    have hδ0 : δ ≠ 0 := pow_ne_zero (M + 1) hε0
    have hpoint : ∀ j : Fin (M + 1),
        δ⁻¹ * (∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j)) -
          (1 - γ * δ) * ∏ i : Fin d, (U (x i)).eval (ε * c j)) =
        (γ • P0 + P1).eval (ε * c j) +
          ∑ t ∈ Sge2, δ ^ (t.card - 1) * (P_t t).eval (ε * c j) := by
      intro j
      rw [prod_add_scaled univ (fun i => (U (x i)).eval (ε * c j))
        (fun i => (V (x i)).eval (ε * c j)) δ]
      have hpart : (univ : Finset (Fin d)).powerset =
          insert ∅ (((univ : Finset (Fin d)).powerset.filter (fun t => t.card = 1)) ∪ Sge2) := by
        ext t
        simp only [mem_powerset, subset_univ, true_iff, mem_insert, mem_union, mem_filter, Sge2,
          true_and]
        by_cases h0 : t.card = 0
        · left; exact Finset.card_eq_zero.mp h0
        · right; omega
      have hdisj1 : ∅ ∉ (((univ : Finset (Fin d)).powerset.filter (fun t => t.card = 1)) ∪ Sge2) := by
        simp [Sge2]
      have hdisj2 : Disjoint ((univ : Finset (Fin d)).powerset.filter (fun t => t.card = 1)) Sge2 := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have h1 := (mem_filter.mp ht1).2
        have h2 := (mem_filter.mp ht2).2
        omega
      rw [hpart, Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
      simp only [card_empty, pow_zero, one_mul, prod_empty, sdiff_empty]
      have h1sum : ∑ t ∈ (univ : Finset (Fin d)).powerset.filter (fun t => t.card = 1),
          δ ^ t.card * (∏ i ∈ t, (V (x i)).eval (ε * c j)) *
            (∏ i ∈ univ \ t, (U (x i)).eval (ε * c j)) =
          δ * P1.eval (ε * c j) := by
        rw [sum_powerset_card_one]
        simp only [P1, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [card_singleton, pow_one, prod_singleton, Finset.sdiff_singleton_eq_erase, mul_assoc]
      have h2sum : ∑ t ∈ Sge2, δ ^ t.card * (∏ i ∈ t, (V (x i)).eval (ε * c j)) *
            (∏ i ∈ univ \ t, (U (x i)).eval (ε * c j)) =
          ∑ t ∈ Sge2, δ * (δ ^ (t.card - 1) * (P_t t).eval (ε * c j)) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htc : 1 ≤ t.card := by have := (mem_filter.mp ht).2; omega
        have hpow : δ ^ t.card = δ * δ ^ (t.card - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel htc]
        simp only [P_t, Polynomial.eval_mul, Polynomial.eval_prod, hpow]
        ring
      rw [h1sum, h2sum, ← Finset.mul_sum]
      have hP0 : (∏ i : Fin d, (U (x i)).eval (ε * c j)) = P0.eval (ε * c j) := by
        simp [P0, Polynomial.eval_prod]
      rw [hP0]
      simp only [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul]
      field_simp [hδ0]
      ring
    have hA : A ε x = (ε ^ M)⁻¹ * ∑ j : Fin (M + 1), wM j *
        (δ⁻¹ * (∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j)) -
          (1 - γ * δ) * ∏ i : Fin d, (U (x i)).eval (ε * c j))) := by
      simp only [A, δ]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hA]
    simp_rw [hpoint, mul_add, Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have htc : 2 ≤ t.card := (mem_filter.mp ht).2
    have hexp : M ≤ (M + 1) * (t.card - 1) :=
      (Nat.le_succ M).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hpow : (ε ^ M)⁻¹ * δ ^ (t.card - 1) = ε ^ ((M + 1) * (t.card - 1) - M) := by
      dsimp only [δ]
      rw [← pow_mul]
      have hsplit : ε ^ ((M + 1) * (t.card - 1)) = ε ^ M * ε ^ ((M + 1) * (t.card - 1) - M) := by
        rw [← pow_add, Nat.add_sub_of_le hexp]
      rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero M hε0), one_mul]
    calc (ε ^ M)⁻¹ * (wM j * (δ ^ (t.card - 1) * (P_t t).eval (ε * c j)))
        = ((ε ^ M)⁻¹ * δ ^ (t.card - 1)) * (wM j * (P_t t).eval (ε * c j)) := by ring
      _ = ε ^ ((M + 1) * (t.card - 1) - M) * (wM j * (P_t t).eval (ε * c j)) := by rw [hpow]
  have hmain := vandermonde_extract_tendsto hμ (γ • P0 + P1)
  have hrem : Tendsto (fun ε : ℝ => ∑ t ∈ Sge2, ε ^ ((M + 1) * (t.card - 1) - M) *
      ∑ j : Fin (M + 1), wM j * (P_t t).eval (ε * c j)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    have hsum : Tendsto (fun ε : ℝ => ∑ t ∈ Sge2, ε ^ ((M + 1) * (t.card - 1) - M) *
        ∑ j : Fin (M + 1), wM j * (P_t t).eval (ε * c j)) (𝓝[Set.Ioi (0 : ℝ)] 0)
        (𝓝 (∑ _t ∈ Sge2, (0 : ℝ))) := by
      refine tendsto_finsetSum Sge2 fun t ht => ?_
      have htc : 2 ≤ t.card := (mem_filter.mp ht).2
      have hpos : 1 ≤ (M + 1) * (t.card - 1) - M := by
        have : M + 1 ≤ (M + 1) * (t.card - 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact vandermonde_higher_tendsto hpos c wM (P_t t)
    simpa using hsum
  have hlim := hmain.add hrem
  rw [add_zero] at hlim
  exact hlim.congr' (heq.mono fun _ h => h.symm)

/-- Lemma `lem:primitives`(b), sum form: `[t^M](U(t)^d + d U(t)^{d-1} V(t))` has real symmetric
border rank at most `2 * (M + 1)`. -/
theorem primitive_b_sum {α : Type*} (d M : ℕ) (U V : α → Polynomial ℝ) :
    symBorderRank ℝ (polySumDerivCoeff d M U V) ≤ ((2 * (M + 1) : ℕ) : ℕ∞) := by
  have h := primitive_b_aux d M U V 1
  convert h.symBorderRank_le using 2
  funext x
  simp [polySumDerivCoeff]

/-- Lemma `lem:primitives`(b), derivative form: `[t^M](d U(t)^{d-1} V(t))` has real symmetric
border rank at most `2 * (M + 1)`. -/
theorem primitive_b_deriv {α : Type*} (d M : ℕ) (U V : α → Polynomial ℝ) :
    symBorderRank ℝ (polyDerivCoeff d M U V) ≤ ((2 * (M + 1) : ℕ) : ℕ∞) := by
  have h := primitive_b_aux d M U V 0
  convert h.symBorderRank_le using 2
  funext x
  simp [polyDerivCoeff]

/-- Lemma `lem:primitives`(c): for `d ≥ 2`, `[t^M](d(d-1) U(t)^{d-2} V(t) W(t))` has real
symmetric border rank at most `4 * (M + 1)`. -/
theorem primitive_c {α : Type*} (d M : ℕ) (_hd : 2 ≤ d) (U V W : α → Polynomial ℝ) :
    symBorderRank ℝ (polyBilinDerivCoeff d M U V W) ≤ ((4 * (M + 1) : ℕ) : ℕ∞) := by
  obtain ⟨c, μ, hμ⟩ := exists_vandermonde_weights M
  let wM : Fin (M + 1) → ℝ := fun j => μ ⟨M, Nat.lt_succ_self M⟩ j
  let A : ℝ → (Fin d → α) → ℝ := fun ε x =>
    let δ := ε ^ (M + 1)
    let fac := fun j => (ε ^ M)⁻¹ * (δ ^ 2)⁻¹ * wM j
    (∑ j : Fin (M + 1), fac j *
      ∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j) + δ * (W (x i)).eval (ε * c j))) +
    (∑ j : Fin (M + 1), (-fac j) *
      ∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j))) +
    (∑ j : Fin (M + 1), (-fac j) *
      ∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (W (x i)).eval (ε * c j))) +
    (∑ j : Fin (M + 1), fac j *
      ∏ i : Fin d, (U (x i)).eval (ε * c j))
  have hWaring : ∀ ε : ℝ, HasWaringRankLe (4 * (M + 1)) (A ε) := by
    intro ε
    let δ := ε ^ (M + 1)
    let fac := fun j => (ε ^ M)⁻¹ * (δ ^ 2)⁻¹ * wM j
    have h1 : HasWaringRankLe (M + 1) (fun x : Fin d → α => ∑ j : Fin (M + 1), fac j *
        ∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j) + δ * (W (x i)).eval (ε * c j))) :=
      ⟨fac, fun j a => (U a).eval (ε * c j) + δ * (V a).eval (ε * c j) + δ * (W a).eval (ε * c j), fun _ => rfl⟩
    have h2 : HasWaringRankLe (M + 1) (fun x : Fin d → α => ∑ j : Fin (M + 1), (-fac j) *
        ∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j))) :=
      ⟨fun j => -fac j, fun j a => (U a).eval (ε * c j) + δ * (V a).eval (ε * c j), fun _ => rfl⟩
    have h3 : HasWaringRankLe (M + 1) (fun x : Fin d → α => ∑ j : Fin (M + 1), (-fac j) *
        ∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (W (x i)).eval (ε * c j))) :=
      ⟨fun j => -fac j, fun j a => (U a).eval (ε * c j) + δ * (W a).eval (ε * c j), fun _ => rfl⟩
    have h4 : HasWaringRankLe (M + 1) (fun x : Fin d → α => ∑ j : Fin (M + 1), fac j *
        ∏ i : Fin d, (U (x i)).eval (ε * c j)) :=
      ⟨fac, fun j a => (U a).eval (ε * c j), fun _ => rfl⟩
    have hadd := ((h1.add h2).add h3).add h4
    rwa [show M + 1 + (M + 1) + (M + 1) + (M + 1) = 4 * (M + 1) by omega] at hadd
  have hne : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  refine (tendsto_hasSymBorderRankLe (l := 𝓝[Set.Ioi (0 : ℝ)] 0)
    (Eventually.of_forall hWaring) ?_).symBorderRank_le
  rw [tendsto_pi_nhds]
  intro x
  -- Expand `(u + δ v + δ w)^d - (u + δ v)^d - (u + δ w)^d + u^d` over disjoint pairs `(S, T)`
  -- via `Finset.prod_add` applied twice: first `(u + δ v) + δ w`, then `u + δ v` on `univ \ T`.
  let Pairs : Finset (Finset (Fin d) × Finset (Fin d)) :=
    ((univ : Finset (Fin d)).powerset ×ˢ (univ : Finset (Fin d)).powerset).filter
      (fun p => Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty)
  let P_p : Finset (Fin d) × Finset (Fin d) → Polynomial ℝ := fun p =>
    (∏ i ∈ p.1, V (x i)) * (∏ j ∈ p.2, W (x j)) * ∏ k ∈ univ \ (p.1 ∪ p.2), U (x k)
  let Pmain : Polynomial ℝ :=
    ∑ i : Fin d, ∑ j ∈ univ.erase i, V (x i) * W (x j) * ∏ k ∈ (univ.erase i).erase j, U (x k)
  let Pairs11 : Finset (Finset (Fin d) × Finset (Fin d)) :=
    Pairs.filter (fun p => p.1.card = 1 ∧ p.2.card = 1)
  let PairsGe3 : Finset (Finset (Fin d) × Finset (Fin d)) :=
    Pairs.filter (fun p => 3 ≤ p.1.card + p.2.card)
  have hPmain : ∑ p ∈ Pairs11, P_p p = Pmain := by
    rw [show Pmain = ∑ ij ∈ ((univ : Finset (Fin d)) ×ˢ (univ : Finset (Fin d))).filter (fun ij => ij.1 ≠ ij.2),
        V (x ij.1) * W (x ij.2) * ∏ k ∈ (univ.erase ij.1).erase ij.2, U (x k) by
      simp only [Pmain]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp [eq_comm]]
    symm
    refine Finset.sum_bij (fun ij _ => ({ij.1}, {ij.2})) ?_ ?_ ?_ ?_
    · intro ij hij
      have hne : ij.1 ≠ ij.2 := (mem_filter.mp hij).2
      simp [Pairs11, Pairs, hne]
    · intro a _ b _ hEq
      have h1 : a.1 = b.1 := Finset.singleton_injective (congrArg Prod.fst hEq)
      have h2 : a.2 = b.2 := Finset.singleton_injective (congrArg Prod.snd hEq)
      exact Prod.ext h1 h2
    · intro p hp
      obtain ⟨hpP, hc1, hc2⟩ := mem_filter.mp hp
      have hdisj : Disjoint p.1 p.2 := (mem_filter.mp hpP).2.1
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc2
      have hne : i ≠ j := by
        rw [hi, hj] at hdisj
        exact Finset.disjoint_singleton.mp hdisj
      refine ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hne⟩, ?_⟩
      exact Prod.ext hi.symm hj.symm
    · intro ij _
      simp only [P_p, prod_singleton]
      congr 1
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext k; simp [and_comm]
  have hpoint : ∀ (ε : ℝ), ε ≠ 0 → ∀ (j : Fin (M + 1)),
      let δ := ε ^ (M + 1)
      (δ ^ 2)⁻¹ *
        ((∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j) + δ * (W (x i)).eval (ε * c j))) -
         (∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j))) -
         (∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (W (x i)).eval (ε * c j))) +
         (∏ i : Fin d, (U (x i)).eval (ε * c j))) =
      Pmain.eval (ε * c j) + ∑ p ∈ PairsGe3, δ ^ (p.1.card + p.2.card - 2) * (P_p p).eval (ε * c j) := by
    intro ε hε0 j
    dsimp only
    let δ := ε ^ (M + 1)
    have hδ0 : δ ≠ 0 := pow_ne_zero (M + 1) hε0
    let u := fun i : Fin d => (U (x i)).eval (ε * c j)
    let v := fun i : Fin d => (V (x i)).eval (ε * c j)
    let w := fun i : Fin d => (W (x i)).eval (ε * c j)
    have hexp1 : ∏ i : Fin d, (u i + δ * v i + δ * w i) =
        ∑ B ∈ (univ : Finset (Fin d)).powerset,
          ∑ A ∈ (univ \ B).powerset,
            δ ^ (A.card + B.card) * (∏ i ∈ A, v i) * (∏ k ∈ B, w k) * ∏ k ∈ univ \ (A ∪ B), u k := by
      rw [prod_add_scaled univ (fun i => u i + δ * v i) w δ]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [prod_add_scaled (univ \ B) u v δ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hsdiff : (univ \ B) \ A = univ \ (A ∪ B) := by
        ext k; simp [and_comm]
      rw [hsdiff, pow_add]
      ring
    have hexp2 : ∏ i : Fin d, (u i + δ * v i) =
        ∑ A ∈ (univ : Finset (Fin d)).powerset,
          δ ^ A.card * (∏ i ∈ A, v i) * ∏ k ∈ univ \ A, u k :=
      prod_add_scaled univ u v δ
    have hexp3 : ∏ i : Fin d, (u i + δ * w i) =
        ∑ B ∈ (univ : Finset (Fin d)).powerset,
          δ ^ B.card * (∏ k ∈ B, w k) * ∏ k ∈ univ \ B, u k :=
      prod_add_scaled univ u w δ
    -- Split `hexp1` by `B = ∅` vs `B.Nonempty`, then split `A` by `A = ∅` vs `A.Nonempty`.
    have hBsplit : ∀ f : Finset (Fin d) → ℝ,
        ∑ B ∈ (univ : Finset (Fin d)).powerset, f B =
          f ∅ + ∑ B ∈ (univ : Finset (Fin d)).powerset.filter Finset.Nonempty, f B := by
      intro f
      have hpart : (univ : Finset (Fin d)).powerset =
          insert ∅ ((univ : Finset (Fin d)).powerset.filter Finset.Nonempty) := by
        ext B; by_cases h : B = ∅ <;> simp [h, Finset.nonempty_iff_ne_empty]
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by simp)]
    have hAsplit : ∀ (S : Finset (Fin d)) (f : Finset (Fin d) → ℝ),
        ∑ A ∈ S.powerset, f A = f ∅ + ∑ A ∈ S.powerset.filter Finset.Nonempty, f A := by
      intro S f
      have hpart : S.powerset = insert ∅ (S.powerset.filter Finset.Nonempty) := by
        ext A; by_cases h : A = ∅ <;> simp [h, Finset.nonempty_iff_ne_empty]
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by simp)]
    have hdiff : (∏ i : Fin d, (u i + δ * v i + δ * w i)) -
        (∏ i : Fin d, (u i + δ * v i)) - (∏ i : Fin d, (u i + δ * w i)) + (∏ i : Fin d, u i) =
        ∑ p ∈ Pairs, δ ^ (p.1.card + p.2.card) * (P_p p).eval (ε * c j) := by
      rw [hexp1, hBsplit, hexp2, hexp3, hBsplit (f := fun B => δ ^ B.card * (∏ k ∈ B, w k) * ∏ k ∈ univ \ B, u k)]
      simp only [sdiff_empty, card_empty, add_zero, prod_empty, mul_one, union_empty, pow_zero, one_mul]
      have hinner : ∑ B ∈ (univ : Finset (Fin d)).powerset.filter Finset.Nonempty,
          ∑ A ∈ (univ \ B).powerset,
            δ ^ (A.card + B.card) * (∏ i ∈ A, v i) * (∏ k ∈ B, w k) * ∏ k ∈ univ \ (A ∪ B), u k =
          (∑ B ∈ (univ : Finset (Fin d)).powerset.filter Finset.Nonempty,
            δ ^ B.card * (∏ k ∈ B, w k) * ∏ k ∈ univ \ B, u k) +
          ∑ B ∈ (univ : Finset (Fin d)).powerset.filter Finset.Nonempty,
            ∑ A ∈ (univ \ B).powerset.filter Finset.Nonempty,
              δ ^ (A.card + B.card) * (∏ i ∈ A, v i) * (∏ k ∈ B, w k) * ∏ k ∈ univ \ (A ∪ B), u k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [hAsplit]
        simp only [card_empty, zero_add, prod_empty, mul_one, empty_union]
      rw [hinner]
      have hcancel : ∀ a b c d : ℝ, (a + (b + c)) - a - (d + b) + d = c := by intros; ring
      rw [hcancel]
      -- Rewrite the nested sum over `B.Nonempty`, `A ⊆ univ \ B`, `A.Nonempty` as sum over `Pairs`
      have hPairs : ∑ p ∈ Pairs, δ ^ (p.1.card + p.2.card) * (P_p p).eval (ε * c j) =
          ∑ B ∈ (univ : Finset (Fin d)).powerset.filter Finset.Nonempty,
            ∑ A ∈ (univ \ B).powerset.filter Finset.Nonempty,
              δ ^ (A.card + B.card) * (∏ i ∈ A, v i) * (∏ k ∈ B, w k) * ∏ k ∈ univ \ (A ∪ B), u k := by
        rw [show Pairs = (((univ : Finset (Fin d)).powerset.filter Finset.Nonempty).biUnion fun B =>
            ((univ \ B).powerset.filter Finset.Nonempty).image fun A => (A, B)) by
          ext ⟨A, B⟩
          simp only [Pairs, mem_filter, mem_product, mem_powerset, subset_univ, true_and,
            mem_biUnion, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hdisj, hA, hB⟩
            refine ⟨B, hB, A, ⟨?_, hA⟩, rfl, rfl⟩
            intro k hk
            exact mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp hdisj hk⟩
          · rintro ⟨B', hB', A', ⟨hsub, hA'⟩, rfl, rfl⟩
            refine ⟨?_, hA', hB'⟩
            rw [Finset.disjoint_left]
            intro k hk
            exact (mem_sdiff.mp (hsub hk)).2]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun A _ => ?_
            simp only [P_p, Polynomial.eval_mul, Polynomial.eval_prod, u, v, w]
            ring
          · intro A₁ _ A₂ _ h; exact congrArg Prod.fst h
        · intro B₁ _ B₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
          obtain ⟨_, _, hEq⟩ := mem_image.mp hp2
          exact hne (congrArg Prod.snd hEq).symm
      rw [hPairs]
    rw [hdiff]
    have hPpart : Pairs = Pairs11 ∪ PairsGe3 := by
      ext p
      simp only [Pairs11, PairsGe3, mem_union, mem_filter]
      constructor
      · intro hp
        have h1 : 1 ≤ p.1.card := Finset.Nonempty.card_pos (mem_filter.mp hp).2.2.1
        have h2 : 1 ≤ p.2.card := Finset.Nonempty.card_pos (mem_filter.mp hp).2.2.2
        by_cases h : p.1.card = 1 ∧ p.2.card = 1
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hPdisj : Disjoint Pairs11 PairsGe3 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_filter.mp hp1).2
      have h2 := (mem_filter.mp hp2).2
      omega
    rw [hPpart, Finset.sum_union hPdisj, mul_add]
    congr 1
    · rw [← hPmain, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hc := (mem_filter.mp hp).2
      rw [hc.1, hc.2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hδ0), one_mul]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hc : 2 ≤ p.1.card + p.2.card := by have := (mem_filter.mp hp).2; omega
      have hpow : δ ^ (p.1.card + p.2.card) = δ ^ 2 * δ ^ (p.1.card + p.2.card - 2) := by
        rw [← pow_add, Nat.add_sub_of_le hc]
      rw [hpow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hδ0), one_mul]
  have heq : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0,
      A ε x =
        (ε ^ M)⁻¹ * ∑ j : Fin (M + 1), wM j * Pmain.eval (ε * c j) +
        ∑ p ∈ PairsGe3, ε ^ ((M + 1) * (p.1.card + p.2.card - 2) - M) *
          ∑ j : Fin (M + 1), wM j * (P_p p).eval (ε * c j) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hA : A ε x = (ε ^ M)⁻¹ * ∑ j : Fin (M + 1), wM j *
        (((ε ^ (M + 1)) ^ 2)⁻¹ *
          ((∏ i : Fin d, ((U (x i)).eval (ε * c j) + ε ^ (M + 1) * (V (x i)).eval (ε * c j) +
              ε ^ (M + 1) * (W (x i)).eval (ε * c j))) -
           (∏ i : Fin d, ((U (x i)).eval (ε * c j) + ε ^ (M + 1) * (V (x i)).eval (ε * c j))) -
           (∏ i : Fin d, ((U (x i)).eval (ε * c j) + ε ^ (M + 1) * (W (x i)).eval (ε * c j))) +
           (∏ i : Fin d, (U (x i)).eval (ε * c j)))) := by
      simp only [A]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hA]
    simp_rw [hpoint ε hε0, mul_add, Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : 3 ≤ p.1.card + p.2.card := (mem_filter.mp hp).2
    have hexp : M ≤ (M + 1) * (p.1.card + p.2.card - 2) :=
      (Nat.le_succ M).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hpow : (ε ^ M)⁻¹ * (ε ^ (M + 1)) ^ (p.1.card + p.2.card - 2) =
        ε ^ ((M + 1) * (p.1.card + p.2.card - 2) - M) := by
      rw [← pow_mul]
      have hsplit : ε ^ ((M + 1) * (p.1.card + p.2.card - 2)) =
          ε ^ M * ε ^ ((M + 1) * (p.1.card + p.2.card - 2) - M) := by
        rw [← pow_add, Nat.add_sub_of_le hexp]
      rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero M hε0), one_mul]
    calc (ε ^ M)⁻¹ * (wM j * ((ε ^ (M + 1)) ^ (p.1.card + p.2.card - 2) * (P_p p).eval (ε * c j)))
        = ((ε ^ M)⁻¹ * (ε ^ (M + 1)) ^ (p.1.card + p.2.card - 2)) * (wM j * (P_p p).eval (ε * c j)) := by ring
      _ = ε ^ ((M + 1) * (p.1.card + p.2.card - 2) - M) * (wM j * (P_p p).eval (ε * c j)) := by rw [hpow]
  have hmain := vandermonde_extract_tendsto hμ Pmain
  have hrem : Tendsto (fun ε : ℝ => ∑ p ∈ PairsGe3, ε ^ ((M + 1) * (p.1.card + p.2.card - 2) - M) *
      ∑ j : Fin (M + 1), wM j * (P_p p).eval (ε * c j)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    have hsum : Tendsto (fun ε : ℝ => ∑ p ∈ PairsGe3, ε ^ ((M + 1) * (p.1.card + p.2.card - 2) - M) *
        ∑ j : Fin (M + 1), wM j * (P_p p).eval (ε * c j)) (𝓝[Set.Ioi (0 : ℝ)] 0)
        (𝓝 (∑ _p ∈ PairsGe3, (0 : ℝ))) := by
      refine tendsto_finsetSum PairsGe3 fun p hp => ?_
      have hc : 3 ≤ p.1.card + p.2.card := (mem_filter.mp hp).2
      have hpos : 1 ≤ (M + 1) * (p.1.card + p.2.card - 2) - M := by
        have : M + 1 ≤ (M + 1) * (p.1.card + p.2.card - 2) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact vandermonde_higher_tendsto hpos c wM (P_p p)
    simpa using hsum
  have hlim := hmain.add hrem
  rw [add_zero] at hlim
  exact hlim.congr' (heq.mono fun _ h => h.symm)

/-- Lemma `lem:primitives`(d): for `d ≥ 2`, `[t^M](C(d, 2) U(t)^{d-2} V(t)^2)` has real
symmetric border rank at most `3 * (M + 1)`. -/
theorem primitive_d {α : Type*} (d M : ℕ) (_hd : 2 ≤ d) (U V : α → Polynomial ℝ) :
    symBorderRank ℝ (polyQuadDerivCoeff d M U V) ≤ ((3 * (M + 1) : ℕ) : ℕ∞) := by
  obtain ⟨c, μ, hμ⟩ := exists_vandermonde_weights M
  let wM : Fin (M + 1) → ℝ := fun j => μ ⟨M, Nat.lt_succ_self M⟩ j
  let A : ℝ → (Fin d → α) → ℝ := fun ε x =>
    let δ := ε ^ (M + 1)
    let fac := fun j => (ε ^ M)⁻¹ * (2 * δ ^ 2)⁻¹ * wM j
    (∑ j : Fin (M + 1), fac j *
      ∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j))) +
    (∑ j : Fin (M + 1), fac j *
      ∏ i : Fin d, ((U (x i)).eval (ε * c j) + (-δ) * (V (x i)).eval (ε * c j))) +
    (∑ j : Fin (M + 1), (-2 * fac j) *
      ∏ i : Fin d, (U (x i)).eval (ε * c j))
  have hWaring : ∀ ε : ℝ, HasWaringRankLe (3 * (M + 1)) (A ε) := by
    intro ε
    let δ := ε ^ (M + 1)
    let fac := fun j => (ε ^ M)⁻¹ * (2 * δ ^ 2)⁻¹ * wM j
    have h1 : HasWaringRankLe (M + 1) (fun x : Fin d → α => ∑ j : Fin (M + 1), fac j *
        ∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j))) :=
      ⟨fac, fun j a => (U a).eval (ε * c j) + δ * (V a).eval (ε * c j), fun _ => rfl⟩
    have h2 : HasWaringRankLe (M + 1) (fun x : Fin d → α => ∑ j : Fin (M + 1), fac j *
        ∏ i : Fin d, ((U (x i)).eval (ε * c j) + (-δ) * (V (x i)).eval (ε * c j))) :=
      ⟨fac, fun j a => (U a).eval (ε * c j) + (-δ) * (V a).eval (ε * c j), fun _ => rfl⟩
    have h3 : HasWaringRankLe (M + 1) (fun x : Fin d → α => ∑ j : Fin (M + 1), (-2 * fac j) *
        ∏ i : Fin d, (U (x i)).eval (ε * c j)) :=
      ⟨fun j => -2 * fac j, fun j a => (U a).eval (ε * c j), fun _ => rfl⟩
    have hadd := (h1.add h2).add h3
    rwa [show M + 1 + (M + 1) + (M + 1) = 3 * (M + 1) by omega] at hadd
  have hne : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  refine (tendsto_hasSymBorderRankLe (l := 𝓝[Set.Ioi (0 : ℝ)] 0)
    (Eventually.of_forall hWaring) ?_).symBorderRank_le
  rw [tendsto_pi_nhds]
  intro x
  let P_t : Finset (Fin d) → Polynomial ℝ := fun t =>
    (∏ i ∈ t, V (x i)) * ∏ i ∈ univ \ t, U (x i)
  let Pmain : Polynomial ℝ := ∑ S ∈ (univ : Finset (Fin d)).powersetCard 2, P_t S
  let Seven : Finset (Finset (Fin d)) :=
    (univ : Finset (Fin d)).powerset.filter (fun t => 4 ≤ t.card ∧ Even t.card)
  have heq : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0,
      A ε x =
        (ε ^ M)⁻¹ * ∑ j : Fin (M + 1), wM j * Pmain.eval (ε * c j) +
        ∑ t ∈ Seven, ε ^ ((M + 1) * (t.card - 2) - M) *
          ∑ j : Fin (M + 1), wM j * (P_t t).eval (ε * c j) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε
    let δ := ε ^ (M + 1)
    have hδ0 : δ ≠ 0 := pow_ne_zero (M + 1) hε0
    have hpoint : ∀ j : Fin (M + 1),
        (2 * δ ^ 2)⁻¹ *
          ((∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j))) +
           (∏ i : Fin d, ((U (x i)).eval (ε * c j) + (-δ) * (V (x i)).eval (ε * c j))) -
           2 * (∏ i : Fin d, (U (x i)).eval (ε * c j))) =
        Pmain.eval (ε * c j) + ∑ t ∈ Seven, δ ^ (t.card - 2) * (P_t t).eval (ε * c j) := by
      intro j
      rw [prod_add_scaled univ (fun i => (U (x i)).eval (ε * c j))
            (fun i => (V (x i)).eval (ε * c j)) δ,
          prod_add_scaled univ (fun i => (U (x i)).eval (ε * c j))
            (fun i => (V (x i)).eval (ε * c j)) (-δ)]
      have hterm : (∑ t ∈ (univ : Finset (Fin d)).powerset,
            δ ^ t.card * (∏ i ∈ t, (V (x i)).eval (ε * c j)) *
              (∏ i ∈ univ \ t, (U (x i)).eval (ε * c j))) +
          (∑ t ∈ (univ : Finset (Fin d)).powerset,
            (-δ) ^ t.card * (∏ i ∈ t, (V (x i)).eval (ε * c j)) *
              (∏ i ∈ univ \ t, (U (x i)).eval (ε * c j))) -
          2 * (∏ i : Fin d, (U (x i)).eval (ε * c j)) =
          ∑ t ∈ (univ : Finset (Fin d)).powerset,
            (if t = ∅ then 0 else if Even t.card then 2 * δ ^ t.card * (P_t t).eval (ε * c j) else 0) := by
        rw [← Finset.sum_add_distrib]
        have hpart : (univ : Finset (Fin d)).powerset =
            insert ∅ ((univ : Finset (Fin d)).powerset.filter (fun t => t ≠ ∅)) := by
          ext t; by_cases h : t = ∅ <;> simp [h]
        rw [hpart, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [card_empty, pow_zero, one_mul, prod_empty, sdiff_empty, ↓reduceIte, zero_add]
        have hcancel : ∀ a b : ℝ, (a + a + b) - 2 * a = b := by intros; ring
        rw [hcancel]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne0 : t ≠ ∅ := (mem_filter.mp ht).2
        rw [if_neg hne0]
        simp only [P_t, Polynomial.eval_mul, Polynomial.eval_prod]
        by_cases hev : Even t.card
        · rw [if_pos hev, Even.neg_pow hev]; ring
        · rw [if_neg hev, (Nat.not_even_iff_odd.mp hev).neg_pow]; ring
      rw [hterm]
      have hsplit : ∑ t ∈ (univ : Finset (Fin d)).powerset,
            (if t = ∅ then (0 : ℝ) else if Even t.card then 2 * δ ^ t.card * (P_t t).eval (ε * c j) else 0) =
          (∑ t ∈ (univ : Finset (Fin d)).powersetCard 2, 2 * δ ^ 2 * (P_t t).eval (ε * c j)) +
          (∑ t ∈ Seven, 2 * δ ^ t.card * (P_t t).eval (ε * c j)) := by
        have hsub : (univ : Finset (Fin d)).powersetCard 2 ∪ Seven ⊆ (univ : Finset (Fin d)).powerset := by
          intro t ht
          simp only [mem_union, mem_powersetCard, Seven, mem_filter] at ht
          rcases ht with ⟨h, _⟩ | ⟨h, _⟩
          · exact mem_powerset.mpr h
          · exact h
        have hdisj : Disjoint ((univ : Finset (Fin d)).powersetCard 2) Seven := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          have h1 := (mem_powersetCard.mp ht1).2
          have h2 := (mem_filter.mp ht2).2.1
          omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun t ht => ?_
            have h2 : t.card = 2 := (mem_powersetCard.mp ht).2
            have hne0 : t ≠ ∅ := by intro h; rw [h] at h2; simp at h2
            rw [if_neg hne0, if_pos (by rw [h2]; exact even_two), h2]
          · refine Finset.sum_congr rfl fun t ht => ?_
            have ⟨h4, hev⟩ := (mem_filter.mp ht).2
            have hne0 : t ≠ ∅ := by intro h; rw [h] at h4; simp at h4
            rw [if_neg hne0, if_pos hev]
        · intro t _ hnot
          by_cases h0 : t = ∅
          · simp [h0]
          · rw [if_neg h0]
            by_cases hev : Even t.card
            · exfalso
              apply hnot
              have hpos : 1 ≤ t.card := Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr h0)
              obtain ⟨k, hk⟩ := hev
              have hcases : t.card = 2 ∨ 4 ≤ t.card := by omega
              rcases hcases with h2 | h4
              · exact mem_union_left _ (mem_powersetCard.mpr ⟨subset_univ _, h2⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h4, ⟨k, hk⟩⟩)
            · simp [hev]
      rw [hsplit, mul_add]
      congr 1
      · simp only [Pmain, Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have h2d : 2 * δ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hδ0)
        rw [← mul_assoc, inv_mul_cancel₀ h2d, one_mul]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have h4 : 4 ≤ t.card := (mem_filter.mp ht).2.1
        have hpow : δ ^ t.card = δ ^ 2 * δ ^ (t.card - 2) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ t.card)]
        have h2d : 2 * δ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hδ0)
        calc (2 * δ ^ 2)⁻¹ * (2 * δ ^ t.card * (P_t t).eval (ε * c j))
            = ((2 * δ ^ 2)⁻¹ * (2 * δ ^ 2)) * (δ ^ (t.card - 2) * (P_t t).eval (ε * c j)) := by
              rw [hpow]; ring
          _ = δ ^ (t.card - 2) * (P_t t).eval (ε * c j) := by rw [inv_mul_cancel₀ h2d, one_mul]
    have hA : A ε x = (ε ^ M)⁻¹ * ∑ j : Fin (M + 1), wM j *
        ((2 * δ ^ 2)⁻¹ *
          ((∏ i : Fin d, ((U (x i)).eval (ε * c j) + δ * (V (x i)).eval (ε * c j))) +
           (∏ i : Fin d, ((U (x i)).eval (ε * c j) + (-δ) * (V (x i)).eval (ε * c j))) -
           2 * (∏ i : Fin d, (U (x i)).eval (ε * c j)))) := by
      simp only [A, δ]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hA]
    simp_rw [hpoint, mul_add, Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4 : 4 ≤ t.card := (mem_filter.mp ht).2.1
    have hexp : M ≤ (M + 1) * (t.card - 2) :=
      (Nat.le_succ M).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hpow : (ε ^ M)⁻¹ * δ ^ (t.card - 2) = ε ^ ((M + 1) * (t.card - 2) - M) := by
      dsimp only [δ]
      rw [← pow_mul]
      have hsplit : ε ^ ((M + 1) * (t.card - 2)) = ε ^ M * ε ^ ((M + 1) * (t.card - 2) - M) := by
        rw [← pow_add, Nat.add_sub_of_le hexp]
      rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero M hε0), one_mul]
    calc (ε ^ M)⁻¹ * (wM j * (δ ^ (t.card - 2) * (P_t t).eval (ε * c j)))
        = ((ε ^ M)⁻¹ * δ ^ (t.card - 2)) * (wM j * (P_t t).eval (ε * c j)) := by ring
      _ = ε ^ ((M + 1) * (t.card - 2) - M) * (wM j * (P_t t).eval (ε * c j)) := by rw [hpow]
  have hmain := vandermonde_extract_tendsto hμ Pmain
  have hrem : Tendsto (fun ε : ℝ => ∑ t ∈ Seven, ε ^ ((M + 1) * (t.card - 2) - M) *
      ∑ j : Fin (M + 1), wM j * (P_t t).eval (ε * c j)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    have hsum : Tendsto (fun ε : ℝ => ∑ t ∈ Seven, ε ^ ((M + 1) * (t.card - 2) - M) *
        ∑ j : Fin (M + 1), wM j * (P_t t).eval (ε * c j)) (𝓝[Set.Ioi (0 : ℝ)] 0)
        (𝓝 (∑ _t ∈ Seven, (0 : ℝ))) := by
      refine tendsto_finsetSum Seven fun t ht => ?_
      have h4 : 4 ≤ t.card := (mem_filter.mp ht).2.1
      have hpos : 1 ≤ (M + 1) * (t.card - 2) - M := by
        have : 2 * (M + 1) ≤ (M + 1) * (t.card - 2) := by
          rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      exact vandermonde_higher_tendsto hpos c wM (P_t t)
    simpa using hsum
  have hlim := hmain.add hrem
  rw [add_zero] at hlim
  exact hlim.congr' (heq.mono fun _ h => h.symm)

end Primitives

/-! ## Section 4.1 (cont.): Complete border-rank table at `R = 2` (`thm:r2-border`) -/

section R2Border

/-- Exact border rank of `T_{d, 2}` for `d ≥ 1` (Table `tab:r2-border`). -/
def r2BorderRankValue (d : ℕ) : ℕ :=
  if d = 1 then 1
  else if d ≤ 4 then 3
  else if d = 5 then 4
  else 5

private lemma borderRank_pos_of_ne_zero {F : Type*} [CommSemiring F] [TopologicalSpace F]
    [T1Space F] {d : ℕ} {ι : Fin d → Type*} {T : ((i : Fin d) → ι i) → F} (hT : T ≠ 0) :
    (1 : ℕ∞) ≤ borderRank F T := by
  refine le_iInf fun r => le_iInf fun hr => ?_
  by_cases hr0 : r = 0
  · subst hr0
    exfalso
    have hsub : { A : ((i : Fin d) → ι i) → F | HasCPRankLe 0 A } ⊆ {0} := by
      intro A hA
      rcases hA with ⟨_, _, hA⟩
      funext x
      simpa using hA x
    have hcl : T ∈ ({0} : Set (((i : Fin d) → ι i) → F)) :=
      closure_minimal hsub isClosed_singleton hr
    exact hT hcl
  · exact_mod_cast (show 1 ≤ r by omega)

private lemma polyDerivCoeff_C_tip (d R : ℕ) (hR : 1 ≤ R) :
    polyDerivCoeff d 0
      (fun a : Fin (R + 1) => Polynomial.C (if a.val = 0 then (1 : ℝ) else 0))
      (fun a : Fin (R + 1) => Polynomial.C (if a.val = R then (1 : ℝ) else 0)) =
    fun x : Fin d → Fin (R + 1) =>
      if ∃ i : Fin d, (x i).val = R ∧ ∀ j : Fin d, j ≠ i → (x j).val = 0 then (1 : ℝ) else 0 := by
  funext x
  simp only [polyDerivCoeff, Polynomial.finsetSum_coeff, ← map_prod Polynomial.C,
    ← map_mul Polynomial.C, Polynomial.coeff_C_zero]
  by_cases hex : ∃ i : Fin d, (x i).val = R ∧ ∀ j : Fin d, j ≠ i → (x j).val = 0
  · rw [if_pos hex]
    obtain ⟨i₀, hi₀, hrest⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · rw [if_pos hi₀, one_mul]
      exact Finset.prod_eq_one fun j hj => if_pos (hrest j (mem_erase.mp hj).1)
    · intro j _ hji
      have hj0 : (x j).val = 0 := hrest j hji
      rw [if_neg (by omega), zero_mul]
    · intro h; exact (h (mem_univ _)).elim
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : (x i).val = R
    · have hnot : ¬ ∀ j : Fin d, j ≠ i → (x j).val = 0 := fun hall => hex ⟨i, hi, hall⟩
      push Not at hnot
      obtain ⟨j, hji, hj0⟩ := hnot
      rw [Finset.prod_eq_zero (mem_erase.mpr ⟨hji, mem_univ j⟩) (if_neg hj0), mul_zero]
    · rw [if_neg hi, zero_mul]

private lemma r2_ub_2_to_4 {d : ℕ} (hd : d ≤ 4) :
    symBorderRank ℝ (ballTensor ℝ d 2) ≤ (3 : ℕ∞) := by
  rw [symBorderRank_ballTensor_eq_redBallTensor]
  let T1 : (Fin d → Fin 3) → ℝ := fun x => ∏ i : Fin d, (if (x i).val ≤ 1 then (1 : ℝ) else 0)
  let U0 : Fin 3 → Polynomial ℝ := fun a => Polynomial.C (if a.val = 0 then (1 : ℝ) else 0)
  let V2 : Fin 3 → Polynomial ℝ := fun a => Polynomial.C (if a.val = 2 then (1 : ℝ) else 0)
  let T2 : (Fin d → Fin 3) → ℝ := polyDerivCoeff d 0 U0 V2
  have heq : redBallTensor ℝ d 2 = T1 + T2 := by
    funext x
    simp only [Pi.add_apply, redBallTensor, T1, T2, U0, V2,
      congrFun (polyDerivCoeff_C_tip d 2 (by omega)) x, show (2 : ℕ) ^ 2 = 4 from rfl]
    by_cases hle1 : ∀ i : Fin d, (x i).val ≤ 1
    · have hsum : ∑ i : Fin d, (x i).val ^ 2 ≤ 4 := by
        calc ∑ i : Fin d, (x i).val ^ 2 ≤ ∑ _i : Fin d, 1 :=
              Finset.sum_le_sum fun i _ => by have := hle1 i; nlinarith
          _ = d := by simp
          _ ≤ 4 := hd
      have hno2 : ¬ ∃ i : Fin d, (x i).val = 2 ∧ ∀ j : Fin d, j ≠ i → (x j).val = 0 := by
        rintro ⟨i, hi, _⟩; have := hle1 i; omega
      rw [if_pos hsum, if_neg hno2, add_zero]
      exact (Finset.prod_eq_one fun i _ => if_pos (hle1 i)).symm
    · push Not at hle1
      obtain ⟨i₀, hi₀⟩ := hle1
      have hi₀2 : (x i₀).val = 2 := by have := (x i₀).isLt; omega
      have hT1 : (∏ i : Fin d, if (x i).val ≤ 1 then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) (if_neg (by omega))
      rw [hT1, zero_add]
      by_cases hrest : ∀ j : Fin d, j ≠ i₀ → (x j).val = 0
      · have hsum : ∑ i : Fin d, (x i).val ^ 2 ≤ 4 := by
          rw [Finset.sum_eq_single i₀]
          · rw [hi₀2]; norm_num
          · intro j _ hji; rw [hrest j hji]; norm_num
          · intro h; exact (h (mem_univ _)).elim
        rw [if_pos hsum, if_pos ⟨i₀, hi₀2, hrest⟩]
      · push Not at hrest
        obtain ⟨j₀, hj₀ne, hj₀pos⟩ := hrest
        have hsum : ¬ ∑ i : Fin d, (x i).val ^ 2 ≤ 4 := by
          have hpair : (x i₀).val ^ 2 + (x j₀).val ^ 2 ≤ ∑ i : Fin d, (x i).val ^ 2 := by
            have := Finset.sum_le_sum_of_subset (f := fun i : Fin d => (x i).val ^ 2)
              (show ({i₀, j₀} : Finset (Fin d)) ⊆ univ from subset_univ _)
            rwa [Finset.sum_pair hj₀ne.symm] at this
          have hj1 : 1 ≤ (x j₀).val := by omega
          have : 1 ≤ (x j₀).val ^ 2 := by nlinarith
          rw [hi₀2] at hpair; omega
        have hno2 : ¬ ∃ i : Fin d, (x i).val = 2 ∧ ∀ j : Fin d, j ≠ i → (x j).val = 0 := by
          rintro ⟨i, hi, hall⟩
          by_cases h : i = i₀
          · subst h; exact hj₀pos (hall j₀ hj₀ne)
          · have := hall i₀ (Ne.symm h); omega
        rw [if_neg hsum, if_neg hno2]
  rw [heq]
  have h1 : symBorderRank ℝ T1 ≤ (1 : ℕ∞) :=
    (HasWaringRankLe.hasSymBorderRankLe
      ⟨fun _ => 1, fun _ a => if a.val ≤ 1 then (1 : ℝ) else 0, fun _ => by simp [T1]⟩).symBorderRank_le
  have h2 : symBorderRank ℝ T2 ≤ (2 : ℕ∞) := by
    simpa using primitive_b_deriv d 0 U0 V2
  exact (symBorderRank_add_le ℝ T1 T2).trans (add_le_add h1 h2)

private lemma r2_ub_5 : symBorderRank ℝ (ballTensor ℝ 5 2) ≤ (4 : ℕ∞) := by
  rw [symBorderRank_ballTensor_eq_redBallTensor]
  let T1 : (Fin 5 → Fin 3) → ℝ := fun x =>
    (∏ i : Fin 5, if (x i).val ≤ 1 then (1 : ℝ) else 0) -
    (∏ i : Fin 5, if (x i).val = 1 then (1 : ℝ) else 0)
  let U0 : Fin 3 → Polynomial ℝ := fun a => Polynomial.C (if a.val = 0 then (1 : ℝ) else 0)
  let V2 : Fin 3 → Polynomial ℝ := fun a => Polynomial.C (if a.val = 2 then (1 : ℝ) else 0)
  let T2 : (Fin 5 → Fin 3) → ℝ := polyDerivCoeff 5 0 U0 V2
  have heq : redBallTensor ℝ 5 2 = T1 + T2 := by
    funext x
    simp only [Pi.add_apply, redBallTensor, T1, T2, U0, V2,
      congrFun (polyDerivCoeff_C_tip 5 2 (by omega)) x, show (2 : ℕ) ^ 2 = 4 from rfl]
    by_cases hle1 : ∀ i : Fin 5, (x i).val ≤ 1
    · have hno2 : ¬ ∃ i : Fin 5, (x i).val = 2 ∧ ∀ j : Fin 5, j ≠ i → (x j).val = 0 := by
        rintro ⟨i, hi, _⟩; have := hle1 i; omega
      rw [if_neg hno2, add_zero, Finset.prod_eq_one fun i _ => if_pos (hle1 i)]
      by_cases hall1 : ∀ i : Fin 5, (x i).val = 1
      · have hsum : ¬ ∑ i : Fin 5, (x i).val ^ 2 ≤ 4 := by
          have : ∑ i : Fin 5, (x i).val ^ 2 = 5 := by simp [hall1]
          omega
        rw [if_neg hsum, Finset.prod_eq_one fun i _ => if_pos (hall1 i), sub_self]
      · push Not at hall1
        obtain ⟨i₀, hi₀⟩ := hall1
        have hi₀0 : (x i₀).val = 0 := by have := hle1 i₀; omega
        have hsum : ∑ i : Fin 5, (x i).val ^ 2 ≤ 4 := by
          rw [← Finset.add_sum_erase _ _ (mem_univ i₀), hi₀0, zero_pow two_ne_zero, zero_add]
          calc ∑ i ∈ univ.erase i₀, (x i).val ^ 2
              ≤ ∑ _i ∈ univ.erase i₀, 1 :=
                Finset.sum_le_sum fun i _ => by have := hle1 i; nlinarith
            _ = 4 := by simp
        rw [if_pos hsum, Finset.prod_eq_zero (mem_univ i₀) (if_neg hi₀), sub_zero]
    · push Not at hle1
      obtain ⟨i₀, hi₀⟩ := hle1
      have hi₀2 : (x i₀).val = 2 := by have := (x i₀).isLt; omega
      have hp1 : (∏ i : Fin 5, if (x i).val ≤ 1 then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) (if_neg (by omega))
      have hp2 : (∏ i : Fin 5, if (x i).val = 1 then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) (if_neg (by omega))
      rw [hp1, hp2, sub_self, zero_add]
      by_cases hrest : ∀ j : Fin 5, j ≠ i₀ → (x j).val = 0
      · have hsum : ∑ i : Fin 5, (x i).val ^ 2 ≤ 4 := by
          rw [Finset.sum_eq_single i₀]
          · rw [hi₀2]; norm_num
          · intro j _ hji; rw [hrest j hji]; norm_num
          · intro h; exact (h (mem_univ _)).elim
        rw [if_pos hsum, if_pos ⟨i₀, hi₀2, hrest⟩]
      · push Not at hrest
        obtain ⟨j₀, hj₀ne, hj₀pos⟩ := hrest
        have hsum : ¬ ∑ i : Fin 5, (x i).val ^ 2 ≤ 4 := by
          have hpair : (x i₀).val ^ 2 + (x j₀).val ^ 2 ≤ ∑ i : Fin 5, (x i).val ^ 2 := by
            have := Finset.sum_le_sum_of_subset (f := fun i : Fin 5 => (x i).val ^ 2)
              (show ({i₀, j₀} : Finset (Fin 5)) ⊆ univ from subset_univ _)
            rwa [Finset.sum_pair hj₀ne.symm] at this
          have hj1 : 1 ≤ (x j₀).val := by omega
          have : 1 ≤ (x j₀).val ^ 2 := by nlinarith
          rw [hi₀2] at hpair; omega
        have hno2 : ¬ ∃ i : Fin 5, (x i).val = 2 ∧ ∀ j : Fin 5, j ≠ i → (x j).val = 0 := by
          rintro ⟨i, hi, hall⟩
          by_cases h : i = i₀
          · subst h; exact hj₀pos (hall j₀ hj₀ne)
          · have := hall i₀ (Ne.symm h); omega
        rw [if_neg hsum, if_neg hno2]
  rw [heq]
  have h1 : symBorderRank ℝ T1 ≤ (2 : ℕ∞) := by
    have hw : HasWaringRankLe 2 T1 :=
      ⟨![1, -1], ![fun a => if a.val ≤ 1 then (1 : ℝ) else 0, fun a => if a.val = 1 then 1 else 0],
        fun x => by simp [T1, Fin.sum_univ_two, sub_eq_add_neg]⟩
    exact hw.hasSymBorderRankLe.symBorderRank_le
  have h2 : symBorderRank ℝ T2 ≤ (2 : ℕ∞) := by
    simpa using primitive_b_deriv 5 0 U0 V2
  exact (symBorderRank_add_le ℝ T1 T2).trans (add_le_add h1 h2)

/-- Theorem `thm:r2-border` and Table `tab:r2-border`: for every dimension `d ≥ 1`, all four
border ranks of `T_{d, 2}` coincide and equal `1` (`d = 1`), `3` (`d ∈ {2, 3, 4}`), `4` (`d = 5`),
or `5` (`d ≥ 6`). -/
theorem r2_borderRank_eq {d : ℕ} (hd : 1 ≤ d) :
    borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ d 2) = (r2BorderRankValue d : ℕ∞) ∧
    borderRank ℝ (ballTensor ℝ d 2) = (r2BorderRankValue d : ℕ∞) ∧
    symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ d 2) = (r2BorderRankValue d : ℕ∞) ∧
    symBorderRank ℝ (ballTensor ℝ d 2) = (r2BorderRankValue d : ℕ∞) := by
  by_cases hd1 : d = 1
  · subst hd1
    have hval : r2BorderRankValue 1 = 1 := rfl
    rw [hval]
    refine border_chain_eq ?_ ?_
    · refine borderRank_pos_of_ne_zero fun h => ?_
      have h0 := congrFun h (fun _ => Box.zero 2)
      simp [ballTensor] at h0
    · rw [symBorderRank_ballTensor_eq_redBallTensor]
      have hw : HasWaringRankLe 1 (redBallTensor ℝ 1 2) := by
        refine ⟨fun _ => 1, fun _ _ => 1, fun x => ?_⟩
        have hx : (x 0).val ^ 2 ≤ 4 := by have := (x 0).isLt; nlinarith
        simp [redBallTensor, hx]
      exact hw.hasSymBorderRankLe.symBorderRank_le
  · by_cases hd4 : d ≤ 4
    · have hval : r2BorderRankValue d = 3 := by simp [r2BorderRankValue, hd1, hd4]
      rw [hval]
      refine border_chain_eq ?_ (r2_ub_2_to_4 hd4)
      rw [ofReal_comp_ballTensor]
      have hflat := cutFlatteningRank_le_borderRank ℂ (by omega : 1 ≤ d) (ballTensor ℂ d 2)
      refine le_trans ?_ hflat
      have h3 : cutFlatteningRank ℂ (by omega : 1 ≤ d) (ballTensor ℂ d 2) = 3 := by
        have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [nested_flatteningRank]; decide
        · rw [nested_flatteningRank]; decide
        · exact cutFlatteningRank_one_of_four_le ℂ (le_refl 4) 2
      exact_mod_cast h3.ge
    · by_cases hd5 : d = 5
      · subst hd5
        have hval : r2BorderRankValue 5 = 4 := rfl
        rw [hval]
        refine border_chain_eq ?_ r2_ub_5
        rw [ofReal_comp_ballTensor]
        have hflat := cutFlatteningRank_le_borderRank ℂ (by omega : 2 ≤ 5) (ballTensor ℂ 5 2)
        refine le_trans ?_ hflat
        have h4 : cutFlatteningRank ℂ (by omega : 2 ≤ 5) (ballTensor ℂ 5 2) = 4 := by
          rw [nested_flatteningRank]; decide
        exact_mod_cast h4.ge
      · have hd6 : 6 ≤ d := by omega
        have hval : r2BorderRankValue d = 5 := by simp [r2BorderRankValue, hd1, hd4, hd5]
        rw [hval]
        refine border_chain_eq ?_ (by simpa using (symBorderRank_ballTensor_le d 2).2.2)
        rw [ofReal_comp_ballTensor]
        have hflat := cutFlatteningRank_le_borderRank ℂ (by omega : 3 ≤ d) (ballTensor ℂ d 2)
        refine le_trans ?_ hflat
        have h5 : cutFlatteningRank ℂ (by omega : 3 ≤ d) (ballTensor ℂ d 2) = 5 := by
          by_cases h6 : d = 6
          · subst h6
            rw [cutFlatteningRank_three_six ℂ 2, gapCount_sum_formula]; decide
          · rw [cutFlatteningRank_three_of_seven_le ℂ (by omega) 2, gapCount_sum_formula]; decide
        exact_mod_cast h5.ge

end R2Border

/-! ## Section 4.2: Mod-4 ball identities (`lem:mod4-ball`), mod-8 sphere recursions (`lem:mod8-sphere`),
and sharpness of `d = 7` (`thm:sharpness-d7`) -/

section Mod4AndMod8

/-! ### Disjoint-predicate monomial evaluation helpers -/

private lemma prod_ite_monomial {ι α : Type*} [DecidableEq ι] (s : Finset ι)
    (p : α → Prop) [DecidablePred p] (e : α → ℕ) (x : ι → α) :
    (∏ i ∈ s, if p (x i) then Polynomial.monomial (e (x i)) (1 : ℝ) else 0) =
      if ∀ i ∈ s, p (x i) then Polynomial.monomial (∑ i ∈ s, e (x i)) (1 : ℝ) else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, ih]
    by_cases ha : p (x a)
    · rw [if_pos ha]
      by_cases hs : ∀ i ∈ s, p (x i)
      · have hall : ∀ i ∈ Finset.cons a s has, p (x i) := by
          intro i hi
          rcases Finset.mem_cons.mp hi with rfl | hi'
          · exact ha
          · exact hs i hi'
        rw [if_pos hs, if_pos hall, Polynomial.monomial_mul_monomial, one_mul, Finset.sum_cons]
      · have hnot : ¬ ∀ i ∈ Finset.cons a s has, p (x i) := fun h =>
          hs fun i hi => h i (Finset.mem_cons_of_mem hi)
        rw [if_neg hs, if_neg hnot, mul_zero]
    · have hnot : ¬ ∀ i ∈ Finset.cons a s has, p (x i) := fun h =>
        ha (h a (Finset.mem_cons_self a s))
      rw [if_neg ha, if_neg hnot, zero_mul]

private lemma polyPowerCoeff_ite_monomial {α : Type*} (d M : ℕ)
    (p : α → Prop) [DecidablePred p] (e : α → ℕ) (x : Fin d → α) :
    polyPowerCoeff d M (fun a => if p a then Polynomial.monomial (e a) (1 : ℝ) else 0) x =
      if (∀ i : Fin d, p (x i)) ∧ ∑ i : Fin d, e (x i) = M then 1 else 0 := by
  simp only [polyPowerCoeff, prod_ite_monomial, mem_univ, forall_true_left]
  by_cases hp : ∀ i : Fin d, p (x i)
  · rw [if_pos hp, Polynomial.coeff_monomial]
    by_cases he : ∑ i : Fin d, e (x i) = M
    · rw [if_pos he, if_pos ⟨hp, he⟩]
    · rw [if_neg he, if_neg (by tauto)]
  · rw [if_neg hp, Polynomial.coeff_zero, if_neg (by tauto)]

private lemma polyPowerCoeffLe_ite_monomial {α : Type*} (d M : ℕ)
    (p : α → Prop) [DecidablePred p] (e : α → ℕ) (x : Fin d → α) :
    polyPowerCoeffLe d M (fun a => if p a then Polynomial.monomial (e a) (1 : ℝ) else 0) x =
      if (∀ i : Fin d, p (x i)) ∧ ∑ i : Fin d, e (x i) ≤ M then 1 else 0 := by
  simp only [polyPowerCoeffLe, prod_ite_monomial, mem_univ, forall_true_left]
  by_cases hp : ∀ i : Fin d, p (x i)
  · rw [if_pos hp]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hle : ∑ i : Fin d, e (x i) ≤ M
    · rw [if_pos ⟨hp, hle⟩]
      rw [Finset.sum_eq_single (⟨∑ i : Fin d, e (x i), Nat.lt_succ_of_le hle⟩ : Fin (M + 1))]
      · simp
      · intro n _ hn
        have hne : ∑ i : Fin d, e (x i) ≠ n.val := fun h => hn (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (mem_univ _)).elim
    · rw [if_neg (by tauto)]
      refine Finset.sum_eq_zero fun n _ => ?_
      have hne : ∑ i : Fin d, e (x i) ≠ n.val := by omega
      simp [hne]
  · rw [if_neg hp, if_neg (by tauto)]
    simp

private lemma polyDerivCoeff_ite_monomial {α : Type*} (d M : ℕ)
    (pU pV : α → Prop) [DecidablePred pU] [DecidablePred pV]
    (hdisj : ∀ a, ¬ (pU a ∧ pV a)) (eU eV : α → ℕ) (x : Fin d → α) :
    polyDerivCoeff d M
      (fun a => if pU a then Polynomial.monomial (eU a) (1 : ℝ) else 0)
      (fun a => if pV a then Polynomial.monomial (eV a) (1 : ℝ) else 0) x =
    if (∃ i : Fin d, pV (x i) ∧ ∀ j : Fin d, j ≠ i → pU (x j)) ∧
        ∑ i : Fin d, (if pV (x i) then eV (x i) else eU (x i)) = M then 1 else 0 := by
  simp only [polyDerivCoeff, Polynomial.finsetSum_coeff]
  have hterm : ∀ i : Fin d,
      ((if pV (x i) then Polynomial.monomial (eV (x i)) (1 : ℝ) else 0) *
        ∏ j ∈ univ.erase i, if pU (x j) then Polynomial.monomial (eU (x j)) (1 : ℝ) else 0).coeff M =
      if (pV (x i) ∧ ∀ j : Fin d, j ≠ i → pU (x j)) ∧
          ∑ k : Fin d, (if pV (x k) then eV (x k) else eU (x k)) = M then 1 else 0 := by
    intro i
    rw [prod_ite_monomial]
    by_cases h1 : pV (x i) ∧ ∀ j : Fin d, j ≠ i → pU (x j)
    · have h1' : ∀ j ∈ univ.erase i, pU (x j) := fun j hj => h1.2 j (mem_erase.mp hj).1
      rw [if_pos h1.1, if_pos h1', Polynomial.monomial_mul_monomial, one_mul, Polynomial.coeff_monomial]
      have hsum : eV (x i) + ∑ j ∈ univ.erase i, eU (x j) =
          ∑ k : Fin d, (if pV (x k) then eV (x k) else eU (x k)) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i), if_pos h1.1]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hnotV : ¬ pV (x j) := fun hv => hdisj (x j) ⟨h1.2 j (mem_erase.mp hj).1, hv⟩
        rw [if_neg hnotV]
      rw [hsum]
      by_cases he : ∑ k : Fin d, (if pV (x k) then eV (x k) else eU (x k)) = M
      · rw [if_pos he, if_pos ⟨h1, he⟩]
      · rw [if_neg he, if_neg (fun h => he h.2)]
    · conv_rhs => rw [if_neg (fun h => h1 h.1)]
      by_cases hi : pV (x i)
      · have hnot : ¬ ∀ j ∈ univ.erase i, pU (x j) := fun hall =>
          h1 ⟨hi, fun j hji => hall j (mem_erase.mpr ⟨hji, mem_univ j⟩)⟩
        rw [if_pos hi, if_neg hnot, mul_zero, Polynomial.coeff_zero]
      · rw [if_neg hi, zero_mul, Polynomial.coeff_zero]
  simp_rw [hterm]
  by_cases hex : ∃ i : Fin d, pV (x i) ∧ ∀ j : Fin d, j ≠ i → pU (x j)
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · by_cases he : ∑ k : Fin d, (if pV (x k) then eV (x k) else eU (x k)) = M
      · rw [if_pos ⟨hi₀, he⟩, if_pos ⟨⟨i₀, hi₀⟩, he⟩]
      · rw [if_neg (fun h => he h.2), if_neg (fun h => he h.2)]
    · intro j _ hji
      have hnot : ¬ pV (x j) := fun hv => hdisj (x j) ⟨hi₀.2 j hji, hv⟩
      rw [if_neg (fun h => hnot h.1.1)]
    · intro h; exact (h (mem_univ _)).elim
  · rw [if_neg (fun h => hex h.1)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ (pV (x i) ∧ ∀ j : Fin d, j ≠ i → pU (x j)) := fun h => hex ⟨i, h⟩
    rw [if_neg (fun h => hnot h.1)]

private lemma polyBilinDerivCoeff_ite_monomial {α : Type*} (d M : ℕ)
    (pU pV pW : α → Prop) [DecidablePred pU] [DecidablePred pV] [DecidablePred pW]
    (hUV : ∀ a, ¬ (pU a ∧ pV a)) (hUW : ∀ a, ¬ (pU a ∧ pW a)) (hVW : ∀ a, ¬ (pV a ∧ pW a))
    (eU eV eW : α → ℕ) (x : Fin d → α) :
    polyBilinDerivCoeff d M
      (fun a => if pU a then Polynomial.monomial (eU a) (1 : ℝ) else 0)
      (fun a => if pV a then Polynomial.monomial (eV a) (1 : ℝ) else 0)
      (fun a => if pW a then Polynomial.monomial (eW a) (1 : ℝ) else 0) x =
    if (∃ i j : Fin d, i ≠ j ∧ pV (x i) ∧ pW (x j) ∧ ∀ k : Fin d, k ≠ i → k ≠ j → pU (x k)) ∧
        ∑ k : Fin d, (if pV (x k) then eV (x k) else if pW (x k) then eW (x k) else eU (x k)) = M
      then 1 else 0 := by
  simp only [polyBilinDerivCoeff, Polynomial.finsetSum_coeff]
  have hterm : ∀ i : Fin d, ∀ j ∈ univ.erase i,
      ((if pV (x i) then Polynomial.monomial (eV (x i)) (1 : ℝ) else 0) *
        (if pW (x j) then Polynomial.monomial (eW (x j)) (1 : ℝ) else 0) *
        ∏ k ∈ (univ.erase i).erase j, if pU (x k) then Polynomial.monomial (eU (x k)) (1 : ℝ) else 0).coeff M =
      if (pV (x i) ∧ pW (x j) ∧ ∀ k : Fin d, k ≠ i → k ≠ j → pU (x k)) ∧
          ∑ k : Fin d, (if pV (x k) then eV (x k) else if pW (x k) then eW (x k) else eU (x k)) = M
        then 1 else 0 := by
    intro i j hj
    have hji : j ≠ i := (mem_erase.mp hj).1
    rw [prod_ite_monomial]
    by_cases h1 : pV (x i) ∧ pW (x j) ∧ ∀ k : Fin d, k ≠ i → k ≠ j → pU (x k)
    · have h1' : ∀ k ∈ (univ.erase i).erase j, pU (x k) := by
        intro k hk
        exact h1.2.2 k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
      rw [if_pos h1.1, if_pos h1.2.1, if_pos h1',
        Polynomial.monomial_mul_monomial, one_mul, Polynomial.monomial_mul_monomial, one_mul,
        Polynomial.coeff_monomial]
      have hsum : eV (x i) + eW (x j) + ∑ k ∈ (univ.erase i).erase j, eU (x k) =
          ∑ k : Fin d, (if pV (x k) then eV (x k) else if pW (x k) then eW (x k) else eU (x k)) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i), if_pos h1.1,
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hji, mem_univ j⟩),
          if_neg (fun hv => hVW (x j) ⟨hv, h1.2.1⟩), if_pos h1.2.1, add_assoc]
        congr 2
        refine Finset.sum_congr rfl fun k hk => ?_
        have hku : pU (x k) := h1' k hk
        rw [if_neg (fun hv => hUV (x k) ⟨hku, hv⟩), if_neg (fun hw => hUW (x k) ⟨hku, hw⟩)]
      rw [hsum]
      by_cases he : ∑ k : Fin d, (if pV (x k) then eV (x k) else if pW (x k) then eW (x k) else eU (x k)) = M
      · rw [if_pos he, if_pos ⟨h1, he⟩]
      · rw [if_neg he, if_neg (fun h => he h.2)]
    · conv_rhs => rw [if_neg (fun h => h1 h.1)]
      by_cases hi : pV (x i)
      · by_cases hjw : pW (x j)
        · have hnot : ¬ ∀ k ∈ (univ.erase i).erase j, pU (x k) := fun hall =>
            h1 ⟨hi, hjw, fun k hki hkj => hall k (mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, mem_univ k⟩⟩)⟩
          rw [if_pos hi, if_pos hjw, if_neg hnot, mul_zero, Polynomial.coeff_zero]
        · rw [if_neg hjw, mul_zero, zero_mul, Polynomial.coeff_zero]
      · rw [if_neg hi, zero_mul, zero_mul, Polynomial.coeff_zero]
  have hinner : ∀ i : Fin d,
      (∑ j ∈ univ.erase i,
        ((if pV (x i) then Polynomial.monomial (eV (x i)) (1 : ℝ) else 0) *
          (if pW (x j) then Polynomial.monomial (eW (x j)) (1 : ℝ) else 0) *
          ∏ k ∈ (univ.erase i).erase j, if pU (x k) then Polynomial.monomial (eU (x k)) (1 : ℝ) else 0).coeff M) =
      ∑ j ∈ univ.erase i,
        if (pV (x i) ∧ pW (x j) ∧ ∀ k : Fin d, k ≠ i → k ≠ j → pU (x k)) ∧
            ∑ k : Fin d, (if pV (x k) then eV (x k) else if pW (x k) then eW (x k) else eU (x k)) = M
          then (1 : ℝ) else 0 :=
    fun i => Finset.sum_congr rfl fun j hj => hterm i j hj
  simp_rw [hinner]
  by_cases hex : ∃ i j : Fin d, i ≠ j ∧ pV (x i) ∧ pW (x j) ∧ ∀ k : Fin d, k ≠ i → k ≠ j → pU (x k)
  · obtain ⟨i₀, j₀, hij, hi₀, hj₀, hrest⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · by_cases he : ∑ k : Fin d, (if pV (x k) then eV (x k) else if pW (x k) then eW (x k) else eU (x k)) = M
        · rw [if_pos ⟨⟨hi₀, hj₀, hrest⟩, he⟩, if_pos ⟨⟨i₀, j₀, hij, hi₀, hj₀, hrest⟩, he⟩]
        · rw [if_neg (fun h => he h.2), if_neg (fun h => he h.2)]
      · intro j hj hjj₀
        have hji₀ : j ≠ i₀ := (mem_erase.mp hj).1
        have hnotW : ¬ pW (x j) := fun hw => hUW (x j) ⟨hrest j hji₀ hjj₀, hw⟩
        rw [if_neg (fun h => hnotW h.1.2.1)]
      · intro h; exact (h (mem_erase.mpr ⟨hij.symm, mem_univ j₀⟩)).elim
    · intro i _ hii₀
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnotV : ¬ pV (x i) := by
        by_cases hij0 : i = j₀
        · subst hij0; exact fun hv => hVW (x i) ⟨hv, hj₀⟩
        · exact fun hv => hUV (x i) ⟨hrest i hii₀ hij0, hv⟩
      rw [if_neg (fun h => hnotV h.1.1)]
    · intro h; exact (h (mem_univ _)).elim
  · rw [if_neg (fun h => hex h.1)]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := (mem_erase.mp hj).1
    have hnot : ¬ (pV (x i) ∧ pW (x j) ∧ ∀ k : Fin d, k ≠ i → k ≠ j → pU (x k)) := fun h =>
      hex ⟨i, j, hji.symm, h⟩
    rw [if_neg (fun h => hnot h.1)]

private lemma polyQuadDerivCoeff_ite_monomial {α : Type*} (d M : ℕ)
    (pU pV : α → Prop) [DecidablePred pU] [DecidablePred pV]
    (hdisj : ∀ a, ¬ (pU a ∧ pV a)) (eU eV : α → ℕ) (x : Fin d → α) :
    polyQuadDerivCoeff d M
      (fun a => if pU a then Polynomial.monomial (eU a) (1 : ℝ) else 0)
      (fun a => if pV a then Polynomial.monomial (eV a) (1 : ℝ) else 0) x =
    if (univ.filter (fun i : Fin d => pV (x i))).card = 2 ∧
        (∀ i : Fin d, pV (x i) ∨ pU (x i)) ∧
        ∑ i : Fin d, (if pV (x i) then eV (x i) else eU (x i)) = M then 1 else 0 := by
  simp only [polyQuadDerivCoeff, Polynomial.finsetSum_coeff]
  let S₀ : Finset (Fin d) := univ.filter (fun i : Fin d => pV (x i))
  have hterm : ∀ S ∈ (univ : Finset (Fin d)).powersetCard 2,
      ((∏ i ∈ S, if pV (x i) then Polynomial.monomial (eV (x i)) (1 : ℝ) else 0) *
        ∏ k ∈ univ \ S, if pU (x k) then Polynomial.monomial (eU (x k)) (1 : ℝ) else 0).coeff M =
      if (S = S₀ ∧ ∀ i : Fin d, pV (x i) ∨ pU (x i)) ∧
          ∑ i : Fin d, (if pV (x i) then eV (x i) else eU (x i)) = M then 1 else 0 := by
    intro S _
    rw [prod_ite_monomial, prod_ite_monomial]
    have hcond : ((∀ i ∈ S, pV (x i)) ∧ (∀ k ∈ univ \ S, pU (x k))) ↔
        (S = S₀ ∧ ∀ i : Fin d, pV (x i) ∨ pU (x i)) := by
      constructor
      · rintro ⟨hSV, hSU⟩
        refine ⟨?_, fun i => by by_cases hi : i ∈ S; exact Or.inl (hSV i hi); exact Or.inr (hSU i (mem_sdiff.mpr ⟨mem_univ i, hi⟩))⟩
        ext i
        simp only [S₀, mem_filter, mem_univ, true_and]
        constructor
        · exact hSV i
        · intro hv
          by_contra hi
          exact hdisj (x i) ⟨hSU i (mem_sdiff.mpr ⟨mem_univ i, hi⟩), hv⟩
      · rintro ⟨rfl, hall⟩
        refine ⟨fun i hi => (mem_filter.mp hi).2, fun k hk => ?_⟩
        have hnotV : ¬ pV (x k) := fun hv => (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ k, hv⟩)
        exact (hall k).resolve_left hnotV
    by_cases h1 : (∀ i ∈ S, pV (x i)) ∧ (∀ k ∈ univ \ S, pU (x k))
    · rw [if_pos h1.1, if_pos h1.2, Polynomial.monomial_mul_monomial, one_mul, Polynomial.coeff_monomial]
      have h1' := hcond.mp h1
      have hsum : (∑ i ∈ S, eV (x i)) + (∑ k ∈ univ \ S, eU (x k)) =
          ∑ i : Fin d, (if pV (x i) then eV (x i) else eU (x i)) := by
        conv_rhs => rw [← Finset.sum_sdiff (subset_univ S), add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => by rw [if_pos (h1.1 i hi)]
        · refine Finset.sum_congr rfl fun k hk => by
            rw [if_neg (fun hv => hdisj (x k) ⟨h1.2 k hk, hv⟩)]
      rw [hsum]
      by_cases he : ∑ i : Fin d, (if pV (x i) then eV (x i) else eU (x i)) = M
      · rw [if_pos he, if_pos ⟨h1', he⟩]
      · rw [if_neg he, if_neg (fun h => he h.2)]
    · have h1' : ¬ (S = S₀ ∧ ∀ i : Fin d, pV (x i) ∨ pU (x i)) := mt hcond.mpr h1
      conv_rhs => rw [if_neg (fun h => h1' h.1)]
      by_cases hSV : ∀ i ∈ S, pV (x i)
      · have hSU : ¬ ∀ k ∈ univ \ S, pU (x k) := fun h => h1 ⟨hSV, h⟩
        rw [if_pos hSV, if_neg hSU, mul_zero, Polynomial.coeff_zero]
      · rw [if_neg hSV, zero_mul, Polynomial.coeff_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hcard : S₀.card = 2
  · have hmem : S₀ ∈ (univ : Finset (Fin d)).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _, hcard⟩
    rw [Finset.sum_eq_single S₀]
    · by_cases hall : (∀ i : Fin d, pV (x i) ∨ pU (x i)) ∧
          ∑ i : Fin d, (if pV (x i) then eV (x i) else eU (x i)) = M
      · rw [if_pos ⟨⟨rfl, hall.1⟩, hall.2⟩, if_pos ⟨hcard, hall.1, hall.2⟩]
      · rw [if_neg (fun h => hall ⟨h.1.2, h.2⟩), if_neg (fun h => hall ⟨h.2.1, h.2.2⟩)]
    · intro S _ hS; rw [if_neg (fun h => hS h.1.1)]
    · intro h; exact (h hmem).elim
  · rw [if_neg (fun h => hcard h.1)]
    refine Finset.sum_eq_zero fun S hS => ?_
    have hne : S ≠ S₀ := by intro h; rw [h] at hS; exact hcard (mem_powersetCard.mp hS).2
    rw [if_neg (fun h => hne h.1.1)]

/-! ### Even/odd coordinate polynomials and sphere border rank -/

/-- Even-coordinate polynomial `E(t) = ∑_{k even} t^{k^2/4} x_k` on `Fin (R + 1)`. -/
noncomputable def evenPoly (R : ℕ) : Fin (R + 1) → Polynomial ℝ :=
  fun a => if Even a.val then Polynomial.monomial (a.val ^ 2 / 4) 1 else 0

/-- Odd-coordinate polynomial `O(t) = ∑_{k odd} t^{(k^2-1)/4} x_k` on `Fin (R + 1)`. -/
noncomputable def oddPoly (R : ℕ) : Fin (R + 1) → Polynomial ℝ :=
  fun a => if Odd a.val then Polynomial.monomial ((a.val ^ 2 - 1) / 4) 1 else 0

/-- `E_+(v) = ∑_{k ≡ 0 (mod 4)} v^{k^2/8} x_k` on `Fin (R + 1)`. -/
noncomputable def evenPlusPoly (R : ℕ) : Fin (R + 1) → Polynomial ℝ :=
  fun a => if a.val % 4 = 0 then Polynomial.monomial (a.val ^ 2 / 8) 1 else 0

/-- `E_-(v) = ∑_{k ≡ 2 (mod 4)} v^{(k^2-4)/8} x_k` on `Fin (R + 1)`. -/
noncomputable def evenMinusPoly (R : ℕ) : Fin (R + 1) → Polynomial ℝ :=
  fun a => if a.val % 4 = 2 then Polynomial.monomial ((a.val ^ 2 - 4) / 8) 1 else 0

/-- `Õ(v) = ∑_{k odd} v^{(k^2-1)/8} x_k` on `Fin (R + 1)`. -/
noncomputable def oddHalfPoly (R : ℕ) : Fin (R + 1) → Polynomial ℝ :=
  fun a => if Odd a.val then Polynomial.monomial ((a.val ^ 2 - 1) / 8) 1 else 0

/-- Even-coordinate sphere tensor `S_{d, q}(x_0, x_2, ..., x_R)` on `Fin (R + 1)`. -/
def evenSphereTensor (d R q : ℕ) : (Fin d → Fin (R + 1)) → ℝ :=
  fun x => if (∀ i : Fin d, Even (x i).val) ∧ ∑ i : Fin d, (x i).val ^ 2 / 4 = q then 1 else 0

/-- The real symmetric border rank `s_d(M) = bR_{S,ℝ}(S_{d,M})` of the lattice sphere indicator
tensor `sphereTensor ℝ d M`. -/
noncomputable def sphereBorderRank (d M : ℕ) : ℕ∞ :=
  symBorderRank ℝ (sphereTensor ℝ d M)

private lemma nat_sq_div4_even {k : ℕ} (hk : Even k) : 4 * (k ^ 2 / 4) = k ^ 2 := by
  obtain ⟨m, rfl⟩ := hk
  have : (m + m) ^ 2 = 4 * (m ^ 2) := by ring
  rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

private lemma nat_sq_div4_odd {k : ℕ} (hk : Odd k) :
    4 * ((k ^ 2 - 1) / 4) + 1 = k ^ 2 ∧ 2 * ((k ^ 2 - 1) / 8) = (k ^ 2 - 1) / 4 := by
  obtain ⟨m, rfl⟩ := hk
  have h1 : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self m).two_dvd
  have h2 : (2 * m + 1) ^ 2 - 1 = 8 * t := by rw [h1, ht]; ring
  constructor
  · have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 4), this]
  · rw [h2, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    omega

private lemma nat_sq_div8_mod4_zero {k : ℕ} (hk : k % 4 = 0) :
    8 * (k ^ 2 / 8) = k ^ 2 ∧ 2 * (k ^ 2 / 8) = k ^ 2 / 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m := ⟨k / 4, by omega⟩
  have h1 : (4 * m) ^ 2 = 8 * (2 * m ^ 2) := by ring
  have h2 : (4 * m) ^ 2 = 4 * (4 * m ^ 2) := by ring
  have hd8 : (4 * m) ^ 2 / 8 = 2 * m ^ 2 := by rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  have hd4 : (4 * m) ^ 2 / 4 = 4 * m ^ 2 := by rw [h2, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  omega

private lemma nat_sq_div8_mod4_two {k : ℕ} (hk : k % 4 = 2) :
    8 * ((k ^ 2 - 4) / 8) + 4 = k ^ 2 ∧ 2 * ((k ^ 2 - 4) / 8) + 1 = k ^ 2 / 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 2 := ⟨k / 4, by omega⟩
  have h1 : (4 * m + 2) ^ 2 = 8 * (2 * m ^ 2 + 2 * m) + 4 := by ring
  have h2 : (4 * m + 2) ^ 2 - 4 = 8 * (2 * m ^ 2 + 2 * m) := by omega
  have h3 : (4 * m + 2) ^ 2 = 4 * (4 * m ^ 2 + 4 * m + 1) := by ring
  have hd8 : ((4 * m + 2) ^ 2 - 4) / 8 = 2 * m ^ 2 + 2 * m := by
    rw [h2, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  have hd4 : (4 * m + 2) ^ 2 / 4 = 4 * m ^ 2 + 4 * m + 1 := by
    rw [h3, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  omega

private lemma card_filter_odd_add_even {d R : ℕ} (x : Fin d → Fin (R + 1)) :
    (univ.filter (fun i : Fin d => Odd (x i).val)).card +
      (univ.filter (fun i : Fin d => Even (x i).val)).card = d := by
  have h := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin d)))
    (p := fun i : Fin d => Odd (x i).val) (f := fun _ => (1 : ℕ))
  simp only [Nat.not_odd_iff_even, Finset.sum_const, smul_eq_mul, mul_one, card_univ,
    Fintype.card_fin] at h
  exact h

private lemma eval_evenPoly_pow (d R M : ℕ) (x : Fin d → Fin (R + 1)) :
    polyPowerCoeff d M (evenPoly R) x =
      if (∀ i : Fin d, Even (x i).val) ∧ ∑ i : Fin d, (x i).val ^ 2 / 4 = M then 1 else 0 := by
  unfold evenPoly; exact polyPowerCoeff_ite_monomial d M (fun a : Fin (R + 1) => Even a.val) (fun a => a.val ^ 2 / 4) x

private lemma eval_oddPoly_pow (d R M : ℕ) (x : Fin d → Fin (R + 1)) :
    polyPowerCoeff d M (oddPoly R) x =
      if (∀ i : Fin d, Odd (x i).val) ∧ ∑ i : Fin d, ((x i).val ^ 2 - 1) / 4 = M then 1 else 0 := by
  unfold oddPoly; exact polyPowerCoeff_ite_monomial d M (fun a : Fin (R + 1) => Odd a.val) (fun a => (a.val ^ 2 - 1) / 4) x

private lemma eval_oddHalfPoly_pow (d R M : ℕ) (x : Fin d → Fin (R + 1)) :
    polyPowerCoeff d M (oddHalfPoly R) x =
      if (∀ i : Fin d, Odd (x i).val) ∧ ∑ i : Fin d, ((x i).val ^ 2 - 1) / 8 = M then 1 else 0 := by
  unfold oddHalfPoly; exact polyPowerCoeff_ite_monomial d M (fun a : Fin (R + 1) => Odd a.val) (fun a => (a.val ^ 2 - 1) / 8) x

private lemma eval_odd_even_deriv (d R M : ℕ) (x : Fin d → Fin (R + 1)) :
    polyDerivCoeff d M (oddPoly R) (evenPoly R) x =
      if (∃ i : Fin d, Even (x i).val ∧ ∀ j : Fin d, j ≠ i → Odd (x j).val) ∧
          ∑ i : Fin d, (if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = M
      then 1 else 0 := by
  unfold oddPoly evenPoly
  exact polyDerivCoeff_ite_monomial d M (fun a : Fin (R + 1) => Odd a.val) (fun a => Even a.val)
    (fun a ⟨ho, he⟩ => Nat.not_odd_iff_even.mpr he ho) _ _ x

private lemma eval_even_odd_deriv (d R M : ℕ) (x : Fin d → Fin (R + 1)) :
    polyDerivCoeff d M (evenPoly R) (oddPoly R) x =
      if (∃ i : Fin d, Odd (x i).val ∧ ∀ j : Fin d, j ≠ i → Even (x j).val) ∧
          ∑ i : Fin d, (if Odd (x i).val then ((x i).val ^ 2 - 1) / 4 else (x i).val ^ 2 / 4) = M
      then 1 else 0 := by
  unfold evenPoly oddPoly
  exact polyDerivCoeff_ite_monomial d M (fun a : Fin (R + 1) => Even a.val) (fun a => Odd a.val)
    (fun a ⟨he, ho⟩ => Nat.not_odd_iff_even.mpr he ho) _ _ x

private lemma eval_oddHalf_evenMinus_deriv (d R M : ℕ) (x : Fin d → Fin (R + 1)) :
    polyDerivCoeff d M (oddHalfPoly R) (evenMinusPoly R) x =
      if (∃ i : Fin d, (x i).val % 4 = 2 ∧ ∀ j : Fin d, j ≠ i → Odd (x j).val) ∧
          ∑ i : Fin d, (if (x i).val % 4 = 2 then ((x i).val ^ 2 - 4) / 8 else ((x i).val ^ 2 - 1) / 8) = M
      then 1 else 0 := by
  unfold oddHalfPoly evenMinusPoly
  exact polyDerivCoeff_ite_monomial d M (fun a : Fin (R + 1) => Odd a.val) (fun a => a.val % 4 = 2)
    (fun a ⟨⟨k, hk⟩, h2⟩ => by omega) _ _ x

private lemma eval_oddHalf_evenPlus_deriv (d R M : ℕ) (x : Fin d → Fin (R + 1)) :
    polyDerivCoeff d M (oddHalfPoly R) (evenPlusPoly R) x =
      if (∃ i : Fin d, (x i).val % 4 = 0 ∧ ∀ j : Fin d, j ≠ i → Odd (x j).val) ∧
          ∑ i : Fin d, (if (x i).val % 4 = 0 then (x i).val ^ 2 / 8 else ((x i).val ^ 2 - 1) / 8) = M
      then 1 else 0 := by
  unfold oddHalfPoly evenPlusPoly
  exact polyDerivCoeff_ite_monomial d M (fun a : Fin (R + 1) => Odd a.val) (fun a => a.val % 4 = 0)
    (fun a ⟨⟨k, hk⟩, h0⟩ => by omega) _ _ x

private lemma eval_oddHalf_evenPlus_evenMinus_bilin (d R M : ℕ) (x : Fin d → Fin (R + 1)) :
    polyBilinDerivCoeff d M (oddHalfPoly R) (evenPlusPoly R) (evenMinusPoly R) x =
      if (∃ i j : Fin d, i ≠ j ∧ (x i).val % 4 = 0 ∧ (x j).val % 4 = 2 ∧
            ∀ k : Fin d, k ≠ i → k ≠ j → Odd (x k).val) ∧
          ∑ k : Fin d, (if (x k).val % 4 = 0 then (x k).val ^ 2 / 8 else
            if (x k).val % 4 = 2 then ((x k).val ^ 2 - 4) / 8 else ((x k).val ^ 2 - 1) / 8) = M
      then 1 else 0 := by
  unfold oddHalfPoly evenPlusPoly evenMinusPoly
  exact polyBilinDerivCoeff_ite_monomial d M (fun a : Fin (R + 1) => Odd a.val)
    (fun a => a.val % 4 = 0) (fun a => a.val % 4 = 2)
    (fun a ⟨⟨k, hk⟩, h0⟩ => by omega) (fun a ⟨⟨k, hk⟩, h2⟩ => by omega)
    (fun _ ⟨h0, h2⟩ => by omega) _ _ _ x

private lemma eval_oddHalf_evenPlus_quad (d R M : ℕ) (x : Fin d → Fin (R + 1)) :
    polyQuadDerivCoeff d M (oddHalfPoly R) (evenPlusPoly R) x =
      if (univ.filter (fun i : Fin d => (x i).val % 4 = 0)).card = 2 ∧
          (∀ i : Fin d, (x i).val % 4 = 0 ∨ Odd (x i).val) ∧
          ∑ i : Fin d, (if (x i).val % 4 = 0 then (x i).val ^ 2 / 8 else ((x i).val ^ 2 - 1) / 8) = M
      then 1 else 0 := by
  unfold oddHalfPoly evenPlusPoly
  exact polyQuadDerivCoeff_ite_monomial d M (fun a : Fin (R + 1) => Odd a.val)
    (fun a => a.val % 4 = 0) (fun a ⟨⟨k, hk⟩, h0⟩ => by omega) _ _ x

private lemma eval_oddHalf_evenMinus_quad (d R M : ℕ) (x : Fin d → Fin (R + 1)) :
    polyQuadDerivCoeff d M (oddHalfPoly R) (evenMinusPoly R) x =
      if (univ.filter (fun i : Fin d => (x i).val % 4 = 2)).card = 2 ∧
          (∀ i : Fin d, (x i).val % 4 = 2 ∨ Odd (x i).val) ∧
          ∑ i : Fin d, (if (x i).val % 4 = 2 then ((x i).val ^ 2 - 4) / 8 else ((x i).val ^ 2 - 1) / 8) = M
      then 1 else 0 := by
  unfold oddHalfPoly evenMinusPoly
  exact polyQuadDerivCoeff_ite_monomial d M (fun a : Fin (R + 1) => Odd a.val)
    (fun a => a.val % 4 = 2) (fun a ⟨⟨k, hk⟩, h2⟩ => by omega) _ _ x

private lemma evenPoly_add_oddPoly (R : ℕ) (a : Fin (R + 1)) :
    evenPoly R a + oddPoly R a =
      Polynomial.monomial (if Even a.val then a.val ^ 2 / 4 else (a.val ^ 2 - 1) / 4) (1 : ℝ) := by
  simp only [evenPoly, oddPoly]
  by_cases h : Even a.val
  · have hno : ¬ Odd a.val := Nat.not_odd_iff_even.mpr h
    simp [h, hno]
  · have ho : Odd a.val := Nat.not_even_iff_odd.mp h
    simp [h, ho]

private lemma sum_sq_eq_four_mul_Q_add_oddCount {d R : ℕ} (x : Fin d → Fin (R + 1)) :
    ∑ i : Fin d, (x i).val ^ 2 =
      4 * (∑ i : Fin d, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) +
        (univ.filter (fun i : Fin d => Odd (x i).val)).card := by
  rw [Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Even (x i).val
  · have hno : ¬ Odd (x i).val := Nat.not_odd_iff_even.mpr h
    rw [if_pos h, if_neg hno, add_zero, nat_sq_div4_even h]
  · have ho : Odd (x i).val := Nat.not_even_iff_odd.mp h
    rw [if_neg h, if_pos ho, (nat_sq_div4_odd ho).1]

private lemma symBorderRank_evenSphereTensor_eq {d R q : ℕ} (hR : 2 * Nat.sqrt q ≤ R) :
    symBorderRank ℝ (evenSphereTensor d R q) = sphereBorderRank d q := by
  let f : Fin (Nat.sqrt q + 1) → Fin (R + 1) := fun k => ⟨2 * k.val, by omega⟩
  have hf : Function.Injective f := fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; dsimp [f] at this; omega)
  have heq : zeroExtendAxes (fun _ => f) (sphereTensor ℝ d q) = evenSphereTensor d R q := by
    classical
    funext x
    simp only [zeroExtendAxes, evenSphereTensor, sphereTensor]
    by_cases hx : ∀ i : Fin d, ∃ a : Fin (Nat.sqrt q + 1), f a = x i
    · rw [dif_pos hx]
      have hval : ∀ i : Fin d, 2 * (Classical.choose (hx i)).val = (x i).val := fun i =>
        congrArg Fin.val (Classical.choose_spec (hx i))
      have hev : ∀ i : Fin d, Even (x i).val := fun i =>
        ⟨(Classical.choose (hx i)).val, by have := hval i; omega⟩
      have hsum : ∑ i : Fin d, (Classical.choose (hx i)).val ^ 2 = ∑ i : Fin d, (x i).val ^ 2 / 4 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hval i, show (2 * (Classical.choose (hx i)).val) ^ 2 = 4 * (Classical.choose (hx i)).val ^ 2 by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      simp [hev, hsum]
    · rw [dif_neg hx]
      symm
      rw [if_neg]
      rintro ⟨hev, hsum⟩
      apply hx
      intro i
      obtain ⟨m, hm⟩ := hev i
      have hsq : m ^ 2 = (x i).val ^ 2 / 4 := by
        rw [hm, show (m + m) ^ 2 = 4 * m ^ 2 by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      have hmle : m ^ 2 ≤ q := by
        rw [hsq, ← hsum]
        exact Finset.single_le_sum (f := fun j : Fin d => (x j).val ^ 2 / 4)
          (fun _ _ => Nat.zero_le _) (mem_univ i)
      have hmsqrt : m ≤ Nat.sqrt q := Nat.le_sqrt.mpr (by rwa [← sq])
      exact ⟨⟨m, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
  rw [← heq]
  exact symBorderRank_zeroExtendSymAxes ℝ hf (sphereTensor ℝ d q)

private lemma symBorderRank_sphereTensorOn_eq {d R M : ℕ} (hR : Nat.sqrt M ≤ R) :
    symBorderRank ℝ (sphereTensorOn ℝ d R M) = sphereBorderRank d M := by
  let f : Fin (Nat.sqrt M + 1) → Fin (R + 1) := Fin.castLE (by omega)
  have hf : Function.Injective f := Fin.castLE_injective (by omega)
  have heq : zeroExtendAxes (fun _ => f) (sphereTensor ℝ d M) = sphereTensorOn ℝ d R M := by
    classical
    funext x
    simp only [zeroExtendAxes, sphereTensor, sphereTensorOn]
    by_cases hx : ∀ i : Fin d, ∃ a : Fin (Nat.sqrt M + 1), f a = x i
    · rw [dif_pos hx]
      have hval : ∀ i : Fin d, (Classical.choose (hx i)).val = (x i).val := fun i =>
        congrArg Fin.val (Classical.choose_spec (hx i))
      simp_rw [hval]
    · rw [dif_neg hx]
      symm
      rw [if_neg]
      intro hsum
      apply hx
      intro i
      have hle : (x i).val ^ 2 ≤ M := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun j : Fin d => (x j).val ^ 2)
          (fun _ _ => Nat.zero_le _) (mem_univ i)
      have hsqrt : (x i).val ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by rwa [← sq])
      exact ⟨⟨(x i).val, by omega⟩, Fin.ext rfl⟩
  rw [← heq]
  exact symBorderRank_zeroExtendSymAxes ℝ hf (sphereTensor ℝ d M)

/-- Universal upper bound `s_d(M) ≤ M + 1` on sphere border rank via `lem:primitives`(a). -/
theorem sphereBorderRank_le (d M : ℕ) : sphereBorderRank d M ≤ ((M + 1 : ℕ) : ℕ∞) := by
  have heq : sphereTensor ℝ d M =
      polyPowerCoeff d M (fun a : Fin (Nat.sqrt M + 1) => Polynomial.monomial (a.val ^ 2) 1) := by
    funext x
    have h := polyPowerCoeff_ite_monomial d M (fun _ : Fin (Nat.sqrt M + 1) => True)
      (fun a => a.val ^ 2) x
    simpa [sphereTensor] using h.symm
  rw [sphereBorderRank, heq]
  exact primitive_a_eq d M _

/-! ### Lemma `lem:mod4-ball` -/

private lemma eval_evenAddOdd_le (d R M : ℕ) (x : Fin d → Fin (R + 1)) :
    polyPowerCoeffLe d M (fun a => evenPoly R a + oddPoly R a) x =
      if (∑ i : Fin d, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) ≤ M
      then 1 else 0 := by
  have h1 : (fun a : Fin (R + 1) => evenPoly R a + oddPoly R a) =
      (fun a => if True then Polynomial.monomial
        (if Even a.val then a.val ^ 2 / 4 else (a.val ^ 2 - 1) / 4) (1 : ℝ) else 0) := by
    funext a; simp [evenPoly_add_oddPoly]
  rw [h1]
  simpa using polyPowerCoeffLe_ite_monomial d M (fun _ : Fin (R + 1) => True)
    (fun a => if Even a.val then a.val ^ 2 / 4 else (a.val ^ 2 - 1) / 4) x

/-- Lemma `lem:mod4-ball`(a) for `d = 3`: for even `R ≥ 2` (`q = R^2 / 4`),
`F_{3, R} = [t^{≤ q - 1}] (E + O)^3 + S_{3, q}(x_0, x_2, ...)`. -/
theorem mod4_ball_even_3 {R : ℕ} (hR : 2 ≤ R) (heven : Even R) :
    redBallTensor ℝ 3 R =
      polyPowerCoeffLe 3 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a) +
      evenSphereTensor 3 R (R ^ 2 / 4) := by
  have h4q : 4 * (R ^ 2 / 4) = R ^ 2 := nat_sq_div4_even heven
  have hqpos : 1 ≤ R ^ 2 / 4 := by nlinarith
  funext x
  simp only [Pi.add_apply, redBallTensor, evenSphereTensor, eval_evenAddOdd_le]
  set Q := ∑ i : Fin 3, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4
  set j := (univ.filter (fun i : Fin 3 => Odd (x i).val)).card
  have hsum : ∑ i : Fin 3, (x i).val ^ 2 = 4 * Q + j := sum_sq_eq_four_mul_Q_add_oddCount x
  have hjle : j ≤ 3 := (Finset.card_filter_le _ _).trans (by simp)
  have hj0 : j = 0 ↔ ∀ i : Fin 3, Even (x i).val := by
    simp only [j, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_univ, true_implies,
      Nat.not_odd_iff_even]
  have hQ_ev : (∀ i : Fin 3, Even (x i).val) → Q = ∑ i : Fin 3, (x i).val ^ 2 / 4 := by
    intro h; exact Finset.sum_congr rfl fun i _ => if_pos (h i)
  rw [hsum]
  by_cases hQ : Q ≤ R ^ 2 / 4 - 1
  · rw [if_pos (by omega), if_pos hQ, if_neg (by rintro ⟨h, hEq⟩; rw [← hQ_ev h] at hEq; omega), add_zero]
  · rw [if_neg hQ, zero_add]
    by_cases hj : j = 0
    · have hev := hj0.mp hj
      rw [← hQ_ev hev]
      by_cases hQe : Q = R ^ 2 / 4
      · rw [if_pos (by omega), if_pos ⟨hev, hQe⟩]
      · rw [if_neg (by omega), if_neg (by tauto)]
    · rw [if_neg (by omega), if_neg (by rintro ⟨hev, _⟩; exact hj (hj0.mpr hev))]

/-- Lemma `lem:mod4-ball`(a) for `d = 4`: for even `R ≥ 2` (`q = R^2 / 4`),
`F_{4, R} = [t^{≤ q - 1}] (E + O)^4 + S_{4, q}(x_0, x_2, ...)`. -/
theorem mod4_ball_even_4 {R : ℕ} (hR : 2 ≤ R) (heven : Even R) :
    redBallTensor ℝ 4 R =
      polyPowerCoeffLe 4 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a) +
      evenSphereTensor 4 R (R ^ 2 / 4) := by
  have h4q : 4 * (R ^ 2 / 4) = R ^ 2 := nat_sq_div4_even heven
  have hqpos : 1 ≤ R ^ 2 / 4 := by nlinarith
  funext x
  simp only [Pi.add_apply, redBallTensor, evenSphereTensor, eval_evenAddOdd_le]
  set Q := ∑ i : Fin 4, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4
  set j := (univ.filter (fun i : Fin 4 => Odd (x i).val)).card
  have hsum : ∑ i : Fin 4, (x i).val ^ 2 = 4 * Q + j := sum_sq_eq_four_mul_Q_add_oddCount x
  have hjle : j ≤ 4 := (Finset.card_filter_le _ _).trans (by simp)
  have hj0 : j = 0 ↔ ∀ i : Fin 4, Even (x i).val := by
    simp only [j, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_univ, true_implies,
      Nat.not_odd_iff_even]
  have hQ_ev : (∀ i : Fin 4, Even (x i).val) → Q = ∑ i : Fin 4, (x i).val ^ 2 / 4 := by
    intro h; exact Finset.sum_congr rfl fun i _ => if_pos (h i)
  rw [hsum]
  by_cases hQ : Q ≤ R ^ 2 / 4 - 1
  · rw [if_pos (by omega), if_pos hQ, if_neg (by rintro ⟨h, hEq⟩; rw [← hQ_ev h] at hEq; omega), add_zero]
  · rw [if_neg hQ, zero_add]
    by_cases hj : j = 0
    · have hev := hj0.mp hj
      rw [← hQ_ev hev]
      by_cases hQe : Q = R ^ 2 / 4
      · rw [if_pos (by omega), if_pos ⟨hev, hQe⟩]
      · rw [if_neg (by omega), if_neg (by tauto)]
    · rw [if_neg (by omega), if_neg (by rintro ⟨hev, _⟩; exact hj (hj0.mpr hev))]

/-- Lemma `lem:mod4-ball`(a) for `d = 5`: for even `R ≥ 2` (`q = R^2 / 4`),
`F_{5, R} = [t^{≤ q - 1}] (E + O)^5 + S_{5, q}(x_0, x_2, ...) - [t^{q - 1}] O^5`. -/
theorem mod4_ball_even_5 {R : ℕ} (hR : 2 ≤ R) (heven : Even R) :
    redBallTensor ℝ 5 R =
      polyPowerCoeffLe 5 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a) +
      evenSphereTensor 5 R (R ^ 2 / 4) -
      polyPowerCoeff 5 (R ^ 2 / 4 - 1) (oddPoly R) := by
  have h4q : 4 * (R ^ 2 / 4) = R ^ 2 := nat_sq_div4_even heven
  have hqpos : 1 ≤ R ^ 2 / 4 := by nlinarith
  funext x
  simp only [Pi.sub_apply, Pi.add_apply, redBallTensor, evenSphereTensor, eval_evenAddOdd_le,
    eval_oddPoly_pow]
  set Q := ∑ i : Fin 5, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4
  set j := (univ.filter (fun i : Fin 5 => Odd (x i).val)).card
  have hsum : ∑ i : Fin 5, (x i).val ^ 2 = 4 * Q + j := sum_sq_eq_four_mul_Q_add_oddCount x
  have hjle : j ≤ 5 := (Finset.card_filter_le _ _).trans (by simp)
  have hj0 : j = 0 ↔ ∀ i : Fin 5, Even (x i).val := by
    simp only [j, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_univ, true_implies,
      Nat.not_odd_iff_even]
  have hj5 : j = 5 ↔ ∀ i : Fin 5, Odd (x i).val := by
    constructor
    · intro h i
      have heq : univ.filter (fun i : Fin 5 => Odd (x i).val) = univ :=
        Finset.eq_univ_of_card _ (by simpa using h)
      have hi : i ∈ univ.filter (fun i : Fin 5 => Odd (x i).val) := by rw [heq]; exact mem_univ i
      exact (mem_filter.mp hi).2
    · intro h
      have heq : univ.filter (fun i : Fin 5 => Odd (x i).val) = univ :=
        Finset.filter_true_of_mem fun i _ => h i
      simp [j, heq]
  have hQ_ev : (∀ i : Fin 5, Even (x i).val) → Q = ∑ i : Fin 5, (x i).val ^ 2 / 4 := fun h =>
    Finset.sum_congr rfl fun i _ => if_pos (h i)
  have hQ_odd : (∀ i : Fin 5, Odd (x i).val) → Q = ∑ i : Fin 5, ((x i).val ^ 2 - 1) / 4 := fun h =>
    Finset.sum_congr rfl fun i _ => if_neg (Nat.not_even_iff_odd.mpr (h i))
  rw [hsum]
  by_cases hQ : Q ≤ R ^ 2 / 4 - 1
  · have hno_ev : ¬ ((∀ i : Fin 5, Even (x i).val) ∧ ∑ i : Fin 5, (x i).val ^ 2 / 4 = R ^ 2 / 4) := by
      rintro ⟨h, hEq⟩; rw [← hQ_ev h] at hEq; omega
    rw [if_pos hQ, if_neg hno_ev, add_zero]
    by_cases hall : ∀ i : Fin 5, Odd (x i).val
    · have hj_eq : j = 5 := hj5.mpr hall
      rw [← hQ_odd hall]
      by_cases hQe : Q = R ^ 2 / 4 - 1
      · rw [if_neg (by omega), if_pos ⟨hall, hQe⟩, sub_self]
      · rw [if_pos (by omega), if_neg (fun h => hQe h.2), sub_zero]
    · have hj_lt : j ≤ 4 := by have := mt hj5.mp hall; omega
      rw [if_pos (by omega), if_neg (fun h => hall h.1), sub_zero]
  · have hno_odd : ¬ ((∀ i : Fin 5, Odd (x i).val) ∧ ∑ i : Fin 5, ((x i).val ^ 2 - 1) / 4 = R ^ 2 / 4 - 1) := by
      rintro ⟨hall, hEq⟩; rw [← hQ_odd hall] at hEq; omega
    rw [if_neg hQ, zero_add, if_neg hno_odd, sub_zero]
    by_cases hj : j = 0
    · have hev := hj0.mp hj
      rw [← hQ_ev hev]
      by_cases hQe : Q = R ^ 2 / 4
      · rw [if_pos (by omega), if_pos ⟨hev, hQe⟩]
      · rw [if_neg (by omega), if_neg (fun h => hQe h.2)]
    · rw [if_neg (by omega), if_neg (by rintro ⟨hev, _⟩; exact hj (hj0.mpr hev))]

/-- Lemma `lem:mod4-ball`(a) for `d = 6`: for even `R ≥ 2` (`q = R^2 / 4`),
`F_{6, R} = [t^{≤ q - 1}] (E + O)^6 + S_{6, q}(x_0, x_2, ...) - [t^{q - 1}] (O^6 + 6 E O^5)`. -/
theorem mod4_ball_even_6 {R : ℕ} (hR : 2 ≤ R) (heven : Even R) :
    redBallTensor ℝ 6 R =
      polyPowerCoeffLe 6 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a) +
      evenSphereTensor 6 R (R ^ 2 / 4) -
      polySumDerivCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) (evenPoly R) := by
  have h4q : 4 * (R ^ 2 / 4) = R ^ 2 := nat_sq_div4_even heven
  have hqpos : 1 ≤ R ^ 2 / 4 := by nlinarith
  have hdisj : ∀ a : Fin (R + 1), ¬ (Odd a.val ∧ Even a.val) := fun a ⟨ho, he⟩ =>
    Nat.not_odd_iff_even.mpr he ho
  funext x
  simp only [Pi.sub_apply, Pi.add_apply, redBallTensor, evenSphereTensor, eval_evenAddOdd_le]
  have hsumderiv : polySumDerivCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) (evenPoly R) x =
      polyPowerCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) x +
      polyDerivCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) (evenPoly R) x := by
    simp only [polySumDerivCoeff, polyPowerCoeff, polyDerivCoeff, Polynomial.coeff_add]
  rw [hsumderiv, eval_oddPoly_pow, eval_odd_even_deriv]
  set Q := ∑ i : Fin 6, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4
  set j := (univ.filter (fun i : Fin 6 => Odd (x i).val)).card
  have hsum : ∑ i : Fin 6, (x i).val ^ 2 = 4 * Q + j := sum_sq_eq_four_mul_Q_add_oddCount x
  have hjle : j ≤ 6 := (Finset.card_filter_le _ _).trans (by simp)
  have hj0 : j = 0 ↔ ∀ i : Fin 6, Even (x i).val := by
    simp only [j, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_univ, true_implies,
      Nat.not_odd_iff_even]
  have hj6 : j = 6 ↔ ∀ i : Fin 6, Odd (x i).val := by
    constructor
    · intro h i
      have heq : univ.filter (fun i : Fin 6 => Odd (x i).val) = univ :=
        Finset.eq_univ_of_card _ (by simpa using h)
      have hi : i ∈ univ.filter (fun i : Fin 6 => Odd (x i).val) := by rw [heq]; exact mem_univ i
      exact (mem_filter.mp hi).2
    · intro h
      have heq : univ.filter (fun i : Fin 6 => Odd (x i).val) = univ :=
        Finset.filter_true_of_mem fun i _ => h i
      simp [j, heq]
  have hj5 : j = 5 ↔ ∃ i : Fin 6, Even (x i).val ∧ ∀ k : Fin 6, k ≠ i → Odd (x k).val := by
    constructor
    · intro h
      have hpart := card_filter_odd_add_even x
      have hne : (univ.filter (fun i : Fin 6 => Even (x i).val)).card = 1 := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hne
      have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin 6 => Even (x i).val) := by
        rw [hi₀]; exact mem_singleton_self i₀
      refine ⟨i₀, (mem_filter.mp hi₀_mem).2, fun k hki => ?_⟩
      by_contra hno
      have hk_ev : Even (x k).val := Nat.not_odd_iff_even.mp hno
      have hk_mem : k ∈ ({i₀} : Finset (Fin 6)) := hi₀ ▸ mem_filter.mpr ⟨mem_univ k, hk_ev⟩
      exact hki (mem_singleton.mp hk_mem)
    · rintro ⟨i₀, hi₀, hrest⟩
      have heq : univ.filter (fun i : Fin 6 => Odd (x i).val) = univ.erase i₀ := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
        constructor
        · intro ho hki; subst hki; exact Nat.not_odd_iff_even.mpr hi₀ ho
        · exact hrest k
      simp [j, heq]
  have hQ_ev : (∀ i : Fin 6, Even (x i).val) → Q = ∑ i : Fin 6, (x i).val ^ 2 / 4 := fun h =>
    Finset.sum_congr rfl fun i _ => if_pos (h i)
  have hQ_odd : (∀ i : Fin 6, Odd (x i).val) → Q = ∑ i : Fin 6, ((x i).val ^ 2 - 1) / 4 := fun h =>
    Finset.sum_congr rfl fun i _ => if_neg (Nat.not_even_iff_odd.mpr (h i))
  rw [hsum]
  by_cases hQ : Q ≤ R ^ 2 / 4 - 1
  · have hno_ev : ¬ ((∀ i : Fin 6, Even (x i).val) ∧ ∑ i : Fin 6, (x i).val ^ 2 / 4 = R ^ 2 / 4) := by
      rintro ⟨h, hEq⟩; rw [← hQ_ev h] at hEq; omega
    rw [if_pos hQ, if_neg hno_ev, add_zero]
    by_cases hj6' : j = 6
    · have hall := hj6.mp hj6'
      have hno5 : ¬ ((∃ i : Fin 6, Even (x i).val ∧ ∀ k : Fin 6, k ≠ i → Odd (x k).val) ∧
          Q = R ^ 2 / 4 - 1) :=
        fun h => by have := hj5.mpr h.1; omega
      rw [if_neg hno5, add_zero, ← hQ_odd hall]
      by_cases hQe : Q = R ^ 2 / 4 - 1
      · rw [if_neg (by omega), if_pos ⟨hall, hQe⟩, sub_self]
      · rw [if_pos (by omega), if_neg (fun h => hQe h.2), sub_zero]
    · by_cases hj5' : j = 5
      · have hex := hj5.mp hj5'
        have hno6 : ¬ ((∀ i : Fin 6, Odd (x i).val) ∧
            ∑ i : Fin 6, ((x i).val ^ 2 - 1) / 4 = R ^ 2 / 4 - 1) :=
          fun h => hj6' (hj6.mpr h.1)
        rw [if_neg hno6, zero_add]
        by_cases hQe : Q = R ^ 2 / 4 - 1
        · rw [if_neg (by omega), if_pos ⟨hex, hQe⟩, sub_self]
        · rw [if_pos (by omega), if_neg (fun h => hQe h.2), sub_zero]
      · have hj4 : j ≤ 4 := by omega
        have hno6 : ¬ ((∀ i : Fin 6, Odd (x i).val) ∧
            ∑ i : Fin 6, ((x i).val ^ 2 - 1) / 4 = R ^ 2 / 4 - 1) :=
          fun h => hj6' (hj6.mpr h.1)
        have hno5 : ¬ ((∃ i : Fin 6, Even (x i).val ∧ ∀ k : Fin 6, k ≠ i → Odd (x k).val) ∧
            Q = R ^ 2 / 4 - 1) :=
          fun h => hj5' (hj5.mpr h.1)
        rw [if_pos (by omega), if_neg hno6, if_neg hno5, add_zero, sub_zero]
  · rw [if_neg hQ, zero_add]
    have hno_odd : ¬ ((∀ i : Fin 6, Odd (x i).val) ∧ ∑ i : Fin 6, ((x i).val ^ 2 - 1) / 4 = R ^ 2 / 4 - 1) := by
      rintro ⟨hall, hEq⟩; rw [← hQ_odd hall] at hEq; omega
    have hno_der : ¬ ((∃ i : Fin 6, Even (x i).val ∧ ∀ k : Fin 6, k ≠ i → Odd (x k).val) ∧ Q = R ^ 2 / 4 - 1) := by
      rintro ⟨_, hEq⟩; omega
    rw [if_neg hno_odd, if_neg hno_der, add_zero, sub_zero]
    by_cases hj : j = 0
    · have hev := hj0.mp hj
      rw [← hQ_ev hev]
      by_cases hQe : Q = R ^ 2 / 4
      · rw [if_pos (by omega), if_pos ⟨hev, hQe⟩]
      · rw [if_neg (by omega), if_neg (fun h => hQe h.2)]
    · rw [if_neg (by omega), if_neg (by rintro ⟨hev, _⟩; exact hj (hj0.mpr hev))]

/-- Lemma `lem:mod4-ball`(a), parity refinements for `R ≡ 0 (mod 4)` and `R ≡ 2 (mod 4)`. -/
theorem mod4_ball_even_mod4 {R : ℕ} (hR : 2 ≤ R) :
    (R % 4 = 0 →
      polyPowerCoeff 5 (R ^ 2 / 4 - 1) (oddPoly R) = 0 ∧
      polyPowerCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) = 0 ∧
      polySumDerivCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) (evenPoly R) =
        polyDerivCoeff 6 ((R ^ 2 / 4 - 2) / 2) (oddHalfPoly R) (evenMinusPoly R)) ∧
    (R % 4 = 2 →
      polyPowerCoeff 5 (R ^ 2 / 4 - 1) (oddPoly R) =
        polyPowerCoeff 5 ((R ^ 2 / 4 - 1) / 2) (oddHalfPoly R) ∧
      polySumDerivCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) (evenPoly R) =
        polySumDerivCoeff 6 ((R ^ 2 / 4 - 1) / 2) (oddHalfPoly R) (evenPlusPoly R)) := by
  have hdisjEO : ∀ a : Fin (R + 1), ¬ (Odd a.val ∧ Even a.val) := fun a ⟨ho, he⟩ =>
    Nat.not_odd_iff_even.mpr he ho
  have hdisjOM : ∀ a : Fin (R + 1), ¬ (Odd a.val ∧ a.val % 4 = 2) := fun a ⟨⟨k, hk⟩, h2⟩ => by omega
  have hdisjOP : ∀ a : Fin (R + 1), ¬ (Odd a.val ∧ a.val % 4 = 0) := fun a ⟨⟨k, hk⟩, h0⟩ => by omega
  constructor
  · intro hR0
    have hq_ev : Even (R ^ 2 / 4) := by
      obtain ⟨m, rfl⟩ : ∃ m, R = 4 * m := ⟨R / 4, by omega⟩
      have : (4 * m) ^ 2 / 4 = 2 * (2 * m ^ 2) := by
        rw [show (4 * m) ^ 2 = 4 * (4 * m ^ 2) by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
        ring
      rw [this]; exact ⟨2 * m ^ 2, by ring⟩
    have hqge2 : 2 ≤ R ^ 2 / 4 := by
      have : 4 ≤ R := by omega
      have : 16 ≤ R ^ 2 := by nlinarith
      omega
    have hodd_sum : ∀ {d : ℕ} (x : Fin d → Fin (R + 1)), (∀ i, Odd (x i).val) →
        Even (∑ i : Fin d, ((x i).val ^ 2 - 1) / 4) := by
      intro d x hall
      have h2 : ∑ i : Fin d, ((x i).val ^ 2 - 1) / 4 = 2 * ∑ i : Fin d, ((x i).val ^ 2 - 1) / 8 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ((nat_sq_div4_odd (hall i)).2).symm
      rw [h2]; exact ⟨_, by ring⟩
    have hO5 : polyPowerCoeff 5 (R ^ 2 / 4 - 1) (oddPoly R) = 0 := by
      funext x
      rw [eval_oddPoly_pow, Pi.zero_apply, if_neg]
      rintro ⟨hall, hEq⟩
      have he1 := hodd_sum x hall
      obtain ⟨a, ha⟩ := hq_ev
      obtain ⟨b, hb⟩ := he1
      omega
    have hO6 : polyPowerCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) = 0 := by
      funext x
      rw [eval_oddPoly_pow, Pi.zero_apply, if_neg]
      rintro ⟨hall, hEq⟩
      have he1 := hodd_sum x hall
      obtain ⟨a, ha⟩ := hq_ev
      obtain ⟨b, hb⟩ := he1
      omega
    refine ⟨hO5, hO6, ?_⟩
    funext x
    have hsd : polySumDerivCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) (evenPoly R) x =
        polyPowerCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) x +
        polyDerivCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) (evenPoly R) x := by
      simp only [polySumDerivCoeff, polyPowerCoeff, polyDerivCoeff, Polynomial.coeff_add]
    rw [hsd, hO6, Pi.zero_apply, zero_add, eval_odd_even_deriv, eval_oddHalf_evenMinus_deriv]
    congr 1
    apply propext
    constructor
    · rintro ⟨⟨i₀, hi₀ev, hrest⟩, hsum⟩
      have hmod2 : (x i₀).val % 4 = 2 := by
        have hpar : (x i₀).val % 4 = 0 ∨ (x i₀).val % 4 = 2 := by obtain ⟨k, hk⟩ := hi₀ev; omega
        rcases hpar with h0 | h2
        · exfalso
          rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev] at hsum
          have hev_i0 := (nat_sq_div8_mod4_zero h0).2
          have hev_rest : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
              2 * ∑ j ∈ univ.erase i₀, ((x j).val ^ 2 - 1) / 8 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have ho := hrest j (mem_erase.mp hj).1
            rw [if_neg (Nat.not_even_iff_odd.mpr ho), (nat_sq_div4_odd ho).2]
          obtain ⟨a, ha⟩ := hq_ev
          omega
        · exact h2
      refine ⟨⟨i₀, hmod2, hrest⟩, ?_⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev] at hsum
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hmod2]
      have h1 := (nat_sq_div8_mod4_two hmod2).2
      have h2 : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
          2 * ∑ j ∈ univ.erase i₀, (if (x j).val % 4 = 2 then ((x j).val ^ 2 - 4) / 8 else ((x j).val ^ 2 - 1) / 8) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have ho := hrest j (mem_erase.mp hj).1
        have hne2 : (x j).val % 4 ≠ 2 := fun h => hdisjOM (x j) ⟨ho, h⟩
        rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg hne2, (nat_sq_div4_odd ho).2]
      obtain ⟨a, ha⟩ := hq_ev
      omega
    · rintro ⟨⟨i₀, hmod2, hrest⟩, hsum⟩
      have hi₀ev : Even (x i₀).val := ⟨(x i₀).val / 2, by omega⟩
      refine ⟨⟨i₀, hi₀ev, hrest⟩, ?_⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hmod2] at hsum
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev]
      have h1 := (nat_sq_div8_mod4_two hmod2).2
      have h2 : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
          2 * ∑ j ∈ univ.erase i₀, (if (x j).val % 4 = 2 then ((x j).val ^ 2 - 4) / 8 else ((x j).val ^ 2 - 1) / 8) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have ho := hrest j (mem_erase.mp hj).1
        have hne2 : (x j).val % 4 ≠ 2 := fun h => hdisjOM (x j) ⟨ho, h⟩
        rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg hne2, (nat_sq_div4_odd ho).2]
      obtain ⟨a, ha⟩ := hq_ev
      omega
  · intro hR2
    have hq_odd : Odd (R ^ 2 / 4) := by
      obtain ⟨m, rfl⟩ : ∃ m, R = 4 * m + 2 := ⟨R / 4, by omega⟩
      have : (4 * m + 2) ^ 2 / 4 = 2 * (2 * m ^ 2 + 2 * m) + 1 := by
        rw [show (4 * m + 2) ^ 2 = 4 * (4 * m ^ 2 + 4 * m + 1) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
        ring
      rw [this]; exact ⟨2 * m ^ 2 + 2 * m, rfl⟩
    have hO_eq : ∀ (d : ℕ), polyPowerCoeff d (R ^ 2 / 4 - 1) (oddPoly R) =
        polyPowerCoeff d ((R ^ 2 / 4 - 1) / 2) (oddHalfPoly R) := by
      intro d; funext x
      rw [eval_oddPoly_pow, eval_oddHalfPoly_pow]
      congr 1; apply propext; constructor <;> rintro ⟨hall, hsum⟩ <;> refine ⟨hall, ?_⟩
      · have h2 : ∑ i : Fin d, ((x i).val ^ 2 - 1) / 4 = 2 * ∑ i : Fin d, ((x i).val ^ 2 - 1) / 8 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => ((nat_sq_div4_odd (hall i)).2).symm
        obtain ⟨a, ha⟩ := hq_odd; omega
      · have h2 : ∑ i : Fin d, ((x i).val ^ 2 - 1) / 4 = 2 * ∑ i : Fin d, ((x i).val ^ 2 - 1) / 8 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => ((nat_sq_div4_odd (hall i)).2).symm
        obtain ⟨a, ha⟩ := hq_odd; omega
    refine ⟨hO_eq 5, ?_⟩
    funext x
    have hsd1 : polySumDerivCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) (evenPoly R) x =
        polyPowerCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) x +
        polyDerivCoeff 6 (R ^ 2 / 4 - 1) (oddPoly R) (evenPoly R) x := by
      simp only [polySumDerivCoeff, polyPowerCoeff, polyDerivCoeff, Polynomial.coeff_add]
    have hsd2 : polySumDerivCoeff 6 ((R ^ 2 / 4 - 1) / 2) (oddHalfPoly R) (evenPlusPoly R) x =
        polyPowerCoeff 6 ((R ^ 2 / 4 - 1) / 2) (oddHalfPoly R) x +
        polyDerivCoeff 6 ((R ^ 2 / 4 - 1) / 2) (oddHalfPoly R) (evenPlusPoly R) x := by
      simp only [polySumDerivCoeff, polyPowerCoeff, polyDerivCoeff, Polynomial.coeff_add]
    rw [hsd1, hsd2, congrFun (hO_eq 6) x]
    apply congrArg (polyPowerCoeff 6 ((R ^ 2 / 4 - 1) / 2) (oddHalfPoly R) x + ·)
    rw [eval_odd_even_deriv, eval_oddHalf_evenPlus_deriv]
    congr 1; apply propext; constructor
    · rintro ⟨⟨i₀, hi₀ev, hrest⟩, hsum⟩
      have hmod0 : (x i₀).val % 4 = 0 := by
        have hpar : (x i₀).val % 4 = 0 ∨ (x i₀).val % 4 = 2 := by obtain ⟨k, hk⟩ := hi₀ev; omega
        rcases hpar with h0 | h2
        · exact h0
        · exfalso
          rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev] at hsum
          have h1 := (nat_sq_div8_mod4_two h2).2
          have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
              2 * ∑ j ∈ univ.erase i₀, ((x j).val ^ 2 - 1) / 8 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have ho := hrest j (mem_erase.mp hj).1
            rw [if_neg (Nat.not_even_iff_odd.mpr ho), (nat_sq_div4_odd ho).2]
          obtain ⟨a, ha⟩ := hq_odd; omega
      refine ⟨⟨i₀, hmod0, hrest⟩, ?_⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev] at hsum
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hmod0]
      have h1 := (nat_sq_div8_mod4_zero hmod0).2
      have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
          2 * ∑ j ∈ univ.erase i₀, (if (x j).val % 4 = 0 then (x j).val ^ 2 / 8 else ((x j).val ^ 2 - 1) / 8) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have ho := hrest j (mem_erase.mp hj).1
        have hne0 : (x j).val % 4 ≠ 0 := fun h => hdisjOP (x j) ⟨ho, h⟩
        rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg hne0, (nat_sq_div4_odd ho).2]
      obtain ⟨a, ha⟩ := hq_odd; omega
    · rintro ⟨⟨i₀, hmod0, hrest⟩, hsum⟩
      have hi₀ev : Even (x i₀).val := ⟨(x i₀).val / 2, by omega⟩
      refine ⟨⟨i₀, hi₀ev, hrest⟩, ?_⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hmod0] at hsum
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev]
      have h1 := (nat_sq_div8_mod4_zero hmod0).2
      have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
          2 * ∑ j ∈ univ.erase i₀, (if (x j).val % 4 = 0 then (x j).val ^ 2 / 8 else ((x j).val ^ 2 - 1) / 8) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have ho := hrest j (mem_erase.mp hj).1
        have hne0 : (x j).val % 4 ≠ 0 := fun h => hdisjOP (x j) ⟨ho, h⟩
        rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg hne0, (nat_sq_div4_odd ho).2]
      obtain ⟨a, ha⟩ := hq_odd; omega

/-- Lemma `lem:mod4-ball`(b): for `d ∈ {3, 4, 5, 6}` and odd `R ≥ 3` (`q = (R^2 - 1) / 4` even),
`F_{d, R} = [t^{≤ q - 1}] (E + O)^d + [t^q] (E^d + d E^{d - 1} O)`. -/
theorem mod4_ball_odd {d R : ℕ} (hd1 : 3 ≤ d) (hd2 : d ≤ 6) (hR : 3 ≤ R) (hodd : Odd R) :
    redBallTensor ℝ d R =
      polyPowerCoeffLe d ((R ^ 2 - 1) / 4 - 1) (fun a => evenPoly R a + oddPoly R a) +
      polySumDerivCoeff d ((R ^ 2 - 1) / 4) (evenPoly R) (oddPoly R) := by
  have ⟨h4q, hq_half⟩ := nat_sq_div4_odd hodd
  have hq_ev : Even ((R ^ 2 - 1) / 4) := ⟨(R ^ 2 - 1) / 8, by omega⟩
  have hqpos : 2 ≤ (R ^ 2 - 1) / 4 := by nlinarith
  have hdisj : ∀ a : Fin (R + 1), ¬ (Even a.val ∧ Odd a.val) := fun a ⟨he, ho⟩ =>
    Nat.not_odd_iff_even.mpr he ho
  funext x
  simp only [Pi.add_apply, redBallTensor, eval_evenAddOdd_le]
  have hsd : polySumDerivCoeff d ((R ^ 2 - 1) / 4) (evenPoly R) (oddPoly R) x =
      polyPowerCoeff d ((R ^ 2 - 1) / 4) (evenPoly R) x +
      polyDerivCoeff d ((R ^ 2 - 1) / 4) (evenPoly R) (oddPoly R) x := by
    simp only [polySumDerivCoeff, polyPowerCoeff, polyDerivCoeff, Polynomial.coeff_add]
  rw [hsd, eval_evenPoly_pow, eval_even_odd_deriv]
  set Q := ∑ i : Fin d, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4
  set j := (univ.filter (fun i : Fin d => Odd (x i).val)).card
  have hsum : ∑ i : Fin d, (x i).val ^ 2 = 4 * Q + j := sum_sq_eq_four_mul_Q_add_oddCount x
  have hjle : j ≤ 6 := (Finset.card_filter_le _ _).trans (by simp; omega)
  have hj0 : j = 0 ↔ ∀ i : Fin d, Even (x i).val := by
    simp only [j, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_univ, true_implies,
      Nat.not_odd_iff_even]
  have hj1 : j = 1 ↔ ∃ i : Fin d, Odd (x i).val ∧ ∀ k : Fin d, k ≠ i → Even (x k).val := by
    constructor
    · intro h
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h
      have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin d => Odd (x i).val) := by
        rw [hi₀]; exact mem_singleton_self i₀
      refine ⟨i₀, (mem_filter.mp hi₀_mem).2, fun k hki => ?_⟩
      by_contra hne
      have hk_odd : Odd (x k).val := Nat.not_even_iff_odd.mp hne
      have hk_mem : k ∈ ({i₀} : Finset (Fin d)) := hi₀ ▸ mem_filter.mpr ⟨mem_univ k, hk_odd⟩
      exact hki (mem_singleton.mp hk_mem)
    · rintro ⟨i₀, hi₀, hrest⟩
      have heq : univ.filter (fun i : Fin d => Odd (x i).val) = {i₀} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro ho; by_contra hki; exact Nat.not_odd_iff_even.mpr (hrest k hki) ho
        · rintro rfl; exact hi₀
      simp [j, heq]
  have hQ_ev : (∀ i : Fin d, Even (x i).val) → Q = ∑ i : Fin d, (x i).val ^ 2 / 4 := fun h =>
    Finset.sum_congr rfl fun i _ => if_pos (h i)
  have hQ_sum : ∑ i : Fin d, (if Odd (x i).val then ((x i).val ^ 2 - 1) / 4 else (x i).val ^ 2 / 4) = Q := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Even (x i).val
    · rw [if_neg (Nat.not_odd_iff_even.mpr h), if_pos h]
    · rw [if_pos (Nat.not_even_iff_odd.mp h), if_neg h]
  rw [hQ_sum, hsum]
  by_cases hQ : Q ≤ (R ^ 2 - 1) / 4 - 1
  · have hno_ev : ¬ ((∀ i : Fin d, Even (x i).val) ∧ ∑ i : Fin d, (x i).val ^ 2 / 4 = (R ^ 2 - 1) / 4) := by
      rintro ⟨h, hEq⟩; rw [← hQ_ev h] at hEq; omega
    have hno_der : ¬ ((∃ i : Fin d, Odd (x i).val ∧ ∀ k : Fin d, k ≠ i → Even (x k).val) ∧
        Q = (R ^ 2 - 1) / 4) := by
      rintro ⟨_, hEq⟩; omega
    rw [if_pos hQ, if_neg hno_ev, if_neg hno_der, add_zero, add_zero]
    by_cases hj6 : j = 6
    · -- If `j = 6`, then `d = 6` and all indices are odd, so `Q` is even, hence `Q ≠ q - 1`!
      have hd6 : d = 6 := by
        have := (Finset.card_filter_le (univ : Finset (Fin d)) (fun i => Odd (x i).val))
        simp only [card_univ, Fintype.card_fin] at this; omega
      have hall : ∀ i : Fin d, Odd (x i).val := by
        have heq : univ.filter (fun i : Fin d => Odd (x i).val) = univ :=
          Finset.eq_univ_of_card _ (by simp [j, hj6, hd6])
        intro i
        have hi : i ∈ univ.filter (fun i : Fin d => Odd (x i).val) := by rw [heq]; exact mem_univ i
        exact (mem_filter.mp hi).2
      have hQ_even : Even Q := by
        have h2 : Q = 2 * ∑ i : Fin d, ((x i).val ^ 2 - 1) / 8 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [if_neg (Nat.not_even_iff_odd.mpr (hall i)), (nat_sq_div4_odd (hall i)).2]
        rw [h2]; exact ⟨_, by ring⟩
      obtain ⟨a, ha⟩ := hq_ev
      obtain ⟨b, hb⟩ := hQ_even
      rw [if_pos (by omega)]
    · rw [if_pos (by omega)]
  · rw [if_neg hQ, zero_add]
    by_cases hj0' : j = 0
    · have hev := hj0.mp hj0'
      have hno1 : ¬ ((∃ i : Fin d, Odd (x i).val ∧ ∀ k : Fin d, k ≠ i → Even (x k).val) ∧
          Q = (R ^ 2 - 1) / 4) :=
        fun h => by have := hj1.mpr h.1; omega
      rw [if_neg hno1, add_zero, ← hQ_ev hev]
      by_cases hQe : Q = (R ^ 2 - 1) / 4
      · rw [if_pos (by omega), if_pos ⟨hev, hQe⟩]
      · rw [if_neg (by omega), if_neg (fun h => hQe h.2)]
    · by_cases hj1' : j = 1
      · have hex := hj1.mp hj1'
        have hno0 : ¬ ((∀ i : Fin d, Even (x i).val) ∧
            ∑ i : Fin d, (x i).val ^ 2 / 4 = (R ^ 2 - 1) / 4) :=
          fun h => hj0' (hj0.mpr h.1)
        rw [if_neg hno0, zero_add]
        by_cases hQe : Q = (R ^ 2 - 1) / 4
        · rw [if_pos (by omega), if_pos ⟨hex, hQe⟩]
        · rw [if_neg (by omega), if_neg (fun h => hQe h.2)]
      · have hno0 : ¬ ((∀ i : Fin d, Even (x i).val) ∧
            ∑ i : Fin d, (x i).val ^ 2 / 4 = (R ^ 2 - 1) / 4) :=
          fun h => hj0' (hj0.mpr h.1)
        have hno1 : ¬ ((∃ i : Fin d, Odd (x i).val ∧ ∀ k : Fin d, k ≠ i → Even (x k).val) ∧
            Q = (R ^ 2 - 1) / 4) :=
          fun h => hj1' (hj1.mpr h.1)
        rw [if_neg (by omega), if_neg hno0, if_neg hno1, add_zero]

/-- Lemma `lem:mod4-ball`(b) (uniform over all odd `R ≥ 1`, including `R = 1`):
for `d ∈ {3, 4, 5, 6}` and odd `R ≥ 1` (`q = R^2 / 4 = (R^2 - 1) / 4`),
`F_{d, R} = [t^{< q}] (E + O)^d + [t^q] (E^d + d E^{d - 1} O)`
(with `[t^{< 0}] = 0`, matching the paper's `[t^{≤ -1}] = 0` convention at `R = 1`). -/
theorem mod4_ball_odd_uniform {d R : ℕ} (hd1 : 3 ≤ d) (hd2 : d ≤ 6) (hR : 1 ≤ R) (hodd : Odd R) :
    redBallTensor ℝ d R =
      polyPowerCoeffLt d (R ^ 2 / 4) (fun a => evenPoly R a + oddPoly R a) +
      polySumDerivCoeff d (R ^ 2 / 4) (evenPoly R) (oddPoly R) := by
  have ⟨h4q, _⟩ := nat_sq_div4_odd hodd
  have hqeq : R ^ 2 / 4 = (R ^ 2 - 1) / 4 := by omega
  by_cases hR3 : 3 ≤ R
  · have hqpos : 1 ≤ R ^ 2 / 4 := by nlinarith
    rw [polyPowerCoeffLt_eq_le d (R ^ 2 / 4) hqpos, hqeq]
    exact mod4_ball_odd hd1 hd2 hR3 hodd
  · have hR1 : R = 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    subst hR1
    rw [show (1 : ℕ) ^ 2 / 4 = 0 from rfl, polyPowerCoeffLt_zero, zero_add]
    funext x
    have hsd : polySumDerivCoeff d 0 (evenPoly 1) (oddPoly 1) x =
        polyPowerCoeff d 0 (evenPoly 1) x + polyDerivCoeff d 0 (evenPoly 1) (oddPoly 1) x := by
      simp only [polySumDerivCoeff, polyPowerCoeff, polyDerivCoeff, Polynomial.coeff_add]
    rw [hsd, eval_evenPoly_pow, eval_even_odd_deriv]
    simp only [redBallTensor, one_pow]
    have hlt2 : ∀ i : Fin d, (x i).val = 0 ∨ (x i).val = 1 := fun i => by
      have := (x i).isLt; omega
    have hdiv0 : ∀ i : Fin d, (x i).val ^ 2 / 4 = 0 := fun i => by
      rcases hlt2 i with h | h <;> simp [h]
    have hdiv_ite : ∀ i : Fin d,
        (if Odd (x i).val then ((x i).val ^ 2 - 1) / 4 else (x i).val ^ 2 / 4) = 0 := fun i => by
      rcases hlt2 i with h | h <;> simp [h]
    have hsum_ev : ∑ i : Fin d, (x i).val ^ 2 / 4 = 0 := by simp [hdiv0]
    have hsum_ite : ∑ i : Fin d,
        (if Odd (x i).val then ((x i).val ^ 2 - 1) / 4 else (x i).val ^ 2 / 4) = 0 := by
      simp [hdiv_ite]
    rw [hsum_ev, hsum_ite]
    simp only [and_true]
    have hsq_eq : ∑ i : Fin d, (x i).val ^ 2 =
        (univ.filter (fun i : Fin d => Odd (x i).val)).card := by
      have hterm : ∀ i : Fin d, (x i).val ^ 2 = if Odd (x i).val then 1 else 0 := fun i => by
        rcases hlt2 i with h | h <;> simp [h]
      simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
    set S := univ.filter (fun i : Fin d => Odd (x i).val)
    rw [hsq_eq]
    by_cases hS0 : S.card = 0
    · have hall : ∀ i : Fin d, Even (x i).val := by
        intro i
        have hi : i ∉ S := by rw [Finset.card_eq_zero.mp hS0]; exact notMem_empty i
        simp only [S, mem_filter, mem_univ, true_and] at hi
        exact Nat.not_odd_iff_even.mp hi
      have hno1 : ¬ ∃ i : Fin d, Odd (x i).val ∧ ∀ k : Fin d, k ≠ i → Even (x k).val := by
        rintro ⟨i, ho, _⟩; exact Nat.not_odd_iff_even.mpr (hall i) ho
      rw [hS0, if_pos (by omega), if_pos hall, if_neg hno1, add_zero]
    · by_cases hS1 : S.card = 1
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hS1
        have hi₀_odd : Odd (x i₀).val := by
          have : i₀ ∈ S := by rw [hi₀]; exact mem_singleton_self i₀
          exact (mem_filter.mp this).2
        have hrest : ∀ k : Fin d, k ≠ i₀ → Even (x k).val := by
          intro k hki
          by_contra hne
          have hk_mem : k ∈ ({i₀} : Finset (Fin d)) :=
            hi₀ ▸ mem_filter.mpr ⟨mem_univ k, Nat.not_even_iff_odd.mp hne⟩
          exact hki (mem_singleton.mp hk_mem)
        have hno0 : ¬ ∀ i : Fin d, Even (x i).val := fun h =>
          Nat.not_odd_iff_even.mpr (h i₀) hi₀_odd
        rw [hS1, if_pos (by omega), if_neg hno0, if_pos ⟨i₀, hi₀_odd, hrest⟩, zero_add]
      · have hgt1 : ¬ S.card ≤ 1 := by omega
        have hno0 : ¬ ∀ i : Fin d, Even (x i).val := by
          intro hall
          apply hS0
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; exact Nat.not_odd_iff_even.mpr (hall i)
        have hno1 : ¬ ∃ i : Fin d, Odd (x i).val ∧ ∀ k : Fin d, k ≠ i → Even (x k).val := by
          rintro ⟨i₀, hi₀, hrest⟩
          apply hS1
          have heq : S = {i₀} := by
            ext k
            simp only [S, mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro ho; by_contra hki; exact Nat.not_odd_iff_even.mpr (hrest k hki) ho
            · rintro rfl; exact hi₀
          simp [heq]
        rw [if_neg hgt1, if_neg hno0, if_neg hno1, add_zero]

/-! ### Lemma `lem:mod8-sphere` -/

private lemma sphereTensor_mod4_even_only {d M q : ℕ} (hM : M = 4 * q)
    (honly : ∀ x : Fin d → Fin (Nat.sqrt M + 1), ∑ i : Fin d, (x i).val ^ 2 = M → ∀ i, Even (x i).val) :
    sphereBorderRank d M = sphereBorderRank d q := by
  have h2sq : 2 * Nat.sqrt q ≤ Nat.sqrt M := by
    rw [Nat.le_sqrt]
    have hq := Nat.sqrt_le q
    nlinarith
  rw [sphereBorderRank, ← symBorderRank_evenSphereTensor_eq (d := d) (R := Nat.sqrt M) h2sq]
  congr 1
  funext x
  simp only [sphereTensor, evenSphereTensor]
  congr 1; apply propext; constructor
  · intro hsum
    have hev := honly x hsum
    refine ⟨hev, ?_⟩
    have h4 : 4 * ∑ i : Fin d, (x i).val ^ 2 / 4 = ∑ i : Fin d, (x i).val ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => nat_sq_div4_even (hev i)
    omega
  · rintro ⟨hev, hsum⟩
    have h4 : 4 * ∑ i : Fin d, (x i).val ^ 2 / 4 = ∑ i : Fin d, (x i).val ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => nat_sq_div4_even (hev i)
    omega

private lemma sphereTensor_mod4_split {d M q : ℕ} (hM : M = 4 * q) (hd : d ≤ 6) (hq : 1 ≤ q) :
    sphereTensor ℝ d M = evenSphereTensor d (Nat.sqrt M) q +
      fun x : Fin d → Fin (Nat.sqrt M + 1) =>
        if (univ.filter (fun i : Fin d => Odd (x i).val)).card = 4 ∧
            (∑ i : Fin d, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = q - 1
        then 1 else 0 := by
  subst hM
  funext x
  simp only [Pi.add_apply, sphereTensor, evenSphereTensor]
  set Q := ∑ i : Fin d, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4
  set j := (univ.filter (fun i : Fin d => Odd (x i).val)).card
  have hsum := sum_sq_eq_four_mul_Q_add_oddCount x
  have hjle : j ≤ 6 := (Finset.card_filter_le _ _).trans (by simp; omega)
  have hj0 : j = 0 ↔ ∀ i : Fin d, Even (x i).val := by
    simp only [j, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_univ, true_implies,
      Nat.not_odd_iff_even]
  have hQ_ev : (∀ i : Fin d, Even (x i).val) → Q = ∑ i : Fin d, (x i).val ^ 2 / 4 := fun h =>
    Finset.sum_congr rfl fun i _ => if_pos (h i)
  rw [hsum]
  by_cases hj : j = 0
  · have hev := hj0.mp hj
    have hno4 : ¬ (j = 4 ∧ Q = q - 1) := fun h => by omega
    rw [if_neg hno4, add_zero, ← hQ_ev hev]
    by_cases hQe : Q = q
    · rw [if_pos (by omega), if_pos ⟨hev, hQe⟩]
    · rw [if_neg (by omega), if_neg (fun h => hQe h.2)]
  · have hno_ev : ¬ ((∀ i : Fin d, Even (x i).val) ∧ ∑ i : Fin d, (x i).val ^ 2 / 4 = q) := by
      rintro ⟨hev, _⟩; exact hj (hj0.mpr hev)
    rw [if_neg hno_ev, zero_add]
    by_cases hj4 : j = 4
    · by_cases hQe : Q = q - 1
      · rw [if_pos (by omega), if_pos ⟨hj4, hQe⟩]
      · rw [if_neg (by omega), if_neg (fun h => hQe h.2)]
    · rw [if_neg (by omega), if_neg (fun h => hj4 h.1)]

private lemma sphereTensor_8m1_split {d m : ℕ} (hd : d ≤ 6) :
    sphereTensor ℝ d (8 * m + 1) =
      polyDerivCoeff d (2 * m) (evenPoly (Nat.sqrt (8 * m + 1))) (oddPoly (Nat.sqrt (8 * m + 1))) +
      fun x : Fin d → Fin (Nat.sqrt (8 * m + 1) + 1) =>
        if (univ.filter (fun i : Fin d => Odd (x i).val)).card = 5 ∧
            (∑ i : Fin d, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * m - 1 ∧
            1 ≤ m
        then 1 else 0 := by
  funext x
  simp only [Pi.add_apply, sphereTensor, eval_even_odd_deriv]
  set Q := ∑ i : Fin d, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4
  set j := (univ.filter (fun i : Fin d => Odd (x i).val)).card
  have hsum := sum_sq_eq_four_mul_Q_add_oddCount x
  have hjle : j ≤ 6 := (Finset.card_filter_le _ _).trans (by simp; omega)
  have hQ_sum : ∑ i : Fin d, (if Odd (x i).val then ((x i).val ^ 2 - 1) / 4 else (x i).val ^ 2 / 4) = Q := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Even (x i).val
    · rw [if_neg (Nat.not_odd_iff_even.mpr h), if_pos h]
    · rw [if_pos (Nat.not_even_iff_odd.mp h), if_neg h]
  have hj1 : j = 1 ↔ ∃ i : Fin d, Odd (x i).val ∧ ∀ k : Fin d, k ≠ i → Even (x k).val := by
    constructor
    · intro h
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h
      have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin d => Odd (x i).val) := by
        rw [hi₀]; exact mem_singleton_self i₀
      refine ⟨i₀, (mem_filter.mp hi₀_mem).2, fun k hki => ?_⟩
      by_contra hne
      have hk_mem : k ∈ ({i₀} : Finset (Fin d)) :=
        hi₀ ▸ mem_filter.mpr ⟨mem_univ k, Nat.not_even_iff_odd.mp hne⟩
      exact hki (mem_singleton.mp hk_mem)
    · rintro ⟨i₀, hi₀, hrest⟩
      have heq : univ.filter (fun i : Fin d => Odd (x i).val) = {i₀} := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun ho => by by_contra h; exact Nat.not_odd_iff_even.mpr (hrest k h) ho, fun h => h ▸ hi₀⟩
      simp [j, heq]
  rw [hQ_sum, hsum]
  by_cases hj1' : j = 1
  · have hno5 : ¬ (j = 5 ∧ Q = 2 * m - 1 ∧ 1 ≤ m) := fun h => by omega
    rw [if_neg hno5, add_zero]
    have hex := hj1.mp hj1'
    by_cases hQe : Q = 2 * m
    · rw [if_pos (by omega), if_pos ⟨hex, hQe⟩]
    · rw [if_neg (by omega), if_neg (fun h => hQe h.2)]
  · have hno1 : ¬ ((∃ i : Fin d, Odd (x i).val ∧ ∀ k : Fin d, k ≠ i → Even (x k).val) ∧ Q = 2 * m) :=
      fun h => hj1' (hj1.mpr h.1)
    rw [if_neg hno1, zero_add]
    by_cases hj5 : j = 5
    · by_cases hm : 1 ≤ m
      · by_cases hQe : Q = 2 * m - 1
        · rw [if_pos (by omega), if_pos ⟨hj5, hQe, hm⟩]
        · rw [if_neg (by omega), if_neg (fun h => hQe h.2.1)]
      · rw [if_neg (by omega), if_neg (fun h => hm h.2.2)]
    · rw [if_neg (by omega), if_neg (fun h => hj5 h.1)]

/-- Lemma `lem:mod8-sphere`(a) (`d = 3`): `s_3(4n) = s_3(n)`, `s_3(1) = 2`, and
`s_3(8m + 1) ≤ 4m + 2`. -/
theorem mod8_sphere_3 :
    (∀ n : ℕ, 1 ≤ n → sphereBorderRank 3 (4 * n) = sphereBorderRank 3 n) ∧
    sphereBorderRank 3 1 = 2 ∧
    (∀ m : ℕ, sphereBorderRank 3 (8 * m + 1) ≤ ((4 * m + 2 : ℕ) : ℕ∞)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    refine sphereTensor_mod4_even_only rfl fun x hsum => ?_
    have h4 := sum_sq_eq_four_mul_Q_add_oddCount x
    set j := (univ.filter (fun i : Fin 3 => Odd (x i).val)).card
    have hjle : j ≤ 3 := (Finset.card_filter_le _ _).trans (by simp)
    have hj0 : j = 0 := by omega
    have hemp : univ.filter (fun i : Fin 3 => Odd (x i).val) = ∅ := Finset.card_eq_zero.mp hj0
    intro i
    exact Nat.not_odd_iff_even.mp fun ho => by
      have : i ∈ (∅ : Finset (Fin 3)) := hemp ▸ mem_filter.mpr ⟨mem_univ i, ho⟩
      simp at this
  · apply le_antisymm
    · have hsqrt1 : Nat.sqrt 1 ≤ 1 := by rw [show (1 : ℕ) = 1 * 1 from rfl, Nat.sqrt_eq]
      rw [← symBorderRank_sphereTensorOn_eq (d := 3) (R := 1) (M := 1) hsqrt1]
      have heq : sphereTensorOn ℝ 3 1 1 =
          polyDerivCoeff 3 0
            (fun a : Fin 2 => Polynomial.C (if a.val = 0 then (1 : ℝ) else 0))
            (fun a : Fin 2 => Polynomial.C (if a.val = 1 then (1 : ℝ) else 0)) := by
        rw [polyDerivCoeff_C_tip 3 1 (le_refl 1)]
        funext x
        simp only [sphereTensorOn]
        congr 1; apply propext; constructor
        · intro hsum
          have hle1 : ∀ i : Fin 3, (x i).val ≤ 1 := fun i => by have := (x i).isLt; omega
          have hex : ∃ i : Fin 3, (x i).val = 1 := by
            by_contra hall; push Not at hall
            have h0 : ∀ i : Fin 3, (x i).val = 0 := fun i => by have := hle1 i; have := hall i; omega
            simp [h0] at hsum
          obtain ⟨i₀, hi₀⟩ := hex
          refine ⟨i₀, hi₀, fun j hji => ?_⟩
          rw [← Finset.add_sum_erase _ _ (mem_univ i₀), hi₀] at hsum
          have hjsq : (x j).val ^ 2 ≤ ∑ k ∈ univ.erase i₀, (x k).val ^ 2 :=
            Finset.single_le_sum (f := fun k : Fin 3 => (x k).val ^ 2)
              (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hji, mem_univ j⟩)
          nlinarith
        · rintro ⟨i₀, hi₀, hrest⟩
          rw [Finset.sum_eq_single i₀]
          · rw [hi₀]; norm_num
          · intro j _ hji; rw [hrest j hji]; norm_num
          · intro h; exact (h (mem_univ _)).elim
      rw [heq]
      simpa using primitive_b_deriv 3 0 _ _
    · -- Lower bound `2 ≤ s_3(1)` via the `1:2` flattening rank
      refine le_trans ?_ ((cutFlatteningRank_le_borderRank ℝ (by omega : 1 ≤ 3) (sphereTensor ℝ 3 1)).trans
        (borderRank_le_symBorderRank ℝ (sphereTensor ℝ 3 1)))
      have hsqrt1 : Nat.sqrt 1 = 1 := by rw [show (1 : ℕ) = 1 * 1 from rfl, Nat.sqrt_eq]
      have h2 : 2 ≤ cutFlatteningRank ℝ (by omega : 1 ≤ 3) (sphereTensor ℝ 3 1) := by
        let r : Fin 2 → (Fin 1 → Fin (Nat.sqrt 1 + 1)) :=
          ![fun _ => ⟨0, by omega⟩, fun _ => ⟨1, by omega⟩]
        let c : Fin 2 → (Fin 2 → Fin (Nat.sqrt 1 + 1)) :=
          ![![⟨1, by omega⟩, ⟨0, by omega⟩], ![⟨0, by omega⟩, ⟨0, by omega⟩]]
        have hsub : (cutFlattening (by omega : 1 ≤ 3) (sphereTensor ℝ 3 1)).submatrix r c = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [cutFlattening, sphereTensor, cutCombine, r, c, Fin.sum_univ_three]
        have hdet : ((cutFlattening (by omega : 1 ≤ 3) (sphereTensor ℝ 3 1)).submatrix r c).det ≠ 0 := by
          rw [hsub, Matrix.det_one]; exact one_ne_zero
        calc 2 = ((cutFlattening (by omega : 1 ≤ 3) (sphereTensor ℝ 3 1)).submatrix r c).rank := by
              rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
          _ ≤ cutFlatteningRank ℝ (by omega : 1 ≤ 3) (sphereTensor ℝ 3 1) :=
              Matrix.rank_submatrix_le _ r c
      exact_mod_cast h2
  · intro m
    have hsplit := sphereTensor_8m1_split (d := 3) (m := m) (by omega)
    have hzero : (fun x : Fin 3 → Fin (Nat.sqrt (8 * m + 1) + 1) =>
        if (univ.filter (fun i : Fin 3 => Odd (x i).val)).card = 5 ∧
            (∑ i : Fin 3, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * m - 1 ∧
            1 ≤ m
        then (1 : ℝ) else 0) = 0 := by
      funext x
      have hjle : (univ.filter (fun i : Fin 3 => Odd (x i).val)).card ≤ 3 :=
        (Finset.card_filter_le _ _).trans (by simp)
      simp [show (univ.filter (fun i : Fin 3 => Odd (x i).val)).card ≠ 5 by omega]
    rw [sphereBorderRank, hsplit, hzero, add_zero]
    have h := primitive_b_deriv 3 (2 * m) (evenPoly (Nat.sqrt (8 * m + 1))) (oddPoly (Nat.sqrt (8 * m + 1)))
    simpa [show 2 * (2 * m + 1) = 4 * m + 2 by omega] using h

/-- Lemma `lem:mod8-sphere`(b) (`d = 4`): `s_4(8m) = s_4(2m)`, `s_4(4) ≤ 3`,
`s_4(4q') ≤ s_4(q') + (q' + 1)/2` for odd `q'`, and `s_4(8m + 1) ≤ 4m + 2`. -/
theorem mod8_sphere_4 :
    (∀ m : ℕ, 1 ≤ m → sphereBorderRank 4 (8 * m) = sphereBorderRank 4 (2 * m)) ∧
    sphereBorderRank 4 4 ≤ 3 ∧
    (∀ q' : ℕ, Odd q' → sphereBorderRank 4 (4 * q') ≤ sphereBorderRank 4 q' + (((q' + 1) / 2 : ℕ) : ℕ∞)) ∧
    (∀ m : ℕ, sphereBorderRank 4 (8 * m + 1) ≤ ((4 * m + 2 : ℕ) : ℕ∞)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m _
    refine sphereTensor_mod4_even_only (by omega : 8 * m = 4 * (2 * m)) fun x hsum => ?_
    have h4 := sum_sq_eq_four_mul_Q_add_oddCount x
    set j := (univ.filter (fun i : Fin 4 => Odd (x i).val)).card
    have hjle : j ≤ 4 := (Finset.card_filter_le _ _).trans (by simp)
    have hj04 : j = 0 ∨ j = 4 := by omega
    rcases hj04 with hj0 | hj4
    · have hemp : univ.filter (fun i : Fin 4 => Odd (x i).val) = ∅ := Finset.card_eq_zero.mp hj0
      intro i
      exact Nat.not_odd_iff_even.mp fun ho => by
        have : i ∈ (∅ : Finset (Fin 4)) := hemp ▸ mem_filter.mpr ⟨mem_univ i, ho⟩
        simp at this
    · exfalso
      have hall : ∀ i : Fin 4, Odd (x i).val := by
        have heq : univ.filter (fun i : Fin 4 => Odd (x i).val) = univ :=
          Finset.eq_univ_of_card _ (by simpa using hj4)
        intro i
        have hi : i ∈ univ.filter (fun i : Fin 4 => Odd (x i).val) := by rw [heq]; exact mem_univ i
        exact (mem_filter.mp hi).2
      have hQ_ev : Even (∑ i : Fin 4, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) := by
        have h2 : (∑ i : Fin 4, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) =
            2 * ∑ i : Fin 4, ((x i).val ^ 2 - 1) / 8 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [if_neg (Nat.not_even_iff_odd.mpr (hall i)), (nat_sq_div4_odd (hall i)).2]
        rw [h2]; exact ⟨_, by ring⟩
      obtain ⟨k, hk⟩ := hQ_ev
      omega
  · -- `s_4(4) ≤ 3`: `S_{4,4} = 4 x_0^3 x_2 + x_1^4`
    have hsqrt4 : Nat.sqrt 4 ≤ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.sqrt_eq]
    rw [← symBorderRank_sphereTensorOn_eq (d := 4) (R := 2) (M := 4) hsqrt4]
    let T1 : (Fin 4 → Fin 3) → ℝ :=
      polyDerivCoeff 4 0
        (fun a => Polynomial.C (if a.val = 0 then (1 : ℝ) else 0))
        (fun a => Polynomial.C (if a.val = 2 then (1 : ℝ) else 0))
    let T2 : (Fin 4 → Fin 3) → ℝ :=
      fun x => ∏ i : Fin 4, if (x i).val = 1 then (1 : ℝ) else 0
    have heq : sphereTensorOn ℝ 4 2 4 = T1 + T2 := by
      funext x
      have htip := congrFun (polyDerivCoeff_C_tip 4 2 (by omega)) x
      simp only [Pi.add_apply, sphereTensorOn, T1, htip, T2]
      have hle2 : ∀ i : Fin 4, (x i).val ≤ 2 := fun i => by have := (x i).isLt; omega
      by_cases hex2 : ∃ i : Fin 4, (x i).val = 2
      · obtain ⟨i₀, hi₀⟩ := hex2
        have hT2 : (∏ i : Fin 4, if (x i).val = 1 then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (mem_univ i₀) (if_neg (by omega))
        rw [hT2, add_zero]
        by_cases hrest : ∀ j : Fin 4, j ≠ i₀ → (x j).val = 0
        · have hsum : ∑ i : Fin 4, (x i).val ^ 2 = 4 := by
            rw [Finset.sum_eq_single i₀, hi₀]
            · norm_num
            · intro j _ hji; rw [hrest j hji]; norm_num
            · intro h; exact (h (mem_univ _)).elim
          rw [if_pos hsum, if_pos ⟨i₀, hi₀, hrest⟩]
        · push Not at hrest
          obtain ⟨j₀, hj₀ne, hj₀pos⟩ := hrest
          have hsum : ∑ i : Fin 4, (x i).val ^ 2 ≠ 4 := by
            have hpair : (x i₀).val ^ 2 + (x j₀).val ^ 2 ≤ ∑ i : Fin 4, (x i).val ^ 2 := by
              have := Finset.sum_le_sum_of_subset (f := fun i : Fin 4 => (x i).val ^ 2)
                (show ({i₀, j₀} : Finset (Fin 4)) ⊆ univ from subset_univ _)
              rwa [Finset.sum_pair hj₀ne.symm] at this
            have hj1 : 1 ≤ (x j₀).val := by omega
            have : 1 ≤ (x j₀).val ^ 2 := by nlinarith
            rw [hi₀] at hpair; omega
          have hno : ¬ ∃ i : Fin 4, (x i).val = 2 ∧ ∀ j : Fin 4, j ≠ i → (x j).val = 0 := by
            rintro ⟨i, _, hall⟩
            by_cases h : i = i₀
            · subst h; exact hj₀pos (hall j₀ hj₀ne)
            · have := hall i₀ (Ne.symm h); omega
          rw [if_neg hsum, if_neg hno]
      · push Not at hex2
        have hle1 : ∀ i : Fin 4, (x i).val ≤ 1 := fun i => by have := hle2 i; have := hex2 i; omega
        have hno : ¬ ∃ i : Fin 4, (x i).val = 2 ∧ ∀ j : Fin 4, j ≠ i → (x j).val = 0 := by
          rintro ⟨i, hi, _⟩; exact hex2 i hi
        rw [if_neg hno, zero_add]
        by_cases hall1 : ∀ i : Fin 4, (x i).val = 1
        · have hsum : ∑ i : Fin 4, (x i).val ^ 2 = 4 := by simp [hall1]
          rw [if_pos hsum, Finset.prod_eq_one fun i _ => if_pos (hall1 i)]
        · push Not at hall1
          obtain ⟨i₀, hi₀⟩ := hall1
          have hi₀0 : (x i₀).val = 0 := by have := hle1 i₀; omega
          have hsum : ∑ i : Fin 4, (x i).val ^ 2 ≠ 4 := by
            rw [← Finset.add_sum_erase _ _ (mem_univ i₀), hi₀0, zero_pow two_ne_zero, zero_add]
            have hle3 : ∑ i ∈ univ.erase i₀, (x i).val ^ 2 ≤ 3 := by
              calc ∑ i ∈ univ.erase i₀, (x i).val ^ 2 ≤ ∑ _i ∈ univ.erase i₀, 1 :=
                    Finset.sum_le_sum fun i _ => by have := hle1 i; nlinarith
                _ = 3 := by simp
            omega
          rw [if_neg hsum, Finset.prod_eq_zero (mem_univ i₀) (if_neg hi₀)]
    rw [heq]
    have h1 : symBorderRank ℝ T1 ≤ (2 : ℕ∞) := by simpa using primitive_b_deriv 4 0 _ _
    have h2 : symBorderRank ℝ T2 ≤ (1 : ℕ∞) :=
      (HasWaringRankLe.hasSymBorderRankLe
        ⟨fun _ => 1, fun _ a => if a.val = 1 then (1 : ℝ) else 0, fun _ => by simp [T2]⟩).symBorderRank_le
    exact (symBorderRank_add_le ℝ T1 T2).trans (add_le_add h1 h2)
  · intro q' hq'
    obtain ⟨k, rfl⟩ := hq'
    have hsplit := sphereTensor_mod4_split (d := 4) (M := 4 * (2 * k + 1)) (q := 2 * k + 1) rfl (by omega) (by omega)
    have hrem : (fun x : Fin 4 → Fin (Nat.sqrt (4 * (2 * k + 1)) + 1) =>
        if (univ.filter (fun i : Fin 4 => Odd (x i).val)).card = 4 ∧
            (∑ i : Fin 4, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * k + 1 - 1
        then (1 : ℝ) else 0) =
        polyPowerCoeff 4 k (oddHalfPoly (Nat.sqrt (4 * (2 * k + 1)))) := by
      funext x
      rw [eval_oddHalfPoly_pow]
      congr 1; apply propext
      have h4iff : (univ.filter (fun i : Fin 4 => Odd (x i).val)).card = 4 ↔ ∀ i : Fin 4, Odd (x i).val := by
        constructor
        · intro h i
          have heq : univ.filter (fun i : Fin 4 => Odd (x i).val) = univ := Finset.eq_univ_of_card _ (by simpa using h)
          have hi : i ∈ univ.filter (fun i : Fin 4 => Odd (x i).val) := by rw [heq]; exact mem_univ i
          exact (mem_filter.mp hi).2
        · intro h; simp [Finset.filter_true_of_mem fun i _ => h i]
      constructor
      · rintro ⟨h4, hsum⟩
        have hall := h4iff.mp h4
        refine ⟨hall, ?_⟩
        have h2 : (∑ i : Fin 4, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) =
            2 * ∑ i : Fin 4, ((x i).val ^ 2 - 1) / 8 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [if_neg (Nat.not_even_iff_odd.mpr (hall i)), (nat_sq_div4_odd (hall i)).2]
        omega
      · rintro ⟨hall, hsum⟩
        refine ⟨h4iff.mpr hall, ?_⟩
        have h2 : (∑ i : Fin 4, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) =
            2 * ∑ i : Fin 4, ((x i).val ^ 2 - 1) / 8 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [if_neg (Nat.not_even_iff_odd.mpr (hall i)), (nat_sq_div4_odd (hall i)).2]
        omega
    have h2sq : 2 * Nat.sqrt (2 * k + 1) ≤ Nat.sqrt (4 * (2 * k + 1)) := by
      rw [Nat.le_sqrt]; have := Nat.sqrt_le (2 * k + 1); nlinarith
    rw [sphereBorderRank, hsplit, hrem]
    refine (symBorderRank_add_le ℝ _ _).trans ?_
    rw [symBorderRank_evenSphereTensor_eq h2sq]
    have h1 := primitive_a_eq 4 k (oddHalfPoly (Nat.sqrt (4 * (2 * k + 1))))
    have hk : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hk]
    exact add_le_add le_rfl h1
  · intro m
    have hsplit := sphereTensor_8m1_split (d := 4) (m := m) (by omega)
    have hzero : (fun x : Fin 4 → Fin (Nat.sqrt (8 * m + 1) + 1) =>
        if (univ.filter (fun i : Fin 4 => Odd (x i).val)).card = 5 ∧
            (∑ i : Fin 4, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * m - 1 ∧
            1 ≤ m
        then (1 : ℝ) else 0) = 0 := by
      funext x
      have hjle : (univ.filter (fun i : Fin 4 => Odd (x i).val)).card ≤ 4 :=
        (Finset.card_filter_le _ _).trans (by simp)
      simp [show (univ.filter (fun i : Fin 4 => Odd (x i).val)).card ≠ 5 by omega]
    rw [sphereBorderRank, hsplit, hzero, add_zero]
    have h := primitive_b_deriv 4 (2 * m) (evenPoly (Nat.sqrt (8 * m + 1))) (oddPoly (Nat.sqrt (8 * m + 1)))
    simpa [show 2 * (2 * m + 1) = 4 * m + 2 by omega] using h

/-- Lemma `lem:mod8-sphere`(c) (`d = 5`): `s_5(8m) ≤ s_5(2m) + 2m`, `s_5(4) ≤ 4`,
`s_5(4q') ≤ s_5(q') + q' + 1` for odd `q'`, and `s_5(8m + 1) ≤ 4m + 2`. -/
theorem mod8_sphere_5 :
    (∀ m : ℕ, 1 ≤ m → sphereBorderRank 5 (8 * m) ≤ sphereBorderRank 5 (2 * m) + ((2 * m : ℕ) : ℕ∞)) ∧
    sphereBorderRank 5 4 ≤ 4 ∧
    (∀ q' : ℕ, Odd q' → sphereBorderRank 5 (4 * q') ≤ sphereBorderRank 5 q' + ((q' + 1 : ℕ) : ℕ∞)) ∧
    (∀ m : ℕ, sphereBorderRank 5 (8 * m + 1) ≤ ((4 * m + 2 : ℕ) : ℕ∞)) := by
  have h5_four : ∀ {R : ℕ} (x : Fin 5 → Fin (R + 1)),
      (univ.filter (fun i : Fin 5 => Odd (x i).val)).card = 4 ↔
        ∃ i : Fin 5, Even (x i).val ∧ ∀ j : Fin 5, j ≠ i → Odd (x j).val := by
    intro R x
    constructor
    · intro h
      have hpart := card_filter_odd_add_even x
      have hne : (univ.filter (fun i : Fin 5 => Even (x i).val)).card = 1 := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hne
      have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin 5 => Even (x i).val) := by
        rw [hi₀]; exact mem_singleton_self i₀
      refine ⟨i₀, (mem_filter.mp hi₀_mem).2, fun j hji => ?_⟩
      by_contra hno
      have hj_mem : j ∈ ({i₀} : Finset (Fin 5)) :=
        hi₀ ▸ mem_filter.mpr ⟨mem_univ j, Nat.not_odd_iff_even.mp hno⟩
      exact hji (mem_singleton.mp hj_mem)
    · rintro ⟨i₀, hi₀, hrest⟩
      have heq : univ.filter (fun i : Fin 5 => Odd (x i).val) = univ.erase i₀ := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
        exact ⟨fun ho hji => by subst hji; exact Nat.not_odd_iff_even.mpr hi₀ ho, hrest j⟩
      simp [heq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    let R := Nat.sqrt (8 * m)
    have hdisj : ∀ a : Fin (R + 1), ¬ (Odd a.val ∧ a.val % 4 = 2) := fun a ⟨⟨k, hk⟩, h2⟩ => by omega
    have hsplit := sphereTensor_mod4_split (d := 5) (M := 8 * m) (q := 2 * m) (by omega) (by omega) (by omega)
    have hrem : (fun x : Fin 5 → Fin (R + 1) =>
        if (univ.filter (fun i : Fin 5 => Odd (x i).val)).card = 4 ∧
            (∑ i : Fin 5, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * m - 1
        then (1 : ℝ) else 0) =
        polyDerivCoeff 5 (m - 1) (oddHalfPoly R) (evenMinusPoly R) := by
      funext x
      rw [eval_oddHalf_evenMinus_deriv]
      congr 1; apply propext; constructor
      · rintro ⟨h4, hsum⟩
        obtain ⟨i₀, hi₀ev, hrest⟩ := (h5_four x).mp h4
        have hmod2 : (x i₀).val % 4 = 2 := by
          have hpar : (x i₀).val % 4 = 0 ∨ (x i₀).val % 4 = 2 := by obtain ⟨k, hk⟩ := hi₀ev; omega
          rcases hpar with h0 | h2
          · exfalso
            rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev] at hsum
            have h1 := (nat_sq_div8_mod4_zero h0).2
            have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
                2 * ∑ j ∈ univ.erase i₀, ((x j).val ^ 2 - 1) / 8 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
              have ho := hrest j (mem_erase.mp hj).1
              rw [if_neg (Nat.not_even_iff_odd.mpr ho), (nat_sq_div4_odd ho).2]
            omega
          · exact h2
        refine ⟨⟨i₀, hmod2, hrest⟩, ?_⟩
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev] at hsum
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hmod2]
        have h1 := (nat_sq_div8_mod4_two hmod2).2
        have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
            2 * ∑ j ∈ univ.erase i₀, (if (x j).val % 4 = 2 then ((x j).val ^ 2 - 4) / 8 else ((x j).val ^ 2 - 1) / 8) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
          have ho := hrest j (mem_erase.mp hj).1
          rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg (fun h => hdisj (x j) ⟨ho, h⟩),
            (nat_sq_div4_odd ho).2]
        omega
      · rintro ⟨⟨i₀, hmod2, hrest⟩, hsum⟩
        have hi₀ev : Even (x i₀).val := ⟨(x i₀).val / 2, by omega⟩
        refine ⟨(h5_four x).mpr ⟨i₀, hi₀ev, hrest⟩, ?_⟩
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hmod2] at hsum
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev]
        have h1 := (nat_sq_div8_mod4_two hmod2).2
        have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
            2 * ∑ j ∈ univ.erase i₀, (if (x j).val % 4 = 2 then ((x j).val ^ 2 - 4) / 8 else ((x j).val ^ 2 - 1) / 8) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
          have ho := hrest j (mem_erase.mp hj).1
          rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg (fun h => hdisj (x j) ⟨ho, h⟩),
            (nat_sq_div4_odd ho).2]
        omega
    have h2sq : 2 * Nat.sqrt (2 * m) ≤ R := by
      dsimp only [R]; rw [Nat.le_sqrt]; have := Nat.sqrt_le (2 * m); nlinarith
    rw [sphereBorderRank, hsplit, hrem]
    refine (symBorderRank_add_le ℝ _ _).trans ?_
    rw [symBorderRank_evenSphereTensor_eq h2sq]
    have h1 : symBorderRank ℝ (polyDerivCoeff 5 (m - 1) (oddHalfPoly R) (evenMinusPoly R)) ≤ ((2 * m : ℕ) : ℕ∞) := by
      have h := primitive_b_deriv 5 (m - 1) (oddHalfPoly R) (evenMinusPoly R)
      rwa [show 2 * (m - 1 + 1) = 2 * m by omega] at h
    exact add_le_add le_rfl h1
  · -- `s_5(4) ≤ 4`: `S_{5,4} = 5 x_0^4 x_2 + 5 x_0 x_1^4`
    have hsqrt4 : Nat.sqrt 4 ≤ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.sqrt_eq]
    rw [← symBorderRank_sphereTensorOn_eq (d := 5) (R := 2) (M := 4) hsqrt4]
    have hdisj01 : ∀ a : Fin 3, ¬ (a.val = 1 ∧ a.val = 0) := fun _ ⟨h1, h0⟩ => by omega
    let T1 : (Fin 5 → Fin 3) → ℝ :=
      polyDerivCoeff 5 0
        (fun a => Polynomial.C (if a.val = 0 then (1 : ℝ) else 0))
        (fun a => Polynomial.C (if a.val = 2 then (1 : ℝ) else 0))
    let T2 : (Fin 5 → Fin 3) → ℝ :=
      polyDerivCoeff 5 0
        (fun a => if a.val = 1 then Polynomial.monomial 0 (1 : ℝ) else 0)
        (fun a => if a.val = 0 then Polynomial.monomial 0 (1 : ℝ) else 0)
    have heq : sphereTensorOn ℝ 5 2 4 = T1 + T2 := by
      funext x
      have hT1 := congrFun (polyDerivCoeff_C_tip 5 2 (by omega)) x
      have hT2 : T2 x = if ∃ i : Fin 5, (x i).val = 0 ∧ ∀ j : Fin 5, j ≠ i → (x j).val = 1 then 1 else 0 := by
        simpa [T2] using polyDerivCoeff_ite_monomial 5 0 (fun a : Fin 3 => a.val = 1)
          (fun a : Fin 3 => a.val = 0) hdisj01 (fun _ => 0) (fun _ => 0) x
      simp only [Pi.add_apply, sphereTensorOn, T1, hT1, hT2]
      have hle2 : ∀ i : Fin 5, (x i).val ≤ 2 := fun i => by have := (x i).isLt; omega
      by_cases hex2 : ∃ i : Fin 5, (x i).val = 2
      · obtain ⟨i₀, hi₀⟩ := hex2
        have hno2 : ¬ ∃ i : Fin 5, (x i).val = 0 ∧ ∀ j : Fin 5, j ≠ i → (x j).val = 1 := by
          rintro ⟨i, hi, hall⟩
          by_cases h : i = i₀
          · subst h; omega
          · have := hall i₀ (Ne.symm h); omega
        rw [if_neg hno2, add_zero]
        by_cases hrest : ∀ j : Fin 5, j ≠ i₀ → (x j).val = 0
        · have hsum : ∑ i : Fin 5, (x i).val ^ 2 = 4 := by
            rw [Finset.sum_eq_single i₀, hi₀]
            · norm_num
            · intro j _ hji; rw [hrest j hji]; norm_num
            · intro h; exact (h (mem_univ _)).elim
          rw [if_pos hsum, if_pos ⟨i₀, hi₀, hrest⟩]
        · push Not at hrest
          obtain ⟨j₀, hj₀ne, hj₀pos⟩ := hrest
          have hsum : ∑ i : Fin 5, (x i).val ^ 2 ≠ 4 := by
            have hpair : (x i₀).val ^ 2 + (x j₀).val ^ 2 ≤ ∑ i : Fin 5, (x i).val ^ 2 := by
              have := Finset.sum_le_sum_of_subset (f := fun i : Fin 5 => (x i).val ^ 2)
                (show ({i₀, j₀} : Finset (Fin 5)) ⊆ univ from subset_univ _)
              rwa [Finset.sum_pair hj₀ne.symm] at this
            have hj1 : 1 ≤ (x j₀).val := by omega
            have : 1 ≤ (x j₀).val ^ 2 := by nlinarith
            rw [hi₀] at hpair; omega
          have hno1 : ¬ ∃ i : Fin 5, (x i).val = 2 ∧ ∀ j : Fin 5, j ≠ i → (x j).val = 0 := by
            rintro ⟨i, _, hall⟩
            by_cases h : i = i₀
            · subst h; exact hj₀pos (hall j₀ hj₀ne)
            · have := hall i₀ (Ne.symm h); omega
          rw [if_neg hsum, if_neg hno1]
      · push Not at hex2
        have hle1 : ∀ i : Fin 5, (x i).val ≤ 1 := fun i => by have := hle2 i; have := hex2 i; omega
        have hno1 : ¬ ∃ i : Fin 5, (x i).val = 2 ∧ ∀ j : Fin 5, j ≠ i → (x j).val = 0 := by
          rintro ⟨i, hi, _⟩; exact hex2 i hi
        rw [if_neg hno1, zero_add]
        have hsq_eq : ∑ i : Fin 5, (x i).val ^ 2 = (univ.filter (fun i : Fin 5 => (x i).val = 1)).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := hle1 i
          interval_cases (x i).val <;> simp
        rw [hsq_eq]
        congr 1; apply propext; constructor
        · intro h4
          have h0card : (univ.filter (fun i : Fin 5 => (x i).val = 0)).card = 1 := by
            have hpart := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin 5)))
              (p := fun i : Fin 5 => (x i).val = 1) (f := fun _ => (1 : ℕ))
            have heq0 : univ.filter (fun i : Fin 5 => ¬ (x i).val = 1) =
                univ.filter (fun i : Fin 5 => (x i).val = 0) := by
              ext i; simp only [mem_filter, mem_univ, true_and]; have := hle1 i; omega
            rw [heq0] at hpart
            simp only [Finset.sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at hpart; omega
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h0card
          have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin 5 => (x i).val = 0) := by
            rw [hi₀]; exact mem_singleton_self i₀
          refine ⟨i₀, (mem_filter.mp hi₀_mem).2, fun j hji => ?_⟩
          have hj0 : (x j).val ≠ 0 := fun h => hji (mem_singleton.mp (hi₀ ▸ mem_filter.mpr ⟨mem_univ j, h⟩))
          have := hle1 j; omega
        · rintro ⟨i₀, hi₀, hrest⟩
          have heq : univ.filter (fun i : Fin 5 => (x i).val = 1) = univ.erase i₀ := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
            exact ⟨fun h hji => by subst hji; omega, hrest j⟩
          simp [heq]
    rw [heq]
    have h1 : symBorderRank ℝ T1 ≤ (2 : ℕ∞) := by simpa using primitive_b_deriv 5 0 _ _
    have h2 : symBorderRank ℝ T2 ≤ (2 : ℕ∞) := by simpa using primitive_b_deriv 5 0 _ _
    exact (symBorderRank_add_le ℝ T1 T2).trans (add_le_add h1 h2)
  · intro q' hq'
    obtain ⟨k, rfl⟩ := hq'
    let R := Nat.sqrt (4 * (2 * k + 1))
    have hdisj : ∀ a : Fin (R + 1), ¬ (Odd a.val ∧ a.val % 4 = 0) := fun a ⟨⟨t, ht⟩, h0⟩ => by omega
    have hsplit := sphereTensor_mod4_split (d := 5) (M := 4 * (2 * k + 1)) (q := 2 * k + 1) rfl (by omega) (by omega)
    have hrem : (fun x : Fin 5 → Fin (R + 1) =>
        if (univ.filter (fun i : Fin 5 => Odd (x i).val)).card = 4 ∧
            (∑ i : Fin 5, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * k + 1 - 1
        then (1 : ℝ) else 0) =
        polyDerivCoeff 5 k (oddHalfPoly R) (evenPlusPoly R) := by
      funext x
      rw [eval_oddHalf_evenPlus_deriv]
      congr 1; apply propext; constructor
      · rintro ⟨h4, hsum⟩
        obtain ⟨i₀, hi₀ev, hrest⟩ := (h5_four x).mp h4
        have hmod0 : (x i₀).val % 4 = 0 := by
          have hpar : (x i₀).val % 4 = 0 ∨ (x i₀).val % 4 = 2 := by obtain ⟨t, ht⟩ := hi₀ev; omega
          rcases hpar with h0 | h2
          · exact h0
          · exfalso
            rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev] at hsum
            have h1 := (nat_sq_div8_mod4_two h2).2
            have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
                2 * ∑ j ∈ univ.erase i₀, ((x j).val ^ 2 - 1) / 8 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
              have ho := hrest j (mem_erase.mp hj).1
              rw [if_neg (Nat.not_even_iff_odd.mpr ho), (nat_sq_div4_odd ho).2]
            omega
        refine ⟨⟨i₀, hmod0, hrest⟩, ?_⟩
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev] at hsum
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hmod0]
        have h1 := (nat_sq_div8_mod4_zero hmod0).2
        have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
            2 * ∑ j ∈ univ.erase i₀, (if (x j).val % 4 = 0 then (x j).val ^ 2 / 8 else ((x j).val ^ 2 - 1) / 8) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
          have ho := hrest j (mem_erase.mp hj).1
          rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg (fun h => hdisj (x j) ⟨ho, h⟩),
            (nat_sq_div4_odd ho).2]
        omega
      · rintro ⟨⟨i₀, hmod0, hrest⟩, hsum⟩
        have hi₀ev : Even (x i₀).val := ⟨(x i₀).val / 2, by omega⟩
        refine ⟨(h5_four x).mpr ⟨i₀, hi₀ev, hrest⟩, ?_⟩
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hmod0] at hsum
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev]
        have h1 := (nat_sq_div8_mod4_zero hmod0).2
        have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
            2 * ∑ j ∈ univ.erase i₀, (if (x j).val % 4 = 0 then (x j).val ^ 2 / 8 else ((x j).val ^ 2 - 1) / 8) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
          have ho := hrest j (mem_erase.mp hj).1
          rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg (fun h => hdisj (x j) ⟨ho, h⟩),
            (nat_sq_div4_odd ho).2]
        omega
    have h2sq : 2 * Nat.sqrt (2 * k + 1) ≤ R := by
      dsimp only [R]; rw [Nat.le_sqrt]; have := Nat.sqrt_le (2 * k + 1); nlinarith
    rw [sphereBorderRank, hsplit, hrem]
    refine (symBorderRank_add_le ℝ _ _).trans ?_
    rw [symBorderRank_evenSphereTensor_eq h2sq]
    have h1 : symBorderRank ℝ (polyDerivCoeff 5 k (oddHalfPoly R) (evenPlusPoly R)) ≤ ((2 * k + 1 + 1 : ℕ) : ℕ∞) := by
      have h := primitive_b_deriv 5 k (oddHalfPoly R) (evenPlusPoly R)
      rwa [show 2 * (k + 1) = 2 * k + 1 + 1 by omega] at h
    exact add_le_add le_rfl h1
  · intro m
    have hsplit := sphereTensor_8m1_split (d := 5) (m := m) (by omega)
    have hzero : (fun x : Fin 5 → Fin (Nat.sqrt (8 * m + 1) + 1) =>
        if (univ.filter (fun i : Fin 5 => Odd (x i).val)).card = 5 ∧
            (∑ i : Fin 5, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * m - 1 ∧
            1 ≤ m
        then (1 : ℝ) else 0) = 0 := by
      funext x
      simp only [Pi.zero_apply]
      rw [if_neg]
      rintro ⟨h5, hsum, hm⟩
      have hall : ∀ i : Fin 5, Odd (x i).val := by
        have heq : univ.filter (fun i : Fin 5 => Odd (x i).val) = univ := Finset.eq_univ_of_card _ (by simpa using h5)
        intro i
        have hi : i ∈ univ.filter (fun i : Fin 5 => Odd (x i).val) := by rw [heq]; exact mem_univ i
        exact (mem_filter.mp hi).2
      have h2 : (∑ i : Fin 5, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) =
          2 * ∑ i : Fin 5, ((x i).val ^ 2 - 1) / 8 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [if_neg (Nat.not_even_iff_odd.mpr (hall i)), (nat_sq_div4_odd (hall i)).2]
      omega
    rw [sphereBorderRank, hsplit, hzero, add_zero]
    have h := primitive_b_deriv 5 (2 * m) (evenPoly (Nat.sqrt (8 * m + 1))) (oddPoly (Nat.sqrt (8 * m + 1)))
    simpa [show 2 * (2 * m + 1) = 4 * m + 2 by omega] using h

/-- Lemma `lem:mod8-sphere`(d) (`d = 6`): `s_6(8m) ≤ s_6(2m) + 4m`, `s_6(4) ≤ 5`,
`s_6(4q') ≤ s_6(q') + 3q'` for odd `q'`, and `s_6(8m + 1) ≤ 6m + 2`. -/
theorem mod8_sphere_6 :
    (∀ m : ℕ, 1 ≤ m → sphereBorderRank 6 (8 * m) ≤ sphereBorderRank 6 (2 * m) + ((4 * m : ℕ) : ℕ∞)) ∧
    sphereBorderRank 6 4 ≤ 5 ∧
    (∀ q' : ℕ, Odd q' → sphereBorderRank 6 (4 * q') ≤ sphereBorderRank 6 q' + ((3 * q' : ℕ) : ℕ∞)) ∧
    (∀ m : ℕ, sphereBorderRank 6 (8 * m + 1) ≤ ((6 * m + 2 : ℕ) : ℕ∞)) := by
  have h6_four : ∀ {R : ℕ} (x : Fin 6 → Fin (R + 1)),
      (univ.filter (fun i : Fin 6 => Odd (x i).val)).card = 4 ↔
        (univ.filter (fun i : Fin 6 => Even (x i).val)).card = 2 := by
    intro R x
    have hpart := card_filter_odd_add_even x
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    let R := Nat.sqrt (8 * m)
    have hUV : ∀ a : Fin (R + 1), ¬ (Odd a.val ∧ a.val % 4 = 0) := fun a ⟨⟨t, ht⟩, h0⟩ => by omega
    have hUW : ∀ a : Fin (R + 1), ¬ (Odd a.val ∧ a.val % 4 = 2) := fun a ⟨⟨t, ht⟩, h2⟩ => by omega
    have hVW : ∀ a : Fin (R + 1), ¬ (a.val % 4 = 0 ∧ a.val % 4 = 2) := fun a ⟨h0, h2⟩ => by omega
    have hsplit := sphereTensor_mod4_split (d := 6) (M := 8 * m) (q := 2 * m) (by omega) (by omega) (by omega)
    have hrem : (fun x : Fin 6 → Fin (R + 1) =>
        if (univ.filter (fun i : Fin 6 => Odd (x i).val)).card = 4 ∧
            (∑ i : Fin 6, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * m - 1
        then (1 : ℝ) else 0) =
        polyBilinDerivCoeff 6 (m - 1) (oddHalfPoly R) (evenPlusPoly R) (evenMinusPoly R) := by
      funext x
      rw [eval_oddHalf_evenPlus_evenMinus_bilin]
      congr 1; apply propext; constructor
      · rintro ⟨h4, hsum⟩
        have he2 := (h6_four x).mp h4
        obtain ⟨i₀, j₀, hij, hpair⟩ := Finset.card_eq_two.mp he2
        have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin 6 => Even (x i).val) := by
          rw [hpair]; exact mem_insert_self i₀ {j₀}
        have hj₀_mem : j₀ ∈ univ.filter (fun i : Fin 6 => Even (x i).val) := by
          rw [hpair]; exact mem_insert_of_mem (mem_singleton_self j₀)
        have hi₀ev : Even (x i₀).val := (mem_filter.mp hi₀_mem).2
        have hj₀ev : Even (x j₀).val := (mem_filter.mp hj₀_mem).2
        have hrest : ∀ k : Fin 6, k ≠ i₀ → k ≠ j₀ → Odd (x k).val := fun k hki hkj => by
          by_contra hno
          have hk : k ∈ ({i₀, j₀} : Finset (Fin 6)) :=
            hpair ▸ mem_filter.mpr ⟨mem_univ k, Nat.not_odd_iff_even.mp hno⟩
          simp [hki, hkj] at hk
        have hsum_split : (∑ i : Fin 6, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) =
            (x i₀).val ^ 2 / 4 + (x j₀).val ^ 2 / 4 +
              2 * ∑ k ∈ (univ.erase i₀).erase j₀, ((x k).val ^ 2 - 1) / 8 := by
          rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev,
            ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j₀⟩), if_pos hj₀ev,
            ← add_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have ho := hrest k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
          rw [if_neg (Nat.not_even_iff_odd.mpr ho), (nat_sq_div4_odd ho).2]
        have hi₀_mod : (x i₀).val % 4 = 0 ∨ (x i₀).val % 4 = 2 := by obtain ⟨t, ht⟩ := hi₀ev; omega
        have hj₀_mod : (x j₀).val % 4 = 0 ∨ (x j₀).val % 4 = 2 := by obtain ⟨t, ht⟩ := hj₀ev; omega
        have hsum_other : ∀ {a b : Fin 6} (hab : a ≠ b) (ha : (x a).val % 4 = 0) (hb : (x b).val % 4 = 2)
            (hr : ∀ k : Fin 6, k ≠ a → k ≠ b → Odd (x k).val),
            ∑ k : Fin 6, (if (x k).val % 4 = 0 then (x k).val ^ 2 / 8 else
              if (x k).val % 4 = 2 then ((x k).val ^ 2 - 4) / 8 else ((x k).val ^ 2 - 1) / 8) =
            (x a).val ^ 2 / 8 + ((x b).val ^ 2 - 4) / 8 +
              ∑ k ∈ (univ.erase a).erase b, ((x k).val ^ 2 - 1) / 8 := by
          intro a b hab ha hb hr
          rw [← Finset.add_sum_erase _ _ (mem_univ a), if_pos ha,
            ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
            if_neg (by omega), if_pos hb, ← add_assoc]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have ho := hr k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
          rw [if_neg (fun h => hUV (x k) ⟨ho, h⟩), if_neg (fun h => hUW (x k) ⟨ho, h⟩)]
        rcases hi₀_mod with hi0 | hi2 <;> rcases hj₀_mod with hj0 | hj2
        · exfalso
          have h1 := (nat_sq_div8_mod4_zero hi0).2
          have h2 := (nat_sq_div8_mod4_zero hj0).2
          omega
        · refine ⟨⟨i₀, j₀, hij, hi0, hj2, hrest⟩, ?_⟩
          rw [hsum_other hij hi0 hj2 hrest]
          have h1 := (nat_sq_div8_mod4_zero hi0).2
          have h2 := (nat_sq_div8_mod4_two hj2).2
          omega
        · refine ⟨⟨j₀, i₀, hij.symm, hj0, hi2, fun k h1 h2 => hrest k h2 h1⟩, ?_⟩
          rw [hsum_other hij.symm hj0 hi2 (fun k h1 h2 => hrest k h2 h1)]
          have h1 := (nat_sq_div8_mod4_zero hj0).2
          have h2 := (nat_sq_div8_mod4_two hi2).2
          have heq_er : (univ.erase j₀).erase i₀ = (univ.erase i₀).erase j₀ := Finset.erase_right_comm
          rw [heq_er]
          omega
        · exfalso
          have h1 := (nat_sq_div8_mod4_two hi2).2
          have h2 := (nat_sq_div8_mod4_two hj2).2
          omega
      · rintro ⟨⟨i₀, j₀, hij, hi0, hj2, hrest⟩, hsum⟩
        have hi₀ev : Even (x i₀).val := ⟨(x i₀).val / 2, by omega⟩
        have hj₀ev : Even (x j₀).val := ⟨(x j₀).val / 2, by omega⟩
        have hpair : univ.filter (fun i : Fin 6 => Even (x i).val) = {i₀, j₀} := by
          ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · intro hev
            by_contra hnot
            push Not at hnot
            exact Nat.not_odd_iff_even.mpr hev (hrest k hnot.1 hnot.2)
          · rintro (rfl | rfl); exact hi₀ev; exact hj₀ev
        refine ⟨(h6_four x).mpr (by rw [hpair, Finset.card_pair hij]), ?_⟩
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi0,
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j₀⟩),
          if_neg (by omega), if_pos hj2] at hsum
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev,
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j₀⟩), if_pos hj₀ev]
        have h1 := (nat_sq_div8_mod4_zero hi0).2
        have h2 := (nat_sq_div8_mod4_two hj2).2
        have h3 : ∑ k ∈ (univ.erase i₀).erase j₀, (if Even (x k).val then (x k).val ^ 2 / 4 else ((x k).val ^ 2 - 1) / 4) =
            2 * ∑ k ∈ (univ.erase i₀).erase j₀, (if (x k).val % 4 = 0 then (x k).val ^ 2 / 8 else
              if (x k).val % 4 = 2 then ((x k).val ^ 2 - 4) / 8 else ((x k).val ^ 2 - 1) / 8) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have ho := hrest k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
          rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg (fun h => hUV (x k) ⟨ho, h⟩),
            if_neg (fun h => hUW (x k) ⟨ho, h⟩), (nat_sq_div4_odd ho).2]
        omega
    have h2sq : 2 * Nat.sqrt (2 * m) ≤ R := by
      dsimp only [R]; rw [Nat.le_sqrt]; have := Nat.sqrt_le (2 * m); nlinarith
    rw [sphereBorderRank, hsplit, hrem]
    refine (symBorderRank_add_le ℝ _ _).trans ?_
    rw [symBorderRank_evenSphereTensor_eq h2sq]
    have h1 : symBorderRank ℝ (polyBilinDerivCoeff 6 (m - 1) (oddHalfPoly R) (evenPlusPoly R) (evenMinusPoly R)) ≤ ((4 * m : ℕ) : ℕ∞) := by
      have h := primitive_c 6 (m - 1) (by omega) (oddHalfPoly R) (evenPlusPoly R) (evenMinusPoly R)
      rwa [show 4 * (m - 1 + 1) = 4 * m by omega] at h
    exact add_le_add le_rfl h1
  · exact sphereBorderRank_le 6 4
  · intro q' hq'
    obtain ⟨k, rfl⟩ := hq'
    let R := Nat.sqrt (4 * (2 * k + 1))
    have hUV : ∀ a : Fin (R + 1), ¬ (Odd a.val ∧ a.val % 4 = 0) := fun a ⟨⟨t, ht⟩, h0⟩ => by omega
    have hUW : ∀ a : Fin (R + 1), ¬ (Odd a.val ∧ a.val % 4 = 2) := fun a ⟨⟨t, ht⟩, h2⟩ => by omega
    have hsplit := sphereTensor_mod4_split (d := 6) (M := 4 * (2 * k + 1)) (q := 2 * k + 1) rfl (by omega) (by omega)
    have h2sq : 2 * Nat.sqrt (2 * k + 1) ≤ R := by
      dsimp only [R]; rw [Nat.le_sqrt]; have := Nat.sqrt_le (2 * k + 1); nlinarith
    by_cases hk0 : k = 0
    · subst hk0
      have hrem : (fun x : Fin 6 → Fin (R + 1) =>
          if (univ.filter (fun i : Fin 6 => Odd (x i).val)).card = 4 ∧
              (∑ i : Fin 6, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * 0 + 1 - 1
          then (1 : ℝ) else 0) =
          polyQuadDerivCoeff 6 0 (oddHalfPoly R) (evenPlusPoly R) := by
        funext x
        rw [eval_oddHalf_evenPlus_quad]
        congr 1; apply propext; constructor
        · rintro ⟨h4, hsum⟩
          have he2 := (h6_four x).mp h4
          have hall0 : ∀ i : Fin 6, Even (x i).val → (x i).val % 4 = 0 := by
            intro i hev
            have hle : (if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) ≤ 0 := by
              have := Finset.single_le_sum (f := fun j : Fin 6 => if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4)
                (fun _ _ => Nat.zero_le _) (mem_univ i)
              omega
            rw [if_pos hev] at hle
            have := nat_sq_div4_even hev
            have h0 : (x i).val = 0 := by nlinarith
            omega
          have hfeq : univ.filter (fun i : Fin 6 => (x i).val % 4 = 0) =
              univ.filter (fun i : Fin 6 => Even (x i).val) := by
            ext i; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h => ⟨(x i).val / 2, by omega⟩, hall0 i⟩
          refine ⟨by rw [hfeq, he2], fun i => ?_, ?_⟩
          · by_cases hev : Even (x i).val
            · exact Or.inl (hall0 i hev)
            · exact Or.inr (Nat.not_even_iff_odd.mp hev)
          · refine Finset.sum_eq_zero fun i _ => ?_
            have hle : (if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 0 := by
              have := Finset.single_le_sum (f := fun j : Fin 6 => if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4)
                (fun _ _ => Nat.zero_le _) (mem_univ i)
              omega
            by_cases h0 : (x i).val % 4 = 0
            · rw [if_pos h0]
              have hev : Even (x i).val := ⟨(x i).val / 2, by omega⟩
              rw [if_pos hev] at hle
              have := (nat_sq_div8_mod4_zero h0).2; omega
            · rw [if_neg h0]
              have ho : Odd (x i).val := Nat.not_even_iff_odd.mp fun hev => h0 (hall0 i hev)
              rw [if_neg (Nat.not_even_iff_odd.mpr ho)] at hle
              have := (nat_sq_div4_odd ho).2; omega
        · rintro ⟨hc2, hall, hsum⟩
          have hfeq : univ.filter (fun i : Fin 6 => Even (x i).val) =
              univ.filter (fun i : Fin 6 => (x i).val % 4 = 0) := by
            ext i; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun hev => (hall i).resolve_right (Nat.not_odd_iff_even.mpr hev), fun h => ⟨(x i).val / 2, by omega⟩⟩
          refine ⟨(h6_four x).mpr (by rw [hfeq, hc2]), ?_⟩
          have h2 : (∑ i : Fin 6, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) =
              2 * ∑ i : Fin 6, (if (x i).val % 4 = 0 then (x i).val ^ 2 / 8 else ((x i).val ^ 2 - 1) / 8) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rcases hall i with h0 | ho
            · rw [if_pos ⟨(x i).val / 2, by omega⟩, if_pos h0, (nat_sq_div8_mod4_zero h0).2]
            · rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg (fun h => hUV (x i) ⟨ho, h⟩),
                (nat_sq_div4_odd ho).2]
          omega
      rw [sphereBorderRank, hsplit, hrem]
      refine (symBorderRank_add_le ℝ _ _).trans ?_
      rw [symBorderRank_evenSphereTensor_eq h2sq]
      simpa using add_le_add le_rfl (primitive_d 6 0 (by omega) (oddHalfPoly R) (evenPlusPoly R))
    · -- `k ≥ 1`: sum of two `primitive_d` terms at `k` and `k - 1`
      have hrem : (fun x : Fin 6 → Fin (R + 1) =>
          if (univ.filter (fun i : Fin 6 => Odd (x i).val)).card = 4 ∧
              (∑ i : Fin 6, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * k + 1 - 1
          then (1 : ℝ) else 0) =
          polyQuadDerivCoeff 6 k (oddHalfPoly R) (evenPlusPoly R) +
          polyQuadDerivCoeff 6 (k - 1) (oddHalfPoly R) (evenMinusPoly R) := by
        funext x
        simp only [Pi.add_apply, eval_oddHalf_evenPlus_quad, eval_oddHalf_evenMinus_quad]
        by_cases h4 : (univ.filter (fun i : Fin 6 => Odd (x i).val)).card = 4
        · have he2 := (h6_four x).mp h4
          obtain ⟨i₀, j₀, hij, hpair⟩ := Finset.card_eq_two.mp he2
          have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin 6 => Even (x i).val) := by
            rw [hpair]; exact mem_insert_self i₀ {j₀}
          have hj₀_mem : j₀ ∈ univ.filter (fun i : Fin 6 => Even (x i).val) := by
            rw [hpair]; exact mem_insert_of_mem (mem_singleton_self j₀)
          have hi₀ev : Even (x i₀).val := (mem_filter.mp hi₀_mem).2
          have hj₀ev : Even (x j₀).val := (mem_filter.mp hj₀_mem).2
          have hrest : ∀ l : Fin 6, l ≠ i₀ → l ≠ j₀ → Odd (x l).val := fun l hli hlj => by
            by_contra hno
            have hl : l ∈ ({i₀, j₀} : Finset (Fin 6)) :=
              hpair ▸ mem_filter.mpr ⟨mem_univ l, Nat.not_odd_iff_even.mp hno⟩
            simp [hli, hlj] at hl
          have hsum_split : (∑ i : Fin 6, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) =
              (x i₀).val ^ 2 / 4 + (x j₀).val ^ 2 / 4 +
                2 * ∑ l ∈ (univ.erase i₀).erase j₀, ((x l).val ^ 2 - 1) / 8 := by
            rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev,
              ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j₀⟩), if_pos hj₀ev,
              ← add_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun l hl => ?_
            have ho := hrest l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1
            rw [if_neg (Nat.not_even_iff_odd.mpr ho), (nat_sq_div4_odd ho).2]
          have hi₀_mod : (x i₀).val % 4 = 0 ∨ (x i₀).val % 4 = 2 := by obtain ⟨t, ht⟩ := hi₀ev; omega
          have hj₀_mod : (x j₀).val % 4 = 0 ∨ (x j₀).val % 4 = 2 := by obtain ⟨t, ht⟩ := hj₀ev; omega
          rcases hi₀_mod with hi0 | hi2 <;> rcases hj₀_mod with hj0 | hj2
          · -- Both `≡ 0 (mod 4)`
            have hf0 : univ.filter (fun i : Fin 6 => (x i).val % 4 = 0) = {i₀, j₀} := by
              ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
              exact ⟨fun h => by by_contra hnot; push Not at hnot; exact hUV (x l) ⟨hrest l hnot.1 hnot.2, h⟩,
                fun h => by rcases h with rfl | rfl; exact hi0; exact hj0⟩
            have hno2 : ¬ ((univ.filter (fun i : Fin 6 => (x i).val % 4 = 2)).card = 2 ∧
                (∀ i : Fin 6, (x i).val % 4 = 2 ∨ Odd (x i).val) ∧
                ∑ i : Fin 6, (if (x i).val % 4 = 2 then ((x i).val ^ 2 - 4) / 8 else ((x i).val ^ 2 - 1) / 8) = k - 1) := by
              rintro ⟨_, h, _⟩
              rcases h i₀ with h2 | ho; omega; exact hUV (x i₀) ⟨ho, hi0⟩
            rw [if_neg hno2, add_zero]
            have hall0 : ∀ i : Fin 6, (x i).val % 4 = 0 ∨ Odd (x i).val := fun l => by
              by_cases hl : l = i₀; subst hl; exact Or.inl hi0
              by_cases hl' : l = j₀; subst hl'; exact Or.inl hj0
              exact Or.inr (hrest l hl hl')
            have h2 : (∑ i : Fin 6, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) =
                2 * ∑ i : Fin 6, (if (x i).val % 4 = 0 then (x i).val ^ 2 / 8 else ((x i).val ^ 2 - 1) / 8) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
              rcases hall0 l with h0 | ho
              · rw [if_pos ⟨(x l).val / 2, by omega⟩, if_pos h0, (nat_sq_div8_mod4_zero h0).2]
              · rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg (fun h => hUV (x l) ⟨ho, h⟩),
                  (nat_sq_div4_odd ho).2]
            have hc0 : (univ.filter (fun i : Fin 6 => (x i).val % 4 = 0)).card = 2 := by
              rw [hf0, Finset.card_pair hij]
            congr 1; apply propext; constructor <;> intro h <;> refine ⟨?_, ?_⟩
            · exact hc0
            · exact ⟨hall0, by omega⟩
            · exact h4
            · omega
          · -- Mixed `0` and `2`: sum is odd, cannot equal `2k`; neither `all 0` nor `all 2` holds
            have h1 := (nat_sq_div8_mod4_zero hi0).2
            have h2 := (nat_sq_div8_mod4_two hj2).2
            have hno0 : ¬ ((univ.filter (fun i : Fin 6 => (x i).val % 4 = 0)).card = 2 ∧
                (∀ i : Fin 6, (x i).val % 4 = 0 ∨ Odd (x i).val) ∧
                ∑ i : Fin 6, (if (x i).val % 4 = 0 then (x i).val ^ 2 / 8 else ((x i).val ^ 2 - 1) / 8) = k) := by
              rintro ⟨_, h, _⟩
              rcases h j₀ with h0 | ho; omega; exact hUW (x j₀) ⟨ho, hj2⟩
            have hno2 : ¬ ((univ.filter (fun i : Fin 6 => (x i).val % 4 = 2)).card = 2 ∧
                (∀ i : Fin 6, (x i).val % 4 = 2 ∨ Odd (x i).val) ∧
                ∑ i : Fin 6, (if (x i).val % 4 = 2 then ((x i).val ^ 2 - 4) / 8 else ((x i).val ^ 2 - 1) / 8) = k - 1) := by
              rintro ⟨_, h, _⟩
              rcases h i₀ with h2' | ho; omega; exact hUV (x i₀) ⟨ho, hi0⟩
            rw [if_neg (by omega), if_neg hno0, if_neg hno2, add_zero]
          · -- Mixed `2` and `0`
            have h1 := (nat_sq_div8_mod4_two hi2).2
            have h2 := (nat_sq_div8_mod4_zero hj0).2
            have hno0 : ¬ ((univ.filter (fun i : Fin 6 => (x i).val % 4 = 0)).card = 2 ∧
                (∀ i : Fin 6, (x i).val % 4 = 0 ∨ Odd (x i).val) ∧
                ∑ i : Fin 6, (if (x i).val % 4 = 0 then (x i).val ^ 2 / 8 else ((x i).val ^ 2 - 1) / 8) = k) := by
              rintro ⟨_, h, _⟩
              rcases h i₀ with h0 | ho; omega; exact hUW (x i₀) ⟨ho, hi2⟩
            have hno2 : ¬ ((univ.filter (fun i : Fin 6 => (x i).val % 4 = 2)).card = 2 ∧
                (∀ i : Fin 6, (x i).val % 4 = 2 ∨ Odd (x i).val) ∧
                ∑ i : Fin 6, (if (x i).val % 4 = 2 then ((x i).val ^ 2 - 4) / 8 else ((x i).val ^ 2 - 1) / 8) = k - 1) := by
              rintro ⟨_, h, _⟩
              rcases h j₀ with h2' | ho; omega; exact hUV (x j₀) ⟨ho, hj0⟩
            rw [if_neg (by omega), if_neg hno0, if_neg hno2, add_zero]
          · -- Both `≡ 2 (mod 4)`
            have hf2 : univ.filter (fun i : Fin 6 => (x i).val % 4 = 2) = {i₀, j₀} := by
              ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
              exact ⟨fun h => by by_contra hnot; push Not at hnot; exact hUW (x l) ⟨hrest l hnot.1 hnot.2, h⟩,
                fun h => by rcases h with rfl | rfl; exact hi2; exact hj2⟩
            have hno0 : ¬ ((univ.filter (fun i : Fin 6 => (x i).val % 4 = 0)).card = 2 ∧
                (∀ i : Fin 6, (x i).val % 4 = 0 ∨ Odd (x i).val) ∧
                ∑ i : Fin 6, (if (x i).val % 4 = 0 then (x i).val ^ 2 / 8 else ((x i).val ^ 2 - 1) / 8) = k) := by
              rintro ⟨_, h, _⟩
              rcases h i₀ with h0 | ho; omega; exact hUW (x i₀) ⟨ho, hi2⟩
            rw [if_neg hno0, zero_add]
            have hall2 : ∀ i : Fin 6, (x i).val % 4 = 2 ∨ Odd (x i).val := fun l => by
              by_cases hl : l = i₀; subst hl; exact Or.inl hi2
              by_cases hl' : l = j₀; subst hl'; exact Or.inl hj2
              exact Or.inr (hrest l hl hl')
            have h2 : (∑ i : Fin 6, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) =
                2 * (∑ i : Fin 6, (if (x i).val % 4 = 2 then ((x i).val ^ 2 - 4) / 8 else ((x i).val ^ 2 - 1) / 8)) + 2 := by
              conv_rhs =>
                rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi2,
                  ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j₀⟩), if_pos hj2]
              have h1 := (nat_sq_div8_mod4_two hi2).2
              have h2' := (nat_sq_div8_mod4_two hj2).2
              have h3 : ∑ l ∈ (univ.erase i₀).erase j₀,
                  (if (x l).val % 4 = 2 then ((x l).val ^ 2 - 4) / 8 else ((x l).val ^ 2 - 1) / 8) =
                  ∑ l ∈ (univ.erase i₀).erase j₀, ((x l).val ^ 2 - 1) / 8 := by
                refine Finset.sum_congr rfl fun l hl => ?_
                have ho := hrest l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1
                rw [if_neg (fun h => hUW (x l) ⟨ho, h⟩)]
              rw [hsum_split, h3]
              omega
            have hc2 : (univ.filter (fun i : Fin 6 => (x i).val % 4 = 2)).card = 2 := by
              rw [hf2, Finset.card_pair hij]
            congr 1; apply propext; constructor <;> intro h <;> refine ⟨?_, ?_⟩
            · exact hc2
            · exact ⟨hall2, by omega⟩
            · exact h4
            · omega
        · -- `j ≠ 4`: none of the three indicators can fire
          have hno0 : ¬ ((univ.filter (fun i : Fin 6 => (x i).val % 4 = 0)).card = 2 ∧
              (∀ i : Fin 6, (x i).val % 4 = 0 ∨ Odd (x i).val) ∧
              ∑ i : Fin 6, (if (x i).val % 4 = 0 then (x i).val ^ 2 / 8 else ((x i).val ^ 2 - 1) / 8) = k) := by
            rintro ⟨hc, hall, _⟩
            apply h4; rw [h6_four]
            have hfeq : univ.filter (fun i : Fin 6 => Even (x i).val) =
                univ.filter (fun i : Fin 6 => (x i).val % 4 = 0) := by
              ext i; simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun hev => (hall i).resolve_right (Nat.not_odd_iff_even.mpr hev), fun h => ⟨(x i).val / 2, by omega⟩⟩
            rw [hfeq, hc]
          have hno2 : ¬ ((univ.filter (fun i : Fin 6 => (x i).val % 4 = 2)).card = 2 ∧
              (∀ i : Fin 6, (x i).val % 4 = 2 ∨ Odd (x i).val) ∧
              ∑ i : Fin 6, (if (x i).val % 4 = 2 then ((x i).val ^ 2 - 4) / 8 else ((x i).val ^ 2 - 1) / 8) = k - 1) := by
            rintro ⟨hc, hall, _⟩
            apply h4; rw [h6_four]
            have hfeq : univ.filter (fun i : Fin 6 => Even (x i).val) =
                univ.filter (fun i : Fin 6 => (x i).val % 4 = 2) := by
              ext i; simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun hev => (hall i).resolve_right (Nat.not_odd_iff_even.mpr hev), fun h => ⟨(x i).val / 2, by omega⟩⟩
            rw [hfeq, hc]
          rw [if_neg (fun h => h4 h.1), if_neg hno0, if_neg hno2, add_zero]
      rw [sphereBorderRank, hsplit, hrem]
      refine (symBorderRank_add_le ℝ _ _).trans ?_
      rw [symBorderRank_evenSphereTensor_eq h2sq]
      refine add_le_add le_rfl ((symBorderRank_add_le ℝ _ _).trans ?_)
      have h1 := primitive_d 6 k (by omega) (oddHalfPoly R) (evenPlusPoly R)
      have h2 := primitive_d 6 (k - 1) (by omega) (oddHalfPoly R) (evenMinusPoly R)
      have hsum := add_le_add h1 h2
      have harith : ((3 * (k + 1) : ℕ) : ℕ∞) + ((3 * (k - 1 + 1) : ℕ) : ℕ∞) = ((3 * (2 * k + 1) : ℕ) : ℕ∞) := by
        exact_mod_cast (show 3 * (k + 1) + 3 * (k - 1 + 1) = 3 * (2 * k + 1) by omega)
      rwa [harith] at hsum
  · intro m
    let R := Nat.sqrt (8 * m + 1)
    have hsplit := sphereTensor_8m1_split (d := 6) (m := m) (by omega)
    by_cases hm0 : m = 0
    · subst hm0
      have hzero : (fun x : Fin 6 → Fin (R + 1) =>
          if (univ.filter (fun i : Fin 6 => Odd (x i).val)).card = 5 ∧
              (∑ i : Fin 6, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * 0 - 1 ∧
              1 ≤ 0
          then (1 : ℝ) else 0) = 0 := by funext x; simp
      rw [sphereBorderRank, hsplit, hzero, add_zero]
      simpa using primitive_b_deriv 6 0 (evenPoly R) (oddPoly R)
    · have hm : 1 ≤ m := by omega
      have hdisj : ∀ a : Fin (R + 1), ¬ (Odd a.val ∧ a.val % 4 = 2) := fun a ⟨⟨t, ht⟩, h2⟩ => by omega
      have h6_five : ∀ x : Fin 6 → Fin (R + 1),
          (univ.filter (fun i : Fin 6 => Odd (x i).val)).card = 5 ↔
            ∃ i : Fin 6, Even (x i).val ∧ ∀ j : Fin 6, j ≠ i → Odd (x j).val := by
        intro x; constructor
        · intro h
          have hpart := card_filter_odd_add_even x
          have h1 : (univ.filter (fun i : Fin 6 => Even (x i).val)).card = 1 := by omega
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
          have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin 6 => Even (x i).val) := by
            rw [hi₀]; exact mem_singleton_self i₀
          refine ⟨i₀, (mem_filter.mp hi₀_mem).2, fun j hji => ?_⟩
          by_contra hno
          exact hji (mem_singleton.mp (hi₀ ▸ mem_filter.mpr ⟨mem_univ j, Nat.not_odd_iff_even.mp hno⟩))
        · rintro ⟨i₀, hi₀, hrest⟩
          have heq : univ.filter (fun i : Fin 6 => Odd (x i).val) = univ.erase i₀ := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
            exact ⟨fun ho hji => by subst hji; exact Nat.not_odd_iff_even.mpr hi₀ ho, hrest j⟩
          simp [heq]
      have hrem : (fun x : Fin 6 → Fin (R + 1) =>
          if (univ.filter (fun i : Fin 6 => Odd (x i).val)).card = 5 ∧
              (∑ i : Fin 6, if Even (x i).val then (x i).val ^ 2 / 4 else ((x i).val ^ 2 - 1) / 4) = 2 * m - 1 ∧
              1 ≤ m
          then (1 : ℝ) else 0) =
          polyDerivCoeff 6 (m - 1) (oddHalfPoly R) (evenMinusPoly R) := by
        funext x
        rw [eval_oddHalf_evenMinus_deriv]
        congr 1; apply propext; constructor
        · rintro ⟨h5, hsum, _⟩
          obtain ⟨i₀, hi₀ev, hrest⟩ := (h6_five x).mp h5
          have hmod2 : (x i₀).val % 4 = 2 := by
            have hpar : (x i₀).val % 4 = 0 ∨ (x i₀).val % 4 = 2 := by obtain ⟨t, ht⟩ := hi₀ev; omega
            rcases hpar with h0 | h2
            · exfalso
              rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev] at hsum
              have h1 := (nat_sq_div8_mod4_zero h0).2
              have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
                  2 * ∑ j ∈ univ.erase i₀, ((x j).val ^ 2 - 1) / 8 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
                have ho := hrest j (mem_erase.mp hj).1
                rw [if_neg (Nat.not_even_iff_odd.mpr ho), (nat_sq_div4_odd ho).2]
              omega
            · exact h2
          refine ⟨⟨i₀, hmod2, hrest⟩, ?_⟩
          rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev] at hsum
          rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hmod2]
          have h1 := (nat_sq_div8_mod4_two hmod2).2
          have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
              2 * ∑ j ∈ univ.erase i₀, (if (x j).val % 4 = 2 then ((x j).val ^ 2 - 4) / 8 else ((x j).val ^ 2 - 1) / 8) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
            have ho := hrest j (mem_erase.mp hj).1
            rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg (fun h => hdisj (x j) ⟨ho, h⟩),
              (nat_sq_div4_odd ho).2]
          omega
        · rintro ⟨⟨i₀, hmod2, hrest⟩, hsum⟩
          have hi₀ev : Even (x i₀).val := ⟨(x i₀).val / 2, by omega⟩
          refine ⟨(h6_five x).mpr ⟨i₀, hi₀ev, hrest⟩, ?_, hm⟩
          rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hmod2] at hsum
          rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos hi₀ev]
          have h1 := (nat_sq_div8_mod4_two hmod2).2
          have h2' : ∑ j ∈ univ.erase i₀, (if Even (x j).val then (x j).val ^ 2 / 4 else ((x j).val ^ 2 - 1) / 4) =
              2 * ∑ j ∈ univ.erase i₀, (if (x j).val % 4 = 2 then ((x j).val ^ 2 - 4) / 8 else ((x j).val ^ 2 - 1) / 8) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
            have ho := hrest j (mem_erase.mp hj).1
            rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_neg (fun h => hdisj (x j) ⟨ho, h⟩),
              (nat_sq_div4_odd ho).2]
          omega
      rw [sphereBorderRank, hsplit, hrem]
      refine (symBorderRank_add_le ℝ _ _).trans ?_
      have h1 := primitive_b_deriv 6 (2 * m) (evenPoly R) (oddPoly R)
      have h2 := primitive_b_deriv 6 (m - 1) (oddHalfPoly R) (evenMinusPoly R)
      have hsum := add_le_add h1 h2
      have harith : ((2 * (2 * m + 1) : ℕ) : ℕ∞) + ((2 * (m - 1 + 1) : ℕ) : ℕ∞) = ((6 * m + 2 : ℕ) : ℕ∞) := by
        exact_mod_cast (show 2 * (2 * m + 1) + 2 * (m - 1 + 1) = 6 * m + 2 by omega)
      rwa [harith] at hsum

/-! ### Helper bounds for `d ∈ {3, 4, 5, 6}` from `lem:mod4-ball` -/

private lemma symBorderRank_sub_le {d : ℕ} {α : Type*} (A B : (Fin d → α) → ℝ) :
    symBorderRank ℝ (A - B) ≤ symBorderRank ℝ A + symBorderRank ℝ B := by
  have heq : A - B = A + (-1 : ℝ) • B := by funext x; simp [sub_eq_add_neg]
  rw [heq]
  exact (symBorderRank_add_le ℝ A ((-1 : ℝ) • B)).trans (add_le_add le_rfl (symBorderRank_smul_le ℝ (-1) B))

private lemma ball_odd_ub {d R : ℕ} (hd1 : 3 ≤ d) (hd2 : d ≤ 6) (hR : 1 ≤ R) (hodd : Odd R) :
    symBorderRank ℝ (ballTensor ℝ d R) ≤ (((3 * R ^ 2 + 5) / 4 : ℕ) : ℕ∞) := by
  by_cases hR1 : R = 1
  · subst hR1
    simpa using (symBorderRank_ballTensor_le d 1).2.2
  · have hR3 : 3 ≤ R := by obtain ⟨k, rfl⟩ := hodd; omega
    have h4q := (nat_sq_div4_odd hodd).1
    have hqpos : 1 ≤ (R ^ 2 - 1) / 4 := by nlinarith
    rw [symBorderRank_ballTensor_eq_redBallTensor, mod4_ball_odd hd1 hd2 hR3 hodd]
    refine (symBorderRank_add_le ℝ _ _).trans ?_
    have h1 := primitive_a_le d ((R ^ 2 - 1) / 4 - 1) (fun a => evenPoly R a + oddPoly R a)
    have h2 := primitive_b_sum d ((R ^ 2 - 1) / 4) (evenPoly R) (oddPoly R)
    have hsum := add_le_add h1 h2
    have harith : ((((R ^ 2 - 1) / 4 - 1 + 1 : ℕ) : ℕ∞) + ((2 * ((R ^ 2 - 1) / 4 + 1) : ℕ) : ℕ∞)) =
        (((3 * R ^ 2 + 5) / 4 : ℕ) : ℕ∞) := by
      exact_mod_cast (show (R ^ 2 - 1) / 4 - 1 + 1 + 2 * ((R ^ 2 - 1) / 4 + 1) = (3 * R ^ 2 + 5) / 4 by omega)
    rwa [harith] at hsum

private lemma ball_even_sphere_ub {d R : ℕ} (hR : 2 ≤ R) (heven : Even R) :
    (d = 3 → symBorderRank ℝ (ballTensor ℝ 3 R) ≤ ((R ^ 2 / 4 : ℕ) : ℕ∞) + sphereBorderRank 3 (R ^ 2 / 4)) ∧
    (d = 4 → symBorderRank ℝ (ballTensor ℝ 4 R) ≤ ((R ^ 2 / 4 : ℕ) : ℕ∞) + sphereBorderRank 4 (R ^ 2 / 4)) ∧
    (d = 5 → R % 4 = 0 → symBorderRank ℝ (ballTensor ℝ 5 R) ≤ ((R ^ 2 / 4 : ℕ) : ℕ∞) + sphereBorderRank 5 (R ^ 2 / 4)) ∧
    (d = 5 → R % 4 = 2 → symBorderRank ℝ (ballTensor ℝ 5 R) ≤ ((R ^ 2 / 4 : ℕ) : ℕ∞) + sphereBorderRank 5 (R ^ 2 / 4) + (((R ^ 2 / 4 + 1) / 2 : ℕ) : ℕ∞)) ∧
    (d = 6 → R % 4 = 0 → symBorderRank ℝ (ballTensor ℝ 6 R) ≤ ((2 * (R ^ 2 / 4) : ℕ) : ℕ∞) + sphereBorderRank 6 (R ^ 2 / 4)) ∧
    (d = 6 → R % 4 = 2 → symBorderRank ℝ (ballTensor ℝ 6 R) ≤ ((2 * (R ^ 2 / 4) + 1 : ℕ) : ℕ∞) + sphereBorderRank 6 (R ^ 2 / 4)) := by
  have h4q := nat_sq_div4_even heven
  have hqpos : 1 ≤ R ^ 2 / 4 := by nlinarith
  have h2sq : 2 * Nat.sqrt (R ^ 2 / 4) ≤ R := by
    have : (2 * Nat.sqrt (R ^ 2 / 4)) ^ 2 ≤ R ^ 2 := by
      have := Nat.sqrt_le (R ^ 2 / 4); nlinarith
    nlinarith
  have hmod4 := mod4_ball_even_mod4 hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    rw [symBorderRank_ballTensor_eq_redBallTensor, mod4_ball_even_3 hR heven]
    refine (symBorderRank_add_le ℝ _ _).trans ?_
    rw [symBorderRank_evenSphereTensor_eq h2sq]
    have h1 := primitive_a_le 3 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a)
    rw [Nat.sub_add_cancel hqpos] at h1
    exact add_le_add h1 le_rfl
  · rintro rfl
    rw [symBorderRank_ballTensor_eq_redBallTensor, mod4_ball_even_4 hR heven]
    refine (symBorderRank_add_le ℝ _ _).trans ?_
    rw [symBorderRank_evenSphereTensor_eq h2sq]
    have h1 := primitive_a_le 4 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a)
    rw [Nat.sub_add_cancel hqpos] at h1
    exact add_le_add h1 le_rfl
  · rintro rfl hR0
    rw [symBorderRank_ballTensor_eq_redBallTensor, mod4_ball_even_5 hR heven, (hmod4.1 hR0).1, sub_zero]
    refine (symBorderRank_add_le ℝ _ _).trans ?_
    rw [symBorderRank_evenSphereTensor_eq h2sq]
    have h1 := primitive_a_le 5 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a)
    rw [Nat.sub_add_cancel hqpos] at h1
    exact add_le_add h1 le_rfl
  · rintro rfl hR2
    rw [symBorderRank_ballTensor_eq_redBallTensor, mod4_ball_even_5 hR heven, (hmod4.2 hR2).1]
    refine (symBorderRank_sub_le _ _).trans ?_
    refine add_le_add ((symBorderRank_add_le ℝ _ _).trans ?_) ?_
    · rw [symBorderRank_evenSphereTensor_eq h2sq]
      have h1 := primitive_a_le 5 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a)
      rw [Nat.sub_add_cancel hqpos] at h1
      exact add_le_add h1 le_rfl
    · have h1 := primitive_a_eq 5 ((R ^ 2 / 4 - 1) / 2) (oddHalfPoly R)
      have hq_odd : R ^ 2 / 4 % 2 = 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, R = 4 * m + 2 := ⟨R / 4, by omega⟩
        rw [show (4 * m + 2) ^ 2 = 4 * (4 * m ^ 2 + 4 * m + 1) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
        omega
      rwa [show (R ^ 2 / 4 - 1) / 2 + 1 = (R ^ 2 / 4 + 1) / 2 by omega] at h1
  · rintro rfl hR0
    rw [symBorderRank_ballTensor_eq_redBallTensor, mod4_ball_even_6 hR heven, (hmod4.1 hR0).2.2]
    refine (symBorderRank_sub_le _ _).trans ?_
    have h1 := primitive_a_le 6 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a)
    rw [Nat.sub_add_cancel hqpos] at h1
    have h2 := primitive_b_deriv 6 ((R ^ 2 / 4 - 2) / 2) (oddHalfPoly R) (evenMinusPoly R)
    have hq_ev : R ^ 2 / 4 % 2 = 0 ∧ 2 ≤ R ^ 2 / 4 := by
      obtain ⟨m, rfl⟩ : ∃ m, R = 4 * m := ⟨R / 4, by omega⟩
      have hm1 : 1 ≤ m := by omega
      rw [show (4 * m) ^ 2 = 4 * (4 * m ^ 2) by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      exact ⟨by omega, by nlinarith⟩
    rw [show 2 * ((R ^ 2 / 4 - 2) / 2 + 1) = R ^ 2 / 4 by omega] at h2
    calc symBorderRank ℝ (polyPowerCoeffLe 6 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a) +
            evenSphereTensor 6 R (R ^ 2 / 4)) +
          symBorderRank ℝ (polyDerivCoeff 6 ((R ^ 2 / 4 - 2) / 2) (oddHalfPoly R) (evenMinusPoly R))
        ≤ (((R ^ 2 / 4 : ℕ) : ℕ∞) + sphereBorderRank 6 (R ^ 2 / 4)) + ((R ^ 2 / 4 : ℕ) : ℕ∞) := by
          refine add_le_add ((symBorderRank_add_le ℝ _ _).trans ?_) h2
          rw [symBorderRank_evenSphereTensor_eq h2sq]
          exact add_le_add h1 le_rfl
      _ = ((2 * (R ^ 2 / 4) : ℕ) : ℕ∞) + sphereBorderRank 6 (R ^ 2 / 4) := by
          rw [add_right_comm]; norm_cast; ring_nf
  · rintro rfl hR2
    rw [symBorderRank_ballTensor_eq_redBallTensor, mod4_ball_even_6 hR heven, (hmod4.2 hR2).2]
    refine (symBorderRank_sub_le _ _).trans ?_
    have h1 := primitive_a_le 6 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a)
    rw [Nat.sub_add_cancel hqpos] at h1
    have h2 := primitive_b_sum 6 ((R ^ 2 / 4 - 1) / 2) (oddHalfPoly R) (evenPlusPoly R)
    have hq_odd : R ^ 2 / 4 % 2 = 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, R = 4 * m + 2 := ⟨R / 4, by omega⟩
      rw [show (4 * m + 2) ^ 2 = 4 * (4 * m ^ 2 + 4 * m + 1) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      omega
    rw [show 2 * ((R ^ 2 / 4 - 1) / 2 + 1) = R ^ 2 / 4 + 1 by omega] at h2
    calc symBorderRank ℝ (polyPowerCoeffLe 6 (R ^ 2 / 4 - 1) (fun a => evenPoly R a + oddPoly R a) +
            evenSphereTensor 6 R (R ^ 2 / 4)) +
          symBorderRank ℝ (polySumDerivCoeff 6 ((R ^ 2 / 4 - 1) / 2) (oddHalfPoly R) (evenPlusPoly R))
        ≤ (((R ^ 2 / 4 : ℕ) : ℕ∞) + sphereBorderRank 6 (R ^ 2 / 4)) + ((R ^ 2 / 4 + 1 : ℕ) : ℕ∞) := by
          refine add_le_add ((symBorderRank_add_le ℝ _ _).trans ?_) h2
          rw [symBorderRank_evenSphereTensor_eq h2sq]
          exact add_le_add h1 le_rfl
      _ = ((2 * (R ^ 2 / 4) + 1 : ℕ) : ℕ∞) + sphereBorderRank 6 (R ^ 2 / 4) := by
          rw [add_right_comm]; norm_cast; ring_nf

/-! ### Theorem `thm:sharpness-d7` -/

/-- Theorem `thm:sharpness-d7` (mod-4 bounds): for `d ∈ {3, 4, 5, 6}` and `R ≥ 3`,
`bR_{S,ℝ}(T_{d,R})` satisfies the three mod-4 upper bounds `(3/4) R^2 + 1` (`4 ∣ R`),
`(11/16) R^2 + 9/4` (`R ≡ 2 mod 4`), and `(3/4) R^2 + 5/4` (`R` odd). -/
theorem sharpness_d7 {d R : ℕ} (hd1 : 3 ≤ d) (hd2 : d ≤ 6) (hR : 3 ≤ R) :
    (R % 4 = 0 → symBorderRank ℝ (ballTensor ℝ d R) ≤ ((3 * R ^ 2 / 4 + 1 : ℕ) : ℕ∞)) ∧
    (R % 4 = 2 → symBorderRank ℝ (ballTensor ℝ d R) ≤ (((11 * R ^ 2 + 36) / 16 : ℕ) : ℕ∞)) ∧
    (Odd R → symBorderRank ℝ (ballTensor ℝ d R) ≤ (((3 * R ^ 2 + 5) / 4 : ℕ) : ℕ∞)) := by
  refine ⟨?_, ?_, ball_odd_ub hd1 hd2 (by omega)⟩
  · intro hR0
    have hev : Even R := ⟨R / 2, by omega⟩
    have h4q := nat_sq_div4_even hev
    have hub := ball_even_sphere_ub (d := d) (by omega) hev
    have hs := sphereBorderRank_le d (R ^ 2 / 4)
    have hd_cases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases hd_cases with rfl | rfl | rfl | rfl
    · refine (hub.1 rfl).trans ((add_le_add le_rfl hs).trans ?_)
      exact_mod_cast (show R ^ 2 / 4 + (R ^ 2 / 4 + 1) ≤ 3 * R ^ 2 / 4 + 1 by omega)
    · refine (hub.2.1 rfl).trans ((add_le_add le_rfl hs).trans ?_)
      exact_mod_cast (show R ^ 2 / 4 + (R ^ 2 / 4 + 1) ≤ 3 * R ^ 2 / 4 + 1 by omega)
    · refine (hub.2.2.1 rfl hR0).trans ((add_le_add le_rfl hs).trans ?_)
      exact_mod_cast (show R ^ 2 / 4 + (R ^ 2 / 4 + 1) ≤ 3 * R ^ 2 / 4 + 1 by omega)
    · refine (hub.2.2.2.2.1 rfl hR0).trans ((add_le_add le_rfl hs).trans ?_)
      exact_mod_cast (show 2 * (R ^ 2 / 4) + (R ^ 2 / 4 + 1) ≤ 3 * R ^ 2 / 4 + 1 by omega)
  · intro hR2
    have hev : Even R := ⟨R / 2, by omega⟩
    have h4q := nat_sq_div4_even hev
    obtain ⟨m, hm⟩ : ∃ m, R ^ 2 / 4 = 8 * m + 1 := by
      have hhalf : Odd (R / 2) := ⟨R / 4, by omega⟩
      have h8 := (nat_sq_div4_odd hhalf).1
      have h8' := (nat_sq_div4_odd hhalf).2
      have hq : R ^ 2 / 4 = (R / 2) ^ 2 := by
        have : R = 2 * (R / 2) := by omega
        conv_lhs => rw [this, show (2 * (R / 2)) ^ 2 = 4 * (R / 2) ^ 2 by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      exact ⟨((R / 2) ^ 2 - 1) / 8, by omega⟩
    have hub := ball_even_sphere_ub (d := d) (by omega) hev
    have hd_cases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases hd_cases with rfl | rfl | rfl | rfl
    · have h1 : sphereBorderRank 3 (R ^ 2 / 4) ≤ ((4 * m + 2 : ℕ) : ℕ∞) := by
        rw [hm]; exact mod8_sphere_3.2.2 m
      refine (hub.1 rfl).trans ((add_le_add le_rfl h1).trans ?_)
      exact_mod_cast (show R ^ 2 / 4 + (4 * m + 2) ≤ (11 * R ^ 2 + 36) / 16 by omega)
    · have h1 : sphereBorderRank 4 (R ^ 2 / 4) ≤ ((4 * m + 2 : ℕ) : ℕ∞) := by
        rw [hm]; exact mod8_sphere_4.2.2.2 m
      refine (hub.2.1 rfl).trans ((add_le_add le_rfl h1).trans ?_)
      exact_mod_cast (show R ^ 2 / 4 + (4 * m + 2) ≤ (11 * R ^ 2 + 36) / 16 by omega)
    · refine (hub.2.2.2.1 rfl hR2).trans ?_
      have h1 : sphereBorderRank 5 (R ^ 2 / 4) ≤ ((4 * m + 2 : ℕ) : ℕ∞) := by
        rw [hm]; exact mod8_sphere_5.2.2.2 m
      refine (add_le_add (add_le_add le_rfl h1) le_rfl).trans ?_
      exact_mod_cast (show R ^ 2 / 4 + (4 * m + 2) + (R ^ 2 / 4 + 1) / 2 ≤ (11 * R ^ 2 + 36) / 16 by omega)
    · refine (hub.2.2.2.2.2 rfl hR2).trans ?_
      have h1 : sphereBorderRank 6 (R ^ 2 / 4) ≤ ((6 * m + 2 : ℕ) : ℕ∞) := by
        rw [hm]; exact mod8_sphere_6.2.2.2 m
      refine (add_le_add le_rfl h1).trans ?_
      exact_mod_cast (show 2 * (R ^ 2 / 4) + 1 + (6 * m + 2) ≤ (11 * R ^ 2 + 36) / 16 by omega)

/-- Theorem `thm:sharpness-d7` (strict ceiling): for `d ∈ {3, 4, 5, 6}` and `R ≥ 3`,
`bR_{S,ℝ}(T_{d,R}) ≤ (3 R^2 + 5) / 4 < R^2 + 1`. -/
theorem sharpness_d7_strict {d R : ℕ} (hd1 : 3 ≤ d) (hd2 : d ≤ 6) (hR : 3 ≤ R) :
    symBorderRank ℝ (ballTensor ℝ d R) ≤ (((3 * R ^ 2 + 5) / 4 : ℕ) : ℕ∞) ∧
    symBorderRank ℝ (ballTensor ℝ d R) < ((R ^ 2 + 1 : ℕ) : ℕ∞) := by
  have ⟨h0, h2, hodd⟩ := sharpness_d7 hd1 hd2 hR
  have hle : symBorderRank ℝ (ballTensor ℝ d R) ≤ (((3 * R ^ 2 + 5) / 4 : ℕ) : ℕ∞) := by
    have hmod : R % 4 = 0 ∨ R % 4 = 2 ∨ Odd R := by
      have := Nat.mod_lt R (by decide : 0 < 4)
      by_cases h : R % 2 = 0
      · have : R % 4 = 0 ∨ R % 4 = 2 := by omega
        tauto
      · right; right; exact ⟨R / 2, by omega⟩
    rcases hmod with h | h | h
    · refine (h0 h).trans ?_
      exact_mod_cast (show 3 * R ^ 2 / 4 + 1 ≤ (3 * R ^ 2 + 5) / 4 by omega)
    · refine (h2 h).trans ?_
      have hR4 : 4 ≤ R := by omega
      have hR2 : 16 ≤ R ^ 2 := by nlinarith
      exact_mod_cast (show (11 * R ^ 2 + 36) / 16 ≤ (3 * R ^ 2 + 5) / 4 by omega)
    · exact hodd h
  refine ⟨hle, lt_of_le_of_lt hle ?_⟩
  have hR2 : 9 ≤ R ^ 2 := by nlinarith
  exact_mod_cast (show (3 * R ^ 2 + 5) / 4 < R ^ 2 + 1 by omega)

/-- Theorem `thm:sharpness-d7` (minimality): `d = 7` is the smallest dimension `d ≥ 1` such that
`bR_ℂ(T_{d,R}) = R^2 + 1` (equivalently `bR_ℝ(T_{d,R}) = R^2 + 1`) for all `R ≥ 1`. -/
theorem d7_is_smallest_threshold :
    (∀ R : ℕ, 1 ≤ R → borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 7 R) = ((R ^ 2 + 1 : ℕ) : ℕ∞)) ∧
    (∀ R : ℕ, 1 ≤ R → borderRank ℝ (ballTensor ℝ 7 R) = ((R ^ 2 + 1 : ℕ) : ℕ∞)) ∧
    (∀ d : ℕ, 1 ≤ d → d < 7 →
      ∃ R : ℕ, 1 ≤ R ∧
        borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ d R) < ((R ^ 2 + 1 : ℕ) : ℕ∞) ∧
        borderRank ℝ (ballTensor ℝ d R) < ((R ^ 2 + 1 : ℕ) : ℕ∞)) := by
  refine ⟨fun R hR => (d7_borderRank_eq R hR).1, fun R hR => (d7_borderRank_eq R hR).2.1, ?_⟩
  intro d hd1 hd7
  by_cases hd2 : d ≤ 2
  · refine ⟨2, by omega, ?_⟩
    have hr2 := r2_borderRank_eq hd1
    have hlt : r2BorderRankValue d < 2 ^ 2 + 1 := by
      have : d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl <;> decide
    rw [hr2.1, hr2.2.1]
    exact ⟨Nat.cast_lt.mpr hlt, Nat.cast_lt.mpr hlt⟩
  · refine ⟨3, by omega, ?_⟩
    have hst := (sharpness_d7_strict (d := d) (R := 3) (by omega) (by omega) (le_refl 3)).2
    have ⟨⟨h1, h2⟩, _⟩ := border_chain (ballTensor ℝ d 3)
    exact ⟨lt_of_le_of_lt (h1.trans h2) hst, lt_of_le_of_lt h2 hst⟩

end Mod4AndMod8

/-! ## Section 4.3: Exact dyadic border rank in `d = 6` (`thm:d6-dyadic`, `rem:d6-small`) -/

section D6Dyadic

private lemma sphereBorderRank_6_four_pow (a : ℕ) (ha : 1 ≤ a) :
    sphereBorderRank 6 (4 ^ a) ≤ (((2 * 4 ^ a + 7) / 3 : ℕ) : ℕ∞) := by
  induction a, ha using Nat.le_induction with
  | base => simpa using mod8_sphere_6.2.1
  | succ a ha ih =>
    have h4a : 4 ^ (a + 1) = 8 * (2 * 4 ^ (a - 1)) := by
      have : 4 ^ a = 4 * 4 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      rw [pow_succ', this]; ring
    have h2m : 2 * (2 * 4 ^ (a - 1)) = 4 ^ a := by
      have : 4 ^ a = 4 * 4 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      omega
    have hpos : 1 ≤ 2 * 4 ^ (a - 1) := by
      have : 0 < 4 ^ (a - 1) := by positivity
      omega
    have hstep := mod8_sphere_6.1 (2 * 4 ^ (a - 1)) hpos
    rw [← h4a, h2m] at hstep
    refine hstep.trans ((add_le_add ih le_rfl).trans ?_)
    have hdiv3 : 3 ∣ 2 * 4 ^ a + 7 := by
      have : 4 ^ a % 3 = 1 := by
        clear ih hstep h4a h2m hpos ha
        induction a with
        | zero => simp
        | succ n hn => rw [pow_succ, Nat.mul_mod, hn]
      omega
    have h4a' : 4 ^ (a + 1) = 4 * 4 ^ a := by rw [pow_succ']
    have h4m : 4 * (2 * 4 ^ (a - 1)) = 2 * 4 ^ a := by omega
    exact_mod_cast (show (2 * 4 ^ a + 7) / 3 + 4 * (2 * 4 ^ (a - 1)) ≤ (2 * 4 ^ (a + 1) + 7) / 3 by omega)

/-- Theorem `thm:d6-dyadic` (part 1): for every `k ≥ 1`, all four border ranks of `T_{6, 2^k}`
equal `4^k + 1 - 2 g(4^k) = (2 * 4^k + 7) / 3` (with `3 ∣ 2 * 4^k + 7`). -/
theorem d6_dyadic_borderRank_eq (k : ℕ) (hk : 1 ≤ k) :
    let r := (2 * 4 ^ k + 7) / 3
    3 ∣ 2 * 4 ^ k + 7 ∧
    4 ^ k + 1 - 2 * gapCount (4 ^ k) = r ∧
    borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 (2 ^ k)) = (r : ℕ∞) ∧
    borderRank ℝ (ballTensor ℝ 6 (2 ^ k)) = (r : ℕ∞) ∧
    symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 (2 ^ k)) = (r : ℕ∞) ∧
    symBorderRank ℝ (ballTensor ℝ 6 (2 ^ k)) = (r : ℕ∞) := by
  have h4mod : 4 ^ k % 3 = 1 := by
    clear hk; induction k with
    | zero => simp
    | succ n hn => rw [pow_succ, Nat.mul_mod, hn]
  have hdiv3 : 3 ∣ 2 * 4 ^ k + 7 := by omega
  have hpow : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4eq : 4 ^ k = 4 * 4 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hgap := gapCount_four_pow k hk
  have h4pos : 1 ≤ 4 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
  have hformula : 4 ^ k + 1 - 2 * gapCount (4 ^ k) = (2 * 4 ^ k + 7) / 3 := by omega
  refine ⟨hdiv3, hformula, ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    simpa [r2BorderRankValue] using r2_borderRank_eq (d := 6) (by omega)
  · have hk2 : 2 ≤ k := by omega
    have hR : 2 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
      omega
    have hev : Even (2 ^ k) := by
      rw [show 2 ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      exact ⟨2 ^ (k - 1), by ring⟩
    have hR0 : 2 ^ k % 4 = 0 := by
      have : 2 ^ k = 4 * 2 ^ (k - 2) := by
        have h1 : 2 ^ k = 2 ^ 2 * 2 ^ (k - 2) := by rw [← pow_add, Nat.add_sub_of_le hk2]
        simpa using h1
      omega
    have hlb : (((2 * 4 ^ k + 7) / 3 : ℕ) : ℕ∞) ≤ borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 (2 ^ k)) := by
      rw [ofReal_comp_ballTensor]
      have hflat := cutFlatteningRank_le_borderRank ℂ (by omega : 3 ≤ 6) (ballTensor ℂ 6 (2 ^ k))
      rw [cutFlatteningRank_three_six ℂ (2 ^ k), hpow, hformula] at hflat
      exact hflat
    have hub : symBorderRank ℝ (ballTensor ℝ 6 (2 ^ k)) ≤ (((2 * 4 ^ k + 7) / 3 : ℕ) : ℕ∞) := by
      have h1 := (ball_even_sphere_ub (d := 6) hR hev).2.2.2.2.1 rfl hR0
      have hq : (2 ^ k) ^ 2 / 4 = 4 ^ (k - 1) := by
        rw [hpow, h4eq, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      rw [hq] at h1
      refine h1.trans ((add_le_add le_rfl (sphereBorderRank_6_four_pow (k - 1) (by omega))).trans ?_)
      have hdiv3' : 3 ∣ 2 * 4 ^ (k - 1) + 7 := by
        have : 4 ^ (k - 1) % 3 = 1 := by omega
        omega
      exact_mod_cast (show 2 * 4 ^ (k - 1) + (2 * 4 ^ (k - 1) + 7) / 3 ≤ (2 * 4 ^ k + 7) / 3 by omega)
    exact border_chain_eq hlb hub

private lemma sphereBorderRank_6_tower {r : ℕ} (hr : Odd r) (b : ℕ) (hb : 1 ≤ b) :
    sphereBorderRank 6 (4 ^ b * r ^ 2) ≤ (((8 * (4 ^ b * r ^ 2) + 13 * r ^ 2 + 15) / 12 : ℕ) : ℕ∞) := by
  have hr8 : r ^ 2 % 8 = 1 := by
    have h := (nat_sq_div4_odd hr).1
    have h' := (nat_sq_div4_odd hr).2
    omega
  have hr1 : 1 ≤ r ^ 2 := by
    obtain ⟨t, rfl⟩ := hr
    have : 1 ≤ 2 * t + 1 := by omega
    nlinarith
  induction b, hb using Nat.le_induction with
  | base =>
    simp only [pow_one]
    have hstep := mod8_sphere_6.2.2.1 (r ^ 2) (hr.pow)
    have hbase : sphereBorderRank 6 (r ^ 2) ≤ ((6 * ((r ^ 2 - 1) / 8) + 2 : ℕ) : ℕ∞) := by
      have hm : r ^ 2 = 8 * ((r ^ 2 - 1) / 8) + 1 := by omega
      conv_lhs => rw [hm]
      exact mod8_sphere_6.2.2.2 ((r ^ 2 - 1) / 8)
    refine hstep.trans ((add_le_add hbase le_rfl).trans ?_)
    exact_mod_cast (show 6 * ((r ^ 2 - 1) / 8) + 2 + 3 * r ^ 2 ≤ (8 * (4 * r ^ 2) + 13 * r ^ 2 + 15) / 12 by omega)
  | succ b hb ih =>
    have h4b : 4 ^ b = 4 * 4 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
    have h8eq : 4 ^ (b + 1) * r ^ 2 = 8 * (2 * 4 ^ (b - 1) * r ^ 2) := by
      rw [pow_succ', h4b]; ring
    have h2eq : 2 * (2 * 4 ^ (b - 1) * r ^ 2) = 4 ^ b * r ^ 2 := by
      rw [h4b]; ring
    have hpos : 1 ≤ 2 * 4 ^ (b - 1) * r ^ 2 := by
      have : 0 < 4 ^ (b - 1) := by positivity
      nlinarith
    have hstep := mod8_sphere_6.1 (2 * 4 ^ (b - 1) * r ^ 2) hpos
    rw [← h8eq, h2eq] at hstep
    refine hstep.trans ((add_le_add ih le_rfl).trans ?_)
    have hdiv12 : 12 ∣ 8 * (4 ^ b * r ^ 2) + 13 * r ^ 2 + 15 := by
      have h4mod3 : 4 ^ b % 3 = 1 := by
        clear ih hstep h8eq h2eq hpos h4b hb
        induction b with
        | zero => simp
        | succ n hn => rw [pow_succ, Nat.mul_mod, hn]
      have h4mod4 : 4 ∣ 4 ^ b := by rw [h4b]; exact dvd_mul_right _ _
      obtain ⟨u, hu⟩ := h4mod4
      have hmod4 : (8 * (4 ^ b * r ^ 2) + 13 * r ^ 2 + 15) % 4 = 0 := by omega
      have hmod3 : (8 * (4 ^ b * r ^ 2) + 13 * r ^ 2 + 15) % 3 = 0 := by
        have : (4 ^ b * r ^ 2) % 3 = r ^ 2 % 3 := by rw [Nat.mul_mod, h4mod3, one_mul, Nat.mod_mod]
        omega
      omega
    have h4step : 4 ^ (b + 1) * r ^ 2 = 4 * (4 ^ b * r ^ 2) := by rw [pow_succ']; ring
    have h4m : 4 * (2 * 4 ^ (b - 1) * r ^ 2) = 2 * (4 ^ b * r ^ 2) := by rw [h4b]; ring
    exact_mod_cast (show (8 * (4 ^ b * r ^ 2) + 13 * r ^ 2 + 15) / 12 + 4 * (2 * 4 ^ (b - 1) * r ^ 2) ≤
        (8 * (4 ^ (b + 1) * r ^ 2) + 13 * r ^ 2 + 15) / 12 by omega)

/-- Theorem `thm:d6-dyadic` (part 2, dyadic-tower bound): for every odd `r ≥ 1` and `a ≥ 2`,
`bR_{S,ℝ}(T_{6, 2^a r}) ≤ (2/3) (2^a r)^2 + (13/12) r^2 + 5/4`. -/
theorem d6_dyadic_tower_ub {r a : ℕ} (hr : Odd r) (ha : 2 ≤ a) :
    12 ∣ 8 * (2 ^ a * r) ^ 2 + 13 * r ^ 2 + 15 ∧
    symBorderRank ℝ (ballTensor ℝ 6 (2 ^ a * r)) ≤
      (((8 * (2 ^ a * r) ^ 2 + 13 * r ^ 2 + 15) / 12 : ℕ) : ℕ∞) := by
  have hrpos : 1 ≤ r := by obtain ⟨t, rfl⟩ := hr; omega
  have hRsq : (2 ^ a * r) ^ 2 = 4 ^ a * r ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm a 2, pow_mul]; norm_num
  have h4a : 4 ^ a = 4 * 4 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have h4a_div : 4 ∣ 4 ^ (a - 1) := by
    have : 4 ^ (a - 1) = 4 * 4 ^ (a - 2) := by rw [show a - 1 = (a - 2) + 1 by omega, pow_succ']
    rw [this]; exact dvd_mul_right _ _
  have hdiv12 : 12 ∣ 8 * (2 ^ a * r) ^ 2 + 13 * r ^ 2 + 15 := by
    rw [hRsq]
    have h4mod3 : 4 ^ a % 3 = 1 := by
      clear ha h4a h4a_div hRsq
      induction a with
      | zero => simp
      | succ n hn => rw [pow_succ, Nat.mul_mod, hn]
    have hr8 : r ^ 2 % 8 = 1 := by
      have h := (nat_sq_div4_odd hr).1; have h' := (nat_sq_div4_odd hr).2; omega
    have hmod4 : (8 * (4 ^ a * r ^ 2) + 13 * r ^ 2 + 15) % 4 = 0 := by omega
    have hmod3 : (8 * (4 ^ a * r ^ 2) + 13 * r ^ 2 + 15) % 3 = 0 := by
      have : (4 ^ a * r ^ 2) % 3 = r ^ 2 % 3 := by rw [Nat.mul_mod, h4mod3, one_mul, Nat.mod_mod]
      omega
    omega
  refine ⟨hdiv12, ?_⟩
  have h2a : 4 ≤ 2 ^ a := by
    have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    omega
  have hR : 2 ≤ 2 ^ a * r := by nlinarith
  have hev : Even (2 ^ a * r) := by
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
    rw [this]; exact ⟨2 ^ (a - 1) * r, by ring⟩
  have hR0 : (2 ^ a * r) % 4 = 0 := by
    have : 2 ^ a = 4 * 2 ^ (a - 2) := by
      have h1 : 2 ^ a = 2 ^ 2 * 2 ^ (a - 2) := by rw [← pow_add, Nat.add_sub_of_le ha]
      simpa using h1
    rw [this, mul_assoc]; exact Nat.mul_mod_right _ _
  have h1 := (ball_even_sphere_ub (d := 6) hR hev).2.2.2.2.1 rfl hR0
  have hq : (2 ^ a * r) ^ 2 / 4 = 4 ^ (a - 1) * r ^ 2 := by
    rw [hRsq, h4a, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  rw [hq] at h1
  refine h1.trans ((add_le_add le_rfl (sphereBorderRank_6_tower hr (a - 1) (by omega))).trans ?_)
  have hdiv12' : 12 ∣ 8 * (4 ^ (a - 1) * r ^ 2) + 13 * r ^ 2 + 15 := by
    have h4mod3 : 4 ^ (a - 1) % 3 = 1 := by
      have : 4 ^ a % 3 = 1 := by
        clear ha h4a h4a_div hRsq hdiv12 h2a hR hev hR0 h1 hq
        induction a with
        | zero => simp
        | succ n hn => rw [pow_succ, Nat.mul_mod, hn]
      rw [h4a] at this; omega
    have hr8 : r ^ 2 % 8 = 1 := by
      have h := (nat_sq_div4_odd hr).1; have h' := (nat_sq_div4_odd hr).2; omega
    have hmod4 : (8 * (4 ^ (a - 1) * r ^ 2) + 13 * r ^ 2 + 15) % 4 = 0 := by omega
    have hmod3 : (8 * (4 ^ (a - 1) * r ^ 2) + 13 * r ^ 2 + 15) % 3 = 0 := by
      have : (4 ^ (a - 1) * r ^ 2) % 3 = r ^ 2 % 3 := by rw [Nat.mul_mod, h4mod3, one_mul, Nat.mod_mod]
      omega
    omega
  have h4mul : (2 ^ a * r) ^ 2 = 4 * (4 ^ (a - 1) * r ^ 2) := by rw [hRsq, h4a]; ring
  exact_mod_cast (show 2 * (4 ^ (a - 1) * r ^ 2) + (8 * (4 ^ (a - 1) * r ^ 2) + 13 * r ^ 2 + 15) / 12 ≤
      (8 * (2 ^ a * r) ^ 2 + 13 * r ^ 2 + 15) / 12 by omega)

private lemma d6_exact_from_ub (R r : ℕ) (hflat : R ^ 2 + 1 - 2 * gapCount (R ^ 2) = r)
    (hub : symBorderRank ℝ (ballTensor ℝ 6 R) ≤ (r : ℕ∞)) :
    borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 R) = (r : ℕ∞) ∧
    borderRank ℝ (ballTensor ℝ 6 R) = (r : ℕ∞) ∧
    symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 R) = (r : ℕ∞) ∧
    symBorderRank ℝ (ballTensor ℝ 6 R) = (r : ℕ∞) := by
  refine border_chain_eq ?_ hub
  rw [ofReal_comp_ballTensor]
  have h := cutFlatteningRank_le_borderRank ℂ (by omega : 3 ≤ 6) (ballTensor ℂ 6 R)
  rwa [cutFlatteningRank_three_six ℂ R, hflat] at h

/-- Remark `rem:d6-small`: exact all-four border ranks in `d = 6` for
`R ∈ {1, 2, 3, 4, 5, 6, 8, 10, 16}` (`2, 5, 8, 13, 20, 27, 45, 71, 173`). -/
theorem d6_small_exact :
    (borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 1) = 2 ∧ symBorderRank ℝ (ballTensor ℝ 6 1) = 2) ∧
    (borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 2) = 5 ∧ symBorderRank ℝ (ballTensor ℝ 6 2) = 5) ∧
    (borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 3) = 8 ∧ symBorderRank ℝ (ballTensor ℝ 6 3) = 8) ∧
    (borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 4) = 13 ∧ symBorderRank ℝ (ballTensor ℝ 6 4) = 13) ∧
    (borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 5) = 20 ∧ symBorderRank ℝ (ballTensor ℝ 6 5) = 20) ∧
    (borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 6) = 27 ∧ symBorderRank ℝ (ballTensor ℝ 6 6) = 27) ∧
    (borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 8) = 45 ∧ symBorderRank ℝ (ballTensor ℝ 6 8) = 45) ∧
    (borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 10) = 71 ∧ symBorderRank ℝ (ballTensor ℝ 6 10) = 71) ∧
    (borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 16) = 173 ∧ symBorderRank ℝ (ballTensor ℝ 6 16) = 173) := by
  have h1 := d6_exact_from_ub 1 2 (by rw [gapCount_sum_formula]; decide)
    (by simpa using (symBorderRank_ballTensor_le 6 1).2.2)
  have h2 := d6_dyadic_borderRank_eq 1 (by decide)
  have h3 := d6_exact_from_ub 3 8 (by rw [gapCount_sum_formula]; decide)
    (by simpa using (sharpness_d7 (d := 6) (R := 3) (by decide) (by decide) (by decide)).2.2 ⟨1, rfl⟩)
  have h4 := d6_dyadic_borderRank_eq 2 (by decide)
  have h5 := d6_exact_from_ub 5 20 (by rw [gapCount_sum_formula]; decide)
    (by simpa using (sharpness_d7 (d := 6) (R := 5) (by decide) (by decide) (by decide)).2.2 ⟨2, rfl⟩)
  have h6 := d6_exact_from_ub 6 27 (by rw [gapCount_sum_formula]; decide)
    (by simpa using (sharpness_d7 (d := 6) (R := 6) (by decide) (by decide) (by decide)).2.1 rfl)
  have h8 := d6_dyadic_borderRank_eq 3 (by decide)
  have h10 := d6_exact_from_ub 10 71 (by rw [gapCount_sum_formula]; decide)
    (by simpa using (sharpness_d7 (d := 6) (R := 10) (by decide) (by decide) (by decide)).2.1 rfl)
  have h16 := d6_dyadic_borderRank_eq 4 (by decide)
  refine ⟨⟨h1.1, h1.2.2.2⟩, ⟨by simpa using h2.2.2.1, by simpa using h2.2.2.2.2.2⟩,
    ⟨h3.1, h3.2.2.2⟩, ⟨by simpa using h4.2.2.1, by simpa using h4.2.2.2.2.2⟩,
    ⟨h5.1, h5.2.2.2⟩, ⟨h6.1, h6.2.2.2⟩,
    ⟨by simpa using h8.2.2.1, by simpa using h8.2.2.2.2.2⟩,
    ⟨h10.1, h10.2.2.2⟩, ⟨by simpa using h16.2.2.1, by simpa using h16.2.2.2.2.2⟩⟩

/-- Remark `rem:d6-small`: at `R = 7`, all four border ranks of `T_{6, 7}` lie in `[36, 38]`. -/
theorem d6_seven_bounds :
    (36 : ℕ∞) ≤ borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 7) ∧
    symBorderRank ℝ (ballTensor ℝ 6 7) ≤ 38 := by
  refine ⟨?_, ?_⟩
  · rw [ofReal_comp_ballTensor]
    have h := cutFlatteningRank_le_borderRank ℂ (by omega : 3 ≤ 6) (ballTensor ℂ 6 7)
    rw [cutFlatteningRank_three_six ℂ 7, show 7 ^ 2 + 1 - 2 * gapCount (7 ^ 2) = 36 by
      rw [gapCount_sum_formula]; decide] at h
    exact h
  · simpa using (sharpness_d7 (d := 6) (R := 7) (by decide) (by decide) (by decide)).2.2 ⟨3, rfl⟩

/-- Remark `rem:d6-small`: at `R = 9`, all four border ranks of `T_{6, 9}` lie in `[58, 62]`. -/
theorem d6_nine_bounds :
    (58 : ℕ∞) ≤ borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 6 9) ∧
    symBorderRank ℝ (ballTensor ℝ 6 9) ≤ 62 := by
  refine ⟨?_, ?_⟩
  · rw [ofReal_comp_ballTensor]
    have h := cutFlatteningRank_le_borderRank ℂ (by omega : 3 ≤ 6) (ballTensor ℂ 6 9)
    rw [cutFlatteningRank_three_six ℂ 9, show 9 ^ 2 + 1 - 2 * gapCount (9 ^ 2) = 58 by
      rw [gapCount_sum_formula]; decide] at h
    exact h
  · simpa using (sharpness_d7 (d := 6) (R := 9) (by decide) (by decide) (by decide)).2.2 ⟨4, rfl⟩

end D6Dyadic

/-! ## Section 4.4 (Part 1): Generalized Vandermonde / Descartes' rule of signs -/

section GeneralizedVandermonde

/-- Generalized Vandermonde matrix `(t i) ^ (e j)` for `m` nodes `t : Fin m → ℝ` and
`m` natural-number exponents `e : Fin m → ℕ`. -/
def genVandermonde {m : ℕ} (t : Fin m → ℝ) (e : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (t i) ^ (e j)

/-- Descartes' rule of signs (generalized Vandermonde non-singularity): for strictly increasing
positive real nodes `0 < t 0 < ... < t (m - 1)` and strictly increasing natural-number exponents
`e 0 < ... < e (m - 1)`, the only solution to `(genVandermonde t e) *ᵥ c = 0` is `c = 0`. -/
lemma genVandermonde_mulVec_eq_zero :
    ∀ {m : ℕ} {t : Fin m → ℝ} {e : Fin m → ℕ},
      (∀ i, 0 < t i) → StrictMono t → StrictMono e →
      ∀ {c : Fin m → ℝ}, (genVandermonde t e).mulVec c = 0 → c = 0
  | 0, _, _, _, _, _, _, _ => funext fun i => Fin.elim0 i
  | m + 1, t, e, ht_pos, ht, he, c, hc => by
    let g : ℝ → ℝ := fun x => ∑ j : Fin (m + 1), c j * x ^ (e j - e 0)
    have hg_zero : ∀ i : Fin (m + 1), g (t i) = 0 := by
      intro i
      have hi : ∑ j : Fin (m + 1), (t i) ^ (e j) * c j = 0 := by
        simpa [Matrix.mulVec, dotProduct, genVandermonde] using congrFun hc i
      have hfac : (t i) ^ (e 0) * g (t i) = 0 := by
        rw [← hi]
        dsimp only [g]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hle : e 0 ≤ e j := he.monotone (Fin.zero_le j)
        calc (t i) ^ (e 0) * (c j * (t i) ^ (e j - e 0))
            = (t i) ^ (e 0 + (e j - e 0)) * c j := by rw [pow_add]; ring
          _ = (t i) ^ (e j) * c j := by rw [Nat.add_sub_of_le hle]
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ (ht_pos i).ne')
    have hg_deriv : ∀ x : ℝ, HasDerivAt g
        (∑ j : Fin m, (c j.succ * ((e j.succ - e 0 : ℕ) : ℝ)) * x ^ (e j.succ - e 0 - 1)) x := by
      intro x
      have hterm : ∀ j : Fin (m + 1), HasDerivAt (fun y : ℝ => c j * y ^ (e j - e 0))
          (c j * (((e j - e 0 : ℕ) : ℝ) * x ^ (e j - e 0 - 1))) x := fun j =>
        (hasDerivAt_pow (e j - e 0) x).const_mul (c j)
      have hsum := HasDerivAt.fun_sum (u := (univ : Finset (Fin (m + 1)))) fun j _ => hterm j
      have hval : (∑ j : Fin (m + 1), c j * (((e j - e 0 : ℕ) : ℝ) * x ^ (e j - e 0 - 1))) =
          ∑ j : Fin m, (c j.succ * ((e j.succ - e 0 : ℕ) : ℝ)) * x ^ (e j.succ - e 0 - 1) := by
        rw [Fin.sum_univ_succ]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun j _ => by ring
      simpa only [g, hval] using hsum
    have hrolle : ∀ i : Fin m, ∃ s ∈ Set.Ioo (t i.castSucc) (t i.succ), deriv g s = 0 := by
      intro i
      have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
      have hcont : ContinuousOn g (Set.Icc (t i.castSucc) (t i.succ)) :=
        (Differentiable.continuous fun x => (hg_deriv x).differentiableAt).continuousOn
      exact exists_deriv_eq_zero hlt hcont (by rw [hg_zero i.castSucc, hg_zero i.succ])
    let t' : Fin m → ℝ := fun i => Classical.choose (hrolle i)
    have ht'_mem : ∀ i : Fin m, t' i ∈ Set.Ioo (t i.castSucc) (t i.succ) := fun i =>
      (Classical.choose_spec (hrolle i)).1
    have ht'_deriv : ∀ i : Fin m, deriv g (t' i) = 0 := fun i =>
      (Classical.choose_spec (hrolle i)).2
    have ht'_pos : ∀ i : Fin m, 0 < t' i := fun i => (ht_pos i.castSucc).trans (ht'_mem i).1
    have ht'_mono : StrictMono t' := by
      intro i k hik
      have h1 : t' i < t i.succ := (ht'_mem i).2
      have h2 : t i.succ ≤ t k.castSucc := ht.monotone (by
        change i.val + 1 ≤ k.val; exact hik)
      have h3 : t k.castSucc < t' k := (ht'_mem k).1
      linarith
    let e' : Fin m → ℕ := fun j => e j.succ - e 0 - 1
    have he'_mono : StrictMono e' := by
      intro j k hjk
      have h0 : e 0 < e j.succ := he (Fin.succ_pos j)
      have hjk' : e j.succ < e k.succ := he (Fin.succ_lt_succ_iff.mpr hjk)
      dsimp only [e']
      omega
    let c' : Fin m → ℝ := fun j => c j.succ * ((e j.succ - e 0 : ℕ) : ℝ)
    have hc' : (genVandermonde t' e').mulVec c' = 0 := by
      funext i
      have hdi := (hg_deriv (t' i)).deriv
      rw [ht'_deriv i] at hdi
      simp only [Matrix.mulVec, dotProduct, genVandermonde, c', e', Pi.zero_apply]
      rw [hdi]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hc'_zero : c' = 0 := genVandermonde_mulVec_eq_zero ht'_pos ht'_mono he'_mono hc'
    have hc_succ : ∀ j : Fin m, c j.succ = 0 := by
      intro j
      have hj := congrFun hc'_zero j
      simp only [c', Pi.zero_apply] at hj
      have hpos : 0 < e j.succ - e 0 := by
        have : e 0 < e j.succ := he (Fin.succ_pos j); omega
      exact (mul_eq_zero.mp hj).resolve_right (Nat.cast_ne_zero.mpr hpos.ne')
    have hc_zero : c 0 = 0 := by
      have h0 := hg_zero 0
      dsimp only [g] at h0
      rw [Fin.sum_univ_succ] at h0
      simp only [Nat.sub_self, pow_zero, mul_one, hc_succ, zero_mul, Finset.sum_const_zero,
        add_zero] at h0
      exact h0
    funext i
    refine Fin.cases hc_zero hc_succ i

/-- Generalized Vandermonde determinant non-vanishing (Descartes' rule of signs):
for strictly increasing positive real nodes `0 < t 0 < ... < t (m - 1)` and strictly increasing
natural-number exponents `e 0 < ... < e (m - 1)`, `det (genVandermonde t e) ≠ 0`. -/
theorem genVandermonde_det_ne_zero {m : ℕ} {t : Fin m → ℝ} {e : Fin m → ℕ}
    (ht_pos : ∀ i, 0 < t i) (ht : StrictMono t) (he : StrictMono e) :
    (genVandermonde t e).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hcmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hc0 (genVandermonde_mulVec_eq_zero ht_pos ht he hcmul)

/-- Existence of generalized Vandermonde dual weights: for any strictly increasing sequence of
exponents `e : Fin m → ℕ`, there exist positive real nodes `c : Fin m → ℝ` and weights
`μ : Fin m → Fin m → ℝ` with `∑ j, μ n j * (c j) ^ (e r) = δ_{n, r}`. -/
lemma exists_genVandermonde_weights {m : ℕ} {e : Fin m → ℕ} (he : StrictMono e) :
    ∃ (c : Fin m → ℝ) (μ : Fin m → Fin m → ℝ),
      (∀ j, 0 < c j) ∧
      ∀ n r : Fin m, ∑ j : Fin m, μ n j * (c j) ^ (e r) = if n = r then 1 else 0 := by
  let c : Fin m → ℝ := fun j => (j.val : ℝ) + 1
  have hc_pos : ∀ j, 0 < c j := fun j => by positivity
  have hc_mono : StrictMono c := fun i j hij => by
    dsimp only [c]
    have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    linarith
  let M : Matrix (Fin m) (Fin m) ℝ := genVandermonde c e
  have hdet : IsUnit M.det := (genVandermonde_det_ne_zero hc_pos hc_mono he).isUnit
  refine ⟨c, fun n j => M⁻¹ n j, hc_pos, fun n r => ?_⟩
  have hmul : (M⁻¹ * M) n r = (1 : Matrix (Fin m) (Fin m) ℝ) n r := by
    rw [Matrix.nonsing_inv_mul M hdet]
  simpa [Matrix.mul_apply, M, genVandermonde, Matrix.one_apply] using hmul

end GeneralizedVandermonde

/-! ## Section 4.4 (Part 2): Upper bounds in `d = 3, 4, 5` (`thm:d345-ub`) -/

section D345UpperBounds

private lemma sphereBorderRank_5_four_pow (a : ℕ) (ha : 1 ≤ a) :
    sphereBorderRank 5 (4 ^ a) ≤ (((4 ^ a + 8) / 3 : ℕ) : ℕ∞) := by
  induction a, ha using Nat.le_induction with
  | base => simpa using mod8_sphere_5.2.1
  | succ a ha ih =>
    have h4a : 4 ^ a = 4 * 4 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
    have h8eq : 4 ^ (a + 1) = 8 * (2 * 4 ^ (a - 1)) := by rw [pow_succ', h4a]; ring
    have h2eq : 2 * (2 * 4 ^ (a - 1)) = 4 ^ a := by omega
    have hpos : 1 ≤ 2 * 4 ^ (a - 1) := by
      have : 0 < 4 ^ (a - 1) := by positivity
      omega
    have hstep := mod8_sphere_5.1 (2 * 4 ^ (a - 1)) hpos
    rw [← h8eq, h2eq] at hstep
    refine hstep.trans ((add_le_add ih le_rfl).trans ?_)
    have hmod3 : 4 ^ a % 3 = 1 := by
      clear ih hstep h4a h8eq h2eq hpos ha
      induction a with
      | zero => simp
      | succ n hn => rw [pow_succ, Nat.mul_mod, hn]
    have h4step : 4 ^ (a + 1) = 4 * 4 ^ a := by rw [pow_succ']
    exact_mod_cast (show (4 ^ a + 8) / 3 + 4 ^ a ≤ (4 ^ (a + 1) + 8) / 3 by omega)

/-- Theorem `thm:d345-ub`(a) (`d = 5`): strict inequality `< R^2 + 1` for all `R ≥ 2`,
mod-4 upper bounds `(1/2) R^2 + 1` (`4 ∣ R`), `(1/2) R^2 + 2` (`R ≡ 2 mod 4`),
`(3/4) R^2 + 5/4` (`R` odd), and dyadic bound `(1/3) R^2 + 8/3` (`R = 2^k, k ≥ 2`). -/
theorem d5_borderRank_ub :
    (∀ R : ℕ, 2 ≤ R → symBorderRank ℝ (ballTensor ℝ 5 R) < ((R ^ 2 + 1 : ℕ) : ℕ∞)) ∧
    (∀ R : ℕ, 1 ≤ R → R % 4 = 0 → symBorderRank ℝ (ballTensor ℝ 5 R) ≤ ((R ^ 2 / 2 + 1 : ℕ) : ℕ∞)) ∧
    (∀ R : ℕ, 1 ≤ R → R % 4 = 2 → symBorderRank ℝ (ballTensor ℝ 5 R) ≤ ((R ^ 2 / 2 + 2 : ℕ) : ℕ∞)) ∧
    (∀ R : ℕ, 1 ≤ R → Odd R → symBorderRank ℝ (ballTensor ℝ 5 R) ≤ (((3 * R ^ 2 + 5) / 4 : ℕ) : ℕ∞)) ∧
    (∀ k : ℕ, 2 ≤ k → 3 ∣ (2 ^ k) ^ 2 + 8 ∧
      symBorderRank ℝ (ballTensor ℝ 5 (2 ^ k)) ≤ ((((2 ^ k) ^ 2 + 8) / 3 : ℕ) : ℕ∞)) := by
  refine ⟨?_, ?_, ?_, fun R hR hodd => ball_odd_ub (by omega) (by omega) hR hodd, ?_⟩
  · intro R hR
    by_cases hR2 : R = 2
    · subst hR2
      have h := (r2_borderRank_eq (d := 5) (by omega)).2.2.2
      rw [h]; exact Nat.cast_lt.mpr (by decide)
    · exact (sharpness_d7_strict (d := 5) (R := R) (by omega) (by omega) (by omega)).2
  · intro R hR hR0
    have hR2 : 2 ≤ R := by omega
    have hev : Even R := ⟨R / 2, by omega⟩
    have h4q := nat_sq_div4_even hev
    have hub := (ball_even_sphere_ub (d := 5) hR2 hev).2.2.1 rfl hR0
    refine hub.trans ((add_le_add le_rfl (sphereBorderRank_le 5 (R ^ 2 / 4))).trans ?_)
    exact_mod_cast (show R ^ 2 / 4 + (R ^ 2 / 4 + 1) ≤ R ^ 2 / 2 + 1 by omega)
  · intro R hR hR2
    have hRge2 : 2 ≤ R := by omega
    have hev : Even R := ⟨R / 2, by omega⟩
    have h4q := nat_sq_div4_even hev
    obtain ⟨m, hm⟩ : ∃ m, R ^ 2 / 4 = 8 * m + 1 := by
      have hhalf : Odd (R / 2) := ⟨R / 4, by omega⟩
      have h8 := (nat_sq_div4_odd hhalf).1
      have h8' := (nat_sq_div4_odd hhalf).2
      have hq : R ^ 2 / 4 = (R / 2) ^ 2 := by
        have : R = 2 * (R / 2) := by omega
        conv_lhs => rw [this, show (2 * (R / 2)) ^ 2 = 4 * (R / 2) ^ 2 by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      exact ⟨((R / 2) ^ 2 - 1) / 8, by omega⟩
    have hub := (ball_even_sphere_ub (d := 5) hRge2 hev).2.2.2.1 rfl hR2
    have hs : sphereBorderRank 5 (R ^ 2 / 4) ≤ ((4 * m + 2 : ℕ) : ℕ∞) := by
      rw [hm]; exact mod8_sphere_5.2.2.2 m
    refine hub.trans ((add_le_add (add_le_add le_rfl hs) le_rfl).trans ?_)
    exact_mod_cast (show R ^ 2 / 4 + (4 * m + 2) + (R ^ 2 / 4 + 1) / 2 ≤ R ^ 2 / 2 + 2 by omega)
  · intro k hk
    have hpow : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hmod3 : 4 ^ k % 3 = 1 := by
      clear hk hpow; induction k with
      | zero => simp
      | succ n hn => rw [pow_succ, Nat.mul_mod, hn]
    have hdiv3 : 3 ∣ (2 ^ k) ^ 2 + 8 := by omega
    refine ⟨hdiv3, ?_⟩
    have hR : 2 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have hev : Even (2 ^ k) := by
      rw [show 2 ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]]
      exact ⟨2 ^ (k - 1), by ring⟩
    have hR0 : 2 ^ k % 4 = 0 := by
      have : 2 ^ k = 4 * 2 ^ (k - 2) := by
        have h1 : 2 ^ k = 2 ^ 2 * 2 ^ (k - 2) := by rw [← pow_add, Nat.add_sub_of_le hk]
        simpa using h1
      omega
    have h4eq : 4 ^ k = 4 * 4 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hq : (2 ^ k) ^ 2 / 4 = 4 ^ (k - 1) := by
      rw [hpow, h4eq, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have hub := (ball_even_sphere_ub (d := 5) hR hev).2.2.1 rfl hR0
    rw [hq] at hub
    refine hub.trans ((add_le_add le_rfl (sphereBorderRank_5_four_pow (k - 1) (by omega))).trans ?_)
    have hdiv3' : 4 ^ (k - 1) % 3 = 1 := by omega
    exact_mod_cast (show 4 ^ (k - 1) + (4 ^ (k - 1) + 8) / 3 ≤ ((2 ^ k) ^ 2 + 8) / 3 by omega)

private lemma sphereBorderRank_4_four_pow (a : ℕ) (ha : 1 ≤ a) :
    sphereBorderRank 4 (4 ^ a) ≤ 3 := by
  induction a, ha using Nat.le_induction with
  | base => simpa using mod8_sphere_4.2.1
  | succ a ha ih =>
    have h4a : 4 ^ a = 4 * 4 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
    have h8eq : 4 ^ (a + 1) = 8 * (2 * 4 ^ (a - 1)) := by rw [pow_succ', h4a]; ring
    have h2eq : 2 * (2 * 4 ^ (a - 1)) = 4 ^ a := by omega
    have hpos : 1 ≤ 2 * 4 ^ (a - 1) := by
      have : 0 < 4 ^ (a - 1) := by positivity
      omega
    have hstep := mod8_sphere_4.1 (2 * 4 ^ (a - 1)) hpos
    rw [← h8eq, h2eq] at hstep
    exact hstep.trans_le ih

/-- Theorem `thm:d345-ub`(b) (`d = 4`): mod-4 upper bounds `(1/2) R^2 + 1` (`4 ∣ R`),
`(3/8) R^2 + 3/2` (`R ≡ 2 mod 4`), `(3/4) R^2 + 5/4` (`R` odd), and dyadic bound
`(1/4) R^2 + 3` (`R = 2^k, k ≥ 2`). -/
theorem d4_borderRank_ub :
    (∀ R : ℕ, 1 ≤ R → R % 4 = 0 → symBorderRank ℝ (ballTensor ℝ 4 R) ≤ ((R ^ 2 / 2 + 1 : ℕ) : ℕ∞)) ∧
    (∀ R : ℕ, 1 ≤ R → R % 4 = 2 → symBorderRank ℝ (ballTensor ℝ 4 R) ≤ (((3 * R ^ 2 + 12) / 8 : ℕ) : ℕ∞)) ∧
    (∀ R : ℕ, 1 ≤ R → Odd R → symBorderRank ℝ (ballTensor ℝ 4 R) ≤ (((3 * R ^ 2 + 5) / 4 : ℕ) : ℕ∞)) ∧
    (∀ k : ℕ, 2 ≤ k → symBorderRank ℝ (ballTensor ℝ 4 (2 ^ k)) ≤ (((2 ^ k) ^ 2 / 4 + 3 : ℕ) : ℕ∞)) := by
  refine ⟨?_, ?_, fun R hR hodd => ball_odd_ub (by omega) (by omega) hR hodd, ?_⟩
  · intro R hR hR0
    have hev : Even R := ⟨R / 2, by omega⟩
    have h4q := nat_sq_div4_even hev
    have hub := (ball_even_sphere_ub (d := 4) (by omega) hev).2.1 rfl
    refine hub.trans ((add_le_add le_rfl (sphereBorderRank_le 4 (R ^ 2 / 4))).trans ?_)
    exact_mod_cast (show R ^ 2 / 4 + (R ^ 2 / 4 + 1) ≤ R ^ 2 / 2 + 1 by omega)
  · intro R hR hR2
    have hev : Even R := ⟨R / 2, by omega⟩
    have h4q := nat_sq_div4_even hev
    obtain ⟨m, hm⟩ : ∃ m, R ^ 2 / 4 = 8 * m + 1 := by
      have hhalf : Odd (R / 2) := ⟨R / 4, by omega⟩
      have h8 := (nat_sq_div4_odd hhalf).1
      have h8' := (nat_sq_div4_odd hhalf).2
      have hq : R ^ 2 / 4 = (R / 2) ^ 2 := by
        have : R = 2 * (R / 2) := by omega
        conv_lhs => rw [this, show (2 * (R / 2)) ^ 2 = 4 * (R / 2) ^ 2 by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      exact ⟨((R / 2) ^ 2 - 1) / 8, by omega⟩
    have hub := (ball_even_sphere_ub (d := 4) (by omega) hev).2.1 rfl
    have hs : sphereBorderRank 4 (R ^ 2 / 4) ≤ ((4 * m + 2 : ℕ) : ℕ∞) := by
      rw [hm]; exact mod8_sphere_4.2.2.2 m
    refine hub.trans ((add_le_add le_rfl hs).trans ?_)
    exact_mod_cast (show R ^ 2 / 4 + (4 * m + 2) ≤ (3 * R ^ 2 + 12) / 8 by omega)
  · intro k hk
    have hpow : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hR : 2 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have hev : Even (2 ^ k) := by
      rw [show 2 ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]]
      exact ⟨2 ^ (k - 1), by ring⟩
    have h4eq : 4 ^ k = 4 * 4 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hq : (2 ^ k) ^ 2 / 4 = 4 ^ (k - 1) := by
      rw [hpow, h4eq, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have hub := (ball_even_sphere_ub (d := 4) hR hev).2.1 rfl
    rw [hq] at hub
    refine hub.trans ((add_le_add le_rfl (sphereBorderRank_4_four_pow (k - 1) (by omega))).trans ?_)
    rw [← hq]; norm_cast

private lemma sphereBorderRank_3_four_pow (a : ℕ) :
    sphereBorderRank 3 (4 ^ a) = 2 := by
  induction a with
  | zero => simpa using mod8_sphere_3.2.1
  | succ a ih =>
    have hpos : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ', mod8_sphere_3.1 (4 ^ a) hpos, ih]

/-- Theorem `thm:d345-ub`(c)(i) (`d = 3`, mod-4/mod-8 bounds): dyadic `(1/4) R^2 + 2` (`k ≥ 1`)
and `R ≡ 2 (mod 4)` bound `(3/8) R^2 + 3/2`. -/
theorem d3_mod4_ub :
    (∀ k : ℕ, 1 ≤ k → symBorderRank ℝ (ballTensor ℝ 3 (2 ^ k)) ≤ (((2 ^ k) ^ 2 / 4 + 2 : ℕ) : ℕ∞)) ∧
    (∀ R : ℕ, 1 ≤ R → R % 4 = 2 → symBorderRank ℝ (ballTensor ℝ 3 R) ≤ (((3 * R ^ 2 + 12) / 8 : ℕ) : ℕ∞)) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    have hpow : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hR : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have hev : Even (2 ^ k) := by
      rw [show 2 ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      exact ⟨2 ^ (k - 1), by ring⟩
    have h4eq : 4 ^ k = 4 * 4 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have hq : (2 ^ k) ^ 2 / 4 = 4 ^ (k - 1) := by
      rw [hpow, h4eq, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have hub := (ball_even_sphere_ub (d := 3) hR hev).1 rfl
    rw [hq, sphereBorderRank_3_four_pow, ← hq] at hub
    exact_mod_cast hub
  · intro R hR hR2
    have hev : Even R := ⟨R / 2, by omega⟩
    have h4q := nat_sq_div4_even hev
    obtain ⟨m, hm⟩ : ∃ m, R ^ 2 / 4 = 8 * m + 1 := by
      have hhalf : Odd (R / 2) := ⟨R / 4, by omega⟩
      have h8 := (nat_sq_div4_odd hhalf).1
      have h8' := (nat_sq_div4_odd hhalf).2
      have hq : R ^ 2 / 4 = (R / 2) ^ 2 := by
        have : R = 2 * (R / 2) := by omega
        conv_lhs => rw [this, show (2 * (R / 2)) ^ 2 = 4 * (R / 2) ^ 2 by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      exact ⟨((R / 2) ^ 2 - 1) / 8, by omega⟩
    have hub := (ball_even_sphere_ub (d := 3) (by omega) hev).1 rfl
    have hs : sphereBorderRank 3 (R ^ 2 / 4) ≤ ((4 * m + 2 : ℕ) : ℕ∞) := by
      rw [hm]; exact mod8_sphere_3.2.2 m
    refine hub.trans ((add_le_add le_rfl hs).trans ?_)
    exact_mod_cast (show R ^ 2 / 4 + (4 * m + 2) ≤ (3 * R ^ 2 + 12) / 8 by omega)

/-- Theorem `thm:d345-ub`(c)(i) (`d = 3, R = 3`): all four border ranks of `T_{3, 3}` equal `4`. -/
theorem d3_r3_borderRank_eq :
    borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 3) = 4 ∧
    borderRank ℝ (ballTensor ℝ 3 3) = 4 ∧
    symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 3) = 4 ∧
    symBorderRank ℝ (ballTensor ℝ 3 3) = 4 := by
  refine border_chain_eq ?_ ?_
  · -- Lower bound `4 ≤ bR_ℂ(T_{3, 3})` via `1:2` flattening rank
    rw [ofReal_comp_ballTensor, borderRank_ballTensor_eq_redBallTensor]
    refine le_trans ?_ (cutFlatteningRank_le_borderRank ℂ (by omega : 1 ≤ 3) (redBallTensor ℂ 3 3))
    have h4 : 4 ≤ cutFlatteningRank ℂ (by omega : 1 ≤ 3) (redBallTensor ℂ 3 3) := by
      let r : Fin 4 → (Fin 1 → Fin 4) :=
        ![fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩,
          fun _ => ⟨2, by decide⟩, fun _ => ⟨3, by decide⟩]
      let c : Fin 4 → (Fin 2 → Fin 4) :=
        ![![⟨3, by decide⟩, ⟨0, by decide⟩],
          ![⟨2, by decide⟩, ⟨2, by decide⟩],
          ![⟨2, by decide⟩, ⟨1, by decide⟩],
          ![⟨0, by decide⟩, ⟨0, by decide⟩]]
      have hdet : ((cutFlattening (by omega : 1 ≤ 3) (redBallTensor ℂ 3 3)).submatrix r c).det ≠ 0 := by
        have hmat : (cutFlattening (by omega : 1 ≤ 3) (redBallTensor ℂ 3 3)).submatrix r c =
            !![(1 : ℂ), 1, 1, 1;
               0, 1, 1, 1;
               0, 0, 1, 1;
               0, 0, 0, 1] := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.submatrix, cutFlattening, cutCombine, redBallTensor, r, c,
              Fin.sum_univ_three]
        rw [hmat]
        have hutri : (!![(1 : ℂ), 1, 1, 1; 0, 1, 1, 1; 0, 0, 1, 1; 0, 0, 0, 1]).BlockTriangular id := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
        rw [Matrix.det_of_isUpperTriangular hutri]
        simp [Fin.prod_univ_four]
      by_contra hlt
      push Not at hlt
      exact hdet ((matrix_rank_le_iff_submatrix_det_eq_zero _ 3).mp (Nat.lt_succ_iff.mp hlt) r c)
    exact_mod_cast h4
  · -- Upper bound `bR_{S,ℝ}(T_{3, 3}) ≤ 4`: `F_{3,3} = (x_0 + x_1 + x_2)^3 - x_2^3 + 3 x_0^2 x_3`
    rw [symBorderRank_ballTensor_eq_redBallTensor]
    let T1 : (Fin 3 → Fin 4) → ℝ := fun x =>
      (∏ i : Fin 3, if (x i).val ≤ 2 then (1 : ℝ) else 0) -
      (∏ i : Fin 3, if (x i).val = 2 then (1 : ℝ) else 0)
    let U0 : Fin 4 → Polynomial ℝ := fun a => Polynomial.C (if a.val = 0 then (1 : ℝ) else 0)
    let V3 : Fin 4 → Polynomial ℝ := fun a => Polynomial.C (if a.val = 3 then (1 : ℝ) else 0)
    let T2 : (Fin 3 → Fin 4) → ℝ := polyDerivCoeff 3 0 U0 V3
    have heq : redBallTensor ℝ 3 3 = T1 + T2 := by
      funext x
      have hT2 := congrFun (polyDerivCoeff_C_tip 3 3 (by omega)) x
      simp only [Pi.add_apply, redBallTensor, T1, T2, U0, V3, hT2, show (3 : ℕ) ^ 2 = 9 from rfl]
      by_cases hle2 : ∀ i : Fin 3, (x i).val ≤ 2
      · have hno3 : ¬ ∃ i : Fin 3, (x i).val = 3 ∧ ∀ j : Fin 3, j ≠ i → (x j).val = 0 := by
          rintro ⟨i, hi, _⟩; have := hle2 i; omega
        rw [if_neg hno3, add_zero, Finset.prod_eq_one fun i _ => if_pos (hle2 i)]
        by_cases hall2 : ∀ i : Fin 3, (x i).val = 2
        · have hsum : ¬ ∑ i : Fin 3, (x i).val ^ 2 ≤ 9 := by
            have : ∑ i : Fin 3, (x i).val ^ 2 = 12 := by simp [hall2]
            omega
          rw [if_neg hsum, Finset.prod_eq_one fun i _ => if_pos (hall2 i), sub_self]
        · push Not at hall2
          obtain ⟨i₀, hi₀⟩ := hall2
          have hi₀1 : (x i₀).val ≤ 1 := by have := hle2 i₀; omega
          have hsum : ∑ i : Fin 3, (x i).val ^ 2 ≤ 9 := by
            rw [← Finset.add_sum_erase _ _ (mem_univ i₀)]
            have h1 : (x i₀).val ^ 2 ≤ 1 := by nlinarith
            have h2 : ∑ i ∈ univ.erase i₀, (x i).val ^ 2 ≤ ∑ _i ∈ univ.erase i₀, 4 :=
              Finset.sum_le_sum fun i _ => by have := hle2 i; nlinarith
            simp only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i₀), card_univ,
              Fintype.card_fin, smul_eq_mul] at h2
            omega
          rw [if_pos hsum, Finset.prod_eq_zero (mem_univ i₀) (if_neg hi₀), sub_zero]
      · push Not at hle2
        obtain ⟨i₀, hi₀⟩ := hle2
        have hi₀3 : (x i₀).val = 3 := by have := (x i₀).isLt; omega
        have hp1 : (∏ i : Fin 3, if (x i).val ≤ 2 then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (mem_univ i₀) (if_neg (by omega))
        have hp2 : (∏ i : Fin 3, if (x i).val = 2 then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (mem_univ i₀) (if_neg (by omega))
        rw [hp1, hp2, sub_self, zero_add]
        by_cases hrest : ∀ j : Fin 3, j ≠ i₀ → (x j).val = 0
        · have hsum : ∑ i : Fin 3, (x i).val ^ 2 ≤ 9 := by
            rw [Finset.sum_eq_single i₀]
            · rw [hi₀3]; norm_num
            · intro j _ hji; rw [hrest j hji]; norm_num
            · intro h; exact (h (mem_univ _)).elim
          rw [if_pos hsum, if_pos ⟨i₀, hi₀3, hrest⟩]
        · push Not at hrest
          obtain ⟨j₀, hj₀ne, hj₀pos⟩ := hrest
          have hsum : ¬ ∑ i : Fin 3, (x i).val ^ 2 ≤ 9 := by
            have hpair : (x i₀).val ^ 2 + (x j₀).val ^ 2 ≤ ∑ i : Fin 3, (x i).val ^ 2 := by
              have := Finset.sum_le_sum_of_subset (f := fun i : Fin 3 => (x i).val ^ 2)
                (show ({i₀, j₀} : Finset (Fin 3)) ⊆ univ from subset_univ _)
              rwa [Finset.sum_pair hj₀ne.symm] at this
            have hj1 : 1 ≤ (x j₀).val := by omega
            have : 1 ≤ (x j₀).val ^ 2 := by nlinarith
            rw [hi₀3] at hpair; omega
          have hno3 : ¬ ∃ i : Fin 3, (x i).val = 3 ∧ ∀ j : Fin 3, j ≠ i → (x j).val = 0 := by
            rintro ⟨i, hi, hall⟩
            by_cases h : i = i₀
            · subst h; exact hj₀pos (hall j₀ hj₀ne)
            · have := hall i₀ (Ne.symm h); omega
          rw [if_neg hsum, if_neg hno3]
    rw [heq]
    have h1 : symBorderRank ℝ T1 ≤ (2 : ℕ∞) := by
      have hw : HasWaringRankLe 2 T1 :=
        ⟨![1, -1], ![fun a => if a.val ≤ 2 then (1 : ℝ) else 0, fun a => if a.val = 2 then 1 else 0],
          fun x => by simp [T1, Fin.sum_univ_two, sub_eq_add_neg]⟩
      exact hw.hasSymBorderRankLe.symBorderRank_le
    have h2 : symBorderRank ℝ T2 ≤ (2 : ℕ∞) := by
      simpa using primitive_b_deriv 3 0 U0 V3
    exact (symBorderRank_add_le ℝ T1 T2).trans (add_le_add h1 h2)

/-- Theorem `thm:d345-ub`(c)(ii) (missing-levels Vandermonde in `d = 3`): for every `R : ℕ`,
`bR_{S,ℝ}(T_{3,R}) ≤ R^2 + 1 - g(R^2)`. -/
theorem d3_missing_levels_ub (R : ℕ) :
    symBorderRank ℝ (ballTensor ℝ 3 R) ≤ ((R ^ 2 + 1 - gapCount (R ^ 2) : ℕ) : ℕ∞) := by
  rw [symBorderRank_ballTensor_eq_redBallTensor, ← card_levelSet_three R]
  set S : Finset ℕ := levelSet 3 R
  set m : ℕ := S.card
  let e : Fin m ↪o ℕ := S.orderEmbOfFin rfl
  have he_mem : ∀ n : Fin m, e n ∈ S := fun n => S.orderEmbOfFin_mem rfl n
  obtain ⟨c, μ, _, hμ⟩ := exists_genVandermonde_weights e.strictMono
  let A : ℝ → (Fin 3 → Fin (R + 1)) → ℝ := fun ε x =>
    ∑ j : Fin m, (∑ n : Fin m, μ n j * (ε ^ (e n))⁻¹) *
      ∏ i : Fin 3, (ε * c j) ^ ((x i).val ^ 2)
  have hWaring : ∀ ε : ℝ, HasWaringRankLe m (A ε) := fun ε =>
    ⟨fun j => ∑ n : Fin m, μ n j * (ε ^ (e n))⁻¹,
     fun j a => (ε * c j) ^ (a.val ^ 2), fun _ => rfl⟩
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine HasSymBorderRankLe.symBorderRank_le ?_
  have htendA : Tendsto A (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (redBallTensor ℝ 3 R)) := by
    rw [tendsto_pi_nhds]
    intro x
    set s : ℕ := ∑ i : Fin 3, (x i).val ^ 2
    have hprod : ∀ (ε : ℝ) (j : Fin m),
        (∏ i : Fin 3, (ε * c j) ^ ((x i).val ^ 2)) = ε ^ s * (c j) ^ s := by
      intro ε j
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    have hA_eq : ∀ ε : ℝ, A ε x =
        ∑ n : Fin m, (ε ^ s * (ε ^ (e n))⁻¹) * (∑ j : Fin m, μ n j * (c j) ^ s) := by
      intro ε
      dsimp only [A]
      simp_rw [hprod, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    by_cases hs : s ≤ R ^ 2
    · have hs_mem : s ∈ S := by
        simp only [S, levelSet, mem_filter, Finset.mem_range]
        exact ⟨by omega, ⟨fun i => (x i).val, rfl⟩⟩
      obtain ⟨r, hr⟩ : ∃ r : Fin m, e r = s := by
        have hmem : s ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]; exact hs_mem
        exact hmem
      have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), A ε x = 1 := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [hA_eq ε]
        simp_rw [← hr, hμ]
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte, mul_one]
          exact mul_inv_cancel₀ (pow_ne_zero _ hε.ne')
        · intro n _ hnr; simp [hnr]
        · intro h; exact (h (mem_univ _)).elim
      have htend : Tendsto (fun ε => A ε x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) :=
        tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      simpa [redBallTensor, s, hs] using htend
    · have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          A ε x = ∑ n : Fin m, (∑ j : Fin m, μ n j * (c j) ^ s) * ε ^ (s - e n) := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [hA_eq ε]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hen : e n ≤ R ^ 2 := by
          have hmem := he_mem n
          simp only [S, levelSet, mem_filter, Finset.mem_range] at hmem
          omega
        have hpow_sub : ε ^ s * (ε ^ (e n))⁻¹ = ε ^ (s - e n) := by
          have h1 : ε ^ s = ε ^ (e n) * ε ^ (s - e n) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [h1, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]
        rw [hpow_sub, mul_comm]
      have htend : Tendsto (fun ε => ∑ n : Fin m, (∑ j : Fin m, μ n j * (c j) ^ s) * ε ^ (s - e n))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
        have h0 : (0 : ℝ) = ∑ _n : Fin m, (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_finsetSum _ fun n _ => ?_
        have hen : e n ≤ R ^ 2 := by
          have hmem := he_mem n
          simp only [S, levelSet, mem_filter, Finset.mem_range] at hmem
          omega
        have hpos : s - e n ≠ 0 := by omega
        have hpow0 : Tendsto (fun ε : ℝ => ε ^ (s - e n)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
          have ht : Tendsto (fun ε : ℝ => ε ^ (s - e n)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ (s - e n))) :=
            (continuous_pow (s - e n)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rwa [zero_pow hpos] at ht
        simpa [mul_zero] using hpow0.const_mul (∑ j : Fin m, μ n j * (c j) ^ s)
      have htend' := htend.congr' (hev.mono fun _ h => h.symm)
      simpa [redBallTensor, s, hs] using htend'
  exact mem_closure_of_tendsto htendA (Filter.Eventually.of_forall hWaring)

/-- Theorem `thm:d345-ub`(c)(ii) (asymptotic): `(R^2 + 1 - g(R^2)) / R^2 → 5 / 6` as `R → ∞`. -/
theorem d3_missing_levels_asymptotic :
    Tendsto (fun R : ℕ => ((R ^ 2 + 1 - gapCount (R ^ 2) : ℕ) : ℝ) / (R : ℝ) ^ 2)
      atTop (nhds (5 / 6 : ℝ)) := by
  set C : ℝ := 1 + 1 / Real.log 4
  have hC : 0 < C := by
    have h4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hinv : Tendsto (fun R : ℕ => 1 / (R : ℝ)) atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ R : ℕ in atTop,
      |((R ^ 2 + 1 - gapCount (R ^ 2) : ℕ) : ℝ) / (R : ℝ) ^ 2 - 5 / 6| ≤
        (2 * C + 1) * (1 / (R : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hg := gapCount_asymptotic (R ^ 2) (by nlinarith)
    have hlog : Real.log ((R ^ 2 : ℕ) : ℝ) + 1 ≤ 2 * (R : ℝ) := by
      have hlogR : Real.log (R : ℝ) ≤ (R : ℝ) - 1 := Real.log_le_sub_one_of_pos hRpos
      have hlogsq : Real.log ((R ^ 2 : ℕ) : ℝ) = 2 * Real.log (R : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]; norm_num
      linarith
    have hg' : |(gapCount (R ^ 2) : ℝ) - (R : ℝ) ^ 2 / 6| ≤ 2 * C * (R : ℝ) := by
      have hcast : ((R ^ 2 : ℕ) : ℝ) = (R : ℝ) ^ 2 := by push_cast; rfl
      calc |(gapCount (R ^ 2) : ℝ) - (R : ℝ) ^ 2 / 6|
          ≤ C * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) := by simpa [C, hcast] using hg
        _ ≤ C * (2 * (R : ℝ)) := mul_le_mul_of_nonneg_left hlog hC.le
        _ = 2 * C * (R : ℝ) := by ring
    have hle : gapCount (R ^ 2) ≤ R ^ 2 + 1 := by
      simpa [gapCount, gapSet] using Finset.card_filter_le (Finset.range (R ^ 2 + 1)) IsGap
    have hsub : ((R ^ 2 + 1 - gapCount (R ^ 2) : ℕ) : ℝ) =
        (R : ℝ) ^ 2 + 1 - (gapCount (R ^ 2) : ℝ) := by
      rw [Nat.cast_sub hle]; push_cast; rfl
    have hdiff : ((R ^ 2 + 1 - gapCount (R ^ 2) : ℕ) : ℝ) / (R : ℝ) ^ 2 - 5 / 6 =
        (1 - ((gapCount (R ^ 2) : ℝ) - (R : ℝ) ^ 2 / 6)) / (R : ℝ) ^ 2 := by
      rw [hsub]; field_simp [hRpos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos (sq_pos_of_pos hRpos)]
    have hnum : |1 - ((gapCount (R ^ 2) : ℝ) - (R : ℝ) ^ 2 / 6)| ≤ (2 * C + 1) * (R : ℝ) := by
      calc |1 - ((gapCount (R ^ 2) : ℝ) - (R : ℝ) ^ 2 / 6)|
          ≤ |(1 : ℝ)| + |(gapCount (R ^ 2) : ℝ) - (R : ℝ) ^ 2 / 6| := abs_sub _ _
        _ ≤ 1 + 2 * C * (R : ℝ) := by rw [abs_one]; linarith
        _ ≤ (2 * C + 1) * (R : ℝ) := by nlinarith
    calc |1 - ((gapCount (R ^ 2) : ℝ) - (R : ℝ) ^ 2 / 6)| / (R : ℝ) ^ 2
        ≤ ((2 * C + 1) * (R : ℝ)) / (R : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (2 * C + 1) * (1 / (R : ℝ)) := by field_simp [hRpos.ne']
  have hlo : ∀ᶠ R : ℕ in atTop,
      5 / 6 - (2 * C + 1) * (1 / (R : ℝ)) ≤
        ((R ^ 2 + 1 - gapCount (R ^ 2) : ℕ) : ℝ) / (R : ℝ) ^ 2 :=
    hbound.mono fun _ h => by linarith [(abs_le.mp h).1]
  have hhi : ∀ᶠ R : ℕ in atTop,
      ((R ^ 2 + 1 - gapCount (R ^ 2) : ℕ) : ℝ) / (R : ℝ) ^ 2 ≤
        5 / 6 + (2 * C + 1) * (1 / (R : ℝ)) :=
    hbound.mono fun _ h => by linarith [(abs_le.mp h).2]
  have htlo : Tendsto (fun R : ℕ => 5 / 6 - (2 * C + 1) * (1 / (R : ℝ))) atTop (nhds (5 / 6)) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul (2 * C + 1))
  have hthi : Tendsto (fun R : ℕ => 5 / 6 + (2 * C + 1) * (1 / (R : ℝ))) atTop (nhds (5 / 6)) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul (2 * C + 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htlo hthi hlo hhi

/-! ### Theorem `thm:d345-ub`(c)(iii): Slice-by-slice 2D disks and asymptotic -/

/-- Exact rank formula for the centred 2D lattice disk indicator matrix `D_ρ(0, 0)`:
`2 * ⌊ρ⌋₊ + 1 - ⌊√2 * ρ⌋₊`. -/
noncomputable def diskRankOrigin (ρ : ℝ) : ℕ :=
  2 * Nat.floor ρ + 1 - Nat.floor (Real.sqrt 2 * ρ)

/-- Centred 2D lattice disk indicator matrix of squared radius `M` on `Box R × Box R`. -/
def diskMatrix (R M : ℕ) : Matrix (Box R) (Box R) ℝ :=
  fun a b => if a.val.natAbs ^ 2 + b.val.natAbs ^ 2 ≤ M then 1 else 0

/-- Folded (nonnegative-quadrant) 2D lattice disk matrix on `Fin (R + 1) × Fin (R + 1)`. -/
def redDiskMatrix (R M : ℕ) : Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ :=
  fun i j => if i.val ^ 2 + j.val ^ 2 ≤ M then 1 else 0

lemma nat_floor_sqrt (n : ℕ) : Nat.floor (Real.sqrt (n : ℝ)) = Nat.sqrt n := by
  refine (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr ⟨?_, ?_⟩
  · rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have h := Nat.sqrt_le n
    exact_mod_cast (show (Nat.sqrt n) ^ 2 ≤ n by simpa [sq] using h)
  · rw [Real.sqrt_lt' (by positivity)]
    have h := Nat.lt_succ_sqrt n
    exact_mod_cast (show n < (Nat.sqrt n + 1) ^ 2 by simpa [sq] using h)

lemma diskRankOrigin_sqrt (M : ℕ) :
    diskRankOrigin (Real.sqrt (M : ℝ)) = 2 * Nat.sqrt M + 1 - Nat.sqrt (2 * M) := by
  unfold diskRankOrigin
  rw [nat_floor_sqrt M]
  have hmul : Real.sqrt 2 * Real.sqrt (M : ℝ) = Real.sqrt ((2 * M : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul, Nat.cast_ofNat]
  rw [hmul, nat_floor_sqrt (2 * M)]

/-- Elementary staircase cardinality: the number of distinct row thresholds
`Nat.sqrt (M - i^2)` for `0 ≤ i ≤ Nat.sqrt M` equals `2 * Nat.sqrt M + 1 - Nat.sqrt (2 * M)`. -/
lemma diskThreshold_image_card (M : ℕ) :
    ((univ : Finset (Fin (Nat.sqrt M + 1))).image (fun i => Nat.sqrt (M - i.val ^ 2))).card =
      2 * Nat.sqrt M + 1 - Nat.sqrt (2 * M) := by
  let f : ℕ → ℕ := fun i => Nat.sqrt (M - i ^ 2)
  set m := Nat.sqrt M
  set s := Nat.sqrt (M / 2)
  have hm_le : m ^ 2 ≤ M := by simpa [sq] using Nat.sqrt_le M
  have hm_lt : M < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt M
  have hs_le : 2 * s ^ 2 ≤ M := by
    have : s ^ 2 ≤ M / 2 := by simpa [sq] using Nat.sqrt_le (M / 2)
    omega
  have hs_lt : M < 2 * (s + 1) ^ 2 := by
    have : M / 2 < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (M / 2)
    omega
  have hsm : s ≤ m := by
    rw [Nat.le_sqrt]; nlinarith
  have hf_iff : ∀ a b : ℕ, a ^ 2 ≤ M → (b ≤ f a ↔ a ^ 2 + b ^ 2 ≤ M) := by
    intro a b ha
    dsimp only [f]
    rw [Nat.le_sqrt, ← sq]
    omega
  have hf_lt : ∀ a : ℕ, a ^ 2 ≤ M → M < a ^ 2 + (f a + 1) ^ 2 := by
    intro a ha
    have h := Nat.lt_succ_sqrt (M - a ^ 2)
    rw [Nat.succ_eq_add_one, ← sq] at h
    dsimp only [f]
    omega
  have hf_le : ∀ a : ℕ, a ^ 2 ≤ M → a ^ 2 + (f a) ^ 2 ≤ M := fun a ha =>
    (hf_iff a (f a) ha).mp le_rfl
  have hf_sym : ∀ a b : ℕ, a ≤ m → b ≤ m → (b ≤ f a ↔ a ≤ f b) := by
    intro a b ha hb
    have ha2 : a ^ 2 ≤ M := (Nat.pow_le_pow_left ha 2).trans hm_le
    have hb2 : b ^ 2 ≤ M := (Nat.pow_le_pow_left hb 2).trans hm_le
    rw [hf_iff a b ha2, hf_iff b a hb2, add_comm]
  -- Every `i > s` (up to `m`) satisfies `f i ≤ s` and `f (f i) = i`.
  have hf_gt_s_le : ∀ i : ℕ, s < i → i ≤ m → f i ≤ s := by
    intro i hsi him
    by_contra hgt
    push Not at hgt
    have hi2 : i ^ 2 ≤ M := (Nat.pow_le_pow_left him 2).trans hm_le
    have h1 := hf_le i hi2
    have : (s + 1) ^ 2 ≤ i ^ 2 := Nat.pow_le_pow_left hsi 2
    have : (s + 1) ^ 2 ≤ (f i) ^ 2 := Nat.pow_le_pow_left hgt 2
    nlinarith
  have hf_inv_gt_s : ∀ i : ℕ, s < i → i ≤ m → f (f i) = i := by
    intro i hsi him
    have hi2 : i ^ 2 ≤ M := (Nat.pow_le_pow_left him 2).trans hm_le
    have hfi_le : f i ≤ s := hf_gt_s_le i hsi him
    have hfi2 : (f i) ^ 2 ≤ M := (Nat.pow_le_pow_left (hfi_le.trans hsm) 2).trans hm_le
    have hge : i ≤ f (f i) := (hf_sym (f i) i (hfi_le.trans hsm) him).mpr le_rfl
    have hlt_succ : M < (f i) ^ 2 + (i + 1) ^ 2 := by
      have h1 := hf_lt i hi2
      nlinarith
    have hle : f (f i) ≤ i := by
      by_contra hgt
      push Not at hgt
      have h1 := hf_le (f i) hfi2
      have : (i + 1) ^ 2 ≤ (f (f i)) ^ 2 := Nat.pow_le_pow_left hgt 2
      omega
    omega
  -- `f` is injective on `Ioc s m`.
  have hf_inj : Set.InjOn f (Set.Ioc s m) := by
    intro a ha b hb hab
    have h1 := hf_inv_gt_s a ha.1 ha.2
    have h2 := hf_inv_gt_s b hb.1 hb.2
    rw [← h1, hab, h2]
  set Im : Finset ℕ := (univ : Finset (Fin (m + 1))).image (fun i => f i.val)
  have hIm_eq : Im = (Finset.range (m + 1)).image f := by
    ext y; simp only [Im, mem_image, mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨a, ha, hay⟩ => ⟨⟨a, ha⟩, hay⟩⟩
  -- Split `Im` into `Im_hi := Im.filter (s < ·)` and `Im_lo := Im.filter (· ≤ s)`.
  have hIm_hi : Im.filter (fun y => s < y) = Finset.Ioc s m := by
    ext y
    simp only [hIm_eq, mem_filter, mem_image, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hy⟩
      refine ⟨hy, ?_⟩
      have ha2 : a ^ 2 ≤ M := (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp ha) 2).trans hm_le
      have h1 := hf_le a ha2
      rw [Nat.le_sqrt]; nlinarith
    · rintro ⟨hsy, hym⟩
      have hfy_le : f y ≤ m := (hf_gt_s_le y hsy hym).trans hsm
      exact ⟨⟨f y, by omega, hf_inv_gt_s y hsy hym⟩, hsy⟩
  have hIm_lo_sub : (Finset.Ioc s m).image f ⊆ Im.filter (fun y => y ≤ s) := by
    intro y hy
    rcases mem_image.mp hy with ⟨a, ha, rfl⟩
    have ha' := Finset.mem_Ioc.mp ha
    simp only [hIm_eq, mem_filter, mem_image, Finset.mem_range]
    exact ⟨⟨a, by omega, rfl⟩, hf_gt_s_le a ha'.1 ha'.2⟩
  have hIm_lo_cases : ∀ y ∈ Im.filter (fun y => y ≤ s), y ∈ (Finset.Ioc s m).image f ∨ y = s := by
    intro y hy
    simp only [hIm_eq, mem_filter, mem_image, Finset.mem_range] at hy
    rcases hy with ⟨⟨a, ha, rfl⟩, hle⟩
    by_cases hsa : s < a
    · exact Or.inl (mem_image.mpr ⟨a, Finset.mem_Ioc.mpr ⟨hsa, by omega⟩, rfl⟩)
    · right
      have ha_le : a ≤ s := by omega
      have ha2 : a ^ 2 ≤ M := (Nat.pow_le_pow_left (ha_le.trans hsm) 2).trans hm_le
      have hge : s ≤ f a := by
        rw [hf_iff a s ha2]
        have : a ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left ha_le 2
        omega
      omega
  have hcard_split : Im.card = (Im.filter (fun y => s < y)).card + (Im.filter (fun y => y ≤ s)).card := by
    have hpart := Finset.sum_filter_add_sum_filter_not Im (fun y => s < y) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, not_lt] at hpart
    exact hpart.symm
  have hcard_hi : (Im.filter (fun y => s < y)).card = m - s := by
    rw [hIm_hi, Nat.card_Ioc]
  have hcard_img : ((Finset.Ioc s m).image f).card = m - s := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hf_inj (Finset.mem_Ioc.mp ha) (Finset.mem_Ioc.mp hb) h),
      Nat.card_Ioc]
  -- Case split on whether `s^2 + (s + 1)^2 ≤ M` (equivalently `Nat.sqrt (2 * M) = 2 * s + 1` vs `2 * s`).
  by_cases hdiag : s ^ 2 + (s + 1) ^ 2 ≤ M
  · have hsqrt2M : Nat.sqrt (2 * M) = 2 * s + 1 := by
      symm; rw [Nat.eq_sqrt]; constructor <;> nlinarith
    have hs_in_img : s ∈ (Finset.Ioc s m).image f := by
      have hs1_le : s + 1 ≤ m := by rw [Nat.le_sqrt]; nlinarith
      refine mem_image.mpr ⟨s + 1, Finset.mem_Ioc.mpr ⟨by omega, hs1_le⟩, ?_⟩
      have h1 : s ≤ f (s + 1) := by
        rw [hf_iff (s + 1) s ((Nat.pow_le_pow_left hs1_le 2).trans hm_le)]; linarith
      have h2 : f (s + 1) ≤ s := hf_gt_s_le (s + 1) (by omega) hs1_le
      omega
    have hIm_lo : Im.filter (fun y => y ≤ s) = (Finset.Ioc s m).image f := by
      refine Finset.Subset.antisymm (fun y hy => ?_) hIm_lo_sub
      rcases hIm_lo_cases y hy with h | rfl
      · exact h
      · exact hs_in_img
    change Im.card = 2 * m + 1 - Nat.sqrt (2 * M)
    rw [hcard_split, hcard_hi, hIm_lo, hcard_img, hsqrt2M]
    omega
  · have hsqrt2M : Nat.sqrt (2 * M) = 2 * s := by
      symm; rw [Nat.eq_sqrt]; constructor <;> nlinarith
    have hs_not_img : s ∉ (Finset.Ioc s m).image f := by
      intro hs_mem
      rcases mem_image.mp hs_mem with ⟨a, ha, hfa⟩
      have ha' := Finset.mem_Ioc.mp ha
      have ha2 : a ^ 2 ≤ M := (Nat.pow_le_pow_left ha'.2 2).trans hm_le
      have h1 := hf_le a ha2
      rw [hfa] at h1
      have : (s + 1) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left ha'.1 2
      omega
    have hs_in_lo : s ∈ Im.filter (fun y => y ≤ s) := by
      simp only [hIm_eq, mem_filter, mem_image, Finset.mem_range]
      refine ⟨⟨s, by omega, ?_⟩, le_rfl⟩
      have hs2 : s ^ 2 ≤ M := (Nat.pow_le_pow_left hsm 2).trans hm_le
      have h1 : s ≤ f s := (hf_iff s s hs2).mpr (by omega)
      have h2 : f s ≤ s := by
        by_contra hgt; push Not at hgt
        have hle := hf_le s hs2
        have : (s + 1) ^ 2 ≤ (f s) ^ 2 := Nat.pow_le_pow_left hgt 2
        omega
      omega
    have hIm_lo : Im.filter (fun y => y ≤ s) = insert s ((Finset.Ioc s m).image f) := by
      ext y; simp only [mem_insert]
      constructor
      · intro hy; rcases hIm_lo_cases y hy with h | rfl; exact Or.inr h; exact Or.inl rfl
      · rintro (rfl | hy); exact hs_in_lo; exact hIm_lo_sub hy
    change Im.card = 2 * m + 1 - Nat.sqrt (2 * M)
    rw [hcard_split, hcard_hi, hIm_lo, Finset.card_insert_of_notMem hs_not_img, hcard_img, hsqrt2M]
    omega

/-- The rank of the centred 2D lattice disk indicator matrix `D_{√M}(0, 0)` on `Box R × Box R`
(for `M ≤ R^2`) equals `diskRankOrigin (√M) = 2 ⌊√M⌋ + 1 - ⌊√(2M)⌋`. -/
theorem diskMatrix_rank_eq (R M : ℕ) (hM : M ≤ R ^ 2) :
    (diskMatrix R M).rank = diskRankOrigin (Real.sqrt (M : ℝ)) := by
  have hm_le : Nat.sqrt M ≤ R := by
    have h := Nat.sqrt_le M
    nlinarith
  -- Step 1: `rank(diskMatrix R M) = rank(redDiskMatrix R M)` via folding `Box R → Fin (R + 1)`.
  have hfold : (diskMatrix R M).rank = (redDiskMatrix R M).rank := by
    let p : Box R → Fin (R + 1) := fun a => ⟨a.val.natAbs, by
      have h1 := a.2.1; have h2 := a.2.2; omega⟩
    let q : Fin (R + 1) → Box R := fun i => ⟨(i.val : ℤ), by omega⟩
    have hpq : ∀ i : Fin (R + 1), p (q i) = i := fun i => by ext; simp [p, q]
    have hdisk : diskMatrix R M =
        (Matrix.of fun a i => if p a = i then (1 : ℝ) else 0) * redDiskMatrix R M *
        (Matrix.of fun j b => if j = p b then (1 : ℝ) else 0) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (p b)]
      · rw [if_pos rfl, mul_one, Finset.sum_eq_single (p a)]
        · simp [diskMatrix, redDiskMatrix, p]
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact (h (mem_univ _)).elim
      · intro j _ hj; simp [hj]
      · intro h; exact (h (mem_univ _)).elim
    have hred : redDiskMatrix R M =
        (Matrix.of fun i a => if q i = a then (1 : ℝ) else 0) * diskMatrix R M *
        (Matrix.of fun b j => if b = q j then (1 : ℝ) else 0) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (q j)]
      · rw [if_pos rfl, mul_one, Finset.sum_eq_single (q i)]
        · simp [diskMatrix, redDiskMatrix, q]
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact (h (mem_univ _)).elim
      · intro b _ hb; simp [hb]
      · intro h; exact (h (mem_univ _)).elim
    apply le_antisymm
    · rw [hdisk]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · rw [hred]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [hfold, diskRankOrigin_sqrt, ← diskThreshold_image_card M]
  set S : Finset ℕ := (univ : Finset (Fin (Nat.sqrt M + 1))).image (fun i => Nat.sqrt (M - i.val ^ 2))
  set r : ℕ := S.card
  let e : Fin r ↪o ℕ := S.orderEmbOfFin rfl
  apply le_antisymm
  · -- Upper bound: `redDiskMatrix R M = A * B` through `Fin r`.
    let A : Matrix (Fin (R + 1)) (Fin r) ℝ := fun i s =>
      if i.val ^ 2 ≤ M ∧ Nat.sqrt (M - i.val ^ 2) = e s then 1 else 0
    let B : Matrix (Fin r) (Fin (R + 1)) ℝ := fun s j =>
      if j.val ≤ e s then 1 else 0
    have hfac : redDiskMatrix R M = A * B := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [redDiskMatrix, A, B]
      by_cases hi : i.val ^ 2 ≤ M
      · have hmem : Nat.sqrt (M - i.val ^ 2) ∈ S :=
          mem_image.mpr ⟨⟨i.val, by have := Nat.le_sqrt.mpr (by simpa [sq] using hi); omega⟩, mem_univ _, rfl⟩
        obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin r, e s₀ = Nat.sqrt (M - i.val ^ 2) := by
          have : Nat.sqrt (M - i.val ^ 2) ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]; exact hmem
          exact this
        symm
        rw [Finset.sum_eq_single s₀]
        · rw [if_pos ⟨hi, hs₀.symm⟩, one_mul, hs₀]
          congr 1; apply propext
          rw [Nat.le_sqrt, ← sq]; omega
        · intro s _ hs
          rw [if_neg (fun h => hs (e.injective (h.2.symm.trans hs₀.symm))), zero_mul]
        · intro h; exact (h (mem_univ _)).elim
      · rw [if_neg (by omega)]
        symm; refine Finset.sum_eq_zero fun s _ => ?_
        rw [if_neg (fun h => hi h.1), zero_mul]
    rw [hfac]
    exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  · -- Lower bound: lower-triangular `r × r` submatrix with 1s on the diagonal.
    have hex : ∀ a : Fin r, ∃ i : Fin (R + 1), i.val ^ 2 ≤ M ∧ Nat.sqrt (M - i.val ^ 2) = e a := by
      intro a
      have hmem : e a ∈ S := S.orderEmbOfFin_mem rfl a
      rcases mem_image.mp hmem with ⟨i, _, hi⟩
      refine ⟨⟨i.val, by omega⟩, ?_, hi⟩
      have : i.val ≤ Nat.sqrt M := by omega
      exact (Nat.pow_le_pow_left this 2).trans (by simpa [sq] using Nat.sqrt_le M)
    let row : Fin r → Fin (R + 1) := fun a => Classical.choose (hex a)
    have hrow : ∀ a : Fin r, (row a).val ^ 2 ≤ M ∧ Nat.sqrt (M - (row a).val ^ 2) = e a :=
      fun a => Classical.choose_spec (hex a)
    have he_le : ∀ b : Fin r, e b ≤ R := by
      intro b
      have hmem : e b ∈ S := S.orderEmbOfFin_mem rfl b
      rcases mem_image.mp hmem with ⟨i, _, hi⟩
      rw [← hi]
      exact (Nat.sqrt_le_sqrt (Nat.sub_le _ _)).trans hm_le
    let col : Fin r → Fin (R + 1) := fun b => ⟨e b, by have := he_le b; omega⟩
    let sub : Matrix (Fin r) (Fin r) ℝ := (redDiskMatrix R M).submatrix row col
    have hsub_entry : ∀ a b : Fin r, sub a b = if b ≤ a then 1 else 0 := by
      intro a b
      simp only [sub, Matrix.submatrix_apply, redDiskMatrix, col]
      congr 1; apply propext
      have h1 := (hrow a).1
      have h2 := (hrow a).2
      have hiff : (row a).val ^ 2 + (e b) ^ 2 ≤ M ↔ e b ≤ e a := by
        rw [← h2, Nat.le_sqrt, ← sq]; omega
      rw [hiff, e.le_iff_le]
    have hltri : sub.BlockTriangular OrderDual.toDual := by
      intro a b hab
      have hlt : a < b := hab
      rw [hsub_entry, if_neg (not_le.mpr hlt)]
    have hdet : sub.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular sub hltri]
      have hprod : (∏ a : Fin r, sub a a) = 1 :=
        Finset.prod_eq_one fun a _ => by rw [hsub_entry, if_pos le_rfl]
      rw [hprod]; exact one_ne_zero
    by_contra hlt
    push Not at hlt
    have hr_pos : 0 < r := by omega
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    have hdet' : ((redDiskMatrix R M).submatrix (row ∘ Fin.cast hr'.symm) (col ∘ Fin.cast hr'.symm)).det ≠ 0 := by
      have hcast : (redDiskMatrix R M).submatrix (row ∘ Fin.cast hr'.symm) (col ∘ Fin.cast hr'.symm) =
          Matrix.reindex (finCongr hr') (finCongr hr') sub := rfl
      rw [hcast, Matrix.det_reindex_self]
      exact hdet
    exact hdet' ((matrix_rank_le_iff_submatrix_det_eq_zero _ r').mp (by omega) _ _)

/-- Theorem `thm:d345-ub`(c)(iii) (finite-`R` inequality): for every `R : ℕ`,
`bR_ℝ(T_{3,R}) ≤ rank_{CP,ℝ}(T_{3,R}) ≤ ∑_{k=0}^R rank(D_{√(R^2 - k^2)}(0, 0))`. -/
theorem d3_slice_cpRank_ub (R : ℕ) :
    borderRank ℝ (ballTensor ℝ 3 R) ≤ cpRank ℝ (ballTensor ℝ 3 R) ∧
    cpRank ℝ (ballTensor ℝ 3 R) ≤
      ((∑ k : Fin (R + 1), diskRankOrigin (Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2)) : ℕ) : ℕ∞) := by
  refine ⟨borderRank_le_cpRank ℝ _, ?_⟩
  rw [cpRank_ballTensor_eq_redBallTensor]
  -- Decompose `redBallTensor ℝ 3 R` as the sum of slices `k : Fin (R + 1)`.
  let slice : Fin (R + 1) → (Fin 3 → Fin (R + 1)) → ℝ := fun k x =>
    if x 0 = k ∧ (x 1).val ^ 2 + (x 2).val ^ 2 ≤ R ^ 2 - k.val ^ 2 then 1 else 0
  have hsum_slice : redBallTensor ℝ 3 R = ∑ k : Fin (R + 1), slice k := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (x 0)]
    · simp only [redBallTensor, slice, Fin.sum_univ_three, true_and]
      have hx0 : (x 0).val ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (x 0).isLt) 2
      congr 1; apply propext; omega
    · intro k _ hk; simp [slice, Ne.symm hk]
    · intro h; exact (h (mem_univ _)).elim
  have hslice_cp : ∀ k : Fin (R + 1),
      cpRank ℝ (slice k) ≤ ((diskRankOrigin (Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2)) : ℕ) : ℕ∞) := by
    intro k
    have hk2 : k.val ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (Nat.lt_succ_iff.mp k.isLt) 2
    have hcast : ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2) = ((R ^ 2 - k.val ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk2, Nat.cast_pow, Nat.cast_pow]
    rw [hcast, diskRankOrigin_sqrt, ← diskThreshold_image_card (R ^ 2 - k.val ^ 2)]
    set M := R ^ 2 - k.val ^ 2
    set S : Finset ℕ := (univ : Finset (Fin (Nat.sqrt M + 1))).image (fun i => Nat.sqrt (M - i.val ^ 2))
    let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
    refine HasCPRankLe.cpRank_le ⟨fun _ => 1, fun s i a =>
      match i with
      | ⟨0, _⟩ => if a = k then 1 else 0
      | ⟨1, _⟩ => if a.val ^ 2 ≤ M ∧ Nat.sqrt (M - a.val ^ 2) = e s then 1 else 0
      | ⟨2, _⟩ => if a.val ≤ e s then 1 else 0, fun x => ?_⟩
    simp only [one_mul, Fin.prod_univ_three, slice]
    by_cases h0 : x 0 = k
    · simp_rw [if_pos h0, one_mul]
      by_cases h1 : (x 1).val ^ 2 ≤ M
      · have hmem : Nat.sqrt (M - (x 1).val ^ 2) ∈ S :=
          mem_image.mpr ⟨⟨(x 1).val, by have := Nat.le_sqrt.mpr (by simpa [sq] using h1); omega⟩, mem_univ _, rfl⟩
        obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin S.card, e s₀ = Nat.sqrt (M - (x 1).val ^ 2) := by
          have : Nat.sqrt (M - (x 1).val ^ 2) ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]; exact hmem
          exact this
        symm
        rw [Finset.sum_eq_single s₀]
        · rw [if_pos ⟨h1, hs₀.symm⟩, one_mul, hs₀]
          congr 1; apply propext
          simp only [h0, true_and]
          rw [Nat.le_sqrt, ← sq]; omega
        · intro s _ hs
          rw [if_neg (fun h => hs (e.injective (h.2.symm.trans hs₀.symm))), zero_mul]
        · intro h; exact (h (mem_univ _)).elim
      · rw [if_neg (by omega)]
        symm; refine Finset.sum_eq_zero fun s _ => ?_
        rw [if_neg (fun h => h1 h.1), zero_mul]
    · rw [if_neg (fun h => h0 h.1)]
      symm; refine Finset.sum_eq_zero fun s _ => ?_
      rw [if_neg h0, zero_mul, zero_mul]
  -- Sum CP ranks over `Fin (R + 1)`.
  have hsum_cp : ∀ s : Finset (Fin (R + 1)),
      cpRank ℝ (∑ k ∈ s, slice k) ≤ ∑ k ∈ s, cpRank ℝ (slice k) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (cpRank_add_le ℝ (slice a) (∑ k ∈ s, slice k)).trans (add_le_add le_rfl ih)
  rw [hsum_slice]
  refine (hsum_cp univ).trans ((Finset.sum_le_sum fun k _ => hslice_cp k).trans ?_)
  rw [Nat.cast_sum]

private lemma integral_sqrt_one_sub_sq :
    ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) = Real.pi / 4 := by
  let F : ℝ → ℝ := fun t => (t * Real.sqrt (1 - t ^ 2) + Real.arcsin t) / 2
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).add
      Real.continuous_arcsin).div_const 2
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (Real.sqrt (1 - t ^ 2)) t := by
    intro t ht
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
        have hp := hasDerivAt_pow 2 t
        have hc := hasDerivAt_const t (1 : ℝ)
        have hsub : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - (2 : ℕ) * t ^ (2 - 1)) t := hc.sub hp
        convert hsub using 1; ring
      simpa using h1.sqrt hpos.ne'
    have hprod := (hasDerivAt_id t).mul hsqrt
    have harcsin := Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
    have hsum := (hprod.add harcsin).div_const 2
    have hval : (1 * Real.sqrt (1 - t ^ 2) + t * (-2 * t / (2 * Real.sqrt (1 - t ^ 2))) +
        1 / Real.sqrt (1 - t ^ 2)) / 2 = Real.sqrt (1 - t ^ 2) := by
      have hs0 : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsq : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
        Real.mul_self_sqrt hpos.le
      field_simp [hs0]
      nlinarith
    have hsum' : HasDerivAt F
        ((1 * Real.sqrt (1 - t ^ 2) + t * (-2 * t / (2 * Real.sqrt (1 - t ^ 2))) +
          1 / Real.sqrt (1 - t ^ 2)) / 2) t := hsum
    rwa [hval] at hsum'
  have hint : IntervalIntegrable (fun t : ℝ => Real.sqrt (1 - t ^ 2)) MeasureTheory.volume 0 1 :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1) hcont hderiv hint]
  simp [F, Real.arcsin_one, Real.arcsin_zero]
  ring

/-- Theorem `thm:d345-ub`(c)(iii) (asymptotic): the normalised sum of centred 2D disk ranks
`(∑_{k=0}^R rank(D_{√(R^2 - k^2)}(0, 0))) / R^2` converges to `(π / 4) * (2 - √2)`. -/
theorem d3_slice_asymptotic :
    Tendsto
      (fun R : ℕ =>
        (∑ k : Fin (R + 1), (diskRankOrigin (Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2)) : ℝ)) /
          (R : ℝ) ^ 2)
      atTop (nhds ((Real.pi / 4) * (2 - Real.sqrt 2))) := by
  let f : ℝ → ℝ := fun t => Real.sqrt (1 - t ^ 2)
  have hf_cont : Continuous f :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hf_anti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → f b ≤ f a := by
    intro a b ha hab hb
    exact Real.sqrt_le_sqrt (by nlinarith)
  -- Step 1: Pointwise bound `|(diskRankOrigin ρ : ℝ) - (2 - √2) ρ| ≤ 2` for `ρ ≥ 0`.
  have hdisk_bounds : ∀ ρ : ℝ, 0 ≤ ρ →
      (2 - Real.sqrt 2) * ρ - 2 ≤ (diskRankOrigin ρ : ℝ) ∧
      (diskRankOrigin ρ : ℝ) ≤ (2 - Real.sqrt 2) * ρ + 2 := by
    intro ρ hρ
    have hfl1 : (Nat.floor ρ : ℝ) ≤ ρ := Nat.floor_le hρ
    have hfl2 : ρ < (Nat.floor ρ : ℝ) + 1 := Nat.lt_floor_add_one ρ
    have hfl3 : (Nat.floor (Real.sqrt 2 * ρ) : ℝ) ≤ Real.sqrt 2 * ρ := Nat.floor_le (by positivity)
    have hfl4 : Real.sqrt 2 * ρ < (Nat.floor (Real.sqrt 2 * ρ) : ℝ) + 1 :=
      Nat.lt_floor_add_one (Real.sqrt 2 * ρ)
    have hno_trunc : Nat.floor (Real.sqrt 2 * ρ) ≤ 2 * Nat.floor ρ + 1 := by
      have hlt : Real.sqrt 2 * ρ < ((2 * Nat.floor ρ + 2 : ℕ) : ℝ) := by
        have hsq2 : Real.sqrt 2 < 2 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        push_cast
        nlinarith
      exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr hlt)
    have hcast : (diskRankOrigin ρ : ℝ) =
        2 * (Nat.floor ρ : ℝ) + 1 - (Nat.floor (Real.sqrt 2 * ρ) : ℝ) := by
      unfold diskRankOrigin
      rw [Nat.cast_sub hno_trunc]
      push_cast; ring
    rw [hcast]
    constructor <;> linarith
  -- Step 2: Riemann-sum sandwich for `(1 / R) * ∑_{k=0}^R f(k / R)`.
  have hriemann : ∀ R : ℕ, 1 ≤ R →
      Real.pi / 4 ≤ (∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) / (R : ℝ) ∧
      (∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) / (R : ℝ) ≤ Real.pi / 4 + 1 / (R : ℝ) := by
    intro R hR
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsplit : ∫ t in (0 : ℝ)..1, f t =
        ∑ k ∈ Finset.range R, ∫ t in ((k : ℝ) / (R : ℝ))..(((k + 1 : ℕ) : ℝ) / (R : ℝ)), f t := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ) / (R : ℝ))
        (n := R) (f := f) (fun k _ => hf_cont.intervalIntegrable _ _)
      have h0 : ((0 : ℕ) : ℝ) / (R : ℝ) = 0 := by simp
      have h1 : (R : ℝ) / (R : ℝ) = 1 := div_self hRpos.ne'
      rw [h0, h1] at h
      exact h.symm
    have hpiece : ∀ k ∈ Finset.range R,
        f (((k + 1 : ℕ) : ℝ) / (R : ℝ)) / (R : ℝ) ≤
          (∫ t in ((k : ℝ) / (R : ℝ))..(((k + 1 : ℕ) : ℝ) / (R : ℝ)), f t) ∧
        (∫ t in ((k : ℝ) / (R : ℝ))..(((k + 1 : ℕ) : ℝ) / (R : ℝ)), f t) ≤
          f ((k : ℝ) / (R : ℝ)) / (R : ℝ) := by
      intro k hk
      have hkR : k < R := Finset.mem_range.mp hk
      have hab : (k : ℝ) / (R : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (R : ℝ) := by
        apply div_le_div_of_nonneg_right _ hRpos.le
        exact_mod_cast Nat.le_succ k
      have hlen : ((k + 1 : ℕ) : ℝ) / (R : ℝ) - (k : ℝ) / (R : ℝ) = 1 / (R : ℝ) := by
        push_cast; field_simp [hRpos.ne']; ring
      have hle1 : ((k + 1 : ℕ) : ℝ) / (R : ℝ) ≤ 1 := by
        rw [div_le_one hRpos]; exact_mod_cast hkR
      constructor
      · have hconst := intervalIntegral.integral_mono_on hab
          (intervalIntegrable_const (μ := MeasureTheory.volume)) (hf_cont.intervalIntegrable _ _)
          (fun t ht => hf_anti (le_trans (by positivity) ht.1) ht.2 hle1)
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hconst
        simpa [div_eq_mul_inv, mul_comm] using hconst
      · have hconst := intervalIntegral.integral_mono_on hab
          (hf_cont.intervalIntegrable _ _) (intervalIntegrable_const (μ := MeasureTheory.volume))
          (fun t ht => hf_anti (by positivity) ht.1 (ht.2.trans hle1))
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hconst
        simpa [div_eq_mul_inv, mul_comm] using hconst
    have hsum_fin : (∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) =
        ∑ k ∈ Finset.range (R + 1), f ((k : ℝ) / (R : ℝ)) :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ => f ((k : ℝ) / (R : ℝ))) (R + 1)
    have hsum_lo : (∑ k ∈ Finset.range R, f ((k : ℝ) / (R : ℝ))) =
        ∑ k ∈ Finset.range (R + 1), f ((k : ℝ) / (R : ℝ)) := by
      rw [Finset.sum_range_succ]
      have hf1 : f ((R : ℝ) / (R : ℝ)) = 0 := by rw [div_self hRpos.ne']; simp [f]
      rw [hf1, add_zero]
    have hsum_hi : (∑ k ∈ Finset.range R, f (((k + 1 : ℕ) : ℝ) / (R : ℝ))) + 1 =
        ∑ k ∈ Finset.range (R + 1), f ((k : ℝ) / (R : ℝ)) := by
      rw [Finset.sum_range_succ']
      have hf0 : f ((0 : ℝ) / (R : ℝ)) = 1 := by simp [f]
      rw [Nat.cast_zero, hf0]
    rw [hsum_fin, ← integral_sqrt_one_sub_sq, hsplit]
    constructor
    · rw [← hsum_lo, Finset.sum_div]
      exact Finset.sum_le_sum fun k hk => (hpiece k hk).2
    · rw [← hsum_hi, add_div, Finset.sum_div]
      exact add_le_add (Finset.sum_le_sum fun k hk => (hpiece k hk).1) le_rfl
  -- Step 3: Combine and apply squeeze theorem.
  have h2s2_pos : 0 < 2 - Real.sqrt 2 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hlower_ev : ∀ᶠ R : ℕ in atTop,
      (Real.pi / 4) * (2 - Real.sqrt 2) - 2 * ((R : ℝ) + 1) / (R : ℝ) ^ 2 ≤
        (∑ k : Fin (R + 1), (diskRankOrigin (Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2)) : ℝ)) /
          (R : ℝ) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_ge :
        (2 - Real.sqrt 2) * (R : ℝ) * (∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) - 2 * ((R : ℝ) + 1) ≤
          ∑ k : Fin (R + 1), (diskRankOrigin (Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2)) : ℝ) := by
      calc (2 - Real.sqrt 2) * (R : ℝ) * (∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) - 2 * ((R : ℝ) + 1)
          = ∑ k : Fin (R + 1), ((2 - Real.sqrt 2) * Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2) - 2) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun k _ => ?_
              have hscale : (R : ℝ) * f ((k.val : ℝ) / (R : ℝ)) = Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2) := by
                dsimp only [f]
                calc (R : ℝ) * Real.sqrt (1 - ((k.val : ℝ) / (R : ℝ)) ^ 2)
                    = Real.sqrt ((R : ℝ) ^ 2) * Real.sqrt (1 - ((k.val : ℝ) / (R : ℝ)) ^ 2) := by
                      rw [Real.sqrt_sq hRpos.le]
                  _ = Real.sqrt ((R : ℝ) ^ 2 * (1 - ((k.val : ℝ) / (R : ℝ)) ^ 2)) :=
                      (Real.sqrt_mul (sq_nonneg _) _).symm
                  _ = Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2) := by
                      congr 1; field_simp [hRpos.ne']
              rw [mul_assoc, hscale]
            · push_cast; ring
        _ ≤ ∑ k : Fin (R + 1), (diskRankOrigin (Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2)) : ℝ) :=
            Finset.sum_le_sum fun k _ => (hdisk_bounds _ (Real.sqrt_nonneg _)).1
    have hdiv := div_le_div_of_nonneg_right hsum_ge (sq_nonneg (R : ℝ))
    have hriem := (hriemann R hR).1
    have hrew : ((2 - Real.sqrt 2) * (R : ℝ) * ∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) / (R : ℝ) ^ 2 =
        ((∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) / (R : ℝ)) * (2 - Real.sqrt 2) := by
      field_simp [hRpos.ne']
    rw [sub_div, hrew] at hdiv
    have hmul : (Real.pi / 4) * (2 - Real.sqrt 2) ≤
        ((∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) / (R : ℝ)) * (2 - Real.sqrt 2) :=
      mul_le_mul_of_nonneg_right hriem h2s2_pos.le
    linarith
  have hupper_ev : ∀ᶠ R : ℕ in atTop,
      (∑ k : Fin (R + 1), (diskRankOrigin (Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2)) : ℝ)) /
          (R : ℝ) ^ 2 ≤
        (Real.pi / 4 + 1 / (R : ℝ)) * (2 - Real.sqrt 2) + 2 * ((R : ℝ) + 1) / (R : ℝ) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_le :
        ∑ k : Fin (R + 1), (diskRankOrigin (Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2)) : ℝ) ≤
          (2 - Real.sqrt 2) * (R : ℝ) * (∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) + 2 * ((R : ℝ) + 1) := by
      calc ∑ k : Fin (R + 1), (diskRankOrigin (Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2)) : ℝ)
          ≤ ∑ k : Fin (R + 1), ((2 - Real.sqrt 2) * Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2) + 2) :=
            Finset.sum_le_sum fun k _ => (hdisk_bounds _ (Real.sqrt_nonneg _)).2
        _ = (2 - Real.sqrt 2) * (R : ℝ) * (∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) + 2 * ((R : ℝ) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun k _ => ?_
              have hscale : (R : ℝ) * f ((k.val : ℝ) / (R : ℝ)) = Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2) := by
                dsimp only [f]
                calc (R : ℝ) * Real.sqrt (1 - ((k.val : ℝ) / (R : ℝ)) ^ 2)
                    = Real.sqrt ((R : ℝ) ^ 2) * Real.sqrt (1 - ((k.val : ℝ) / (R : ℝ)) ^ 2) := by
                      rw [Real.sqrt_sq hRpos.le]
                  _ = Real.sqrt ((R : ℝ) ^ 2 * (1 - ((k.val : ℝ) / (R : ℝ)) ^ 2)) :=
                      (Real.sqrt_mul (sq_nonneg _) _).symm
                  _ = Real.sqrt ((R : ℝ) ^ 2 - (k.val : ℝ) ^ 2) := by
                      congr 1; field_simp [hRpos.ne']
              rw [mul_assoc, hscale]
            · push_cast; ring
    have hdiv := div_le_div_of_nonneg_right hsum_le (sq_nonneg (R : ℝ))
    have hriem := (hriemann R hR).2
    have hrew : ((2 - Real.sqrt 2) * (R : ℝ) * ∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) / (R : ℝ) ^ 2 =
        ((∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) / (R : ℝ)) * (2 - Real.sqrt 2) := by
      field_simp [hRpos.ne']
    rw [add_div, hrew] at hdiv
    have hmul : ((∑ k : Fin (R + 1), f ((k.val : ℝ) / (R : ℝ))) / (R : ℝ)) * (2 - Real.sqrt 2) ≤
        (Real.pi / 4 + 1 / (R : ℝ)) * (2 - Real.sqrt 2) :=
      mul_le_mul_of_nonneg_right hriem h2s2_pos.le
    linarith
  have hinv : Tendsto (fun R : ℕ => 1 / (R : ℝ)) atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun R : ℕ => 2 * ((R : ℝ) + 1) / (R : ℝ) ^ 2) atTop (nhds 0) := by
    have h1 : Tendsto (fun R : ℕ => 2 * (1 / (R : ℝ)) + 2 * ((1 / (R : ℝ)) * (1 / (R : ℝ)))) atTop (nhds 0) := by
      simpa using (hinv.const_mul 2).add ((hinv.mul hinv).const_mul 2)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hR0]
  have htend_lo : Tendsto (fun R : ℕ => (Real.pi / 4) * (2 - Real.sqrt 2) - 2 * ((R : ℝ) + 1) / (R : ℝ) ^ 2)
      atTop (nhds ((Real.pi / 4) * (2 - Real.sqrt 2))) := by
    simpa using tendsto_const_nhds.sub herr
  have htend_hi : Tendsto (fun R : ℕ => (Real.pi / 4 + 1 / (R : ℝ)) * (2 - Real.sqrt 2) + 2 * ((R : ℝ) + 1) / (R : ℝ) ^ 2)
      atTop (nhds ((Real.pi / 4) * (2 - Real.sqrt 2))) := by
    simpa using ((tendsto_const_nhds.add hinv).mul_const (2 - Real.sqrt 2)).add herr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi hlower_ev hupper_ev

/-! ### Theorem `thm:d345-ub`(c)(iv): Alexander–Hirschowitz algebraic pieces -/

/-- At `R = 5`, slices `x_1` and `x_2` coincide in `redBallTensor ℝ 3 5` (since
`{21, 22, 23, 24} ∩ A_2 = ∅`), reducing the concise dimension of `T_{3, 5}` from `6` to `5`. -/
theorem d3_r5_slice_coincidence :
    (∀ y z : Fin 6, redBallTensor ℝ 3 5 ![⟨1, by decide⟩, y, z] =
      redBallTensor ℝ 3 5 ![⟨2, by decide⟩, y, z]) ∧
    ∃ (S : (Fin 3 → Fin 5) → ℝ) (f : Fin 6 → Fin 5),
      (∀ σ : Equiv.Perm (Fin 3), S ∘ (fun x i => x (σ i)) = S) ∧
      redBallTensor ℝ 3 5 = restrictSymAxes f S := by
  have h21_24 : ∀ a b : Fin 6, a.val ^ 2 + b.val ^ 2 ≤ 24 ↔ a.val ^ 2 + b.val ^ 2 ≤ 21 := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  constructor
  · intro y z
    simp only [redBallTensor, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1; apply propext
    have := h21_24 y z
    omega
  · let f : Fin 6 → Fin 5 := fun a =>
      if h : a.val ≤ 1 then ⟨a.val, by omega⟩ else ⟨a.val - 1, by have := a.isLt; omega⟩
    let val5 : Fin 5 → ℕ := ![0, 1, 3, 4, 5]
    let S : (Fin 3 → Fin 5) → ℝ := fun x =>
      if ∑ i : Fin 3, (val5 (x i)) ^ 2 ≤ 25 then 1 else 0
    refine ⟨S, f, ?_, ?_⟩
    · intro σ; funext x
      simp only [Function.comp_apply, S]
      congr 1; apply propext
      rw [Equiv.sum_comp σ (fun i => (val5 (x i)) ^ 2)]
    · funext x
      simp only [restrictSymAxes, redBallTensor, S]
      congr 1; apply propext
      have hsq : ∀ a : Fin 6, (a.val = 2 → val5 (f a) = 1) ∧ (a.val ≠ 2 → val5 (f a) = a.val) := by
        intro a; fin_cases a <;> simp [f, val5]
      -- Each coordinate `x i` with `(x i).val = 2` can be replaced by `1` without changing `≤ 25`!
      have hstep : ∀ a b c : Fin 6,
          a.val ^ 2 + b.val ^ 2 + c.val ^ 2 ≤ 25 ↔
          (val5 (f a)) ^ 2 + b.val ^ 2 + c.val ^ 2 ≤ 25 := by
        intro a b c
        by_cases ha : a.val = 2
        · rw [(hsq a).1 ha, ha]
          have := h21_24 b c
          omega
        · rw [(hsq a).2 ha]
      simp only [Fin.sum_univ_three, Function.comp_apply]
      have hv5 : ∀ a : Fin 6, val5 (f a) < 6 := fun a => by fin_cases a <;> decide
      have h1 := hstep (x 0) (x 1) (x 2)
      have h2 := hstep (x 1) (x 2) ⟨val5 (f (x 0)), hv5 (x 0)⟩
      have h3 := hstep (x 2) ⟨val5 (f (x 0)), hv5 (x 0)⟩ ⟨val5 (f (x 1)), hv5 (x 1)⟩
      dsimp only at h2 h3
      omega

/-- Alexander–Hirschowitz expected rank identity:
`⌈C(R + 3, 3) / (R + 1)⌉ = ⌈(R + 2)(R + 3) / 6⌉`. -/
theorem d3_ah_ceil_formula (R : ℕ) :
    Nat.ceil ((Nat.choose (R + 3) 3 : ℝ) / (R + 1 : ℝ)) =
      Nat.ceil ((((R + 2) * (R + 3) : ℕ) : ℝ) / 6) := by
  congr 1
  have hchoose : 6 * Nat.choose (R + 3) 3 = (R + 3) * (R + 2) * (R + 1) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ R + 3 by omega)
    have hfac : (R + 3).factorial = (R + 3) * (R + 2) * (R + 1) * R.factorial := by
      simp [Nat.factorial_succ]; ring
    rw [show R + 3 - 3 = R by omega, hfac, show Nat.factorial 3 = 6 by decide] at h
    have hpos : 0 < R.factorial := Nat.factorial_pos R
    nlinarith
  have hR1 : ((R : ℝ) + 1) ≠ 0 := by positivity
  have hcast : (6 : ℝ) * (Nat.choose (R + 3) 3 : ℝ) = ((R + 3 : ℕ) : ℝ) * ((R + 2 : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ) := by
    exact_mod_cast hchoose
  push_cast at hcast ⊢
  field_simp [hR1]
  linarith

/-- Alexander–Hirschowitz asymptotic: `⌈(R + 2)(R + 3) / 6⌉ / R^2 → 1 / 6`. -/
theorem d3_ah_limit :
    Tendsto (fun R : ℕ => (Nat.ceil ((((R + 2) * (R + 3) : ℕ) : ℝ) / 6) : ℝ) / (R : ℝ) ^ 2)
      atTop (nhds (1 / 6)) := by
  have hinv : Tendsto (fun R : ℕ => 1 / (R : ℝ)) atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlo_ev : ∀ᶠ R : ℕ in atTop,
      1 / 6 + 5 / 6 * (1 / (R : ℝ)) + (1 / (R : ℝ)) * (1 / (R : ℝ)) ≤
        (Nat.ceil ((((R + 2) * (R + 3) : ℕ) : ℝ) / 6) : ℝ) / (R : ℝ) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hceil : (((R + 2) * (R + 3) : ℕ) : ℝ) / 6 ≤
        (Nat.ceil ((((R + 2) * (R + 3) : ℕ) : ℝ) / 6) : ℝ) := Nat.le_ceil _
    have hdiv := div_le_div_of_nonneg_right hceil (sq_nonneg (R : ℝ))
    refine le_trans ?_ hdiv
    push_cast; field_simp [hRpos.ne']; linarith
  have hhi_ev : ∀ᶠ R : ℕ in atTop,
      (Nat.ceil ((((R + 2) * (R + 3) : ℕ) : ℝ) / 6) : ℝ) / (R : ℝ) ^ 2 ≤
        1 / 6 + 5 / 6 * (1 / (R : ℝ)) + 2 * ((1 / (R : ℝ)) * (1 / (R : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hceil : (Nat.ceil ((((R + 2) * (R + 3) : ℕ) : ℝ) / 6) : ℝ) ≤
        (((R + 2) * (R + 3) : ℕ) : ℝ) / 6 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv := div_le_div_of_nonneg_right hceil (sq_nonneg (R : ℝ))
    refine hdiv.trans ?_
    push_cast; field_simp [hRpos.ne']; linarith
  have htlo : Tendsto (fun R : ℕ => 1 / 6 + 5 / 6 * (1 / (R : ℝ)) + (1 / (R : ℝ)) * (1 / (R : ℝ)))
      atTop (nhds (1 / 6)) := by
    simpa using (tendsto_const_nhds.add (hinv.const_mul (5 / 6))).add (hinv.mul hinv)
  have hthi : Tendsto (fun R : ℕ => 1 / 6 + 5 / 6 * (1 / (R : ℝ)) + 2 * ((1 / (R : ℝ)) * (1 / (R : ℝ))))
      atTop (nhds (1 / 6)) := by
    simpa using (tendsto_const_nhds.add (hinv.const_mul (5 / 6))).add ((hinv.mul hinv).const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htlo hthi hlo_ev hhi_ev

/-- Explicit Alexander–Hirschowitz cubic secant-filling hypothesis: every symmetric `3`-tensor
on `ℂ^n` has complex symmetric border rank at most `r`. (Taken as an explicit theorem hypothesis,
never as a global axiom.) -/
def CubicSecantFills (n r : ℕ) : Prop :=
  ∀ T : (Fin 3 → Fin n) → ℂ,
    (∀ σ : Equiv.Perm (Fin 3), T ∘ (fun x i => x (σ i)) = T) →
    symBorderRank ℂ T ≤ (r : ℕ∞)

/-- Theorem `thm:d345-ub`(c)(iv) (conditional on Alexander–Hirschowitz):
given `CubicSecantFills (R + 1) r` (where `r = ⌈(R + 2)(R + 3) / 6⌉` for `R ≠ 4`, or `r = 8` for
`R = 4`), `bR_ℂ(T_{3,R}) ≤ bR_{S,ℂ}(T_{3,R}) ≤ r`; and given `CubicSecantFills 5 8`,
`bR_{S,ℂ}(T_{3,5}) ≤ 8` via the `x_1 = x_2` slice coincidence. -/
theorem d3_ah_conditional_ub :
    (∀ R r : ℕ, CubicSecantFills (R + 1) r →
      borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 R) ≤
        symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 R) ∧
      symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 R) ≤ (r : ℕ∞)) ∧
    (CubicSecantFills 5 8 →
      symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 4) ≤ 8 ∧
      symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 3 5) ≤ 8) := by
  have hsym : ∀ R : ℕ, ∀ σ : Equiv.Perm (Fin 3),
      (redBallTensor ℂ 3 R) ∘ (fun x i => x (σ i)) = redBallTensor ℂ 3 R := by
    intro R σ; funext x
    simp only [Function.comp_apply, redBallTensor]
    congr 1; apply propext
    rw [Equiv.sum_comp σ (fun i => (x i).val ^ 2)]
  refine ⟨?_, ?_⟩
  · intro R r hAH
    refine ⟨borderRank_le_symBorderRank ℂ _, ?_⟩
    rw [ofReal_comp_ballTensor, symBorderRank_ballTensor_eq_redBallTensor]
    exact hAH (redBallTensor ℂ 3 R) (hsym R)
  · intro hAH5
    refine ⟨?_, ?_⟩
    · rw [ofReal_comp_ballTensor, symBorderRank_ballTensor_eq_redBallTensor]
      exact hAH5 (redBallTensor ℂ 3 4) (hsym 4)
    · rw [ofReal_comp_ballTensor, symBorderRank_ballTensor_eq_redBallTensor]
      obtain ⟨S, f, hSsym, hpull⟩ := d3_r5_slice_coincidence.2
      have hpullC : redBallTensor ℂ 3 5 = restrictSymAxes f (Complex.ofReal ∘ S) := by
        funext x
        have h := congrFun hpull x
        have h' : (Complex.ofReal ∘ redBallTensor ℝ 3 5) x = Complex.ofReal (restrictSymAxes f S x) :=
          congrArg Complex.ofReal h
        have hof : Complex.ofReal ∘ redBallTensor ℝ 3 5 = redBallTensor ℂ 3 5 := by
          funext y; simp [redBallTensor]; split_ifs <;> simp
        rw [hof] at h'
        exact h'
      rw [hpullC]
      refine (symBorderRank_restrictSymAxes_le ℂ f (Complex.ofReal ∘ S)).trans ?_
      refine hAH5 (Complex.ofReal ∘ S) fun σ => ?_
      funext x
      have h := congrFun (hSsym σ) x
      simpa [Function.comp_apply] using congrArg Complex.ofReal h

end D345UpperBounds

/-! ## Section 4.4 (Part 3): Certified strict non-monotonicity in `d = 5` (`thm:nonmonotone`) -/

section NonMonotoneD5

/-- The `1:2:2` Vandermonde-projected `3`-way tensor in `d = 5`:
`X_t(i, j) = ∑_{0 ≤ k ≤ R, k^2 + ‖rep i‖^2 + ‖rep j‖^2 ≤ R^2} k^t` (`t ∈ {0, 1, 2}`). -/
def d5ProjSlices (F : Type*) [CommRing F] {B : Type} (R : ℕ)
    (rep : B → Fin 2 → Fin (R + 1)) (t : Fin 3) (i j : B) : F :=
  ∑ k : Fin (R + 1),
    if k.val ^ 2 + (rep i 0).val ^ 2 + (rep i 1).val ^ 2 +
        (rep j 0).val ^ 2 + (rep j 1).val ^ 2 ≤ R ^ 2
    then (k.val : F) ^ t.val else 0

private def d5ProjOfTensor {B : Type} (R : ℕ) (rep : B → Fin 2 → Fin (R + 1))
    (T : (Fin 5 → Fin (R + 1)) → ℂ) (t : Fin 3) (i j : B) : ℂ :=
  ∑ k : Fin (R + 1), (k.val : ℂ) ^ t.val * T ![k, rep i 0, rep i 1, rep j 0, rep j 1]

private lemma d5ProjOfTensor_ball {B : Type} (R : ℕ) (rep : B → Fin 2 → Fin (R + 1)) :
    d5ProjOfTensor R rep (redBallTensor ℂ 5 R) = d5ProjSlices ℂ R rep := by
  funext t i j
  simp only [d5ProjOfTensor, d5ProjSlices, redBallTensor, Fin.sum_univ_five]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : ![k, rep i 0, rep i 1, rep j 0, rep j 1] 0 = k := rfl
  have h1 : ![k, rep i 0, rep i 1, rep j 0, rep j 1] 1 = rep i 0 := rfl
  have h2 : ![k, rep i 0, rep i 1, rep j 0, rep j 1] 2 = rep i 1 := rfl
  have h3 : ![k, rep i 0, rep i 1, rep j 0, rep j 1] 3 = rep j 0 := rfl
  have h4 : ![k, rep i 0, rep i 1, rep j 0, rep j 1] 4 = rep j 1 := rfl
  rw [h0, h1, h2, h3, h4]
  split_ifs <;> simp

private lemma d5ProjOfTensor_cp {B : Type} (R : ℕ) (rep : B → Fin 2 → Fin (R + 1))
    {T : (Fin 5 → Fin (R + 1)) → ℂ} {r : ℕ} (h : HasCPRankLe r T) :
    HasCPRankLe r (ofTri (d5ProjOfTensor R rep T)) := by
  obtain ⟨v, hv⟩ := (hasCPRankLe_iff_unweighted (by decide : 0 < 5)).mp h
  let u (s : Fin r) : (a : Fin 3) → triAxis (Fin 3) B B a → ℂ
    | 0 => fun t => ∑ k : Fin (R + 1), (k.val : ℂ) ^ t.val * v s 0 k
    | 1 => fun i => v s 1 (rep i 0) * v s 2 (rep i 1)
    | 2 => fun j => v s 3 (rep j 0) * v s 4 (rep j 1)
  refine (hasCPRankLe_iff_unweighted (by decide : 0 < 3)).mpr ⟨u, fun x => ?_⟩
  simp only [ofTri, d5ProjOfTensor, hv, Fin.prod_univ_three, Fin.prod_univ_five, u]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (k.val : ℂ) ^ (x 0).val *
      (v s 0 k * v s 1 (rep (x 1) 0) * v s 2 (rep (x 1) 1) *
        v s 3 (rep (x 2) 0) * v s 4 (rep (x 2) 1)) = _
  ring

private lemma continuous_d5ProjOfTensor {B : Type} (R : ℕ) (rep : B → Fin 2 → Fin (R + 1)) :
    Continuous (fun T : (Fin 5 → Fin (R + 1)) → ℂ => ofTri (d5ProjOfTensor R rep T)) := by
  refine continuous_pi fun x => ?_
  simp only [ofTri, d5ProjOfTensor]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply _)

private lemma koszulPsi_d5Proj_le_two_mul_borderRank {B : Type} [Fintype B] (R : ℕ)
    (rep : B → Fin 2 → Fin (R + 1)) :
    ((koszulPsi (d5ProjSlices ℂ R rep)).rank : ℕ∞) ≤
      2 * borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 5 R) := by
  rw [ofReal_comp_ballTensor, borderRank_ballTensor_eq_redBallTensor, koszulPsi_rank]
  refine (koszulPhi_rank_le_two_mul_borderRank (d5ProjSlices ℂ R rep)).trans ?_
  have hbr : borderRank ℂ (ofTri (d5ProjSlices ℂ R rep)) ≤ borderRank ℂ (redBallTensor ℂ 5 R) := by
    rw [← d5ProjOfTensor_ball R rep]
    refine le_iInf fun r => le_iInf fun hr => HasBorderRankLe.borderRank_le ?_
    have hmem : ofTri (d5ProjOfTensor R rep (redBallTensor ℂ 5 R)) ∈
        (fun T => ofTri (d5ProjOfTensor R rep T)) '' closure { A | HasCPRankLe r A } :=
      ⟨redBallTensor ℂ 5 R, hr, rfl⟩
    refine closure_mono ?_
      (image_closure_subset_closure_image (continuous_d5ProjOfTensor R rep) hmem)
    rintro _ ⟨A, hA, rfl⟩
    exact d5ProjOfTensor_cp R rep hA
  rw [two_mul, two_mul]
  exact add_le_add hbr hbr

/-! ### Computable mod-3 LU certificate verifier (pure kernel `decide`, zero `native_decide`) -/

private def dotMod3 : List ℕ → List ℕ → ℕ → ℕ
  | [], _, acc => acc % 3
  | _, [], acc => acc % 3
  | a :: as, b :: bs, acc => dotMod3 as bs (acc + a * b)

private def xMod3 (R t s : ℕ) : ℕ :=
  ((List.range (R + 1)).foldl
    (fun acc k => if k * k + s ≤ R * R then acc + k ^ t else acc) 0) % 3

private def psiEntryMod3 (R bi bj s : ℕ) : ℕ :=
  match bi, bj with
  | 0, 0 => (3 - xMod3 R 1 s) % 3
  | 0, 1 => xMod3 R 0 s
  | 1, 0 => (3 - xMod3 R 2 s) % 3
  | 1, 2 => xMod3 R 0 s
  | 2, 1 => (3 - xMod3 R 2 s) % 3
  | 2, 2 => xMod3 R 1 s
  | _, _ => 0

private def checkRow (R bi si : ℕ) (lrow : List ℕ) : List (ℕ × ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | (bj, sj) :: cs, ucol :: us =>
      (dotMod3 lrow ucol 0 == psiEntryMod3 R bi bj (si + sj)) &&
      checkRow R bi si lrow cs us
  | _, _ => false

private def checkLU (R : ℕ) (colInfo : List (ℕ × ℕ)) (Ucols : List (List ℕ)) :
    List (ℕ × ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | (bi, si) :: rs, lrow :: ls =>
      checkRow R bi si lrow colInfo Ucols &&
      checkLU R colInfo Ucols rs ls
  | _, _ => false

private def checkLTri : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, row :: rest =>
      (row.length == i + 1) && (row.getLast? == some 1) && checkLTri (i + 1) rest

private def checkUTri : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | j, col :: rest =>
      (col.length == j + 1) &&
      (match col.getLast? with | some v => v % 3 != 0 | none => false) &&
      checkUTri (j + 1) rest

private def mkNormInfo (reps idx : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  idx.map fun p =>
    let q := reps.getD p.2 (0, 0)
    (p.1, q.1 ^ 2 + q.2 ^ 2)

private lemma dotMod3_eq_sum :
    ∀ {r : ℕ} (u v : List ℕ) (acc : ℕ), u.length ≤ r → v.length ≤ r →
      ((dotMod3 u v acc : ℕ) : ZMod 3) =
        (acc : ZMod 3) + ∑ k : Fin r,
          (if h1 : k.val < u.length then (u[k.val] : ZMod 3) else 0) *
          (if h2 : k.val < v.length then (v[k.val] : ZMod 3) else 0)
  | 0, u, v, acc, hu, hv => by
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    simp [dotMod3, ZMod.natCast_mod]
  | r + 1, [], v, acc, _, _ => by
    simp [dotMod3, ZMod.natCast_mod]
  | r + 1, a :: as, [], acc, _, _ => by
    simp [dotMod3, ZMod.natCast_mod]
  | r + 1, a :: as, b :: bs, acc, hu, hv => by
    simp only [dotMod3, Fin.sum_univ_succ]
    rw [dotMod3_eq_sum as bs (acc + a * b) (by simpa using hu) (by simpa using hv)]
    simp only [Fin.val_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
      List.getElem_cons_zero, Fin.val_succ, Nat.add_lt_add_iff_right, List.getElem_cons_succ,
      Nat.cast_add, Nat.cast_mul]
    ring

private lemma xMod3_eq (R t s : ℕ) :
    ((xMod3 R t s : ℕ) : ZMod 3) =
      ∑ k : Fin (R + 1), if k.val ^ 2 + s ≤ R ^ 2 then ((k.val : ZMod 3) ^ t) else 0 := by
  unfold xMod3
  rw [ZMod.natCast_mod]
  have hfold : ∀ (n acc : ℕ),
      (((List.range n).foldl
        (fun a k => if k * k + s ≤ R * R then a + k ^ t else a) acc : ℕ) : ZMod 3) =
      (acc : ZMod 3) + ∑ k ∈ Finset.range n,
        if k ^ 2 + s ≤ R ^ 2 then ((k : ZMod 3) ^ t) else 0 := by
    intro n
    induction n with
    | zero => intro acc; simp
    | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ]
      by_cases hcond : n ^ 2 + s ≤ R ^ 2
      · have hcond' : n * n + s ≤ R * R := by simpa [sq] using hcond
        rw [if_pos hcond', if_pos hcond, Nat.cast_add, Nat.cast_pow, ih]
        ring
      · have hcond' : ¬ n * n + s ≤ R * R := by simpa [sq] using hcond
        rw [if_neg hcond', if_neg hcond, ih]
        ring
  rw [hfold (R + 1) 0, Nat.cast_zero, zero_add]
  exact (Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    if k ^ 2 + s ≤ R ^ 2 then ((k : ZMod 3) ^ t) else 0) (R + 1)).symm

private lemma zmod3_sub_mod (n : ℕ) : (((3 - n % 3) % 3 : ℕ) : ZMod 3) = -(n : ZMod 3) := by
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  rw [← ZMod.natCast_mod n 3]
  interval_cases (n % 3) <;> decide

private lemma psiEntryMod3_eq {B : Type} (R : ℕ) (rep : B → Fin 2 → Fin (R + 1))
    (bi bj : Fin 3) (i j : B) :
    ((psiEntryMod3 R bi.val bj.val
      ((rep i 0).val ^ 2 + (rep i 1).val ^ 2 + ((rep j 0).val ^ 2 + (rep j 1).val ^ 2)) : ℕ) : ZMod 3) =
    koszulPsi (d5ProjSlices (ZMod 3) R rep) (bi, i) (bj, j) := by
  have hx : ∀ t : Fin 3, ((xMod3 R t.val
      ((rep i 0).val ^ 2 + (rep i 1).val ^ 2 + ((rep j 0).val ^ 2 + (rep j 1).val ^ 2)) : ℕ) : ZMod 3) =
      d5ProjSlices (ZMod 3) R rep t i j := by
    intro t
    rw [xMod3_eq]
    simp only [d5ProjSlices]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; apply propext; omega
  have hx_neg : ∀ t : Fin 3,
      (((3 - xMod3 R t.val
        ((rep i 0).val ^ 2 + (rep i 1).val ^ 2 + ((rep j 0).val ^ 2 + (rep j 1).val ^ 2))) % 3 : ℕ) : ZMod 3) =
      -(d5ProjSlices (ZMod 3) R rep t i j) := by
    intro t
    have hlt : xMod3 R t.val
        ((rep i 0).val ^ 2 + (rep i 1).val ^ 2 + ((rep j 0).val ^ 2 + (rep j 1).val ^ 2)) < 3 :=
      Nat.mod_lt _ (by decide)
    have hmod := zmod3_sub_mod (xMod3 R t.val
      ((rep i 0).val ^ 2 + (rep i 1).val ^ 2 + ((rep j 0).val ^ 2 + (rep j 1).val ^ 2)))
    rw [Nat.mod_eq_of_lt hlt] at hmod
    rw [hmod, hx t]
  fin_cases bi <;> fin_cases bj <;>
    simp only [psiEntryMod3, koszulPsi, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero]
  · exact hx_neg 1
  · exact hx 0
  · exact hx_neg 2
  · exact hx 0
  · exact hx_neg 2
  · exact hx 1

private lemma checkLTri_spec : ∀ (k : ℕ) (L : List (List ℕ)),
    checkLTri k L = true →
    ∀ (i : ℕ) (hi : i < L.length),
      ∃ hlen : (L[i]).length = k + i + 1, (L[i])[k + i]'(by omega) = 1
  | _, [], _, i, hi => by simp at hi
  | k, row :: rest, h, i, hi => by
    simp only [checkLTri, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hlen, hlast⟩, hrest⟩
    cases i with
    | zero =>
      refine ⟨by simpa using hlen, ?_⟩
      have hgl : row.getLast? = some (row[row.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?]
        exact List.getElem?_eq_getElem (by omega)
      rw [hgl] at hlast
      have h1 : row[row.length - 1]'(by omega) = 1 := Option.some.inj hlast
      simpa [hlen] using h1
    | succ i =>
      obtain ⟨ih1, ih2⟩ := checkLTri_spec (k + 1) rest hrest i (by simpa using hi)
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih1, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih2

private lemma checkUTri_spec : ∀ (k : ℕ) (U : List (List ℕ)),
    checkUTri k U = true →
    ∀ (j : ℕ) (hj : j < U.length),
      ∃ hlen : (U[j]).length = k + j + 1, ((U[j])[k + j]'(by omega)) % 3 ≠ 0
  | _, [], _, j, hj => by simp at hj
  | k, col :: rest, h, j, hj => by
    simp only [checkUTri, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hlen, hlast⟩, hrest⟩
    cases j with
    | zero =>
      refine ⟨by simpa using hlen, ?_⟩
      have hgl : col.getLast? = some (col[col.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?]
        exact List.getElem?_eq_getElem (by omega)
      rw [hgl] at hlast
      simp only [bne_iff_ne, ne_eq] at hlast
      simpa [hlen] using hlast
    | succ j =>
      obtain ⟨ih1, ih2⟩ := checkUTri_spec (k + 1) rest hrest j (by simpa using hj)
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih1, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih2

private lemma checkRow_spec (R bi si : ℕ) (lrow : List ℕ) :
    ∀ (cs : List (ℕ × ℕ)) (us : List (List ℕ)),
      checkRow R bi si lrow cs us = true →
      ∃ hlen : cs.length = us.length,
      ∀ (j : ℕ) (hj : j < cs.length),
        dotMod3 lrow (us[j]'(by omega)) 0 =
          psiEntryMod3 R bi (cs[j]).1 (si + (cs[j]).2)
  | [], [], _ => ⟨rfl, fun _ hj => by simp at hj⟩
  | [], _ :: _, h => by simp [checkRow] at h
  | _ :: _, [], h => by simp [checkRow] at h
  | (bj, sj) :: cs, ucol :: us, h => by
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, hrest⟩ := checkRow_spec R bi si lrow cs us h.2
    refine ⟨by simp [hlen], fun j hj => ?_⟩
    cases j with
    | zero => simpa using h.1
    | succ j => simpa using hrest j (by simpa using hj)

private lemma checkLU_spec (R : ℕ) (colInfo : List (ℕ × ℕ)) (Ucols : List (List ℕ)) :
    ∀ (rs : List (ℕ × ℕ)) (ls : List (List ℕ)),
      checkLU R colInfo Ucols rs ls = true →
      ∃ hlen : rs.length = ls.length,
      ∀ (i : ℕ) (hi : i < rs.length) (j : ℕ) (hj : j < colInfo.length),
        ∃ (hju : j < Ucols.length),
          dotMod3 (ls[i]'(by omega)) (Ucols[j]'hju) 0 =
            psiEntryMod3 R (rs[i]).1 (colInfo[j]).1 ((rs[i]).2 + (colInfo[j]).2)
  | [], [], _ => ⟨rfl, fun _ hi => by simp at hi⟩
  | [], _ :: _, h => by simp [checkLU] at h
  | _ :: _, [], h => by simp [checkLU] at h
  | (bi, si) :: rs, lrow :: ls, h => by
    simp only [checkLU, Bool.and_eq_true] at h
    obtain ⟨hcol_len, hrow⟩ := checkRow_spec R bi si lrow colInfo Ucols h.1
    obtain ⟨hrest_len, hrest⟩ := checkLU_spec R colInfo Ucols rs ls h.2
    refine ⟨by simp [hrest_len], fun i hi j hj => ?_⟩
    cases i with
    | zero => exact ⟨by omega, by simpa using hrow j hj⟩
    | succ i =>
      obtain ⟨hju, heq⟩ := hrest i (by simpa using hi) j hj
      exact ⟨hju, by simpa using heq⟩

private lemma rank_ge_of_lu_mod3 {R m r : ℕ}
    (reps rowIdx colIdx : List (ℕ × ℕ)) (Lrows Ucols : List (List ℕ))
    (hreps_len : reps.length = m)
    (hreps_bd : reps.all (fun p => decide (p.1 ≤ R ∧ p.2 ≤ R)) = true)
    (hrow_len : rowIdx.length = r) (hcol_len : colIdx.length = r)
    (hrow_bd : rowIdx.all (fun p => decide (p.1 < 3 ∧ p.2 < m)) = true)
    (hcol_bd : colIdx.all (fun p => decide (p.1 < 3 ∧ p.2 < m)) = true)
    (hL_len : Lrows.length = r) (hU_len : Ucols.length = r)
    (hL_tri : checkLTri 0 Lrows = true) (hU_tri : checkUTri 0 Ucols = true)
    (hcheck : checkLU R (mkNormInfo reps colIdx) Ucols (mkNormInfo reps rowIdx) Lrows = true) :
    ∃ (rep : Fin m → Fin 2 → Fin (R + 1)),
      r ≤ (koszulPsi (d5ProjSlices ℂ R rep)).rank := by
  have hrep_le : ∀ i : Fin m, (reps[i.val]'(by omega)).1 ≤ R ∧ (reps[i.val]'(by omega)).2 ≤ R := by
    intro i
    have hmem := List.getElem_mem (l := reps) (n := i.val) (by omega)
    have h := List.all_eq_true.mp hreps_bd _ hmem
    simpa using h
  let rep : Fin m → Fin 2 → Fin (R + 1) := fun i a =>
    match a with
    | ⟨0, _⟩ => ⟨(reps[i.val]'(by omega)).1, by have := (hrep_le i).1; omega⟩
    | ⟨1, _⟩ => ⟨(reps[i.val]'(by omega)).2, by have := (hrep_le i).2; omega⟩
  refine ⟨rep, ?_⟩
  have hrow_ok : ∀ i : Fin r, (rowIdx[i.val]'(by omega)).1 < 3 ∧ (rowIdx[i.val]'(by omega)).2 < m := by
    intro i
    have h := List.all_eq_true.mp hrow_bd _ (List.getElem_mem (l := rowIdx) (n := i.val) (by omega))
    simpa using h
  have hcol_ok : ∀ j : Fin r, (colIdx[j.val]'(by omega)).1 < 3 ∧ (colIdx[j.val]'(by omega)).2 < m := by
    intro j
    have h := List.all_eq_true.mp hcol_bd _ (List.getElem_mem (l := colIdx) (n := j.val) (by omega))
    simpa using h
  let rows : Fin r → Fin 3 × Fin m := fun i =>
    (⟨(rowIdx[i.val]'(by omega)).1, (hrow_ok i).1⟩, ⟨(rowIdx[i.val]'(by omega)).2, (hrow_ok i).2⟩)
  let cols : Fin r → Fin 3 × Fin m := fun j =>
    (⟨(colIdx[j.val]'(by omega)).1, (hcol_ok j).1⟩, ⟨(colIdx[j.val]'(by omega)).2, (hcol_ok j).2⟩)
  -- Build lower-triangular `L` and upper-triangular `U` over `ZMod 3`.
  have hLspec := checkLTri_spec 0 Lrows hL_tri
  have hUspec := checkUTri_spec 0 Ucols hU_tri
  let L : Matrix (Fin r) (Fin r) (ZMod 3) := fun i k =>
    if h : k.val < (Lrows[i.val]'(by omega)).length then
      ((Lrows[i.val]'(by omega))[k.val]'h : ZMod 3)
    else 0
  let U : Matrix (Fin r) (Fin r) (ZMod 3) := fun k j =>
    if h : k.val < (Ucols[j.val]'(by omega)).length then
      ((Ucols[j.val]'(by omega))[k.val]'h : ZMod 3)
    else 0
  have hL_tri_mat : L.BlockTriangular OrderDual.toDual := by
    intro i k hik
    have hlt : i < k := hik
    obtain ⟨hlen, _⟩ := hLspec i.val (by omega)
    have hnot : ¬ k.val < (Lrows[i.val]'(by omega)).length := by omega
    simp [L, hnot]
  have hU_tri_mat : U.BlockTriangular id := by
    intro k j hkj
    have hlt : j < k := hkj
    obtain ⟨hlen, _⟩ := hUspec j.val (by omega)
    have hnot : ¬ k.val < (Ucols[j.val]'(by omega)).length := by omega
    simp [U, hnot]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri_mat]
    refine Finset.prod_eq_one fun i _ => ?_
    obtain ⟨hlen, hdiag⟩ := hLspec i.val (by omega)
    simp only [Nat.zero_add] at hlen hdiag
    simp only [L, show i.val < (Lrows[i.val]'(by omega)).length by omega, ↓reduceDIte, hdiag,
      Nat.cast_one]
  have hU_det : U.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri_mat]
    have hprod_ne : ∀ (s : Finset (Fin r)) (f : Fin r → ZMod 3),
        (∀ j ∈ s, f j = 1 ∨ f j = 2) → (∏ j ∈ s, f j) = 1 ∨ (∏ j ∈ s, f j) = 2 := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => left; simp
      | cons a s ha ih =>
        rw [Finset.prod_cons]
        rcases hf a (mem_cons_self a s) with h1 | h1 <;>
        rcases ih (fun j hj => hf j (mem_cons_of_mem hj)) with h2 | h2 <;>
        simp [h1, h2]
        left; decide
    have hdiag_mem : ∀ j ∈ (univ : Finset (Fin r)), U j j = 1 ∨ U j j = 2 := by
      intro j _
      obtain ⟨hlen, hdiag⟩ := hUspec j.val (by omega)
      simp only [Nat.zero_add] at hlen hdiag
      simp only [U, show j.val < (Ucols[j.val]'(by omega)).length by omega, ↓reduceDIte]
      set v := (Ucols[j.val]'(by omega))[j.val]'(by omega)
      rw [← ZMod.natCast_mod v 3]
      have hlt : v % 3 < 3 := Nat.mod_lt v (by decide)
      have hv : v % 3 = 1 ∨ v % 3 = 2 := by omega
      rcases hv with hv1 | hv2
      · left; rw [hv1]; simp
      · right; rw [hv2]; simp
    rcases hprod_ne univ (fun j => U j j) hdiag_mem with h1 | h2
    · rw [h1]; decide
    · rw [h2]; decide
  -- Verify `(koszulPsi (d5ProjSlices (ZMod 3) R rep)).submatrix rows cols = L * U`.
  have hLU_eq : (koszulPsi (d5ProjSlices (ZMod 3) R rep)).submatrix rows cols = L * U := by
    obtain ⟨_, hspec⟩ := checkLU_spec R (mkNormInfo reps colIdx) Ucols (mkNormInfo reps rowIdx) Lrows hcheck
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    have hri_lt : i.val < (mkNormInfo reps rowIdx).length := by simp [mkNormInfo, hrow_len]
    have hcj_lt : j.val < (mkNormInfo reps colIdx).length := by simp [mkNormInfo, hcol_len]
    obtain ⟨hju, hdot⟩ := hspec i.val hri_lt j.val hcj_lt
    have hri_eq : (mkNormInfo reps rowIdx)[i.val]'hri_lt =
        ((rows i).1.val, (rep (rows i).2 0).val ^ 2 + (rep (rows i).2 1).val ^ 2) := by
      simp only [mkNormInfo, List.getElem_map, rows, rep]
      have hlt : (rowIdx[i.val]'(by omega)).2 < reps.length := by have := (hrow_ok i).2; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hcj_eq : (mkNormInfo reps colIdx)[j.val]'hcj_lt =
        ((cols j).1.val, (rep (cols j).2 0).val ^ 2 + (rep (cols j).2 1).val ^ 2) := by
      simp only [mkNormInfo, List.getElem_map, cols, rep]
      have hlt : (colIdx[j.val]'(by omega)).2 < reps.length := by have := (hcol_ok j).2; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hri_eq, hcj_eq] at hdot
    have hpsi := psiEntryMod3_eq R rep (rows i).1 (cols j).1 (rows i).2 (cols j).2
    have hL_le : (Lrows[i.val]'(by omega)).length ≤ r := by
      obtain ⟨hlen, _⟩ := hLspec i.val (by omega); omega
    have hU_le : (Ucols[j.val]'hju).length ≤ r := by
      obtain ⟨hlen, _⟩ := hUspec j.val (by omega); omega
    have hsum := dotMod3_eq_sum (Lrows[i.val]'(by omega)) (Ucols[j.val]'hju) 0 hL_le hU_le
    rw [Nat.cast_zero, zero_add] at hsum
    rw [← hpsi, ← hdot, hsum]
  have hdet_mod3 : ((koszulPsi (d5ProjSlices (ZMod 3) R rep)).submatrix rows cols).det ≠ 0 := by
    rw [hLU_eq, Matrix.det_mul, hL_det, one_mul]
    exact hU_det
  -- Lift nonzero determinant from `ZMod 3` to `ℤ` to `ℂ`.
  let psiInt : Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) ℤ :=
    .of fun p q => (!![-d5ProjSlices ℤ R rep 1 p.2 q.2, d5ProjSlices ℤ R rep 0 p.2 q.2, 0;
      -d5ProjSlices ℤ R rep 2 p.2 q.2, 0, d5ProjSlices ℤ R rep 0 p.2 q.2;
      0, -d5ProjSlices ℤ R rep 2 p.2 q.2, d5ProjSlices ℤ R rep 1 p.2 q.2] :
      Matrix (Fin 3) (Fin 3) ℤ) p.1 q.1
  have hmap_mod3 : (koszulPsi (d5ProjSlices (ZMod 3) R rep)).submatrix rows cols =
      (psiInt.submatrix rows cols).map (Int.castRingHom (ZMod 3)) := by
    ext i j
    have hslice : ∀ t a b, d5ProjSlices (ZMod 3) R rep t a b =
        (Int.castRingHom (ZMod 3)) (d5ProjSlices ℤ R rep t a b) := by
      intro t a b
      simp only [d5ProjSlices, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    simp only [Matrix.submatrix_apply, Matrix.map_apply, koszulPsi, psiInt, Matrix.of_apply]
    rcases hi : rows i with ⟨bi, li⟩
    rcases hj : cols j with ⟨bj, lj⟩
    fin_cases bi <;> fin_cases bj <;>
      simp [hslice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hdet_int : (psiInt.submatrix rows cols).det ≠ 0 := by
    intro h0
    apply hdet_mod3
    rw [hmap_mod3]
    change ((Int.castRingHom (ZMod 3)).mapMatrix (psiInt.submatrix rows cols)).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hmap_C : (koszulPsi (d5ProjSlices ℂ R rep)).submatrix rows cols =
      (psiInt.submatrix rows cols).map (Int.castRingHom ℂ) := by
    ext i j
    have hslice : ∀ t a b, d5ProjSlices ℂ R rep t a b =
        (Int.castRingHom ℂ) (d5ProjSlices ℤ R rep t a b) := by
      intro t a b
      simp only [d5ProjSlices, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    simp only [Matrix.submatrix_apply, Matrix.map_apply, koszulPsi, psiInt, Matrix.of_apply]
    rcases hi : rows i with ⟨bi, li⟩
    rcases hj : cols j with ⟨bj, lj⟩
    fin_cases bi <;> fin_cases bj <;>
      simp [hslice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hdet_C : ((koszulPsi (d5ProjSlices ℂ R rep)).submatrix rows cols).det ≠ 0 := by
    rw [hmap_C]
    change ((Int.castRingHom ℂ).mapMatrix (psiInt.submatrix rows cols)).det ≠ 0
    rw [← RingHom.map_det]
    simpa using hdet_int
  -- Conclude `r ≤ (koszulPsi (d5ProjSlices ℂ R rep)).rank`.
  by_contra hlt
  push Not at hlt
  have hr_pos : 0 < r := by omega
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
  have hdet' : ((koszulPsi (d5ProjSlices ℂ R rep)).submatrix
      (rows ∘ Fin.cast hr'.symm) (cols ∘ Fin.cast hr'.symm)).det ≠ 0 := by
    have hcast : (koszulPsi (d5ProjSlices ℂ R rep)).submatrix
        (rows ∘ Fin.cast hr'.symm) (cols ∘ Fin.cast hr'.symm) =
        Matrix.reindex (finCongr hr') (finCongr hr')
          ((koszulPsi (d5ProjSlices ℂ R rep)).submatrix rows cols) := rfl
    rw [hcast, Matrix.det_reindex_self]
    exact hdet_C
  exact hdet' ((matrix_rank_le_iff_submatrix_det_eq_zero _ r').mp (by omega) _ _)

/-! ### Explicit mod-3 LU certificates for `R = 7` (`rank ≥ 60`) and `R = 8` (`rank ≥ 48`) -/

private def d5Reps7 : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (3, 3), (2, 4), (0, 5), (1, 5), (2, 5), (4, 4), (3, 5), (0, 6), (1, 6), (2, 6), (4, 5), (3, 6), (0, 7)]
private def d5Rows7 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0, 19), (0, 20), (0, 21), (0, 22), (0, 23), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23), (2, 0), (2, 1), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 12), (2, 13)]
private def d5Cols7 : List (ℕ × ℕ) := [(0, 0), (0, 13), (0, 16), (0, 22), (0, 12), (0, 10), (0, 9), (0, 18), (0, 8), (0, 6), (0, 5), (0, 14), (0, 4), (0, 1), (0, 11), (0, 15), (0, 2), (0, 17), (0, 7), (0, 19), (0, 21), (0, 20), (0, 3), (1, 0), (1, 1), (1, 7), (1, 16), (1, 8), (1, 5), (1, 3), (1, 6), (1, 9), (1, 4), (1, 10), (1, 11), (1, 13), (1, 14), (1, 12), (1, 15), (1, 17), (1, 2), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23), (2, 0), (2, 3), (2, 5), (2, 22), (2, 4), (2, 1), (2, 6), (2, 8), (2, 7), (2, 9), (2, 10), (2, 12), (2, 18)]
private def d5Lrows7 : List (List ℕ) := [[1], [0, 1], [0, 1, 1], [0, 1, 1, 1], [0, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 0, 1], [0, 0, 2, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1], [1, 2, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [1, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [1, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1], [1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 2, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 1, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [2, 1, 0, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 0, 1, 2, 2, 0, 2, 1], [1, 2, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 0, 1, 2, 2, 0, 0, 1, 1], [1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 0, 1, 2, 2, 0, 0, 1, 1, 1], [1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 0, 1, 2, 2, 0, 0, 1, 0, 1, 1], [1, 2, 1, 2, 0, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 2, 1, 2, 0, 0, 2, 0, 1, 1, 1], [1, 2, 1, 2, 0, 0, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 2, 1], [1, 1, 0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 0, 1, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1], [1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 0, 1, 0, 0, 0, 2, 2, 0, 2, 0, 0, 1, 1, 1], [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 0, 1, 2, 0, 2, 0, 1], [1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 2, 1], [1, 1, 2, 1, 2, 2, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1, 1, 0, 2, 0, 2, 0, 0, 1, 1], [1, 1, 2, 1, 2, 2, 2, 0, 0, 0, 0, 0, 1, 1, 1, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 2, 0, 1, 1, 1], [1, 1, 2, 1, 2, 2, 2, 0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 0, 0, 2, 2, 0, 2, 1, 1, 2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 1, 0, 1, 0, 2, 0, 2, 1, 1, 2, 2, 1], [0, 0, 0, 0, 1, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1], [0, 0, 0, 0, 0, 1, 2, 0, 2, 2, 2, 1, 2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 1, 1, 1, 2, 0, 1, 2, 0, 2, 1, 1, 2, 2, 1, 2, 1], [0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 1, 2, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0, 2, 0, 0, 1], [2, 1, 0, 1, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 0, 2, 0, 0, 0, 2, 1, 0, 0, 2, 2, 2, 2, 1, 1, 0, 0, 2, 1, 1, 0, 2, 0, 1], [2, 1, 0, 1, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 0, 1, 2, 2, 0, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 2, 2, 2, 0, 0, 0, 2, 0, 2, 1], [2, 1, 0, 1, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 1, 2, 0, 2, 0, 1, 0, 0, 0, 1, 2, 1, 0, 0, 0, 2, 0, 1, 0, 2, 2, 1, 2, 1, 1, 2, 0, 2, 1, 1], [2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1, 2, 0, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 2, 1, 0, 1, 0, 1, 1], [2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 1, 0, 2, 0, 1, 1, 2, 0, 2, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0, 0, 1, 0, 2, 2, 2, 0, 1], [2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 1, 2, 1, 1, 2, 2, 0, 2, 2, 0, 0, 1, 1, 2, 2, 2, 2, 2, 1, 0, 0, 1, 2, 0, 2, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 2, 1, 0, 2, 1, 2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 1, 0, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 1, 2, 1, 0, 2, 1, 2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 2, 1, 0, 2, 1, 2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 2, 1, 0, 2, 1, 2, 2, 0, 2, 2, 0, 0, 0, 2, 1, 2, 0, 1, 2, 1, 2, 2, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 2, 1, 0, 2, 1, 1, 1, 2, 0, 0, 1, 0, 0, 0, 2, 1, 2, 1, 1, 2, 1, 0, 2, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 2, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 2, 0, 0, 1, 2, 0, 1, 0, 2, 1, 1, 2, 2, 2, 1, 2, 1, 0, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 2, 1, 0, 1, 1, 1, 1, 2, 0, 0, 1, 0, 0, 0, 1, 0, 2, 1, 1, 2, 0, 2, 1, 0, 0, 2, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 2, 0, 1, 1, 2, 2, 0, 1, 0, 1, 2, 0, 0, 1, 1, 2, 2, 2, 0, 1, 1, 1, 2, 0, 1, 2, 0, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 2, 0, 0, 2, 0, 0, 0, 1, 1, 1, 2, 0, 2, 0, 1, 0, 1, 2, 0, 0, 0, 2, 0, 2, 2, 1, 2, 2, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 1, 1, 2, 2, 1, 0, 2, 2, 0, 0, 0, 0, 2, 2, 1, 0, 2, 2, 1, 2, 0, 2, 2, 0, 0, 1, 0, 2, 1]]
private def d5Ucols7 : List (List ℕ) := [[2], [2, 2], [2, 2, 1], [0, 2, 0, 1], [0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [2, 2, 0, 0, 0, 1, 2, 0, 0, 0, 1, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 2, 0, 0, 1, 2], [2, 2, 0, 0, 1, 0, 2, 0, 0, 1, 2, 2, 2, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 2, 1, 0, 2, 2, 1, 2, 0, 2], [0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 2, 2, 1, 2, 0, 0, 0, 2], [0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 1, 2, 1, 0, 2, 2, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1], [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 2, 1, 1, 1, 2, 1, 1, 0, 2, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 1, 2, 2, 1, 1, 2, 2, 1, 0, 1, 2, 0, 0, 2], [1, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2], [2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 2, 0, 1, 0, 0, 0, 1, 0, 1], [1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 1, 1, 2, 1, 1, 2, 2, 0, 0, 1, 2, 1, 1, 0, 1, 0, 0, 0, 2], [1, 1, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1, 2, 2, 1, 1, 1, 2, 1, 2, 2, 1, 2, 0, 2, 0, 0, 0, 2, 2], [1, 1, 0, 0, 2, 0, 1, 0, 0, 1, 0, 1, 2, 1, 2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 1, 1, 1, 2], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 1, 0, 2, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 1, 0, 0, 2, 1, 2, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 2], [0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 1, 2, 0, 0, 0, 0, 2, 1, 2, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2], [2, 2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 2, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 2], [2, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 0, 2, 1, 2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 2], [0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 2], [2, 2, 0, 0, 2, 0, 2, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 1, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 1, 0, 1], [1, 1, 0, 0, 0, 2, 1, 0, 2, 1, 2, 1, 2, 1, 0, 2, 2, 1, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 2, 1, 1, 2, 1, 0, 1, 2, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 1, 2, 2, 1, 1, 1, 2, 1, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 0, 0, 2, 0, 1, 2, 1, 1, 0, 1, 2, 0, 2, 0, 1, 2, 0, 2, 2, 2, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 2, 2, 2, 1, 0, 2, 2, 2, 0, 1], [1, 1, 0, 2, 0, 0, 2, 0, 1, 0, 0, 2, 1, 2, 2, 2, 1, 2, 0, 2, 0, 0, 1, 0, 2, 2, 0, 0, 1, 1, 0, 2, 2, 2, 0, 2, 0, 0, 2, 2, 2, 0, 2], [1, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 1, 0, 1, 0, 1, 1, 0, 0, 0, 2, 1, 0, 1, 1, 0, 1, 2, 1, 2, 1, 2, 0, 0, 1, 1, 2, 0, 2, 1, 2, 1, 1], [0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 1, 1, 2, 2, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 1, 0, 1, 1], [0, 2, 0, 2, 2, 0, 1, 0, 0, 2, 0, 1, 2, 1, 2, 0, 1, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 1, 2, 2, 1, 1, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0, 1, 2, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 0, 0, 1, 1, 2, 1, 1, 2, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 1, 1, 0, 2, 1, 1, 1, 2, 0, 1, 2, 1, 0, 2, 0, 0, 2, 2, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 1, 2, 0, 1, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 1, 2, 2, 0, 2, 2, 1, 0, 1, 1, 2, 1, 1, 1, 0, 1, 1, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 1, 2, 2, 1, 1, 0, 0, 0, 2, 2, 0, 2, 1, 0, 1, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 2, 1, 1, 2, 0, 0, 1, 2, 2, 2, 1, 0, 0, 1, 2, 1, 1, 0, 0, 2, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 2, 2, 1, 0, 1, 0, 1, 2, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 2, 0, 2, 2, 0, 1, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 2, 2, 1, 1, 2, 0, 0, 1, 0, 0, 1, 2, 0, 2, 1, 1, 0, 0, 0, 0, 2, 2, 0, 0, 1, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 2, 2, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 2, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 2, 2, 0, 0, 0, 1, 1, 2, 0, 2, 2, 0, 0, 2, 1, 0, 2, 0, 1, 2, 1, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 2, 0, 1, 1, 0, 1, 2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 0, 1, 1, 2, 0, 0, 0, 2, 0, 1, 1, 1, 2, 0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 2, 2, 1, 1, 2, 2, 0, 0, 1, 0, 1, 2, 1, 0, 1, 0, 0, 1, 2, 0, 0, 2, 0, 2, 1, 0, 1, 0, 1]]

private def d5Reps8 : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (3, 3), (2, 4), (0, 5), (1, 5), (2, 5), (4, 4), (3, 5), (0, 6), (1, 6), (2, 6), (4, 5), (3, 6), (0, 7), (1, 7), (4, 6), (2, 7), (3, 7), (5, 6), (0, 8)]
private def d5Rows8 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 3), (0, 5), (0, 6), (0, 8), (0, 9), (0, 10), (0, 12), (0, 13), (0, 15), (0, 16), (0, 17), (0, 18), (0, 20), (0, 21), (0, 22), (0, 23), (0, 25), (0, 26), (0, 27), (0, 28), (0, 29), (1, 0), (1, 1), (1, 3), (1, 5), (1, 6), (1, 8), (1, 9), (1, 10), (1, 12), (1, 13), (1, 15), (1, 16), (1, 17), (1, 18), (1, 20), (1, 21), (1, 22), (1, 23), (1, 25), (1, 26), (1, 27), (1, 28), (1, 29), (2, 0), (2, 5)]
private def d5Cols8 : List (ℕ × ℕ) := [(0, 1), (0, 0), (0, 8), (0, 5), (0, 20), (0, 3), (0, 13), (0, 16), (0, 12), (0, 9), (0, 15), (0, 11), (0, 17), (0, 21), (0, 7), (0, 18), (0, 22), (0, 23), (0, 25), (0, 26), (0, 27), (1, 6), (1, 0), (1, 1), (1, 29), (0, 28), (1, 5), (1, 3), (1, 8), (1, 9), (1, 16), (1, 13), (1, 12), (1, 15), (1, 10), (1, 18), (1, 17), (1, 20), (1, 21), (1, 25), (1, 22), (1, 23), (1, 26), (2, 6), (2, 3), (2, 0), (1, 28), (1, 27)]
private def d5Lrows8 : List (List ℕ) := [[1], [1, 1], [1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 2, 0, 0, 0, 0, 2, 0, 1, 1], [0, 0, 2, 2, 0, 0, 0, 2, 0, 1, 0, 1], [0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 1], [0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 1], [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 2, 0, 0, 0, 0, 1], [1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 2, 0, 0, 1, 0, 1, 1], [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1], [0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 2, 0, 2, 1, 1], [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 2, 2, 1, 1], [1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0, 2, 1, 0, 1, 1, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 2, 2, 0, 2, 2, 1, 2, 2, 1, 2, 0, 1], [2, 2, 0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 2, 2, 0, 2, 2, 1, 2, 2, 1, 2, 2, 1, 1], [2, 2, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 2, 2, 0, 1, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1], [2, 2, 1, 1, 2, 0, 1, 2, 1, 1, 0, 0, 1, 2, 0, 0, 1, 2, 1, 1, 2, 1, 2, 1, 1, 2, 1], [2, 2, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 2, 0, 0, 1, 2, 2, 0, 0, 2, 1, 2, 2, 1, 1, 1], [2, 2, 1, 1, 0, 1, 1, 2, 1, 1, 2, 0, 0, 1, 0, 2, 2, 0, 0, 1, 2, 2, 0, 0, 0, 1, 2, 0, 1], [1, 1, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 1, 2, 0, 0, 1, 0, 1, 2, 2, 0, 1, 2, 2, 1, 1, 0, 2, 1], [1, 1, 0, 0, 2, 0, 0, 1, 1, 1, 0, 0, 1, 2, 0, 0, 1, 0, 1, 2, 2, 0, 1, 2, 2, 1, 1, 0, 2, 1, 1], [1, 1, 0, 0, 2, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 1, 2, 2, 2, 1], [1, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 0, 0, 0, 0, 0, 2, 1, 2, 0, 0, 0, 1], [1, 1, 1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1, 2, 2, 0, 1, 1, 1], [1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 0, 2, 0, 2, 0, 0, 0, 1, 2, 1, 1, 0, 2, 1, 2, 2, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 0, 2, 0, 2, 2, 1, 0, 2, 1, 0, 2, 0, 2, 0, 0, 0, 1, 2, 1, 1, 0, 2, 1, 2, 0, 2, 0, 0, 2, 0, 1], [1, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 0, 2, 2, 2, 1, 1, 2, 2, 2, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 2, 1, 2, 1, 1, 0, 2, 0, 0, 0, 1, 0, 1, 2, 0, 1, 2, 1], [0, 0, 1, 1, 0, 0, 0, 1, 1, 2, 1, 0, 2, 2, 0, 2, 0, 1, 0, 1, 2, 1, 2, 1, 1, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1], [0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 2, 0, 0, 0, 0, 1, 1, 1, 2, 0, 0, 1, 2, 1, 1, 0, 1, 0, 2, 1, 1, 1, 2, 0, 0, 2, 0, 2, 1, 1], [2, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 2, 1, 1, 0, 2, 2, 2, 0, 1, 0, 2, 2, 0, 2, 2, 2, 1, 0, 1], [2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 0, 0, 1, 1, 2, 2, 0, 2, 1, 2, 1, 1, 2, 2, 0, 0, 0, 0, 2, 1, 0, 1, 1], [2, 2, 2, 1, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 1, 2, 0, 1, 1, 2, 2, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 2, 2, 0, 1, 0, 0, 1, 1], [2, 2, 2, 2, 2, 1, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 2, 2, 1, 1, 0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1], [1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0, 2, 1, 0, 1, 1, 2, 1, 1, 2, 2, 0, 0, 2, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 1, 0, 2, 2, 2, 2, 1, 1, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 0, 2, 0, 2, 1, 2, 2, 2, 0, 0, 1, 1, 1, 1, 1, 1, 2, 1, 2, 0, 1, 1, 1]]
private def d5Ucols8 : List (List ℕ) := [[2], [0, 2], [2, 0, 1], [2, 0, 0, 1], [2, 0, 0, 0, 1], [2, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 2, 0, 0, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 2, 2, 0, 1, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 1], [2, 0, 0, 1, 0, 0, 0, 0, 2, 1, 2, 0, 0, 1], [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 2, 0, 0, 1, 0, 0, 0, 2, 0, 0, 2, 0, 1, 1], [2, 0, 1, 0, 0, 0, 2, 0, 1, 2, 2, 2, 0, 1, 2, 1, 1], [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 2], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 2], [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 0, 1, 2, 2], [0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 2, 0, 1, 1, 2, 1], [2, 0, 0, 2, 0, 0, 1, 0, 2, 1, 2, 0, 0, 0, 2, 0, 1, 1, 2, 0, 2, 2], [0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 2, 2, 2, 1, 2, 2, 1, 1, 2, 0, 2, 0, 1], [2, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 2, 2, 1, 2, 2, 1, 1, 2, 0, 2, 0, 0, 2], [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2], [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 2, 2, 2, 0, 0, 0, 0, 2], [2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 2, 0, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 1], [2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 2, 0, 2, 0, 1], [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 1, 2, 1, 2, 2, 1, 2, 0, 2, 0, 1, 0, 2, 1], [1, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 1, 1, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 2, 1, 1, 1, 1], [0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 1, 2, 2, 2, 1, 0, 1, 1, 2, 0, 2, 0, 0, 2, 0, 1, 0, 1, 2, 2, 1], [1, 0, 2, 0, 0, 0, 2, 0, 0, 1, 2, 1, 1, 1, 2, 2, 1, 2, 0, 1, 2, 0, 0, 0, 0, 2, 0, 1, 2, 0, 0, 2], [1, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 1, 2, 2, 1, 1, 1, 2, 0, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 2, 2], [1, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 1, 1, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 0, 0, 1], [0, 0, 2, 0, 0, 2, 1, 0, 2, 0, 2, 2, 1, 2, 2, 1, 1, 1, 2, 2, 2, 0, 0, 0, 0, 1, 1, 2, 1, 2, 0, 1, 1, 2, 0, 2], [0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 2, 2, 1, 2, 1, 0, 1, 1, 2, 0, 2, 0, 0, 2, 0, 1, 0, 1, 2, 0, 0, 0, 0, 1, 1, 0, 1], [2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 1, 0, 0, 0, 0, 2, 0, 2, 2, 0, 1, 1, 0, 0, 0, 1, 1, 2, 0, 2], [2, 0, 0, 2, 0, 0, 0, 0, 2, 1, 2, 1, 1, 0, 1, 2, 1, 0, 1, 1, 0, 0, 0, 2, 0, 2, 2, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 2, 2], [1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 2, 2, 1, 2, 2, 0, 0, 2, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 2, 2], [2, 0, 2, 0, 0, 2, 2, 0, 1, 2, 0, 0, 2, 2, 0, 1, 1, 1, 0, 2, 2, 0, 0, 2, 0, 2, 1, 0, 1, 1, 0, 1, 2, 1, 0, 1, 2, 2, 1, 0, 1], [1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 2, 0, 2, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 1], [1, 0, 2, 2, 0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 2, 1, 2, 2, 0, 2, 0, 2, 1, 2, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 1, 0, 0, 1, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 1, 0, 0, 2, 0, 0, 2, 2, 0, 1, 2, 2, 2, 0, 0, 0, 1], [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 2, 2, 2, 0, 0, 1, 0, 2, 2, 2, 2, 1, 0, 0, 2, 0, 2, 1, 1, 2, 1, 2, 1, 1, 1, 0, 0, 0, 1], [0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 2, 0, 1, 1, 2, 1, 0, 0, 2, 0, 1, 2, 2, 1, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 1]]

private lemma d5_r7_koszul_rank_ge :
    ∃ rep : Fin 24 → Fin 2 → Fin 8, 60 ≤ (koszulPsi (d5ProjSlices ℂ 7 rep)).rank :=
  rank_ge_of_lu_mod3 d5Reps7 d5Rows7 d5Cols7 d5Lrows7 d5Ucols7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma d5_r8_koszul_rank_ge :
    ∃ rep : Fin 30 → Fin 2 → Fin 9, 48 ≤ (koszulPsi (d5ProjSlices ℂ 8 rep)).rank :=
  rank_ge_of_lu_mod3 d5Reps8 d5Rows8 d5Cols8 d5Lrows8 d5Ucols8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma le_of_two_mul_le_enat {n : ℕ} {x : ℕ∞} (h : ((2 * n : ℕ) : ℕ∞) ≤ 2 * x) :
    (n : ℕ∞) ≤ x := by
  by_cases hx : x = ⊤
  · simp [hx]
  · lift x to ℕ using hx with m
    have hnat : 2 * n ≤ 2 * m := by exact_mod_cast h
    exact_mod_cast (show n ≤ m by omega)

/-- Theorem `thm:nonmonotone` (certified strict non-monotonicity of border rank in `d = 5`):
`bR_ℂ(T_{5, 7}) ≥ 30 > 24 = bR_ℂ(T_{5, 8}) = bR_ℝ(T_{5, 8}) = bR_{S,ℂ}(T_{5, 8}) = bR_{S,ℝ}(T_{5, 8})`. -/
theorem d5_nonmonotone :
    (30 : ℕ∞) ≤ borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 5 7) ∧
    borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 5 8) = 24 ∧
    borderRank ℝ (ballTensor ℝ 5 8) = 24 ∧
    symBorderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 5 8) = 24 ∧
    symBorderRank ℝ (ballTensor ℝ 5 8) = 24 ∧
    borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 5 8) <
      borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 5 7) := by
  have hlb7 : (30 : ℕ∞) ≤ borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 5 7) := by
    obtain ⟨rep, hrank⟩ := d5_r7_koszul_rank_ge
    refine le_of_two_mul_le_enat (le_trans ?_ (koszulPsi_d5Proj_le_two_mul_borderRank 7 rep))
    exact_mod_cast hrank
  have hlb8 : (24 : ℕ∞) ≤ borderRank ℂ (Complex.ofReal ∘ ballTensor ℝ 5 8) := by
    obtain ⟨rep, hrank⟩ := d5_r8_koszul_rank_ge
    refine le_of_two_mul_le_enat (le_trans ?_ (koszulPsi_d5Proj_le_two_mul_borderRank 8 rep))
    exact_mod_cast hrank
  have hub8 : symBorderRank ℝ (ballTensor ℝ 5 8) ≤ 24 := by
    have h := (d5_borderRank_ub.2.2.2.2 3 (by decide)).2
    simpa using h
  have ⟨h8c, h8r, h8sc, h8sr⟩ := border_chain_eq hlb8 hub8
  refine ⟨hlb7, h8c, h8r, h8sc, h8sr, ?_⟩
  rw [h8c]
  exact lt_of_lt_of_le (by exact_mod_cast (by decide : 24 < 30)) hlb7

end NonMonotoneD5

end LatticeBall
