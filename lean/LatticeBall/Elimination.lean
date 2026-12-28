import LatticeBall.Basic
import LatticeBall.Squares
import Mathlib.LinearAlgebra.Lagrange

/-! Substitution bounds on the nonnegative orthant. -/
namespace LatticeBall
open Finset
noncomputable section
variable {F : Type*} [Field F] {d R : ℕ}

abbrev Grid {d : ℕ} (u : Fin d → ℕ) := (i : Fin d) → Fin (u i + 1)

def shrink (u : Fin d → ℕ) (i : Fin d) (j : Fin d) := if j = i then u j - 1 else u j

def shrinkCast {u : Fin d → ℕ} {i : Fin d} (x : Grid (shrink u i)) : Grid u :=
  fun j => ⟨(x j).val, by have := (x j).isLt; unfold shrink at this; split at this <;> omega⟩

lemma optimalCP {ι : Fin d → Type*} [∀ i, Fintype (ι i)] (A : ((i : Fin d) → ι i) → F) :
    ∃ r : ℕ, cpRank F A = r ∧ HasCPRankLe r A := by
  have h := ENat.natCast_toNat (cpRank_lt_top F A).ne
  exact ⟨_, h.symm, cpRank_le_iff_hasCPRankLe.mp h.ge⟩

lemma cpRank_finset {ι : Fin d → Type*} {α : Type*} (s : Finset α)
    (w : α → F) (v : α → (i : Fin d) → ι i → F) (A : ((i : Fin d) → ι i) → F)
    (h : ∀ x, A x = ∑ a ∈ s, w a * ∏ j, v a j (x j)) : cpRank F A ≤ s.card := by
  let e := s.equivFin.symm
  apply cpRank_le_iff_hasCPRankLe.mpr
  refine ⟨fun a => w (e a), fun a => v (e a), fun x => ?_⟩
  rw [h, ← s.sum_attach]
  exact (Equiv.sum_comp e (fun a => w a.val * ∏ j, v a.val j (x j))).symm

theorem dec_elim {u : Fin d → ℕ} (hu : ∀ j, u j ≤ R) {B : Grid u → F}
    (hB : HasBoundaryInvariant R u B) (i : Fin d) (hi : 1 ≤ u i)
    (hy : ∃ y : Grid u, ∑ j ∈ univ.erase i, (y j).val ^ 2 = R ^ 2 - u i ^ 2) :
    ∃ C : Grid (shrink u i) → F, HasBoundaryInvariant R (shrink u i) C ∧
      1 + cpRank F C ≤ cpRank F B ∧ (u i = R → ∀ x : Grid (shrink u i),
        2 ≤ (univ.filter fun j => (x j).val ≠ 0).card → C x = B (shrinkCast x)) := by
  classical
  let t := Fin.last (u i)
  let top (x : Grid u) := Function.update x i t
  have norm (x : Grid u) : ∑ j, (top x j).val ^ 2 =
      u i ^ 2 + ∑ j ∈ univ.erase i, (x j).val ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [top, Function.update_self, t, Fin.val_last]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  obtain ⟨y, hy⟩ := hy
  obtain ⟨r, hr, w, v, hv⟩ := optimalCP B
  have hn := hB.1 (top y) (by rw [norm, hy, Nat.add_sub_of_le (Nat.pow_le_pow_left (hu i) 2)])
  obtain ⟨a, ha⟩ : ∃ a, v a i t ≠ 0 := by
    by_contra! h
    apply hn
    rw [hv]
    exact sum_eq_zero fun l _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [top, h]))
  let c (z : Fin (u i + 1)) := v a i z / v a i t
  let f (l : Fin r) := Function.update (v l) i (fun z => v l i z - c z * v l i t)
  let C (x : Grid (shrink u i)) := B (shrinkCast x) - c (shrinkCast x i) * B (top (shrinkCast x))
  have eqn (x : Grid (shrink u i)) (h : R^2 < ∑ j, (top (shrinkCast x) j).val ^ 2) :
      C x = B (shrinkCast x) := by simp [C, hB.2 _ h]
  have same (x : Grid (shrink u i)) (h : R^2 ≤ ∑ j, (x j).val ^ 2) : C x = B (shrinkCast x) := by
    apply eqn
    rw [norm]
    rw [← add_sum_erase _ _ (mem_univ i)] at h
    apply lt_of_le_of_lt h
    apply Nat.add_lt_add_right
    apply Nat.pow_lt_pow_left _ (by decide)
    have := (x i).isLt
    simp [shrink] at this
    omega
  refine ⟨C, ⟨fun x h => (same x h.ge).symm ▸ hB.1 (shrinkCast x) h,
    fun x h => (same x h.le).trans (hB.2 _ h)⟩, ?_, ?_⟩
  · let g (l : Fin r) (j : Fin d) (z : Fin (shrink u i j + 1)) :=
      f l j ⟨z.val, by have := z.isLt; unfold shrink at this; split at this <;> omega⟩
    have bound := cpRank_finset (univ.erase a) w g C (by
      intro x
      let z : Grid u := shrinkCast x
      change B z - c (z i) * B (top z) = ∑ l ∈ univ.erase a, w l * ∏ j, f l j (z j)
      have zero : w a * ∏ j, f a j (z j) = 0 := mul_eq_zero_of_right _
        (prod_eq_zero (mem_univ i) (by simp [f, c, div_mul_cancel₀ _ ha]))
      trans ∑ l, w l * ∏ j, f l j (z j)
      swap
      · rw [← add_sum_erase _ _ (mem_univ a), zero, zero_add]
      rw [hv, hv, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro l _
      have p : ∏ j ∈ univ.erase i, f l j (z j) = ∏ j ∈ univ.erase i, v l j (z j) :=
        prod_congr rfl fun j hj => by simp [f, (mem_erase.mp hj).1]
      have q : ∏ j ∈ univ.erase i, v l j (top z j) = ∏ j ∈ univ.erase i, v l j (z j) :=
        prod_congr rfl fun j hj => by simp [top, (mem_erase.mp hj).1]
      rw [← mul_prod_erase _ (fun j => v l j (z j)) (mem_univ i),
        ← mul_prod_erase _ (fun j => v l j (top z j)) (mem_univ i),
        ← mul_prod_erase _ (fun j => f l j (z j)) (mem_univ i), p, q]
      simp only [f, top, Function.update_self]
      ring)
    rw [hr]
    refine (add_le_add_right bound 1).trans ?_
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    exact_mod_cast (show 1 + (r - 1) ≤ r by have := a.isLt; omega)
  · intro hiR x hx
    apply eqn
    rw [norm, hiR]
    apply Nat.lt_add_of_pos_right
    obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card
      (show ( {i} : Finset (Fin d)).card < (univ.filter fun j => (x j).val ≠ 0).card by simp only [card_singleton]; omega)
    exact lt_of_lt_of_le (pow_pos (Nat.pos_of_ne_zero (mem_filter.mp hj).2) 2)
      (single_le_sum (f := fun j => (x j).val ^ 2) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨by simpa using hj', mem_univ _⟩))

/- Pivot on the largest remaining positive level. The surviving slices change
only below their respective boundaries. -/
lemma pivot_levels {α β γ : Type*} (N : ℕ) (n : α → ℕ) (m : β → ℕ)
    (z : β) (hz : m z = 0) (P : Finset β) (hp : ∀ p ∈ P, 0 < m p)
    (hinj : Set.InjOn m P) (hy : ∀ p ∈ P, ∃ y, n y + m p = N)
    (S : Finset γ) (v : γ → α → F) (w : γ → β → F)
    (h : ∀ p ∈ P, ∀ y, N ≤ n y + m p →
      ((∑ a ∈ S, w a p * v a y) ≠ 0 ↔ n y + m p = N)) :
    ∃ (T : Finset γ) (c : γ → F), P.card + T.card ≤ S.card ∧
      ∀ y, N ≤ n y → ∑ a ∈ T, c a * v a y = ∑ a ∈ S, w a z * v a y := by
  classical
  induction P using Finset.strongInductionOn generalizing S w with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with he | he
    · subst P; exact ⟨S, fun a => w a z, by simp, fun _ _ => rfl⟩
    obtain ⟨p, hP, hmax⟩ := P.exists_max_image m he
    obtain ⟨x, hx⟩ := hy p hP
    have hne := (h p hP x hx.ge).mpr hx
    obtain ⟨a, ha, hw⟩ : ∃ a ∈ S, w a p ≠ 0 := by
      by_contra! bad
      exact hne (sum_eq_zero fun b hb => by rw [bad b hb, zero_mul])
    let W (b : γ) (q : β) := w b q - w a q / w a p * w b p
    have same (q : β) (hq : m q < m p) (y : α) (hy' : N ≤ n y + m q) :
        ∑ b ∈ S.erase a, W b q * v b y = ∑ b ∈ S, w b q * v b y := by
      have heq : ∑ b ∈ S, w b p * v b y = 0 := by
        by_contra hn
        have := (h p hP y (by omega)).mp hn
        omega
      trans ∑ b ∈ S, W b q * v b y
      · rw [← add_sum_erase S _ ha]; simp [W, div_mul_cancel₀ _ hw]
      · simp only [W, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, heq, mul_zero, sub_zero]
    have sub := erase_subset a S
    have ps := erase_subset p P
    obtain ⟨T, c, hc, ht⟩ := ih (P.erase p) (erase_ssubset hP)
      (fun q hq => hp q (ps hq)) (hinj.mono ps) (fun q hq => hy q (ps hq)) (S.erase a) W (by
        intro q hq y hy'
        have lt := lt_of_le_of_ne (hmax q (ps hq)) (fun e => (mem_erase.mp hq).1 (hinj (ps hq) hP e))
        rw [same q lt y hy']; exact h q (ps hq) y hy')
    refine ⟨T, c, ?_, fun y hy' => (ht y hy').trans (same z (by rw [hz]; exact hp p hP) y (by omega))⟩
    have := card_erase_add_one hP
    have := card_erase_add_one ha
    omega

def gridNorm {u : Fin d → ℕ} (x : Grid u) := ∑ j, (x j).val ^ 2

theorem block_elim_cp {b : ℕ} {u : Fin (d+b) → ℕ} {B : Grid u → F}
    (hB : HasBoundaryInvariant R u B)
    (P : Finset (Grid (fun j => u (Fin.natAdd d j)))) (hz : 0 ∈ P)
    (hinj : Set.InjOn (gridNorm (u := fun j => u (Fin.natAdd d j))) P)
    (hy : ∀ p ∈ P, ∃ y : Grid (fun j => u (Fin.castAdd b j)), gridNorm y + gridNorm p = R^2) :
    ∃ C : Grid (fun j => u (Fin.castAdd b j)) → F,
      HasBoundaryInvariant R _ C ∧ ((↑(P.card - 1) : ℕ∞) + cpRank F C ≤ cpRank F B) := by
  classical
  obtain ⟨r, hr, w, v, hv⟩ := optimalCP B
  let V := Grid (fun j => u (Fin.castAdd b j))
  let U := Grid (fun j => u (Fin.natAdd d j))
  let f (l : Fin r) (y : V) := ∏ j, v l (Fin.castAdd b j) (y j)
  let g (l : Fin r) (p : U) := w l * ∏ j, v l (Fin.natAdd d j) (p j)
  have inv (p : U) (y : V) (hle : R^2 ≤ gridNorm y + gridNorm p) :
      (∑ l, g l p * f l y) ≠ 0 ↔ gridNorm y + gridNorm p = R^2 := by
    let x : Grid u := Fin.addCases y p
    have hn : ∑ j, (x j).val ^ 2 = gridNorm y + gridNorm p := by
      simp [Fin.sum_univ_add, x, gridNorm]
    have he : B x = ∑ l, g l p * f l y := by
      rw [hv]; apply sum_congr rfl; intro l _
      simp [Fin.prod_univ_add, f, g, x]; ring
    rw [← he]
    exact ⟨fun h => by by_contra e; exact h (hB.2 x (by omega)), fun h => hB.1 x (hn.trans h)⟩
  have zero : gridNorm (0 : U) = 0 := sum_eq_zero fun _ _ => rfl
  obtain ⟨T,c,hc,ht⟩ := pivot_levels (R^2) (gridNorm (u := fun j => u (Fin.castAdd b j)))
    (gridNorm (u := fun j => u (Fin.natAdd d j))) (0 : U) zero (P.erase 0) (fun p hp => Nat.pos_of_ne_zero fun e =>
      (mem_erase.mp hp).1 (hinj (mem_erase.mp hp).2 hz (e.trans zero.symm)))
    (hinj.mono (erase_subset _ _)) (fun p hp => hy p (mem_erase.mp hp).2) univ f g (fun p _ => inv p)
  let C (y : V) := ∑ l ∈ T, c l * f l y
  have eq (y : V) (h : R^2 ≤ gridNorm y) : C y ≠ 0 ↔ gridNorm y = R^2 := by
    unfold C; rw [ht y h, inv _ _ (by omega), zero, add_zero]
  refine ⟨C, ⟨fun y h => (eq y h.ge).mpr h, fun y h => by
    by_contra hn; exact h.ne ((eq y h.le).mp hn).symm⟩, ?_⟩
  have hC := cpRank_finset T c (fun l j => v l (Fin.castAdd b j)) C (fun _ => rfl)
  rw [hr]
  rw [card_erase_of_mem hz, card_univ, Fintype.card_fin] at hc
  exact (add_le_add le_rfl hC).trans (by exact_mod_cast hc)

theorem superlinear_filling (F : Type*) [Field F] (n : ℕ) (_hn : 1 ≤ n) :
    ∃ A : (Fin (2*n) → Box 3) → F, IsBoundaryNonzero A ∧
      (↑(n.choose 2) : ℕ∞) ≤ cpRank F A := by
  classical
  rw [two_mul]
  let S := powersetCard 2 (univ : Finset (Fin n))
  let v (s : S) (j : Fin n) : Box 3 := Box.ofFin (if j ∈ s.val then 1 else 0)
  have norm (s : S) : ∑ j, (v s j).val ^ 2 = (2 : ℤ) := by
    have hc := (mem_powersetCard.mp s.property).2
    simp [v, apply_ite, hc]
  have inj : Function.Injective v := by
    intro s t h
    apply Subtype.ext; ext j
    have e := Box.ofFin_injective (congrFun h j)
    by_cases hs : j ∈ s.val <;> by_cases ht : j ∈ t.val <;> simp [hs, ht] at e ⊢
  let A (x : Fin (n+n) → Box 3) : F :=
    if ∑ j, (x j).val^2 = (3:ℤ)^2 then 1 else
    if ∑ j, (x j).val^2 = (4:ℤ) ∧ (fun j => x (Fin.castAdd n j)) = (fun j => x (Fin.natAdd n j)) then 1 else 0
  refine ⟨A, ⟨fun x hx => by simp [A, hx], fun x hx => by
    norm_num at hx; simp [A, show ∑ j, (x j).val ^ 2 ≠ 9 by omega,
      show ∑ j, (x j).val ^ 2 ≠ 4 by omega]⟩, ?_⟩
  have val (s t : S) : A (Fin.append (v s) (v t)) = if s = t then 1 else 0 := by
    simp only [A, Fin.sum_univ_add, Fin.append_left, Fin.append_right, norm, inj.eq_iff]; norm_num
  obtain ⟨r, hr, w, f, hf⟩ := optimalCP A
  let L : Matrix S (Fin r) F := fun s a => w a * ∏ j, f a (Fin.castAdd n j) (v s j)
  let M : Matrix (Fin r) S F := fun a t => ∏ j, f a (Fin.natAdd n j) (v t j)
  have he : L * M = 1 := by
    ext s t
    rw [Matrix.mul_apply, Matrix.one_apply, ← val, hf]
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, L, M, mul_assoc]
  have h := Matrix.rank_mul_le_left L M
  rw [he, Matrix.rank_one] at h
  have bound := h.trans L.rank_le_card_width
  simp [S] at bound
  rw [hr]; exact_mod_cast bound

def subGrid {u t : Fin d → ℕ} (h : t ≤ u) (x : Grid t) : Grid u :=
  fun j => ⟨(x j).val, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ (x j).isLt) (h j))⟩

lemma shrink_to {u t : Fin d → ℕ} (hu : ∀ i, u i ≤ R) (htu : t ≤ u)
    (hy : ∀ i, ∀ a, t i < a → a ≤ u i → ∃ y : Grid t,
      ∑ j ∈ univ.erase i, (y j).val ^ 2 = R ^ 2 - a ^ 2)
    {B : Grid u → F} (hB : HasBoundaryInvariant R u B) :
    ∃ C : Grid t → F, HasBoundaryInvariant R t C ∧
      (↑(∑ i, (u i - t i)) : ℕ∞) + cpRank F C ≤ cpRank F B ∧
      ((∀ i, R - 1 ≤ t i) → ∀ x : Grid t, 2 ≤ (univ.filter fun j => (x j).val ≠ 0).card →
        C x = B (subGrid htu x)) := by
  classical
  by_cases he : u = t
  · subst u; exact ⟨B, hB, by simp, fun _ _ _ => rfl⟩
  obtain ⟨i,hi⟩ : ∃ i, t i < u i := by
    by_contra! h; exact he (le_antisymm h htu)
  have le : shrink u i ≤ u := by intro j; unfold shrink; split; exact Nat.sub_le _ _; exact le_rfl
  have lo : t ≤ shrink u i := by
    intro j; unfold shrink; split
    · subst j; exact Nat.le_sub_one_of_lt hi
    · exact htu j
  have gain : ∑ j, (u j - t j) = (∑ j, (shrink u i j - t j)) + 1 := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => shrink u i j - t j) (mem_univ i)]
    have e : ∑ j ∈ univ.erase i, (shrink u i j - t j) = ∑ j ∈ univ.erase i, (u j - t j) :=
      sum_congr rfl fun j hj => by simp [shrink, (mem_erase.mp hj).1]
    rw [e]; simp only [shrink, if_true]; omega
  obtain ⟨y,hy'⟩ := hy i _ hi le_rfl
  obtain ⟨B',hb',hb,heq⟩ := dec_elim hu hB i (by omega) ⟨subGrid htu y, hy'⟩
  obtain ⟨C,hC,hc,hh⟩ := shrink_to (fun j => le_trans (le j) (hu j)) lo
    (fun j a l h => hy j a l (le_trans h (le j))) hb'
  refine ⟨C,hC,?_,fun h x hx => (hh h x hx).trans (heq (by have := h i; have := hu i; omega) _ hx)⟩
  rw [gain, Nat.cast_add, Nat.cast_one, add_comm _ 1, add_assoc]
  exact (add_le_add le_rfl hc).trans hb
termination_by ∑ i, (u i - t i)
decreasing_by omega

theorem eliminate_tips {A : (Fin d → Box R) → F} (hA : IsBoundaryNonzero A) (hR : 1 ≤ R) :
    ∃ B : Grid (fun _ : Fin d => R-1) → F, HasBoundaryInvariant R _ B ∧
      (↑d : ℕ∞) + cpRank F B ≤ cpRank F A ∧
      ∀ x : Grid (fun _ : Fin d => R-1), 2 ≤ (univ.filter fun j => (x j).val ≠ 0).card →
        B x = A (fun j => Box.ofFin ⟨(x j).val, by have h : (x j).val < R-1+1 := (x j).isLt; omega⟩) := by
  obtain ⟨B,hB,hc,he⟩ := shrink_to (fun _ => le_rfl) (t := fun _ => R-1)
    (fun _ => Nat.sub_le _ _) (by
      intro i a l h
      have e : a = R := by omega
      refine ⟨fun _ => 0, by simp [e]⟩) hA.restrict_hasBoundaryInvariant
  simp [show R - (R-1) = 1 by omega] at hc
  exact ⟨B,hB,hc.trans (cpRank_restrictAxes_le F (fun _ => Box.ofFin) A), he (fun _ => le_rfl)⟩

lemma cpRank_one_of_entry {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    {B : ((i : Fin d) → ι i) → F} {x} (h : B x ≠ 0) : 1 ≤ cpRank F B := by
  obtain ⟨r,hr,w,v,hv⟩ := optimalCP B
  rw [hr]; cases r with
  | zero => exact (h (by simp [hv])).elim
  | succ r => exact_mod_cast Nat.succ_pos r

theorem r2_fullSupport_lb {A : (Fin d → Box 2) → F} (hd : d = 2 ∨ d = 3) (hA : IsFullSupport A) :
    (↑(d+1) : ℕ∞) ≤ cpRank F A := by
  obtain ⟨B,_,hc,he⟩ := eliminate_tips hA.isBoundaryNonzero (by decide)
  let x : Grid (fun _ : Fin d => 2-1) := fun _ => 1
  have hn : B x ≠ 0 := by
    rw [he x (by simp [x]; omega)]
    apply hA.1; simp [x]; omega
  rw [Nat.cast_add, Nat.cast_one]
  exact (add_le_add le_rfl (cpRank_one_of_entry hn)).trans hc

theorem r2_boundaryNonzero_lb {A : (Fin d → Box 2) → F} (hd : 4 ≤ d) (hA : IsBoundaryNonzero A) :
    (↑(2*d-3) : ℕ∞) ≤ cpRank F A := by
  obtain ⟨B,hB,hc,_⟩ := eliminate_tips hA (by decide)
  let t (j : Fin d) := if j.val < 4 then 1 else 0
  have ht : t ≤ (fun _ => 2-1) := by intro j; change t j ≤ (1 : ℕ); simp [t]; split <;> omega
  have witness (k : ℕ) (hk : k ≤ 4) : ∃ x : Grid t, gridNorm x = k ∧ ∀ j, 4 ≤ j.val → (x j).val = 0 := by
    let x : Grid t := fun j => ⟨if j.val < k then 1 else 0, by simp only [t]; split_ifs <;> omega⟩
    refine ⟨x, ?_, fun j h => by simp [x, show ¬ j.val < k by omega]⟩
    simpa [gridNorm, x, ite_pow, cutSet] using card_cutSet (d := d) (k := k) (by omega)
  obtain ⟨C,hC,hl,_⟩ := shrink_to (fun _ => by decide) ht (by
    intro i a l h
    have hi : 4 ≤ i.val := by unfold t at l; split at l <;> omega
    obtain ⟨y,hy,hz⟩ := witness 3 (by decide)
    refine ⟨y, ?_⟩
    unfold gridNorm at hy; rw [← add_sum_erase _ _ (mem_univ i), hz i hi] at hy
    rw [show a = 1 by omega]; simpa using hy) hB
  obtain ⟨x,hx,_⟩ := witness 4 le_rfl
  have h1 := cpRank_one_of_entry (hC.1 x hx)
  have s : ∑ j, (2-1-t j) = d-4 := by
    have e := card_cutSet (d := d) hd
    simp only [cutSet] at e
    have ht' : ∑ j, t j = 4 := by simpa [t] using e
    have add : ∑ j, (2-1-t j) + ∑ j, t j = d := by
      rw [← sum_add_distrib]; simp [show ∀ j, 2-1-t j+t j = 1 from fun j => Nat.sub_add_cancel (ht j)]
    omega
  rw [s] at hl
  refine le_trans ?_ (le_trans (add_le_add le_rfl (le_trans (add_le_add le_rfl h1) hl)) hc)
  exact_mod_cast (show 2*d-3 ≤ d + (d-4+1) by omega)

theorem r2_tipOnly_exact (F : Type*) [Field F] (hd : d = 2 ∨ d = 3) :
    ∃ A : (Fin d → Box 2) → F, IsBoundaryNonzero A ∧
      (∀ x, ∑ j, (x j).val ^ 2 < 4 → A x = 0) ∧ cpRank F A = d := by
  let A (x : Fin d → Box 2) := tipTensor F d 2 (Box.absFin ∘ x)
  have same (x : Fin d → Box 2) (h : (2:ℤ)^2 ≤ ∑ j, (x j).val ^ 2) : A x = ballTensor F d 2 x := by
    have bad : ¬ ∀ i, (Box.absFin (x i)).val < 2 := by
      intro h'
      have hh : ∑ j, (x j).val ^ 2 ≤ ∑ _ : Fin d, (1:ℤ) := by
        apply sum_le_sum; intro i _; rw [← Box.absFin_sq_cast]; have := h' i; nlinarith
      simp at hh; omega
    rw [← restrictSymAxes_absFin_redBallTensor, tip_split F (by decide : 1 ≤ 2)]
    simp only [restrictSymAxes, Pi.add_apply, redBallInterior, Function.comp_apply, bad, false_and, if_false, zero_add]; rfl
  have hb := ballTensor_isBoundaryNonzero F d 2
  have hA : IsBoundaryNonzero A :=
    ⟨fun x h => (same x h.ge).symm ▸ hb.1 x h, fun x h => (same x h.le).trans (hb.2 x h)⟩
  obtain ⟨_, _, hl, _⟩ := eliminate_tips hA (by decide)
  refine ⟨A, hA, ?_, le_antisymm ?_ (le_trans le_self_add hl)⟩
  · intro x hx
    apply sum_eq_zero
    intro i _
    apply if_neg
    rintro ⟨hi, _⟩
    have h := single_le_sum (s := univ) (f := fun j => (x j).val ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    rw [← Box.absFin_sq_cast, show (Box.absFin (x i)).val = 2 from hi] at h
    norm_num at h
    omega
  apply cpRank_le_iff_hasCPRankLe.mpr
  refine ⟨fun _ => 1, fun i j z => if (Box.absFin z).val = (if j = i then 2 else 0) then 1 else 0, ?_⟩
  intro x; apply sum_congr rfl; intro i _
  simp only [one_mul, Function.comp_apply]
  by_cases h : ∀ j, (Box.absFin (x j)).val = (if j = i then 2 else 0)
  · simp only [h, if_true, prod_const_one]; simp
  · have hn : ¬ ((Box.absFin (x i)).val = 2 ∧ ∀ j, j ≠ i → (Box.absFin (x j)).val = 0) := by
      rintro ⟨a,b⟩; apply h; intro j; split; subst j; exact a; exact b j ‹_›
    push Not at h; obtain ⟨j,hj⟩ := h
    rw [if_neg hn, prod_eq_zero (mem_univ j) (if_neg hj)]

theorem r2_tipOnly_ub (F : Type*) [Field F] (hd : d = 2 ∨ d = 3) :
    ∃ A : (Fin d → Box 2) → F, IsBoundaryNonzero A ∧ cpRank F A ≤ d := by
  obtain ⟨A, hA, _, he⟩ := r2_tipOnly_exact F hd
  exact ⟨A, hA, he.le⟩

section Moments
open Polynomial
variable {α : Type} [DecidableEq α]

def baryMoment (s : Finset α) (v : α → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ s, v i ^ k / ∏ j ∈ s.erase i, (v i - v j)

lemma bary_low {s : Finset α} {v : α → ℚ} (hv : Function.Injective v) {k : ℕ} (hk : k < s.card) :
    baryMoment s v k = if k = s.card - 1 then 1 else 0 := by
  have h := Lagrange.coeff_eq_sum (s := s) hv.injOn (P := X ^ k) (by simpa using hk)
  simpa [baryMoment, coeff_X_pow, eq_comm] using h.symm

lemma bary_step {s : Finset α} {v : α → ℚ} (hv : Function.Injective v) {a : α} (ha : a ∈ s) (k : ℕ) :
    baryMoment s v (k+1) = v a * baryMoment s v k + baryMoment (s.erase a) v k := by
  unfold baryMoment
  rw [← sub_eq_iff_eq_add', mul_sum, ← sum_sub_distrib, ← add_sum_erase s _ ha]
  simp only [pow_succ, mul_div_assoc', mul_comm (v a) (v a ^ k), sub_self, zero_add]
  apply sum_congr rfl; intro i hi
  have ne := (mem_erase.mp hi).1
  have hne := sub_ne_zero.mpr (hv.ne ne)
  rw [← mul_prod_erase (s.erase i) _ (mem_erase.mpr ⟨ne.symm, ha⟩), erase_right_comm]
  generalize ∏ j ∈ (s.erase a).erase i, (v i - v j) = b
  by_cases hb : b = 0
  · simp [hb]
  field_simp

lemma bary_first {s : Finset α} {v : α → ℚ} (hv : Function.Injective v) :
    baryMoment s v s.card = ∑ i ∈ s, v i := by
  induction s using Finset.induction_on with
  | empty => simp [baryMoment]
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, bary_step hv (mem_insert_self _ _), erase_insert ha,
      bary_low hv (by rw [card_insert_of_notMem ha]; omega), card_insert_of_notMem ha, ih]
    simp [ha]

lemma bary_second {s : Finset α} {v : α → ℚ} (hv : Function.Injective v) :
    2 * baryMoment s v (s.card+1) = (∑ i ∈ s, v i)^2 + ∑ i ∈ s, v i ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [baryMoment]
  | @insert a s ha ih =>
    rw [bary_step hv (mem_insert_self _ _), bary_first hv, erase_insert ha,
      card_insert_of_notMem ha, sum_insert ha, sum_insert ha]; linarith

end Moments

lemma zeroSumNodes (hd : 2 ≤ d) : ∃ v : Fin d → ℚ, Function.Injective v ∧
    (∀ i, v i ≠ 0) ∧ ∑ i, v i = 0 := by
  cases d with
  | zero => omega
  | succ m =>
    let a (i : Fin m) : ℚ := i.val + 1
    have pos (i) : 0 < a i := by unfold a; positivity
    have hp : 0 < ∑ i, a i := sum_pos (fun i _ => pos i) ⟨⟨0,by omega⟩, mem_univ _⟩
    refine ⟨Fin.cons (-∑ i, a i) a, ?_, ?_, by simp [Fin.sum_univ_succ]⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
      · simp
      · rename_i j; intro h; linarith [pos j]
      · rename_i i; intro h; linarith [pos i]
      · simp [a, Fin.ext_iff]
    · intro i; cases i using Fin.cases
      · simpa using hp.ne'
      · simpa using (pos _).ne'

lemma firstMomentWeights (hd : 2 ≤ d) : ∃ c s : Fin d → ℚ, ∀ k : ℕ, k ≤ d →
    ∑ i, c i * s i ^ k = if k = 1 then (d : ℚ)⁻¹ else 0 := by
  obtain ⟨v,hv,hn,hz⟩ := zeroSumNodes hd
  let b (i : Fin d) := ∏ j ∈ univ.erase i, (v i - v j)
  refine ⟨fun i => (d : ℚ)⁻¹ * (v i ^ d / b i), fun i => (v i)⁻¹, fun k hk => ?_⟩
  trans (d : ℚ)⁻¹ * baryMoment univ v (d-k)
  · rw [baryMoment, mul_sum]; apply sum_congr rfl; intro i _
    rw [pow_sub₀ _ (hn i) hk, inv_pow]; unfold b; ring
  · by_cases h : k = 0
    · subst k; have e := bary_first (s := univ) hv; simp [hz] at e; simp [e]
    · rw [bary_low hv (by simp; omega), card_univ, Fintype.card_fin]
      split_ifs <;> first | ring1 | omega

def tipForm (d : ℕ) (l : Fin (R+1) → F) (x : Fin d → Fin (R+1)) : F :=
  (d : F)⁻¹ * ∑ i, l (x i) * ∏ j ∈ univ.erase i, if x j = 0 then (1:F) else 0

theorem leftover_absorption [CharZero F] (hd : 2 ≤ d) (l : Fin (R+1) → F) :
    ∃ c s : Fin d → ℚ, ∀ x, tipForm d l x = ∑ i, (c i : F) *
      ∏ j, ((if x j = 0 then (1:F) else 0) + (s i : F) * l (x j)) := by
  obtain ⟨c,s,h⟩ := firstMomentWeights hd
  refine ⟨c,s,fun x => ?_⟩
  let e (j : Fin d) : F := if x j = 0 then 1 else 0
  let G (t : Finset (Fin d)) := (∏ j ∈ t, l (x j)) * ∏ j ∈ univ \ t, e j
  trans ∑ t ∈ (univ : Finset (Fin d)).powerset, if t.card = 1 then (d:F)⁻¹ * G t else 0
  · rw [← sum_filter, tipForm, mul_sum]
    refine sum_bij (fun i _ => {i}) (by simp) (by simp) ?_ ?_
    · intro t ht; obtain ⟨j,rfl⟩ := card_eq_one.mp (mem_filter.mp ht).2; exact ⟨j,mem_univ _,rfl⟩
    · intro i _; simp [G, e, sdiff_singleton_eq_erase]
  · symm
    simp_rw [add_comm (if _ then (1:F) else 0), prod_add, mul_sum]
    rw [sum_comm]; apply sum_congr rfl; intro t ht
    have hc : ∑ i, (c i : F) * (s i : F) ^ t.card = if t.card = 1 then (d:F)⁻¹ else 0 := by
      have he := congrArg (fun q : ℚ => (q : F)) (h t.card (by simpa using card_le_univ t))
      simpa [apply_ite] using he
    trans (∑ i, (c i : F) * (s i : F) ^ t.card) * G t
    · rw [sum_mul]; apply sum_congr rfl; intro i _
      simp only [prod_mul_distrib, prod_const, G, e]; ring
    rw [hc]; split <;> simp

theorem tipForm_waring [CharZero F] (hd : 2 ≤ d) (l : Fin (R+1) → F) :
    HasWaringRankLe d (tipForm d l) := by
  obtain ⟨c,s,h⟩ := leftover_absorption hd l
  exact ⟨fun i => c i, fun i z => (if z = 0 then 1 else 0) + (s i : F) * l z, h⟩

/- Reflect the first basis vector along (-S,1,...,m), where S is the
sum of the positive entries. Homogeneous coordinates also allow a zero node. -/
lemma unitNodes {m : ℕ} (hm : 1 ≤ m) : ∃ u : Fin m → ℚ, Function.Injective u ∧
    ∑ i, u i = 1 ∧ ∑ i, u i ^ 2 = 1 := by
  cases m with
  | zero => omega
  | succ n =>
    by_cases h : n = 0
    · subst n; exact ⟨fun _ => 1, fun i j _ => by omega, by simp, by simp⟩
    let a (i : Fin n) : ℚ := i.val + 1
    let S := ∑ i, a i
    let Q := ∑ i, a i ^ 2
    have pos (i) : 0 < a i := by unfold a; positivity
    have hs : 0 < S := sum_pos (fun i _ => pos i) ⟨⟨0,by omega⟩, mem_univ _⟩
    have hq : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
    have hle : Q ≤ S ^ 2 := by
      rw [sq]; unfold Q; conv_rhs => lhs; unfold S
      rw [sum_mul]; exact sum_le_sum fun i hi => by
        rw [sq]; exact mul_le_mul_of_nonneg_left (single_le_sum (f := a) (fun j _ => (pos j).le) hi) (pos i).le
    let c := 2*S / (S^2+Q)
    have hc : 0 < c := by unfold c; positivity
    have h0 : 1 - c*S ≤ 0 := by
      unfold c; rw [div_mul_eq_mul_div, sub_nonpos, le_div_iff₀ (by positivity)]; linarith
    refine ⟨Fin.cons (1-c*S) (fun i => c*a i), ?_, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
      · simp
      · rename_i j; intro e; linarith [mul_pos hc (pos j)]
      · rename_i i; intro e; linarith [mul_pos hc (pos i)]
      · simp [hc.ne', a, Fin.ext_iff]
    · simp [Fin.sum_univ_succ, ← mul_sum, S]
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_pow, ← mul_sum]
      change (1-c*S)^2 + c^2*Q = 1
      unfold c; field_simp; ring

def binaryPart (m d : ℕ) (u w : Fin m → ℚ) (x : Fin d → Fin 3) :=
  ∑ i, w i * ∏ j, if x j = 0 then u i else if x j = 1 then 1 else 0

lemma binaryMoments {m : ℕ} (hm : 1 ≤ m) : ∃ u w : Fin m → ℚ, ∀ k : ℕ, k ≤ m+1 →
    ∑ i, w i * u i ^ k = if m ≤ k+1 then 1 else 0 := by
  obtain ⟨u,hu,h1,h2⟩ := unitNodes hm
  refine ⟨u,fun i => (∏ j ∈ univ.erase i, (u i - u j))⁻¹,fun k hk => ?_⟩
  trans baryMoment univ u k
  · simp [baryMoment, div_eq_mul_inv, mul_comm]
  by_cases h : k < m
  · rw [bary_low hu (by simpa), card_univ, Fintype.card_fin]; split_ifs <;> first | rfl | omega
  have ha := bary_first (s := univ) hu
  have hb := bary_second (s := univ) hu
  simp only [card_univ, Fintype.card_fin, h1, h2] at ha hb
  rw [if_pos (by omega)]
  rcases show k = m ∨ k = m+1 by omega with rfl|rfl <;> linarith

lemma binaryPart_apply {m : ℕ} (u w : Fin m → ℚ) (x : Fin d → Fin 3) :
    binaryPart m d u w x = if ∀ i, x i ≠ 2 then
      ∑ i, w i * u i ^ (univ.filter fun j => x j = 0).card else 0 := by
  split
  · rename_i h
    apply sum_congr rfl; intro i _; congr 1
    rw [← prod_const, prod_filter]
    apply prod_congr rfl; intro j _; have := h j
    split_ifs <;> first | rfl | omega
  · rename_i h; push Not at h; obtain ⟨j,hj⟩ := h
    exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (by simp [hj]))

lemma binaryPart_matches {m : ℕ} (hm : m = max 1 (d-3)) {u w : Fin m → ℚ}
    (hmom : ∀ k : ℕ, k ≤ m+1 → ∑ i, w i * u i ^ k = if m ≤ k+1 then 1 else 0)
    (x : Fin d → Fin 3) (hx : 2 ≤ (univ.filter fun j => x j ≠ 0).card) :
    redBallTensor ℚ d 2 x = binaryPart m d u w x := by
  rw [binaryPart_apply, redBallTensor]
  have count : (univ.filter fun j => x j = 0).card + (univ.filter fun j => x j ≠ 0).card = d := by
    simpa using card_filter_add_card_filter_not (s := univ) (fun j => x j = 0)
  by_cases h : ∀ i, x i ≠ 2
  · have eq : ∑ i, (x i).val ^ 2 = (univ.filter fun j => x j ≠ 0).card := by
      trans ∑ j, if x j ≠ 0 then 1 else (0 : ℕ)
      · apply sum_congr rfl; intro i _; have := h i
        rcases show x i = 0 ∨ x i = 1 by omega with e|e <;> simp [e]
      rw [← sum_filter]; simp
    rw [if_pos h, eq, hmom _ (by omega)]; split_ifs <;> first | rfl | omega
  rw [if_neg h]; push Not at h; obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset (Fin d)).card < (univ.filter fun j => x j ≠ 0).card by rw [card_singleton]; omega)
  rw [← add_sum_erase _ _ (mem_univ i),hi,if_neg]
  have hp : 0 < ∑ j ∈ univ.erase i, (x j).val^2 :=
    lt_of_lt_of_le (pow_pos (show 0 < (x j).val by have := (mem_filter.mp hj).2; omega) 2)
      (single_le_sum (f := fun j => (x j).val^2) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨by simpa using ne,mem_univ _⟩))
  change ¬ 2^2 + _ ≤ (2:ℕ)^2
  omega

lemma supported_tipForm (hd : 2 ≤ d) {T : (Fin d → Fin 3) → ℚ} (hs : IsSymmetric T)
    (hz : ∀ x, 2 ≤ (univ.filter fun j => x j ≠ 0).card → T x = 0) :
    ∃ l : Fin 3 → ℚ, T = tipForm (R := 2) d l := by
  let a : Fin d := ⟨0,by omega⟩
  let l (z : Fin 3) := if z = 0 then T 0 else (d:ℚ) * T (fun j => if j = a then z else 0)
  have dn : (d:ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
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
      have p : ∏ j ∈ univ.erase i, (if x j = 0 then (1:ℚ) else 0) = 1 :=
        prod_eq_one fun j hj => if_pos (hall j (mem_erase.mp hj).1)
      rw [p,mul_one, show l (x i) = (d:ℚ) * T x by simp [l,hi,e],inv_mul_cancel_left₀ dn]
    · push Not at hall; obtain ⟨j,hj,hx⟩ := hall
      have hh : ({i,j} : Finset (Fin d)) ⊆ univ.filter (fun k => x k ≠ 0) := by
        intro k hk; simp at hk; rcases hk with rfl|rfl <;> simp [*]
      rw [hz x (by simpa [hj.symm] using card_le_card hh), prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) (if_neg hx)]
      simp
  · intro j _ hj; rw [prod_eq_zero (mem_erase.mpr ⟨hj.symm, mem_univ i⟩) (if_neg hi),mul_zero]
  · simp

def r2Rank (d : ℕ) := if d = 1 then 1 else if d = 2 then 3 else if d = 3 then 4 else 2*d-3

theorem r2_rational_waring (hd : 1 ≤ d) : HasWaringRankLe (r2Rank d) (ballTensor ℚ d 2) := by
  by_cases h : d = 1
  · subst d; change HasWaringRankLe 1 _
    exact ⟨fun _ => 1,fun _ z => ballTensor ℚ 1 2 (fun _ => z),fun x => by
      simp [show (fun _ : Fin 1 => x 0) = x by ext j; fin_cases j; rfl]⟩
  let m := max 1 (d-3)
  obtain ⟨u,w,hw⟩ := binaryMoments (m := m) (by unfold m; omega)
  have hb : HasWaringRankLe m (binaryPart m d u w) :=
    ⟨w,fun i z => if z = 0 then u i else if z = 1 then 1 else 0,fun _ => rfl⟩
  obtain ⟨l,hl⟩ := supported_tipForm (d := d) (by omega) (T := redBallTensor ℚ d 2 - binaryPart m d u w)
    (fun σ x => by simp only [Pi.sub_apply, redBallTensor_isSymmetric ℚ d 2 σ x, hb.isSymmetric σ x])
    (fun x hx => sub_eq_zero.mpr (binaryPart_matches rfl hw x hx))
  rw [← restrictSymAxes_absFin_redBallTensor, show r2Rank d = m+d by unfold r2Rank m; split_ifs <;> omega]
  apply HasWaringRankLe.restrictSymAxes
  rw [show redBallTensor ℚ d 2 = binaryPart m d u w + tipForm d l by rw [← hl, add_sub_cancel]]
  exact hb.add (tipForm_waring (by omega) l)

theorem r2_exact_cp_waring (F : Type*) [Field F] [CharZero F] (hd : 1 ≤ d) :
    cpRank F (ballTensor F d 2) = r2Rank d ∧ waringRank F (ballTensor F d 2) = r2Rank d := by
  have ub : waringRank F (ballTensor F d 2) ≤ r2Rank d := by
    have e : (Rat.castHom F) ∘ ballTensor ℚ d 2 = ballTensor F d 2 := by
      ext x; simp [ballTensor,apply_ite]
    rw [← e]; exact ((r2_rational_waring hd).map _).waringRank_le
  have lb : (↑(r2Rank d) : ℕ∞) ≤ cpRank F (ballTensor F d 2) := by
    have h := ballTensor_isFullSupport F d 2
    by_cases h1 : d = 1
    · subst d; simp only [r2Rank, if_true, Nat.cast_one]
      exact cpRank_one_of_entry (h.1 (fun _ => Box.zero 2) (by simp [Box.zero]))
    by_cases h2 : d = 2 ∨ d = 3
    · rw [show r2Rank d = d+1 by unfold r2Rank; split_ifs <;> omega]; exact r2_fullSupport_lb h2 h
    rw [show r2Rank d = 2*d-3 by unfold r2Rank; split_ifs <;> omega]
    exact r2_boundaryNonzero_lb (by omega) h.isBoundaryNonzero
  have mid := cpRank_le_waringRank F (ballTensor F d 2)
  exact ⟨le_antisymm (mid.trans ub) lb,le_antisymm ub (lb.trans mid)⟩

theorem r2_exact_rat (hd : 1 ≤ d) : cpRank ℚ (ballTensor ℚ d 2) = r2Rank d ∧
    waringRank ℚ (ballTensor ℚ d 2) = r2Rank d := r2_exact_cp_waring ℚ hd
theorem r2_exact_real (hd : 1 ≤ d) : cpRank ℝ (ballTensor ℝ d 2) = r2Rank d ∧
    waringRank ℝ (ballTensor ℝ d 2) = r2Rank d := r2_exact_cp_waring ℝ hd
theorem r2_exact_complex (hd : 1 ≤ d) : cpRank ℂ (ballTensor ℂ d 2) = r2Rank d ∧
    waringRank ℂ (ballTensor ℂ d 2) = r2Rank d := r2_exact_cp_waring ℂ hd

end
end LatticeBall
