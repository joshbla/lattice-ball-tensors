import LatticeBall.Elimination
import Mathlib.Data.Fin.Tuple.Sort

/-! Three-axis substitution and the four endgames. -/
namespace LatticeBall
noncomputable section
open Finset Filter Asymptotics
open scoped Classical
variable {F : Type*} [Field F] {d b R n : ℕ}

def u2 (R : ℕ) := Nat.sqrt (R^2 / 2)
def u3 (R : ℕ) := Nat.sqrt (R^2 / 3)
def u4 (R : ℕ) := R/2
def deltaPow2 (R : ℕ) := if ∃ k : ℕ, R = 2^k then 1 else 0
def K3 (R : ℕ) := R^2 - gapCount (R^2) - deltaPow2 R + 2*R + 1 - u2 R - u3 R
def shortThree (R : ℕ) := (levelSet 3 R).filter (· ≤ R^2 - deltaPow2 R)
def pairs4 (R : ℕ) := (levelSet 2 R).filter fun a => 0 < a ∧ a < R^2 ∧ R^2-a ∈ sumSqSet 2
def pairs5 (R : ℕ) := (levelSet 2 R).filter fun a => a < R^2 ∧ R^2-a ∈ shortThree R
def E4 (R : ℕ) := 4 + (pairs4 R).card
def E5 (R : ℕ) := 5 + (R-1-u3 R) + (pairs5 R).card
def E6 (R : ℕ) := 6 + 2*(2*R-2-u2 R-u3 R) + (R^2+1-2*gapCount (R^2)-2*deltaPow2 R)
def E8 (R : ℕ) := R^2 + 6*R + 3 - 2*u2 R - 2*u3 R - 2*u4 R
def endgame (k R : ℕ) := if k = 4 then E4 R else if k = 5 then E5 R else if k = 6 then E6 R else E8 R

lemma sqrt_div_floor (R c : ℕ) (hc : 0 < c) :
    Nat.sqrt (R^2/c) = ⌊(R:ℝ)/Real.sqrt c⌋₊ := by
  apply eq_of_forall_le_iff
  intro k
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hc, Nat.le_floor_iff (by positivity),
    le_div_iff₀ (by positivity), ← sq_le_sq₀ (by positivity : (0:ℝ) ≤ k * Real.sqrt c) (by positivity), mul_pow,
    Real.sq_sqrt (by positivity)]
  norm_cast; rw [sq k]

theorem u2_floor (R : ℕ) : u2 R = ⌊(R:ℝ)/Real.sqrt 2⌋₊ := by
  simpa [u2] using sqrt_div_floor R 2 (by decide)
theorem u3_floor (R : ℕ) : u3 R = ⌊(R:ℝ)/Real.sqrt 3⌋₊ := by
  simpa [u3] using sqrt_div_floor R 3 (by decide)
theorem u4_floor (R : ℕ) : u4 R = ⌊(R:ℝ)/2⌋₊ := by
  apply eq_of_forall_le_iff; intro k
  rw [u4,Nat.le_div_iff_mul_le (by decide), Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity)]
  norm_cast

lemma thresholds (hR : 2 ≤ R) : u4 R ≤ u3 R ∧ u3 R ≤ u2 R ∧ u2 R ≤ R-1 := by
  unfold u2 u3 u4
  refine ⟨Nat.le_sqrt.mpr ?_, Nat.sqrt_le_sqrt (by omega), ?_⟩
  · rw [Nat.le_div_iff_mul_le (by decide)]; nlinarith [Nat.pow_le_pow_left (show 2*(R/2) ≤ R by omega) 2]
  · have h := Nat.sqrt_le (R^2/2)
    have hp : 0 < R^2 := by positivity
    have : Nat.sqrt (R^2/2) < R := by nlinarith [show R^2/2 < R^2 by omega]
    omega

theorem E8_ge (hR : 2 ≤ R) : R^2+9 ≤ E8 R := by
  have := thresholds hR; unfold E8; omega

lemma shortThree_zero (R : ℕ) : 0 ∈ shortThree R := by
  simp [shortThree]; exact ⟨fun _ => 0, by simp⟩

lemma shortThree_card (hR : 2 ≤ R) : (shortThree R).card = R^2+1-gapCount (R^2)-deltaPow2 R := by
  have hN : 0 < R^2 := by positivity
  have h : R^2 ∈ levelSet 3 R := mem_levelSet.mpr ⟨le_rfl, ![R,0,0], by simp [Fin.sum_univ_succ]⟩
  rw [← card_levelSet_three]
  unfold shortThree deltaPow2; split
  · have he : (levelSet 3 R).filter (· ≤ R^2-1) = (levelSet 3 R).erase (R^2) := by
      ext a; simp only [mem_filter, mem_erase, mem_levelSet]; constructor
      · rintro ⟨⟨l,m⟩,e⟩; exact ⟨by omega,l,m⟩
      · rintro ⟨e,l,m⟩; exact ⟨⟨l,m⟩,by omega⟩
    rw [he, card_erase_of_mem h]
  · rw [Nat.sub_zero, Nat.sub_zero, filter_true_of_mem (fun _ ha => (mem_levelSet.mp ha).1)]

lemma gap_delta_le (hR : 2 ≤ R) : gapCount (R^2) + deltaPow2 R ≤ R^2 := by
  have h := card_pos.mpr (show (shortThree R).Nonempty from ⟨0,shortThree_zero R⟩)
  rw [shortThree_card hR] at h; omega

theorem K3_two : K3 2 = 6 := by
  have h0 : gapCount 0 = 0 := by
    have h : ¬ IsGap 0 := (mem_sumSqSet_three_iff 0).mp ⟨fun _ => 0,by simp⟩
    simp [gapCount,gapSet,h]
  have hg : gapCount 4 = 0 := by rw [gapCount_rec, show 4/4 = 1 by decide, gapCount_rec 1, show 1/4 = 0 by decide,h0]
  have hd : deltaPow2 2 = 1 := if_pos ⟨1,rfl⟩
  have h2 : u2 2 = 1 := by unfold u2; norm_num
  have h3 : u3 2 = 1 := by unfold u3; norm_num
  unfold K3; rw [hd,show 2^2 = (4:ℕ) by decide,hg,h2,h3]

theorem K3_slope_asymptotic : (fun R : ℕ => (K3 R : ℝ)/3 -
    (5/18 * (R:ℝ)^2 + ((2-1/Real.sqrt 2-1/Real.sqrt 3)/3)*R)) =O[atTop]
    (fun R => Real.log R) := by
  let c := 1 + 1 / Real.log 4
  refine isBigO_iff.mpr ⟨c+2, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)] with R hR hl
  change 1 ≤ Real.log (R:ℝ) at hl
  have hg := gapCount_asymptotic (R^2) (by nlinarith)
  rw [Nat.cast_pow, Real.log_pow] at hg
  have hc : 0 ≤ c := by unfold c; positivity
  have hu := thresholds hR
  have hd : deltaPow2 R ≤ 1 := by unfold deltaPow2; split <;> decide
  have hd' : (deltaPow2 R : ℝ) ≤ 1 := by exact_mod_cast hd
  have hn : 0 ≤ (deltaPow2 R : ℝ) := by positivity
  have hs := gap_delta_le hR
  have he : (K3 R:ℝ) = (R:ℝ)^2 - gapCount (R^2) - deltaPow2 R + 2*R + 1 - u2 R - u3 R := by
    unfold K3; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
  rw [u2_floor,u3_floor] at he
  simp only [Real.norm_eq_abs, he, abs_of_pos (show 0 < Real.log (R:ℝ) by linarith)]
  have h2 := Nat.floor_le (by positivity : (0:ℝ) ≤ R / Real.sqrt 2)
  have h3 := Nat.floor_le (by positivity : (0:ℝ) ≤ R / Real.sqrt 3)
  have h2' := Nat.lt_floor_add_one ((R:ℝ)/Real.sqrt 2)
  have h3' := Nat.lt_floor_add_one ((R:ℝ)/Real.sqrt 3)
  have hcl := mul_le_mul_of_nonneg_left hl hc
  unfold c at *; norm_num at hg
  rw [abs_le] at hg ⊢
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

def Realizes (u : Fin d → ℕ) (n : ℕ) := ∃ x : Grid u, gridNorm x = n
def cap3 (R : ℕ) : Fin 3 → ℕ := ![R-1,u2 R,u3 R]
def cap4 (R : ℕ) : Fin 4 → ℕ := ![R-1,u2 R,u3 R,u4 R]

lemma sorted_roots (x : Fin d → ℕ) (hx : ∀ i, x i < R) (he : ∑ i, x i ^ 2 = n)
    (hn : n ≤ R^2) : ∃ y : Fin d → ℕ, (∑ i, y i ^ 2 = n) ∧ (∀ i, y i < R) ∧
      ∀ i, (i.val+1) * y i ^ 2 ≤ R^2 := by
  let e := Tuple.sort (fun i => OrderDual.toDual (x i))
  let y := x ∘ e
  have hs : Antitone y := Tuple.monotone_sort (fun i => OrderDual.toDual (x i))
  have eq : ∑ i, y i ^ 2 = n := (Equiv.sum_comp e (fun i => x i ^ 2)).trans he
  refine ⟨y,eq,fun i => hx _,fun i => ?_⟩
  calc
    _ = ∑ _j ∈ cutSet (d := d) (i.val+1), y i ^ 2 := by simp [card_cutSet i.isLt]
    _ ≤ ∑ j ∈ cutSet (d := d) (i.val+1), y j ^ 2 := sum_le_sum fun j hj =>
      Nat.pow_le_pow_left (hs (show j ≤ i from Nat.le_of_lt_succ (mem_filter.mp hj).2)) _
    _ ≤ ∑ j, y j ^ 2 := sum_le_sum_of_subset (subset_univ _)
    _ ≤ R^2 := eq.le.trans hn

lemma interior_roots (hn : n < R^2) (h : n ∈ sumSqSet d) :
    ∃ x : Fin d → ℕ, (∀ i, x i < R) ∧ ∑ i, x i ^ 2 = n := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x,fun i => ?_,hx⟩
  have hle := single_le_sum (f := fun j => x j ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact lt_of_not_ge fun h' => (Nat.pow_le_pow_left h' 2).not_gt (hle.trans_lt (hx.trans_lt hn))

lemma realizes_interior (hn : n < R^2) (h : n ∈ sumSqSet d) :
    Realizes (fun _ : Fin d => R-1) n := by
  obtain ⟨x,hx,he⟩ := interior_roots hn h
  exact ⟨fun i => ⟨x i,Nat.lt_succ_of_le (Nat.le_sub_one_of_lt (hx i))⟩,he⟩

lemma realizes_three (hR : 2 ≤ R) (h : n ∈ shortThree R) : Realizes (cap3 R) n := by
  obtain ⟨hn,hs⟩ := mem_filter.mp h
  obtain ⟨hle,hm⟩ := mem_levelSet.mp hn
  obtain ⟨x,hx,he⟩ : ∃ x : Fin 3 → ℕ, (∀ i, x i < R) ∧ ∑ i, x i ^ 2 = n := by
    rcases hle.eq_or_lt with rfl|lt
    · have hpow : ¬ ∃ k : ℕ, R = 2^k := by
        intro hp; rw [deltaPow2,if_pos hp] at hs; have : 0 < R^2 := by positivity
        omega
      obtain ⟨a,b,c,ha,hb,hc,h⟩ := (nonmax_three_squares_iff R hR).mpr hpow
      exact ⟨![a,b,c],by intro i; fin_cases i <;> assumption,by simpa [Fin.sum_univ_succ,add_assoc] using h⟩
    exact interior_roots lt hm
  obtain ⟨y,hy,hl,hb⟩ := sorted_roots x hx he hle
  have le (i : Fin 3) : y i ≤ cap3 R i := by
    have z := hb i
    fin_cases i
    · exact Nat.le_sub_one_of_lt (hl _)
    · apply Nat.le_sqrt.mpr; rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_comm,← sq]; exact z
    · apply Nat.le_sqrt.mpr; rw [Nat.le_div_iff_mul_le (by decide : 0 < 3),mul_comm,← sq]; exact z
  exact ⟨fun i => ⟨y i,Nat.lt_succ_of_le (le i)⟩,hy⟩

lemma realizes_four (hR : 2 ≤ R) (hn : n ≤ R^2) : Realizes (cap4 R) n := by
  obtain ⟨x,hx,he⟩ : ∃ x : Fin 4 → ℕ, (∀ i, x i < R) ∧ ∑ i, x i ^ 2 = n := by
    rcases hn.eq_or_lt with rfl|lt
    · obtain ⟨a,b,c,d,ha,hb,hc,hd,h⟩ := nonmax_four_squares R hR
      exact ⟨![a,b,c,d],by intro i; fin_cases i <;> assumption,by simpa [Fin.sum_univ_succ,add_assoc] using h⟩
    exact interior_roots lt (mem_sumSqSet_four n)
  obtain ⟨y,hy,hl,hb⟩ := sorted_roots x hx he hn
  have le (i : Fin 4) : y i ≤ cap4 R i := by
    have z := hb i
    fin_cases i
    · exact Nat.le_sub_one_of_lt (hl _)
    · apply Nat.le_sqrt.mpr; rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_comm,← sq]; exact z
    · apply Nat.le_sqrt.mpr; rw [Nat.le_div_iff_mul_le (by decide : 0 < 3),mul_comm,← sq]; exact z
    · change 4*y 3^2 ≤ R^2 at z
      change y 3 ≤ R/2; rw [Nat.le_div_iff_mul_le (by decide)]; nlinarith
  exact ⟨fun i => ⟨y i,Nat.lt_succ_of_le (le i)⟩,hy⟩

lemma Realizes.embed {u : Fin b → ℕ} {t : Fin d → ℕ} (h : Realizes u n)
    (f : Fin b → Fin d) (hf : Function.Injective f) (le : ∀ i, u i ≤ t (f i)) :
    ∃ x : Grid t, gridNorm x = n ∧ ∀ j, (∀ i, f i ≠ j) → (x j).val = 0 := by
  obtain ⟨y,hy⟩ := h
  let g := Function.extend f (fun i => (y i).val) (fun _ => 0)
  have eq (i) : g (f i) = (y i).val := hf.extend_apply _ _ _
  have hz (j) (hj : ∀ i, f i ≠ j) : g j = 0 := by simp [g,not_exists.mpr hj]
  have hle (j) : g j ≤ t j := by
    by_cases h : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := h; rw [eq]; exact (Nat.le_of_lt_succ (y i).isLt).trans (le i)
    · rw [hz j (not_exists.mp h)]; omega
  refine ⟨fun j => ⟨g j,Nat.lt_succ_of_le (hle j)⟩,?_,hz⟩
  change ∑ j, g j ^ 2 = n
  rw [← sum_subset (subset_univ (univ.image f)) (by
    intro j _ hj; simp only [mem_image,mem_univ,true_and,not_exists] at hj; simp [hz j hj]),sum_image hf.injOn]
  simp only [eq]; exact hy

lemma cap4_le (hR : 2 ≤ R) (j : Fin 4) : cap4 R j ≤ R-1 := by
  have := thresholds hR; fin_cases j <;> simp [cap4] <;> omega

lemma realizes_full (hd : 4 ≤ d) (hR : 2 ≤ R) (hn : n ≤ R^2) :
    Realizes (fun _ : Fin d => R-1) n := by
  obtain ⟨x,hx,_⟩ := (realizes_four hR hn).embed (t := fun _ : Fin d => R-1)
    (Fin.castLE hd) (Fin.castLE_injective hd) (cap4_le hR)
  exact ⟨x,hx⟩

def CanShrink (R : ℕ) (t : Fin d → ℕ) : Prop :=
  ∀ i, t i < R-1 → ∃ f : Fin 4 → Fin d, Function.Injective f ∧ (∀ j, f j ≠ i) ∧
    ∀ j, cap4 R j ≤ t (f j)

lemma reduce_caps (hR : 2 ≤ R) {t : Fin d → ℕ} (ht : ∀ i, t i ≤ R-1) (hs : CanShrink R t)
    {B : Grid (fun _ : Fin d => R-1) → F} (hB : HasBoundaryInvariant R _ B) :
    ∃ C : Grid t → F, HasBoundaryInvariant R t C ∧
      (↑(∑ i, (R-1-t i)) : ℕ∞) + cpRank F C ≤ cpRank F B := by
  obtain ⟨C,hC,hc,_⟩ := shrink_to (u := fun _ => R-1) (t := t) (fun _ => Nat.sub_le _ _) ht (by
    intro i a hl hu
    obtain ⟨f,hi,hf,he⟩ := hs i (hl.trans_le hu)
    obtain ⟨x,hx,hz⟩ := (realizes_four hR (Nat.sub_le (R^2) (a^2))).embed f hi he
    refine ⟨x,?_⟩
    unfold gridNorm at hx; rw [← add_sum_erase _ _ (mem_univ i),hz i hf] at hx; simpa using hx) hB
  exact ⟨C,hC,hc⟩

/- Shift the levels by one so that the pivot lemma counts the zero slice too. -/
lemma matched_levels {t : Fin (d+b) → ℕ} {B : Grid t → F} (hB : HasBoundaryInvariant R t B)
    (P : Finset ℕ) (hp : ∀ a ∈ P, a ≤ R^2 ∧ Realizes (fun j => t (Fin.castAdd b j)) a ∧
      Realizes (fun j => t (Fin.natAdd d j)) (R^2-a)) : (↑P.card : ℕ∞) ≤ cpRank F B := by
  obtain ⟨r,hr,w,v,hv⟩ := optimalCP B
  let V := Grid (fun j => t (Fin.castAdd b j))
  let U := Grid (fun j => t (Fin.natAdd d j))
  let y (a : ℕ) : V := if h : a ∈ P then (hp a h).2.1.choose else 0
  have hy (a) (ha : a ∈ P) : gridNorm (y a) = a := by
    rw [show y a = _ from dif_pos ha]; exact (hp a ha).2.1.choose_spec
  let f (l : Fin r) (x : U) := ∏ j, v l (Fin.natAdd d j) (x j)
  let g (l : Fin r) (a : ℕ) := w l * ∏ j, v l (Fin.castAdd b j) (y (a-1) j)
  obtain ⟨T,_,hc,_⟩ := pivot_levels (R^2+1) (gridNorm (u := fun j => t (Fin.natAdd d j)))
    id 0 rfl (P.image Nat.succ) (by simp) (Function.injective_id.injOn) (by
      intro a ham; obtain ⟨a,ha,rfl⟩ := mem_image.mp ham
      obtain ⟨le,_,x,hx⟩ := hp a ha; exact ⟨x,by simp only [id]; omega⟩) univ f g (by
    intro a ham x hle; obtain ⟨a,ha,rfl⟩ := mem_image.mp ham
    let z : Grid t := Fin.addCases (y a) x
    have hn : ∑ j, (z j).val ^ 2 = a + gridNorm x := by
      simp only [Fin.sum_univ_add,z,Fin.addCases_left,Fin.addCases_right]
      exact congrArg (· + gridNorm x) (hy a ha)
    have eq : B z = ∑ l, g l (a+1) * f l x := by
      rw [hv]; simp only [Fin.prod_univ_add,z,Fin.addCases_left,Fin.addCases_right,g,f,Nat.add_sub_cancel,mul_assoc]
    simp only [id] at hle ⊢
    rw [← eq]; exact ⟨fun h => by by_contra he; exact h (hB.2 z (by omega)),fun h => hB.1 z (by omega)⟩)
  rw [card_image_of_injective _ Nat.succ_injective,card_univ,Fintype.card_fin] at hc
  rw [hr]; exact_mod_cast (show P.card ≤ r by omega)

def pairs6 (R : ℕ) := (shortThree R).filter fun a => R^2-a ∈ shortThree R

lemma pairs6_card (hR : 2 ≤ R) : R^2+1-2*gapCount (R^2)-2*deltaPow2 R ≤ (pairs6 R).card := by
  let s := shortThree R
  let f (a : ℕ) := R^2-a
  have le (a) (ha : a ∈ s) := (mem_levelSet.mp (mem_filter.mp ha).1).1
  have inj : Set.InjOn f s := by
    intro a ha b hb e; have := le a ha; have := le b hb; unfold f at e; omega
  have sub : s ∩ s.image f ⊆ pairs6 R := by
    intro a ha; obtain ⟨h,h'⟩ := mem_inter.mp ha; obtain ⟨b,hb,rfl⟩ := mem_image.mp h'
    exact mem_filter.mpr ⟨h,by rw [show R^2-f b = b by unfold f; have := le b hb; omega]; exact hb⟩
  have hu : (s ∪ s.image f).card ≤ R^2+1 := by
    rw [← card_range (R^2+1)]; apply card_le_card; intro a ha; apply mem_range.mpr
    rcases mem_union.mp ha with h|h
    · exact Nat.lt_succ_of_le (le a h)
    obtain ⟨b,_,rfl⟩ := mem_image.mp h; unfold f; omega
  have h := card_union_add_card_inter s (s.image f)
  rw [card_image_of_injOn inj] at h
  have hc : s.card = _ := shortThree_card hR
  have := card_le_card sub; omega

def PostTipBound (F : Type*) [Field F] (R d L : ℕ) : Prop :=
  ∀ B : Grid (fun _ : Fin d => R-1) → F, HasBoundaryInvariant R _ B →
    (↑L : ℕ∞) ≤ (↑d : ℕ∞) + cpRank F B

lemma endgame_caps (hR : 2 ≤ R) (l : Fin d → ℕ) (r : Fin b → ℕ) (P : Finset ℕ)
    (ht : ∀ i, Fin.append l r i ≤ R-1) (hs : CanShrink R (Fin.append l r))
    (hp : ∀ a ∈ P, a ≤ R^2 ∧ Realizes l a ∧ Realizes r (R^2-a)) {L : ℕ}
    (hl : L ≤ d+b + ((∑ i, (R-1-l i)) + ∑ i, (R-1-r i)) + P.card) :
    PostTipBound F R (d+b) L := by
  intro B hB
  obtain ⟨C,hC,hc⟩ := reduce_caps hR ht hs hB
  have hm := matched_levels (d := d) (b := b) hC P (by
    simp only [Fin.append_left,Fin.append_right]; exact hp)
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right] at hc
  refine le_trans ?_ (add_le_add le_rfl ((add_le_add le_rfl hm).trans hc))
  exact_mod_cast (by omega : L ≤ d+b + ((∑ i, (R-1-l i)) + ∑ i, (R-1-r i) + P.card))

lemma post_four (_hR : 2 ≤ R) : PostTipBound F R 4 (E4 R) := by
  intro B hB
  have h := matched_levels (d := 2) (b := 2) hB (pairs4 R) (by
    intro a ha; obtain ⟨h,ha,hl,hr⟩ := mem_filter.mp ha
    exact ⟨hl.le,realizes_interior hl (mem_levelSet.mp h).2,realizes_interior (by omega) hr⟩)
  unfold E4; rw [Nat.cast_add]; exact add_le_add le_rfl h

def cap5 (R : ℕ) : Fin 3 → ℕ := ![R-1,R-1,u3 R]

lemma post_five (hR : 2 ≤ R) : PostTipBound F R 5 (E5 R) := by
  have hu := thresholds hR
  apply endgame_caps hR (fun _ : Fin 2 => R-1) (cap5 R) (pairs5 R)
  · intro i; fin_cases i <;> first | exact le_rfl | exact hu.2.1.trans hu.2.2
  · intro i hi
    refine ⟨Fin.castLE (by decide : 4 ≤ 2+3), Fin.castLE_injective _, ?_, ?_⟩
    · have e : i.val = 4 := by fin_cases i <;> first | rfl | exact (lt_irrefl _ hi).elim
      intro j he; have := congrArg Fin.val he; simp at this; omega
    · intro j; have h := cap4_le hR j; fin_cases j <;> exact h
  · intro a ha; obtain ⟨h,hl,hr⟩ := mem_filter.mp ha
    obtain ⟨x,hx⟩ := realizes_three hR hr
    have le : cap3 R ≤ cap5 R := by
      intro i; fin_cases i <;> first | exact le_rfl | exact hu.2.2
    exact ⟨hl.le,realizes_interior hl (mem_levelSet.mp h).2,subGrid le x,hx⟩
  · simp [E5,cap5,Fin.sum_univ_succ]

lemma shrink_six (hR : 2 ≤ R) : CanShrink R (Fin.append (cap3 R) (cap3 R)) := by
  have hu := thresholds hR
  intro i hi
  by_cases h : i.val < 3
  · refine ⟨![3,4,5,0], by decide, ?_, ?_⟩
    · have ne : i.val ≠ 0 := by
        intro he; have : i = 0 := Fin.ext he; subst i; exact lt_irrefl _ hi
      intro j; fin_cases j <;> simp <;> omega
    · intro j; fin_cases j <;> first | exact le_rfl | exact hu.1.trans (hu.2.1.trans hu.2.2)
  · refine ⟨![0,1,2,3], by decide, ?_, ?_⟩
    · have ne : i.val ≠ 3 := by
        intro he; have : i = 3 := Fin.ext he; subst i; exact lt_irrefl _ hi
      intro j; fin_cases j <;> simp <;> omega
    · intro j; fin_cases j <;> first | exact le_rfl | exact hu.1.trans (hu.2.1.trans hu.2.2)

lemma post_six (hR : 2 ≤ R) : PostTipBound F R 6 (E6 R) := by
  have hu := thresholds hR
  apply endgame_caps hR (cap3 R) (cap3 R) (pairs6 R) _ (shrink_six hR)
  · intro a ha; obtain ⟨h,hr⟩ := mem_filter.mp ha
    exact ⟨(mem_levelSet.mp (mem_filter.mp h).1).1,realizes_three hR h,realizes_three hR hr⟩
  · have := pairs6_card hR; simp [E6,cap3,Fin.sum_univ_succ]; omega
  · intro i; fin_cases i <;> first | exact le_rfl | exact hu.2.2 | exact hu.2.1.trans hu.2.2

lemma post_eight (hR : 2 ≤ R) : PostTipBound F R 8 (E8 R) := by
  have hu := thresholds hR
  apply endgame_caps hR (cap4 R) (cap4 R) (range (R^2+1))
  · intro i; cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> exact cap4_le hR _
  · intro i _; cases i using Fin.addCases with
    | left i =>
      refine ⟨Fin.natAdd 4, by decide, fun j => ?_, fun j => ?_⟩
      · intro he; have := congrArg Fin.val he; simp at this; omega
      · rw [Fin.append_right]
    | right i =>
      refine ⟨Fin.castAdd 4, by decide, fun j => ?_, fun j => ?_⟩
      · intro he; have := congrArg Fin.val he; simp at this; omega
      · rw [Fin.append_left]
  · intro a ha; have h := Nat.le_of_lt_succ (mem_range.mp ha)
    exact ⟨h,realizes_four hR h,realizes_four hR (Nat.sub_le _ _)⟩
  · simp [E8,cap4,Fin.sum_univ_succ]; omega

lemma peel_levels {t : Fin (d+b) → ℕ} {B : Grid t → F} (hB : HasBoundaryInvariant R t B)
    (hl : (fun j => t (Fin.castAdd b j)) = fun _ => R-1) (hd : 4 ≤ d) (hR : 2 ≤ R)
    (s : Finset ℕ) (hz : 0 ∈ s) (hs : ∀ a ∈ s, a ≤ R^2 ∧ Realizes (fun j => t (Fin.natAdd d j)) a) :
    ∃ C : Grid (fun _ : Fin d => R-1) → F, HasBoundaryInvariant R _ C ∧
      (↑(s.card-1) : ℕ∞) + cpRank F C ≤ cpRank F B := by
  let U := Grid (fun j => t (Fin.natAdd d j))
  let p (a : ℕ) : U := if ha : a ∈ s then (hs a ha).2.choose else 0
  have he (a) (ha : a ∈ s) : gridNorm (p a) = a := by
    rw [show p a = _ from dif_pos ha]; exact (hs a ha).2.choose_spec
  have h0 : p 0 = 0 := by
    funext j; apply Fin.ext
    have h := single_le_sum (f := fun i => (p 0 i).val^2) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h' : (p 0 j).val ^ 2 ≤ 0 := h.trans (he 0 hz).le
    change (p 0 j).val = 0; simpa using h'
  have inj : Set.InjOn p s := by
    intro a ha b hb e; exact (he a ha).symm.trans ((congrArg gridNorm e).trans (he b hb))
  have res := block_elim_cp (d := d) (b := b) hB (s.image p) (mem_image.mpr ⟨0,hz,h0⟩) (by
    intro x hx y hy e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [he a ha, he b hb] at e; rw [e]) (by
    intro x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [he a ha,hl]
    obtain ⟨y,hy⟩ := realizes_full hd hR (Nat.sub_le (R^2) a)
    exact ⟨y,by rw [hy,Nat.sub_add_cancel (hs a ha).1]⟩)
  rw [hl,card_image_of_injOn inj] at res
  exact res

lemma post_step (hd : 4 ≤ d) (hR : 2 ≤ R) {L : ℕ} (ih : PostTipBound F R d L) :
    PostTipBound F R (d+3) (K3 R + L) := by
  intro B hB
  let t := Fin.append (fun _ : Fin d => R-1) (cap3 R)
  have hu := thresholds hR
  have ht (i) : t i ≤ R-1 := by
    cases i using Fin.addCases with
    | left i => simp only [t,Fin.append_left,le_refl]
    | right i =>
      rw [show t (Fin.natAdd d i) = cap3 R i from Fin.append_right _ _ _]
      fin_cases i <;> first | exact le_rfl | exact hu.2.2 | exact hu.2.1.trans hu.2.2
  have hs : CanShrink R t := by
    intro i; cases i using Fin.addCases with
    | left i => simp [t,Fin.append_left]
    | right i =>
      intro _
      refine ⟨fun j => Fin.castAdd 3 (Fin.castLE hd j),
        (Fin.castAdd_injective _ _).comp (Fin.castLE_injective hd),fun j => ?_,fun j => ?_⟩
      · intro e; have := congrArg Fin.val e; simp at this; omega
      · simp only [t,Fin.append_left]; exact cap4_le hR _
  obtain ⟨C,hC,hc⟩ := reduce_caps hR ht hs hB
  obtain ⟨D,hD,hd'⟩ := peel_levels (d := d) (b := 3) hC (by simp only [t,Fin.append_left]) hd hR
    (shortThree R) (shortThree_zero R) (by
      simp only [t,Fin.append_right]
      exact fun a ha => ⟨(mem_levelSet.mp (mem_filter.mp ha).1).1,realizes_three hR ha⟩)
  have hg : ∑ i, (R-1-t i) = R-1-u2 R + (R-1-u3 R) := by
    rw [Fin.sum_univ_add]; simp only [t,Fin.append_left,Fin.append_right]
    simp [cap3,Fin.sum_univ_succ]
  rw [hg] at hc
  have hK : K3 R + d = d+3 + (R-1-u2 R + (R-1-u3 R) + ((shortThree R).card-1)) := by
    rw [shortThree_card hR]; have := gap_delta_le hR; unfold K3; omega
  rw [Nat.cast_add (K3 R)]
  refine (add_le_add le_rfl (ih D hD)).trans ?_
  rw [← add_assoc,← Nat.cast_add,hK,Nat.cast_add,Nat.cast_add _ ((shortThree R).card-1),add_assoc,add_assoc]
  exact add_le_add le_rfl ((add_le_add le_rfl hd').trans hc)

lemma post_iterate {k L : ℕ} (hk : 4 ≤ k) (hR : 2 ≤ R) (base : PostTipBound F R k L) (q : ℕ) :
    PostTipBound F R (k+3*q) (q*K3 R+L) := by
  induction q with
  | zero => simpa using base
  | succ q ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.succ_mul q (K3 R),add_comm (q*K3 R),add_assoc (K3 R)]
    exact post_step (by omega) hR ih

lemma PostTipBound.apply {L : ℕ} (h : PostTipBound F R d L) (hR : 2 ≤ R)
    {A : (Fin d → Box R) → F} (hA : IsBoundaryNonzero A) : (↑L : ℕ∞) ≤ cpRank F A := by
  obtain ⟨B,hB,hc,_⟩ := eliminate_tips hA (by omega)
  exact (h B hB).trans hc

theorem block_lb (hd : 4 ≤ d) (hR : 2 ≤ R) {A : (Fin d → Box R) → F} (hA : IsBoundaryNonzero A) :
    (↑(((d-4)/3)*K3 R + endgame (d-3*((d-4)/3)) R) : ℕ∞) ≤ cpRank F A := by
  let q := (d-4)/3
  let k := d-3*q
  have hk : k = 4 ∨ k = 5 ∨ k = 6 := by unfold k q; omega
  have base : PostTipBound F R k (endgame k R) := by
    rcases hk with e|e|e
    · rw [e]; exact post_four hR
    · rw [e]; exact post_five hR
    · rw [e]; exact post_six hR
  have h := post_iterate (by omega) hR base q
  rw [show k+3*q = d by unfold k q; omega] at h
  exact h.apply hR hA

theorem block_lb_d8_mod3 (hd : 8 ≤ d) (hm : d % 3 = 2) (hR : 2 ≤ R)
    {A : (Fin d → Box R) → F} (hA : IsBoundaryNonzero A) :
    (↑(((d-8)/3)*K3 R + E8 R) : ℕ∞) ≤ cpRank F A := by
  have h := post_iterate (by decide : 4 ≤ 8) hR (post_eight (F := F) hR) ((d-8)/3)
  rw [show 8+3*((d-8)/3) = d by omega] at h
  exact h.apply hR hA

lemma post_extra (hR : 2 ≤ R) (b : ℕ) : PostTipBound F R (8+b) (b+E8 R) := by
  intro B hB
  obtain ⟨C,hC,hc⟩ := peel_levels (d := 8) (b := b) hB rfl (by decide) hR {0} (by simp) (by
    intro a ha; simp only [mem_singleton] at ha; subst a
    exact ⟨Nat.zero_le _,fun _ => 0,by simp [gridNorm]⟩)
  simp at hc
  rw [Nat.cast_add,Nat.cast_add,add_comm (↑(8:ℕ) : ℕ∞) (↑b),add_assoc]
  exact add_le_add le_rfl ((post_eight hR C hC).trans (add_le_add le_rfl hc))

theorem block_lb_d8 (hd : 8 ≤ d) (hR : 2 ≤ R) {A : (Fin d → Box R) → F} (hA : IsBoundaryNonzero A) :
    (↑((d-8)+E8 R) : ℕ∞) ≤ cpRank F A := by
  have h := post_extra (F := F) hR (d-8)
  rw [Nat.add_sub_of_le hd] at h
  exact h.apply hR hA

end
end LatticeBall
