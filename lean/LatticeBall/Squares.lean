import LatticeBall.LegendreThreeSquares
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi

/-! # Squared radii of lattice points and the Legendre gaps -/

namespace LatticeBall
open Finset Filter Asymptotics

def sumSqSet (k : ℕ) : Set ℕ := { n | ∃ x : Fin k → ℕ, ∑ i, (x i) ^ 2 = n }

theorem mem_sumSqSet_iff_int (k n : ℕ) : n ∈ sumSqSet k ↔
    ∃ x : Fin k → ℤ, ∑ i, (x i) ^ 2 = (n : ℤ) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun i => x i, by simp⟩
  · rintro ⟨x, h⟩
    refine ⟨fun i => (x i).natAbs, ?_⟩
    apply Int.ofNat_inj.mp
    simpa using h

theorem mem_sumSqSet_iff_fin (k n : ℕ) : n ∈ sumSqSet k ↔
    ∃ x : Fin k → Fin (n + 1), ∑ i, (x i).val ^ 2 = n := by
  constructor
  · rintro ⟨x, h⟩
    refine ⟨fun i => ⟨x i, ?_⟩, h⟩
    have : x i ^ 2 ≤ n := h ▸ single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    nlinarith
  · rintro ⟨x, h⟩
    exact ⟨fun i => (x i).val, h⟩

instance decidableSumSqSet (k : ℕ) : DecidablePred (· ∈ sumSqSet k) :=
  fun n => decidable_of_iff _ (mem_sumSqSet_iff_fin k n).symm

def levelSet (k R : ℕ) : Finset ℕ := (range (R ^ 2 + 1)).filter (· ∈ sumSqSet k)

@[simp] theorem mem_levelSet {k R n : ℕ} : n ∈ levelSet k R ↔ n ≤ R ^ 2 ∧ n ∈ sumSqSet k := by
  simp [levelSet]

theorem sumSqSet_mono {k l : ℕ} (h : k ≤ l) : sumSqSet k ⊆ sumSqSet l := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step l _ ih =>
    intro n hn
    obtain ⟨x, hx⟩ := ih hn
    exact ⟨Fin.cons 0 x, by simp [Fin.sum_univ_succ, hx]⟩

theorem levelSet_mono {k l R : ℕ} (h : k ≤ l) : levelSet k R ⊆ levelSet l R := by
  intro n hn
  exact mem_levelSet.mpr ⟨(mem_levelSet.mp hn).1, sumSqSet_mono h (mem_levelSet.mp hn).2⟩

theorem mem_sumSqSet_four (n : ℕ) : n ∈ sumSqSet 4 := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n
  exact ⟨![a,b,c,d], by simpa [Fin.sum_univ_succ, add_assoc] using h⟩

theorem mem_sumSqSet_of_four_le (k n : ℕ) (hk : 4 ≤ k) : n ∈ sumSqSet k :=
  sumSqSet_mono hk (mem_sumSqSet_four n)

theorem levelSet_eq_range_of_four_le (k R : ℕ) (hk : 4 ≤ k) :
    levelSet k R = range (R^2 + 1) :=
  filter_true_of_mem fun n _ => mem_sumSqSet_of_four_le k n hk

theorem card_levelSet_one (R : ℕ) : (levelSet 1 R).card = R + 1 := by
  have e : levelSet 1 R = (range (R + 1)).image (· ^ 2) := by
    ext n
    rw [mem_levelSet, mem_image]
    constructor
    · rintro ⟨hn,x,rfl⟩
      simp at hn ⊢
      nlinarith
    · rintro ⟨x,hx,rfl⟩
      simp at hx
      exact ⟨by nlinarith, fun _ => x, by simp⟩
  rw [e, card_image_of_injective _ (by intro a b h; dsimp at h; nlinarith), card_range]

def IsGap (n : ℕ) : Prop := ∃ a q : ℕ, n = 4 ^ a * (8 * q + 7)

def gapExp (n : ℕ) : ℕ :=
  if h : 0 < n ∧ 4 ∣ n then gapExp (n / 4) + 1 else 0
termination_by n
decreasing_by omega

theorem gapExp_eq (a q : ℕ) : gapExp (4 ^ a * (8 * q + 7)) = a := by
  induction a with
  | zero => rw [gapExp]; simp; omega
  | succ a ih =>
    rw [pow_succ', mul_assoc, gapExp, dif_pos ⟨by positivity, dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ (by decide : 0 < 4), ih]

theorem gap_decomp_unique {a b q r : ℕ}
    (h : 4 ^ a * (8*q+7) = 4 ^ b * (8*r+7)) : a = b ∧ q = r := by
  have e := congrArg gapExp h
  rw [gapExp_eq, gapExp_eq] at e
  subst b
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 4 ^ a) h
  exact ⟨rfl, by omega⟩

theorem isGap_iff (n : ℕ) : IsGap n ↔ n = 4 ^ gapExp n * (8 * (n / 4 ^ gapExp n / 8) + 7) := by
  constructor
  · rintro ⟨a,q,rfl⟩
    rw [gapExp_eq, Nat.mul_div_cancel_left _ (by positivity), show (8*q+7)/8 = q by omega]
  · exact fun h => ⟨_,_,h⟩

instance decidableIsGap : DecidablePred IsGap := fun n => decidable_of_iff _ (isGap_iff n).symm

def gapSet (N : ℕ) : Finset ℕ := (range (N + 1)).filter IsGap
def gapCount (N : ℕ) : ℕ := (gapSet N).card

@[simp] theorem mem_gapSet {N n : ℕ} : n ∈ gapSet N ↔ n ≤ N ∧ IsGap n := by
  simp [gapSet]

theorem mem_sumSqSet_three_iff (n : ℕ) : n ∈ sumSqSet 3 ↔ ¬ IsGap n := by
  rw [← show (∃ x y z : ℕ, n = x^2 + y^2 + z^2) ↔ ¬ IsGap n from Legendre.sum_three_sq_iff n]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x 0,x 1,x 2,by simp [Fin.sum_univ_succ, add_assoc]⟩
  · rintro ⟨x,y,z,rfl⟩
    exact ⟨![x,y,z],by simp [Fin.sum_univ_succ, add_assoc]⟩

theorem levelSet_three_eq_sdiff (R : ℕ) : levelSet 3 R = range (R^2+1) \ gapSet (R^2) := by
  ext n
  simp [mem_sumSqSet_three_iff]
  tauto

theorem card_levelSet_three (R : ℕ) : (levelSet 3 R).card = R^2 + 1 - gapCount (R^2) := by
  rw [levelSet_three_eq_sdiff, gapSet, card_sdiff_of_subset (filter_subset _ _), card_range]
  rfl

theorem isGap_cases {n : ℕ} (h : IsGap n) : n % 8 = 7 ∨ ∃ m, IsGap m ∧ n = 4*m := by
  obtain ⟨a,q,rfl⟩ := h
  cases a with
  | zero => left; simp
  | succ a => exact .inr ⟨_, ⟨a,q,rfl⟩, by rw [pow_succ', mul_assoc]⟩

theorem IsGap.mod_cases {n : ℕ} (h : IsGap n) : n % 8 = 7 ∨ 4 ∣ n := by
  rcases isGap_cases h with h | ⟨m,_,rfl⟩ <;> omega

theorem gap_consecutive {n : ℕ} (h : IsGap n) (h' : IsGap (n+1)) :
    n % 8 = 7 ∧ 16 ∣ n+1 := by
  have := h.mod_cases
  rcases isGap_cases h' with e | ⟨m,hm,e⟩
  · omega
  have := hm.mod_cases
  omega

theorem gap_no_three_consecutive (n : ℕ) : ¬ (IsGap n ∧ IsGap (n+1) ∧ IsGap (n+2)) := by
  rintro ⟨h,h',h''⟩
  have := gap_consecutive h h'
  have := gap_consecutive h' h''
  omega

private theorem square_mod (x : ℕ) :
    (x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4) ∧ (4 ∣ x^2 → 2 ∣ x) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_mod, Nat.pow_mod x 2 4]
  have := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases hx : x % 8 <;> rw [show x % 4 = x % 8 % 4 by omega, hx] <;> norm_num <;> omega

theorem IsGap.add_ne_sq {x y : ℕ} (hx : IsGap x) (hy : IsGap y) (R : ℕ) : x+y ≠ R^2 := by
  induction R using Nat.strong_induction_on generalizing x y with
  | _ R ih =>
    intro e
    obtain ⟨hr,he⟩ := square_mod R
    have hpos : 0 < x := by obtain ⟨a,q,rfl⟩ := hx; positivity
    rcases isGap_cases hx with h | ⟨u,hu,rfl⟩
    · have := hy.mod_cases; omega
    rcases isGap_cases hy with h | ⟨v,hv,rfl⟩
    · omega
    obtain ⟨r,rfl⟩ := he (by omega)
    have hr0 : r ≠ 0 := by intro h; subst r; norm_num at e; omega
    apply ih r (by omega) hu hv
    linarith

theorem gap_disjoint (R : ℕ) (_hR : 1 ≤ R) :
    ∀ x ∈ gapSet (R^2), ∀ y ∈ gapSet (R^2), x+y ≠ R^2 :=
  fun _ hx _ hy => (mem_gapSet.mp hx).2.add_ne_sq (mem_gapSet.mp hy).2 R

theorem sub_gap_mem_levelSet_three {R x : ℕ} (hx : x ∈ gapSet (R^2)) :
    R^2 - x ∈ levelSet 3 R := by
  obtain ⟨hle,h⟩ := mem_gapSet.mp hx
  rw [mem_levelSet, mem_sumSqSet_three_iff]
  exact ⟨Nat.sub_le _ _, fun h' => h.add_ne_sq h' R (by omega)⟩

/-- Separate the gaps with exponent zero from the multiples of four. -/
theorem gapCount_rec (N : ℕ) : gapCount N = (N+1)/8 + gapCount (N/4) := by
  let A := (range ((N+1)/8)).image (fun q => 8*q+7)
  let B := (gapSet (N/4)).image (fun m => 4*m)
  have e : gapSet N = A ∪ B := by
    ext n
    simp only [A,B,mem_gapSet,mem_union,mem_image,mem_range]
    constructor
    · rintro ⟨hn,h⟩
      rcases isGap_cases h with h | ⟨m,hm,rfl⟩
      · exact .inl ⟨n/8,by omega,by omega⟩
      · exact .inr ⟨m,⟨by omega,hm⟩,rfl⟩
    · rintro (⟨q,hq,rfl⟩ | ⟨m,⟨hm,a,q,rfl⟩,rfl⟩)
      · exact ⟨by omega,0,q,by simp⟩
      · exact ⟨by omega,a+1,q,by rw [pow_succ',mul_assoc]⟩
  have hd : Disjoint A B := by
    simp only [disjoint_left,A,B,mem_image]
    rintro n ⟨q,_,eq⟩ ⟨m,_,em⟩
    omega
  unfold gapCount
  rw [e,card_union_of_disjoint hd]
  dsimp [A,B]
  rw [card_image_of_injective _ (by intro a b h; dsimp at h; omega), card_range,
    card_image_of_injective _ (by intro a b h; dsimp at h; omega)]

theorem gapCount_four_mul (n : ℕ) (_hn : 1 ≤ n) : gapCount (4*n) = n/2 + gapCount n := by
  rw [gapCount_rec,show (4*n+1)/8 = n/2 by omega,show 4*n/4 = n by omega]

theorem gapCount_four_mul_sub_one (n : ℕ) (hn : 1 ≤ n) :
    gapCount (4*n-1) = n/2 + gapCount (n-1) := by
  rw [gapCount_rec,show (4*n-1+1)/8 = n/2 by omega,show (4*n-1)/4 = n-1 by omega]

@[simp] theorem gapCount_zero : gapCount 0 = 0 := by
  have h : ¬ IsGap 0 := by rintro ⟨a,q,e⟩; exact (by positivity : 0 < 4^a * (8*q+7)).ne e
  simp [gapCount,gapSet,h]

theorem gapCount_four_pow (k : ℕ) (hk : 1 ≤ k) :
    3 * gapCount (4^k) = 2 * (4^(k-1)-1) := by
  induction k, hk using Nat.le_induction with
  | base => rw [gapCount_rec]; norm_num [show gapCount 1 = 0 by rw [gapCount_rec]; norm_num]
  | succ k hk ih =>
    have e : 4^k = 4 * 4^(k-1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have : 0 < 4^(k-1) := by positivity
    rw [pow_succ',gapCount_four_mul _ (by omega),Nat.add_sub_cancel]
    omega

theorem gapCount_four_pow_real (k : ℕ) (hk : 1 ≤ k) :
    (gapCount (4^k) : ℝ) = 2/3 * (4^(k-1)-1) := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (gapCount_four_pow k hk)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 4))] at h
  push_cast at h
  linarith

theorem gapCount_sum_formula (N : ℕ) :
    gapCount N = ∑ a ∈ range (Nat.log 4 N + 1), (N / 4^a + 1) / 8 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rw [gapCount_rec,sum_range_succ',pow_zero,Nat.div_one,add_comm]
    by_cases h : 4 ≤ N
    · have := Nat.log_pos (by decide : 1 < 4) h
      rw [ih (N/4) (by omega),Nat.log_div_base,Nat.sub_add_cancel this]
      simp only [pow_succ', Nat.div_div_eq_div_mul]
    · have : Nat.log 4 N = 0 := by have := Nat.log_pos_iff (b := 4) (n := N); omega
      simp [this,show N/4 = 0 by omega]

private theorem gapCount_error (N : ℕ) :
    6 * gapCount N ≤ N + 6 * (Nat.log 4 N + 1) ∧ N ≤ 6 * gapCount N + 6 * (Nat.log 4 N + 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rw [gapCount_rec]
    by_cases h : 4 ≤ N
    · have hi := ih (N/4) (by omega)
      rw [Nat.log_div_base] at hi
      have := Nat.log_pos (by decide : 1 < 4) h
      omega
    · rw [show N/4 = 0 by omega,gapCount_zero]; omega

theorem gapCount_asymptotic (N : ℕ) (hN : 1 ≤ N) :
    |(gapCount N : ℝ) - N/6| ≤ (1 + 1 / Real.log 4) * (Real.log N + 1) := by
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 4 ^ Nat.log 4 N)
    (show (4:ℝ)^Nat.log 4 N ≤ N by exact_mod_cast Nat.pow_log_le_self 4 (by omega : N ≠ 0))
  rw [Real.log_pow] at hl
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have he := (le_div_iff₀ hp).mpr hl
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have hd : (Nat.log 4 N : ℝ) + 1 ≤ (1 + 1 / Real.log 4) * (Real.log N + 1) := by
    rw [add_mul,div_mul_eq_mul_div,one_mul,add_div]
    linarith [one_div_pos.mpr hp]
  have h : 6 * (gapCount N : ℝ) ≤ N + 6 * ((Nat.log 4 N : ℝ) + 1) ∧
      (N : ℝ) ≤ 6 * gapCount N + 6 * ((Nat.log 4 N : ℝ) + 1) := by exact_mod_cast gapCount_error N
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem gapCount_isBigO : (fun N : ℕ => (gapCount N : ℝ) - N/6) =O[atTop]
    (fun N => Real.log N) := by
  refine isBigO_iff.mpr ⟨(1 + 1 / Real.log 4) * 2, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with N hN hlog
  change 1 ≤ Real.log N at hlog
  simp only [Real.norm_eq_abs,abs_of_pos (by linarith : 0 < Real.log N)]
  rw [mul_assoc]
  exact (gapCount_asymptotic N hN).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem nonmax_four_squares (R : ℕ) (hR : 2 ≤ R) :
    ∃ a b c d : ℕ, a < R ∧ b < R ∧ c < R ∧ d < R ∧ a^2+b^2+c^2+d^2 = R^2 := by
  by_cases he : 2 ∣ R
  · obtain ⟨m,rfl⟩ := he
    exact ⟨m,m,m,m,by omega,by omega,by omega,by omega,by ring⟩
  have hg : ¬ IsGap (2*R-1) := fun h => by have := h.mod_cases; omega
  obtain ⟨a,b,c,h⟩ := (Legendre.sum_three_sq_iff _).mpr hg
  have : a^2+b^2+c^2+(R-1)^2 = R^2 := by
    rw [← h]
    have e : R = R-1+1 := by omega
    nlinarith [show 2*R-1+1 = 2*R by omega]
  have hp : 0 < (R-1)^2 := pow_pos (by omega) _
  exact ⟨a,b,c,R-1,by nlinarith,by nlinarith,by nlinarith,by omega,this⟩

private def Short (R : ℕ) : Prop :=
  ∃ a b c : ℕ, a < R ∧ b < R ∧ c < R ∧ a^2+b^2+c^2 = R^2

private theorem Short.scale {R : ℕ} (h : Short R) (m : ℕ) (hm : 0 < m) : Short (m*R) := by
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := h
  exact ⟨m*a,m*b,m*c,Nat.mul_lt_mul_of_pos_left ha hm,Nat.mul_lt_mul_of_pos_left hb hm,
    Nat.mul_lt_mul_of_pos_left hc hm,by simp only [mul_pow,← mul_add,e]⟩

private theorem not_short_pow (k : ℕ) : ¬ Short (2^k) := by
  induction k with
  | zero => simp [Short]
  | succ k ih =>
    rw [pow_succ']
    rintro ⟨a,b,c,ha,hb,hc,e⟩
    have h : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
      obtain ⟨a₁,a₂⟩ := square_mod a
      obtain ⟨b₁,b₂⟩ := square_mod b
      obtain ⟨c₁,c₂⟩ := square_mod c
      rw [mul_pow] at e
      norm_num at e
      omega
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ := h
    exact ih ⟨x,y,z,by omega,by omega,by omega,by linarith⟩

/-- For an odd nonsquare radius, apply Legendre to twice the radius.
The identity `(u²-R)² + (uv)² + (uw)² = R²` gives a nonzero first coordinate. -/
private theorem short_of_twice {R u v w : ℕ} (hu : 0 < u) (he : 2*R = u^2+v^2+w^2)
    (ho : ¬ 2 ∣ R) (hn : u^2 ≠ R) : Short R := by
  have hlt : u^2 < 2*R := by
    have := (square_mod u).1
    omega
  suffices ∃ a : ℕ, 0 < a ∧ a < R ∧ a^2+(u*v)^2+(u*w)^2 = R^2 by
    obtain ⟨a,ha,ha',h⟩ := this
    exact ⟨a,u*v,u*w,ha',by nlinarith,by nlinarith,h⟩
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨R-u^2,by omega,by nlinarith [Nat.sub_add_cancel h.le],?_⟩
    have e := Nat.sub_add_cancel h.le
    nlinarith [congrArg (· ^ 2) e, congrArg (u^2 * ·) he, congrArg (u^2 * ·) e]
  · refine ⟨u^2-R,by omega,by omega,?_⟩
    have e := Nat.sub_add_cancel h.le
    nlinarith [congrArg (· ^ 2) e, congrArg (u^2 * ·) he, congrArg (R * ·) e]

theorem nonmax_three_squares_iff (R : ℕ) (hR : 2 ≤ R) :
    (∃ a b c : ℕ, a < R ∧ b < R ∧ c < R ∧ a^2+b^2+c^2 = R^2) ↔ ¬ ∃ k : ℕ, R = 2^k := by
  change Short R ↔ _
  constructor
  · rintro h ⟨k,rfl⟩
    exact not_short_pow k h
  intro hn
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    by_cases ho : 2 ∣ R
    · obtain ⟨m,rfl⟩ := ho
      have hm : m ≠ 1 := fun e => hn ⟨1,by rw [e]; decide⟩
      refine (ih m (by omega) (by omega) ?_).scale 2 (by decide)
      rintro ⟨k,rfl⟩
      exact hn ⟨k+1,by rw [pow_succ']⟩
    by_cases hs : ∃ m : ℕ, R = m^2
    · obtain ⟨m,rfl⟩ := hs
      have hm : 2 ≤ m := by by_contra! h; interval_cases m <;> norm_num at hR
      have h := ih m (by nlinarith) hm (by
        rintro ⟨k,rfl⟩
        exact hn ⟨k*2,by rw [pow_mul]⟩)
      rw [sq]
      exact h.scale m (by omega)
    obtain ⟨a,b,c,e⟩ := (Legendre.sum_three_sq_iff (2*R)).mpr
      (fun h => by have := IsGap.mod_cases h; omega)
    by_cases ha : 0 < a
    · exact short_of_twice ha e ho (fun h => hs ⟨a,h.symm⟩)
    by_cases hb : 0 < b
    · exact short_of_twice (v := a) (w := c) hb (by linarith) ho (fun h => hs ⟨b,h.symm⟩)
    have hc : 0 < c := by by_contra! h; simp [Nat.eq_zero_of_not_pos ha,
      Nat.eq_zero_of_not_pos hb,show c = 0 by omega] at e; omega
    exact short_of_twice (v := a) (w := b) hc (by linarith) ho (fun h => hs ⟨c,h.symm⟩)

end LatticeBall
