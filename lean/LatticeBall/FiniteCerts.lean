import LatticeBall.JointScaling

/-! Kernel-checked finite computations for the lattice ball tensor tables. -/
namespace LatticeBall
noncomputable section
open Finset

variable {F : Type*} [Field F] {R d : ℕ}

private def gaps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => (n+1)/8 + gaps k (n/4)

private lemma gaps_eq (k n : ℕ) (h : n < 4^k) : gaps k n = gapCount n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n; rw [gapCount_sum_formula]; decide +kernel
  | succ k ih =>
    rw [pow_succ] at h
    rw [gapCount_rec, gaps, ih _ (by omega)]

private lemma delta_eq (R : ℕ) : deltaPow2 R =
    if (List.range (R+1)).any (fun i => R == 2^i) then 1 else 0 := by
  unfold deltaPow2
  congr 1
  simp only [List.any_eq_true,List.mem_range,beq_iff_eq]
  exact propext ⟨fun ⟨i,h⟩ => ⟨i,by rw [h]; exact Nat.lt_succ_of_lt (Nat.lt_two_pow_self),h⟩,
    fun ⟨i,_,h⟩ => ⟨i,h⟩⟩

theorem slope_table : [2,3,4,5,6,7,8,9,10,11,12].map
    (fun R => (gapCount (R^2), deltaPow2 R, K3 R)) =
    [(0,1,6),(1,0,12),(2,1,18),(3,0,28),(5,0,37),(7,0,49),(10,1,61),
      (12,0,77),(15,0,94),(19,0,112),(23,0,132)] := by
  simp only [List.map_cons,List.map_nil,K3,delta_eq,gapCount_sum_formula]
  decide +kernel

theorem d6_flattening_table (F : Type*) [Field F] :
    [1,2,3,4,5,6,7,8,9,10,16].map (fun R =>
      cutFlatteningRank F (by decide : 3 ≤ 6) (ballTensor F 6 R)) =
    [2,5,8,13,20,27,36,45,58,71,173] := by
  simp only [List.map_cons,List.map_nil,cutFlatteningRank_three_six,gapCount_sum_formula]
  decide +kernel

def diskSliceSum (R : ℕ) := ∑ k ∈ range (R+1),
  (2 * Nat.sqrt (R^2-k^2) + 1 - Nat.sqrt (2*(R^2-k^2)))

theorem diskSliceSum_table : [1,2,3,4,5,6,7,8,9,10].map diskSliceSum =
    [3,5,7,12,18,22,28,36,45,56] ∧ diskSliceSum 100 = 4688 := by decide +kernel

/-- Numerical Alexander–Hirschowitz expression for cubics in `R+1` variables. -/
def cubicAH (R : ℕ) := if R = 4 then 8 else ((R+2)*(R+3)+5)/6

theorem cubicAH_table : [1,2,3,4,5,6,7,8,9,10].map cubicAH =
    [2,4,5,8,10,12,15,19,22,26] ∧ cubicAH (5-1) = 8 := by decide

private def sqLists : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | k+1, R => (List.range (R+1)).flatMap fun x => (sqLists k R).map (x^2 + ·)

private theorem sqLists_mem (k R n : ℕ) (hn : n ≤ R^2) :
    n ∈ sqLists k R ↔ n ∈ sumSqSet k := by
  induction k generalizing n with
  | zero => simp [sqLists,sumSqSet,eq_comm]
  | succ k ih =>
    simp only [sqLists,List.mem_flatMap,List.mem_range,List.mem_map]
    constructor
    · rintro ⟨x,_,y,hy,rfl⟩
      obtain ⟨z,hz⟩ := (ih y (by omega)).mp hy
      exact ⟨Fin.cons x z,by simp [Fin.sum_univ_succ,hz]⟩
    · rintro ⟨x,rfl⟩
      rw [Fin.sum_univ_succ] at hn ⊢
      exact ⟨x 0,by nlinarith [Nat.zero_le (∑ i : Fin k, x i.succ ^ 2)],_,
        (ih _ (Nat.le_trans (Nat.le_add_left _ _) hn)).mpr ⟨fun i => x i.succ,rfl⟩,rfl⟩

private def levels (k R : ℕ) : Finset ℕ :=
  ((sqLists k R).filter (· ≤ R^2)).toFinset

private lemma levels_eq (k R : ℕ) : levels k R = levelSet k R := by
  ext n
  simp only [levels,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_levelSet]
  by_cases h : n ≤ R^2 <;> simp [h,sqLists_mem k R n]

private def flat (k l R : ℕ) := ((levels k R).image fun x =>
  ((levels l R).filter (· ≤ R^2-x)).sup id).card

private lemma flat_eq (F : Type*) [Field F] {k : ℕ} (h : k ≤ d) (R : ℕ) :
    cutFlatteningRank F h (ballTensor F d R) = flat k (d-k) R := by
  rw [nested_flatteningRank,flat,levels_eq,levels_eq]
  congr 2
  funext x
  exact le_antisymm (le_sup (f := id) (mem_filter.mpr
    ⟨nestedThreshold_mem _ _ _,nestedThreshold_le _ _ _⟩))
    (Finset.sup_le fun _ hy => le_nestedThreshold (mem_filter.mp hy).1 (mem_filter.mp hy).2)

set_option maxHeartbeats 2000000 in
theorem d345_flattening_table (F : Type*) [Field F] :
    [1,2,3,4,5,6,7,8,9,10].map (fun R =>
      (cutFlatteningRank F (by decide : 1 ≤ 3) (ballTensor F 3 R),
       cutFlatteningRank F (by decide : 2 ≤ 4) (ballTensor F 4 R),
       cutFlatteningRank F (by decide : 2 ≤ 5) (ballTensor F 5 R))) =
    [(2,2,2),(3,3,4),(4,6,7),(5,7,8),(5,10,14),(7,13,18),(7,16,24),
     (9,19,23),(10,28,37),(10,27,41)] := by
  simp only [flat_eq]
  decide +kernel

theorem E4_ten : E4 10 = 19 := by
  have e : pairs4 10 = (levels 2 10).filter fun a => 0 < a ∧ a < 10^2 ∧ 10^2-a ∈ levels 2 10 := by
    ext a; simp [pairs4,levels_eq]
  rw [E4,e]; decide +kernel

private def boxLevels (R a b c : ℕ) :=
  (((List.range (a+1)).flatMap fun x => (List.range (b+1)).flatMap fun y =>
    (List.range (c+1)).map fun z => x^2+y^2+z^2).filter (· ≤ R^2)).toFinset

private lemma boxLevels_spec {a b c n : ℕ} (h : n ∈ boxLevels R a b c) :
    n ≤ R^2 ∧ Realizes ![a,b,c] n := by
  simp only [boxLevels,List.mem_toFinset,List.mem_filter,List.mem_flatMap,List.mem_map,
    List.mem_range,decide_eq_true_eq] at h
  rcases h with ⟨⟨x,hx,y,hy,z,hz,rfl⟩,hn⟩
  let u : Grid ![a,b,c] := Fin.cons ⟨x,hx⟩ (Fin.cons ⟨y,hy⟩ (Fin.cons ⟨z,hz⟩ (fun i => i.elim0)))
  exact ⟨hn,u,by simp [u,gridNorm,Fin.sum_univ_succ,add_assoc]; rfl⟩

private lemma refine_step {a b c K L : ℕ} (hd : 4 ≤ d) (hR : 2 ≤ R)
    (ha : a ≤ R-1) (hb : b ≤ R-1) (hc : c ≤ R-1)
    (hK : K = 3 + ((R-1-a) + ((R-1-b) + (R-1-c)) + ((boxLevels R a b c).card-1)))
    (ih : PostTipBound F R d L) : PostTipBound F R (d+3) (K+L) := by
  intro B hB
  let t := Fin.append (fun _ : Fin d => R-1) ![a,b,c]
  have ht (i) : t i ≤ R-1 := by
    cases i using Fin.addCases with
    | left i => simp [t]
    | right i =>
      simp only [t,Fin.append_right]
      fin_cases i <;> first | exact ha | exact hb | exact hc
  have hs : CanShrink R t := by
    intro i; cases i using Fin.addCases with
    | left i => simp [t]
    | right i =>
      intro _
      refine ⟨fun j => Fin.castAdd 3 (Fin.castLE hd j),
        (Fin.castAdd_injective _ _).comp (Fin.castLE_injective hd),fun j => ?_,fun j => ?_⟩
      · intro e; have := congrArg Fin.val e; simp at this; omega
      · simp only [t,Fin.append_left]; exact cap4_le hR _
  obtain ⟨C,hC,hcost⟩ := reduce_caps hR ht hs hB
  have hz : 0 ∈ boxLevels R a b c := by
    simp only [boxLevels,List.mem_toFinset,List.mem_filter,List.mem_flatMap,List.mem_map,
      List.mem_range,decide_eq_true_eq]
    exact ⟨⟨0,by omega,0,by omega,0,by omega,by decide⟩,Nat.zero_le _⟩
  obtain ⟨D,hD,hd'⟩ := peel_levels (d := d) (b := 3) hC (by simp [t]) hd hR
    (boxLevels R a b c) hz (by simp only [t,Fin.append_right]; exact fun _ => boxLevels_spec)
  have hg : ∑ i, (R-1-t i) = R-1-a + ((R-1-b)+(R-1-c)) := by
    rw [Fin.sum_univ_add]; simp [t,Fin.sum_univ_succ]
  rw [hg] at hcost
  rw [Nat.cast_add K]
  refine (add_le_add le_rfl (ih D hD)).trans ?_
  rw [← add_assoc,← Nat.cast_add, show K+d = d+3 + ((R-1-a) + ((R-1-b) + (R-1-c)) +
    ((boxLevels R a b c).card-1)) by omega,Nat.cast_add,Nat.cast_add _ ((boxLevels R a b c).card-1),
    add_assoc,add_assoc]
  exact add_le_add le_rfl ((add_le_add le_rfl hd').trans hcost)

theorem refined_six {L : ℕ} (hd : 4 ≤ d) (base : PostTipBound F 6 d L) :
    PostTipBound F 6 (d+3) (38+L) :=
  refine_step (a := 5) (b := 4) (c := 2) hd (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) base

theorem refined_ten {L : ℕ} (hd : 4 ≤ d) (base : PostTipBound F 10 d L) :
    PostTipBound F 10 (d+3) (96+L) :=
  refine_step (a := 9) (b := 6) (c := 4) hd (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) base

theorem refined_hundred {A : (Fin 100 → Box 10) → F} (hA : IsBoundaryNonzero A) :
    3091 ≤ cpRank F A := by
  have h (q : ℕ) : PostTipBound F 10 (4+3*q) (q*96+19) := by
    induction q with
    | zero => simpa [E4_ten] using (post_four (F := F) (R := 10) (by decide))
    | succ q ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.succ_mul q 96,add_comm (q*96),add_assoc 96]
      exact refined_ten (by omega) ih
  exact (h 32).apply (by decide) hA

/- Each set bit marks a gap. Check the generator recurrence through a full
   period beyond the last possible gap; addition of r² handles the tail. -/
private def reachable (bits n : ℕ) : Bool := n ≥ 200 || bits / 2^n % 2 == 0

private def sgCheck (r bits : ℕ) := (List.range (200+r^2)).all fun n =>
  reachable bits n == (n == 0 || (List.range r).any fun j =>
    decide (r^2-j^2 ≤ n) && reachable bits (n-(r^2-j^2)))

private lemma sg_eq {r bits : ℕ} (hr : 2 ≤ r) (h : sgCheck r bits = true) :
    semigroupGapSet r = (range 200).filter (fun n => reachable bits n = false) := by
  have step (n : ℕ) : reachable bits n = true ↔ n = 0 ∨
      ∃ j < r, r^2-j^2 ≤ n ∧ reachable bits (n-(r^2-j^2)) = true := by
    by_cases hn : n < 200+r^2
    · have e := List.all_eq_true.mp h n (List.mem_range.mpr hn)
      rw [beq_iff_eq.mp e]; simp
    · have ht : 200 ≤ n - r^2 := by omega
      exact iff_of_true (by simp [reachable,show 200 ≤ n by omega])
        (.inr ⟨0,by omega,by simp; omega,by simp [reachable,ht]⟩)
  have forward (n : ℕ) (hn : n ∈ compSemigroup r) :
      ∀ m, reachable bits m = true → reachable bits (m+n) = true := by
    refine AddSubmonoid.closure_induction (motive := fun n _ =>
      ∀ m, reachable bits m = true → reachable bits (m+n) = true) ?_ ?_ ?_ hn
    · rintro n ⟨j,hj,rfl⟩ m hm
      exact (step _).mpr (.inr ⟨j,hj,by omega,by simpa⟩)
    · simp
    · intro a b _ _ ia ib m hm; rw [← add_assoc]; exact ib _ (ia m hm)
  have backward (n : ℕ) (hn : reachable bits n = true) : n ∈ compSemigroup r := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases (step n).mp hn with rfl | ⟨j,hj,hjn,hj'⟩
      · exact AddSubmonoid.zero_mem _
      have hlt : j^2 < r^2 := by nlinarith
      have hm := ih _ (show n-(r^2-j^2) < n by omega) hj'
      rw [← Nat.sub_add_cancel hjn]
      exact AddSubmonoid.add_mem _ hm (AddSubmonoid.subset_closure ⟨j,hj,rfl⟩)
  ext n; rw [mem_semigroupGapSet hr,mem_filter,mem_range]
  constructor
  · intro h'
    have e := mt (backward n) h'
    exact ⟨by by_contra! hn; simp [reachable,hn] at e,by simpa using e⟩
  · rintro ⟨_,he⟩ hn
    have := forward n hn 0 ((step 0).mpr (.inl rfl)); simp [he] at this

private def sgBits : ℕ → ℕ
  | 2 => 38
  | 3 => 6366
  | 4 => 35008382
  | 5 => 158641946295806
  | 6 => 2307288473875249150
  | 7 => 444003305989496365054
  | 8 => 622771938145563183446720510
  | 9 => 334716955597381290530256950525950
  | 10 => 11150394117018654247001459279162993567858686
  | _ => 5986359947978230982104727720032985697696011591352318

set_option maxHeartbeats 2000000 in
theorem semigroup_table : semigroupGapCount 1 = 0 ∧
    [2,3,4,5,6,7,8,9,10,11].map (fun r => (semigroupGapCount r,frobeniusNum r)) =
    [(3,5),(8,12),(15,25),(27,47),(34,61),(45,68),(59,89),(72,108),(86,143),(106,172)] := by
  refine ⟨by simp [semigroupGapCount,semigroupGapSet_one],?_⟩
  have h : [2,3,4,5,6,7,8,9,10,11].all (fun r : ℕ => decide (2 ≤ r) && sgCheck r (sgBits r)) = true :=
    by decide +kernel
  trans [2,3,4,5,6,7,8,9,10,11].map (fun r =>
    let S := (range 200).filter (fun n => reachable (sgBits r) n = false)
    (S.card,S.sup id))
  · apply List.map_congr_left
    intro r hr
    obtain ⟨hl,hc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r hr)
    simp only [semigroupGapCount,frobeniusNum,sg_eq (of_decide_eq_true hl) hc]
  · decide +kernel

/- For x+y=n, replacing x by x mod 8 and transferring the removed multiple
   of eight to y preserves the first summand of the gap recurrence. The
   quotient sum is either n/4 or n/4-1; only the parity of x/4 is needed. -/
private abbrev Bounds := (ℕ × ℕ) × (ℕ × ℕ)

private def lookupBound (b : Bounds) (m s p : ℕ) :=
  let t := if m = s then b.1 else b.2
  if p = 0 then t.1 else t.2

private def splitBound (m : ℕ) (b : Bounds) (s r : ℕ) :=
  if r ≤ s then (r+1)/8 + (s-r+1)/8 + lookupBound b m (r/4+(s-r)/4) (r/4) else 0

private def parityBound (m : ℕ) (b : Bounds) (s p : ℕ) :=
  let f := splitBound m b s
  max (max (f p) (f (p+2))) (max (f (p+4)) (f (p+6)))

private def gapBounds : ℕ → ℕ → Bounds
  | 0, _ => ((0,0),(0,0))
  | k+1, n =>
    let f := parityBound (n/4) (gapBounds k (n/4))
    ((f n 0, f n 1), (f (n-1) 0, f (n-1) 1))

private lemma bound_spec (k n x y : ℕ) (hn : n < 4^k) (hs : n-1 ≤ x+y) (ht : x+y ≤ n) :
    gapCount x + gapCount y ≤ lookupBound (gapBounds k n) n (x+y) (x%2) := by
  induction k generalizing n x y with
  | zero =>
    simp only [pow_zero] at hn
    have h0 : gapCount 0 = 0 := (gaps_eq 0 0 (by decide)).symm
    simp [show x = 0 by omega,show y = 0 by omega,h0]
  | succ k ih =>
    rw [pow_succ] at hn
    have hi := ih (n/4) (x/4) (y/4) (by omega) (by omega) (by omega)
    let b := gapBounds k (n/4)
    have h1 : gapCount x + gapCount y ≤ splitBound (n/4) b (x+y) (x%8) := by
      rw [gapCount_rec x,gapCount_rec y,splitBound,if_pos (by omega),
        show x%8/4+(x+y-x%8)/4 = x/4+y/4 by omega,
        show x%8/4 = x/4%2 by omega]
      dsimp only [b]; omega
    have h2 : splitBound (n/4) b (x+y) (x%8) ≤ parityBound (n/4) b (x+y) (x%2) := by
      dsimp only [parityBound]
      rcases (show x%8 = x%2 ∨ x%8 = x%2+2 ∨ x%8 = x%2+4 ∨ x%8 = x%2+6 by omega) with
        e|e|e|e <;> rw [e] <;> omega
    refine (h1.trans h2).trans ?_
    rw [gapBounds,lookupBound]
    dsimp only [b]
    rcases (show x+y = n ∨ x+y = n-1 ∧ n ≠ n-1 by omega) with h|⟨h,he⟩ <;>
      rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with e|e <;> simp [h,e] <;> simp [he]

private def noExcess (R : ℕ) :=
  let t := (gapBounds 8 (R^2-1)).1
  decide (max t.1 t.2 ≤ gaps 8 (R^2))

set_option maxHeartbeats 3000000 in
private theorem gap_scan : ((List.range 200).map Nat.succ).filter (fun R => !noExcess R) =
    [71,123,142,153,185] := by decide +kernel

theorem gap_search {R : ℕ} (hR : R ∈ Icc 1 200) :
    (∃ x < R^2, gapCount x + gapCount (R^2-x-1) > gapCount (R^2)) ↔
      R ∈ ({71,123,142,153,185} : Finset ℕ) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hR
  have hn : R^2 < 4^8 := by nlinarith
  constructor
  · rintro ⟨x,hx,he⟩
    suffices R ∈ ((List.range 200).map Nat.succ).filter (fun r => !noExcess r) by
      rw [gap_scan] at this; simpa using this
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨R-1,List.mem_range.mpr (by omega),by omega⟩,?_⟩
    have hb := bound_spec 8 (R^2-1) x (R^2-x-1) (by omega) (by omega) (by omega)
    rw [lookupBound,if_pos (show R^2-1 = x+(R^2-x-1) by omega)] at hb
    simp only [noExcess,Bool.not_eq_true',decide_eq_false_iff_not,gaps_eq _ _ hn]
    split at hb <;> omega
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨448,by decide,by simp only [gapCount_sum_formula]; decide +kernel⟩
    · exact ⟨7168,by decide,by simp only [gapCount_sum_formula]; decide +kernel⟩
    · exact ⟨1792,by decide,by simp only [gapCount_sum_formula]; decide +kernel⟩
    · exact ⟨7168,by decide,by simp only [gapCount_sum_formula]; decide +kernel⟩
    · exact ⟨448,by decide,by simp only [gapCount_sum_formula]; decide +kernel⟩

/- A packed natural represents a whole row in radix B. With n p² < B
   the product of a row with a matrix has no carries across columns. -/
private def radix : ℕ := 65536

private def digit (base x i : ℕ) := x / base^i % base

private def fastSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => fastSum f k + f k

private lemma fastSum_eq (f : ℕ → ℕ) (n : ℕ) : fastSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [fastSum]
  | succ k ih => rw [fastSum,ih,sum_range_succ]

private def packRow (n : ℕ) (f : ℕ → ℕ) := fastSum (fun j => f j * radix^j) n

private def certCheck (n p : ℕ) (A : ℕ → ℕ → ℕ) (W : List ℕ) :=
  let row := fun k => packRow n (fun j => A k j % p)
  (List.range n).all fun i =>
    let x := fastSum (fun k => digit p (W[i]?.getD 0) k * row k) n
    (List.range n).all fun j => digit radix x j % p == (if i = j then 1 else 0)

private lemma digit_pack (f : ℕ → ℕ) {n j : ℕ} (h : ∀ i < n, f i < radix) (hj : j < n) :
    digit radix (packRow n f) j = f j := by
  induction n generalizing j f with
  | zero => omega
  | succ n ih =>
    have e : packRow (n+1) f = f 0 + radix * packRow n (fun i => f (i+1)) := by
      simp only [packRow,fastSum_eq,sum_range_succ',pow_zero,mul_one,mul_sum,pow_succ]
      rw [add_comm]; congr 1
      exact sum_congr rfl fun _ _ => by ring
    have h0 := h 0 (by omega)
    rw [e]; cases j with
    | zero => simp [digit,Nat.mod_eq_of_lt h0]
    | succ j =>
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < radix),
        Nat.div_eq_of_lt h0,zero_add]
      exact ih _ (fun i hi => h (i+1) (by omega)) (by omega)

private lemma digit_mul {n p : ℕ} (hp : 0 < p) (hn : n * (p*p) < radix)
    (A : ℕ → ℕ → ℕ) (w : ℕ) {j : ℕ} (hj : j < n) :
    digit radix (fastSum (fun k => digit p w k * packRow n (fun l => A k l % p)) n) j =
      ∑ k ∈ range n, digit p w k * (A k j % p) := by
  let f := fun l => ∑ k ∈ range n, digit p w k * (A k l % p)
  have hb (l : ℕ) (_ : l < n) : f l < radix := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun _ => p*p) (fun k _ =>
      Nat.mul_le_mul (Nat.mod_lt _ hp).le (Nat.mod_lt _ hp).le)) ?_
    simpa using hn
  refine Eq.trans ?_ (digit_pack f hb hj)
  congr 1
  simp only [packRow,fastSum_eq,f,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

private lemma certRank {n p : ℕ} (hp : 1 < p) (hn : n * (p*p) < radix)
    (A : ℕ → ℕ → ℕ) (W : List ℕ) (h : certCheck n p A W = true)
    (M : Matrix (Fin n) (Fin n) ℤ) (e : ∀ i j, (M i j : ZMod p) = (A i j : ZMod p))
    [CharZero F] : ((Int.castRingHom F).mapMatrix M).rank = n := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  let U : Matrix (Fin n) (Fin n) (ZMod p) := .of fun i j => digit p (W[i.val]?.getD 0) j
  have hu : U * (Int.castRingHom (ZMod p)).mapMatrix M = 1 := by
    ext i j
    have h' := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h i.val
      (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt))
    dsimp only at h'
    rw [digit_mul (by omega) hn A _ j.isLt,← Fin.sum_univ_eq_sum_range] at h'
    have hc := congrArg (Nat.cast : ℕ → ZMod p) h'
    simp only [ZMod.natCast_mod,Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      ← Fin.ext_iff] at hc
    simpa only [Matrix.mul_apply,U,Matrix.of_apply,Matrix.one_apply,RingHom.mapMatrix_apply,
      Matrix.map_apply,Int.coe_castRingHom,e] using hc
  have hd : M.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hu
    rw [Matrix.det_mul,← RingHom.map_det,h0,map_zero,mul_zero,Matrix.det_one] at this
    exact zero_ne_one this
  rw [Matrix.rank_of_det_ne_zero,Fintype.card_fin]
  rw [← RingHom.map_det]; exact Int.cast_ne_zero.mpr hd

private def slEntry (R : ℕ) (s : List ℕ) (i j : ℕ) :=
  let z := s[i]?.getD 0 + s[j]?.getD 0
  if z ≤ R^2 then
    let t := Nat.sqrt (R^2-z)
    (t+1)*(t+2)/2
  else 0

private lemma alpha_sum (R z : ℕ) :
    (∑ r ∈ range (R+1), if z + r^2 ≤ R^2 then r+1 else 0) =
    if z ≤ R^2 then (Nat.sqrt (R^2-z)+1)*(Nat.sqrt (R^2-z)+2)/2 else 0 := by
  split_ifs with hz
  · let t := Nat.sqrt (R^2-z)
    have ht : t ≤ R := by
      exact (Nat.sqrt_le_sqrt (Nat.sub_le (R^2) z)).trans (Nat.sqrt_eq' R).le
    have hf : (range (R+1)).filter (fun r => z + r^2 ≤ R^2) = range (t+1) := by
      ext i
      simp only [mem_filter,mem_range,Nat.lt_succ_iff]
      have hi : i ≤ t ↔ i^2 ≤ R^2-z := by rw [sq]; exact Nat.le_sqrt
      omega
    rw [← sum_filter,hf]
    have he := sum_range_id (t+2)
    rw [sum_range_succ' _ (t+1),add_zero,show t+2-1 = t+1 by omega,mul_comm (t+2)] at he
    exact he
  · exact sum_eq_zero fun i _ => if_neg (by omega)

private lemma sliceCert [CharZero F] (R n p : ℕ) (s W : List ℕ)
    (hp : 1 < p) (hn : n*(p*p) < radix) (hN : R^2 < 4^8)
    (hc : n = R^2+1 - gaps 8 (R^2))
    (hs : (List.range n).all (fun i => let x := s[i]?.getD 0
      decide (x ≤ R^2) && (gaps 8 x == gaps 8 (x-1))) = true)
    (hw : certCheck n p (slEntry R s) W = true) :
    (sliceLinComb (R := R) (fun r => (r.val : F)+1)).rank = (levelSet 3 R).card := by
  have h (i : Fin n) : s[i.val]?.getD 0 ∈ levelSet 3 R := by
    obtain ⟨hi,he⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs _ (List.mem_range.mpr i.isLt))
    have hi' := of_decide_eq_true hi
    refine mem_levelSet.mpr ⟨hi',(mem_sumSqSet_three_iff _).mpr ?_⟩
    have hg := beq_iff_eq.mp he
    rw [gaps_eq _ _ (hi'.trans_lt hN),gaps_eq _ _ (by omega)] at hg
    generalize s[i.val]?.getD 0 = x at *
    intro hx
    cases x with
    | zero => exact (mem_sumSqSet_three_iff _).mp (zero_mem_sumSqSet _) hx
    | succ x =>
      change gapCount (x+1) = gapCount x at hg
      unfold gapCount gapSet at hg
      rw [range_add_one,filter_insert,if_pos hx,card_insert_of_notMem (by simp)] at hg
      omega
  let f : Fin n → levelSet 3 R := fun i => ⟨_,h i⟩
  let M : Matrix (Fin n) (Fin n) ℤ := .of fun i j => slEntry R s i j
  have hr := certRank (F := F) hp hn _ _ hw M (by simp [M])
  let T := sliceLinComb (R := R) (fun r => (r.val : F)+1)
  have he : (Int.castRingHom F).mapMatrix M = T.submatrix f f := by
    ext i j
    let z := s[i.val]?.getD 0 + s[j.val]?.getD 0
    have ha := congrArg (Nat.cast : ℕ → F) (alpha_sum R z)
    rw [← Fin.sum_univ_eq_sum_range] at ha
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at ha
    simp only [M,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom,
      Int.cast_natCast]
    simpa [T,Matrix.sum_apply,sliceLinComb,levelSlice,slEntry,f,z,mul_ite] using ha.symm
  rw [he] at hr
  have hc' : n = (levelSet 3 R).card := by rw [card_levelSet_three,hc,gaps_eq _ _ hN]
  refine le_antisymm (by simpa using T.rank_le_card_width) ?_
  rw [← hc',← hr]; exact T.rank_submatrix_le f f

/- Inverse rows are encoded least significant digit first in base p. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 18000000 in
theorem sliceLinComb_full (F : Type*) [Field F] [CharZero F] (R : ℕ)
    (hl : 1 ≤ R) (hu : R ≤ 14) :
    (sliceLinComb (R := R) (fun r => (r.val : F)+1)).rank = (levelSet 3 R).card := by
  interval_cases R
  · exact sliceCert (F := F) 1 2 2
      [0, 1]
      [
        2,
        3]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 2 5 2
      [0, 1, 2, 3, 4]
      [
        16,
        24,
        12,
        6,
        19]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 3 9 2
      [0, 1, 2, 3, 4, 5, 6, 8, 9]
      [
        256,
        384,
        204,
        12,
        352,
        432,
        212,
        358,
        435]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 4 15 5
      [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16]
      [
        6103515625,
        14387890625,
        10170312500,
        23176953125,
        11423437500,
        18157421875,
        23180078125,
        16438359375,
        5382606040,
        27963020805,
        24127640415,
        8002099345,
        24793982415,
        15962796705,
        15711147911]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 5 23 2
      [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25]
      [
        4194304,
        6291456,
        3342336,
        196608,
        5767168,
        7077888,
        3473408,
        5865472,
        7127040,
        3499520,
        1536,
        5877760,
        7133184,
        3500544,
        1684224,
        842112,
        355020,
        12,
        4305760,
        6347184,
        3173076,
        1586022,
        793011]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 6 32 5
      [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36]
      [
        4656612873077392578125,
        10244548320770263671875,
        6705522537231445312500,
        15310943126678466796875,
        7718801498413085937500,
        12328922748565673828125,
        15314817428588867187500,
        20420767083731425312500,
        4104509287059762343750,
        14046479478445780781250,
        2090945906459829843750,
        8944684758749735859375,
        6855394087017037734375,
        19153967718898794687500,
        12299881853282906875000,
        13823049902334940937500,
        20154914846945536640625,
        3541088017045246953125,
        20532705957450520390625,
        17064730297793160781250,
        12186712100950308359375,
        17774837268715493906250,
        6221502998133652343750,
        11776238035023895156250,
        18963490932233692421875,
        17216850457526284043750,
        5669679009306771446875,
        13125,
        3840881599615248298250,
        15088124297921544097775,
        14307527418811739948930,
        8012024666521295288536]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 7 43 5
      [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49]
      [
        227373675443232059478759765625,
        500222085975110530853271484375,
        384854502044618129730224609375,
        823914888314902782440185546875,
        450338120572268962860107421875,
        655723852105438709259033203125,
        823667505756020545959472656250,
        627452391199767589569091796875,
        349848996847867965698242187500,
        525052579492330551147460937500,
        368916149064898490905761718750,
        149133791588246822357177734375,
        808192661218345165252685546875,
        96809883043169975280761718750,
        68634863607585430145263671875,
        687684336014091968536376953125,
        127825660332602881469726562500,
        528895670666359113006591796875,
        622004000510138892211914062500,
        327815695746869467773437500000,
        580932770228801415710449218750,
        968885882836223290710449218750,
        843771500184710456390380859375,
        1029953211620936826019287109375,
        229549939787788020629882812500,
        482139902493437917022705078125,
        813539375181447494354248046875,
        640869140625,
        407132526413587423925781250000,
        49450484183735943349994140625,
        775072829466531526599841796875,
        595232804455148971770648437500,
        930355558656738503353390625000,
        1111921113208118358570023437500,
        610658981949290729912096093750,
        36822564304643281602131718750,
        671369580256314900125403004925,
        1024342750014904418384476024850,
        785808246733271254139889445550,
        570347915890892891038649564025,
        950078526667695841840386180675,
        368369410115512135629329202955,
        314279448283431272217543569786]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 8 55 5
      [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 64]
      [
        55511151231257827021181583404541015625,
        228211421242059079408645629882812500000,
        20767767804298524633049964904785156250,
        30591722858781215213239192962646484375,
        33255556385282285399734973907470703125,
        2114594795378432385623455047607421875,
        30289742196083172634243965148925781250,
        52726553863570368625223636627197265625,
        49373331421520560979843139648437500000,
        48089773034649373330175876617431640625,
        37849167253562702275812625885009765625,
        46510245450716207623481750488281250000,
        30543987012338878884911537170410156250,
        48775183873252169936895370483398437500,
        34755809897936340197920799255371093750,
        35740608992472332678735256195068359375,
        1296679694806629158556461334228515625,
        48738115593772705532610416412353515625,
        12634554962988477200269699096679687500,
        39360735989926615729928016662597656250,
        20491386515427073240280151367187500000,
        23048493298722896724939346313476562500,
        44826768370737077556550502777099609375,
        36056996438945270851254463195800781250,
        44058449655179747678339481353759765625,
        26293213537596537619829177856445312500,
        6118961842657543905079364776611328125,
        156462192535400390625,
        34445993037779504575662996520621435805,
        35778679026518608632490924338840121610,
        41383853164865212556355383147818701430,
        23445418282482330244772723655246371610,
        5274712165983487889454462776556786845,
        52299366281096939485860254516226904555,
        5234568299926448881252386818304833720,
        18702673236468853063057593017578125000,
        35078580509492539360123189804529507290,
        25387120480967221078886315093619482680,
        29503466270847010544224486472629184110,
        15362881970770073760675128952478726040,
        35834584562411187483956333992377099345,
        15440507137009688173428960219183739970,
        710467428265350838332217733278661845,
        51780781120544897951359740680168569790,
        47610980449462248316988258338774887235,
        19079311165440072307196288616159765625,
        41043892800062836227633505938567578125,
        12364762163244847136505991240596239970,
        3936702177873345095032488877522343750,
        43205380942157283394094759742339701610,
        4387297335475907181572505108312762470,
        51029401637256646609259295983600296665,
        3272570041455145183754387697288174860,
        12933070441260248162673632927968704650,
        55511151231257827021181583404541015646]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 9 70 5
      [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81]
      [
        1694065894508600678136645001359283924102783203125,
        3726944967918921491900619002990424633026123046875,
        2867389485572413576619510422460734844207763671875,
        6138644280395677554906797013245522975921630859375,
        3355280463190890571922864182852208614349365234375,
        4885523409436931530080983066000044345855712890625,
        6136801136702452197368984343484044075012207031250,
        4674884611366447728642015135847032070159912109375,
        2606578147767990571992413606494665145874023437500,
        3911946561130363875236071180552244186401367187500,
        2748639502114791355324996402487158775329589843750,
        1111133333953073787370158242993056774139404296875,
        6021504560249635318314176402054727077484130859375,
        721289836191907340889883926138281822204589843750,
        511369583067189381608841358684003353118896484375,
        5123647570715039734068341203965246677398681640625,
        952375384663066874963988084346055984497070312500,
        3940579821663790293087004101835191249847412109375,
        4634290937409839721112803090363740921020507812500,
        2442417262098710743885021656751632690429687500000,
        4328286425983916340101131936535239219665527343750,
        7218762359292978724170097848400473594665527343750,
        6286587567513513985204554046504199504852294921875,
        7673749414242333367610626737587153911590576171875,
        1710280327407926474734267685562372207641601562500,
        3592222202520354964008220122195780277252197265625,
        6061340683560427236216128221713006496429443359375,
        4774847184307873249053955078125,
        3033373701673652409954229369759559631347656250000,
        368434817967831666395024512894451618194580078125,
        5774742584426190902291549718938767910003662109375,
        4434829983526088087042036931961774826049804687500,
        6931689073568124349068035371601581573486328125000,
        8284457871378349949196155648678541183471679687500,
        4549763962248643710554362041875720024108886718750,
        274349483137155187145856907591223716735839843750,
        5002093168022594601850234008766710758209228515625,
        7631948217860642212513655609264969825744628906250,
        5854727676013642952888380330428481101989746093750,
        4249423115632630072822046011872589588165283203125,
        7078636636344312443140046154521405696868896484375,
        2744565979506910857776770017705857753753662109375,
        2341564359392458738517340792611241340637207031250,
        4928953734621804817507423467635673903503417968750,
        3076475930418255439309656994535587476043701171875,
        8366485876927091707724594590294224642791748046875,
        3807821187813294494945182276970774554290771484375,
        194997903114207449006009788556812451629638671875,
        7492194019924197918785740779791415379791259765625,
        7882733584514823746465241652585144473571777343750,
        4968685143048452173281880761571715310363769531250,
        272965753071312621161626182540161239166259765625,
        7701451450186582202859534326313516289978027343750,
        3675904580169793100271359437707017886962890625000,
        1694065894508600678136645001359283924743652343750,
        2208913603452655612907298697643963190679931640625,
        59333552564405587240227198307521439108050781250,
        942151290093441121691468277614782106433826171875,
        5176499456592883556736037817001628673766498046875,
        4830277240439973876184864597879932625667843750000,
        5891768922236520924091173758953991809802933593750,
        7483553153560499014858056990541717506798082421875,
        3593492304569091444400771104135387548112141484375,
        7692623791629773025522971383931608822549719411175,
        3513442266015708472538132595645430961048050243600,
        3275161026841446589163756747880601061421383586175,
        6998212147853016845717415131184538749803298001525,
        388535787485386183374996460198801360181450633800,
        1772898508838743509072652568410368683938655374830,
        397315444798082191114693985363063554474623647911]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 10 86 5
      [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100]
      [
        258493941422821148397315216271863391739316284656524658203125,
        568686671130206526474093475798099461826495826244354248046875,
        372231275648862453692133911431483284104615449905395507812500,
        849928079398235935930372431101886832038871943950653076171875,
        428479557302468335583389702492240758147090673446655273437500,
        684392695214124037635106123644845865783281624317169189453125,
        850143146357499723125838997361825022380799055099487304687500,
        1133580289843307015856810338050308928359299898147583007812500,
        227846035764076712201720020800621568923816084861755371093750,
        779736246594763303743857996153110434534028172492980957031250,
        116070814429871096637447713817437033867463469505310058593750,
        496529748358883519197826128532824441208504140377044677734375,
        380550817914273461183005675678714396781288087368011474609375,
        1063258798722421499122203769616135105025023221969604492187500,
        682780601684191239264531958497173036448657512664794921875000,
        767333413605738642176978814291032904293388128280639648437500,
        1118822526121917384535342510076816324726678431034088134765625,
        196569872437393597559840419108923015301115810871124267578125,
        1139794145590984375017440388688783059478737413883209228515625,
        947282824281423562265413984562201221706345677375793457031250,
        676498418447652369832334695587405803962610661983489990234375,
        986701679734663600687682993850557977566495537757873535156250,
        345362793815121157589564937495651975041255354881286621093750,
        653712530497501951090577598790787305915728211402893066406250,
        1052685213011810973042503558616544978576712310314178466796875,
        955727189473692064977661253522001061355695128440856933593750,
        314730408918316242709856123127565297181718051433563232421875,
        728583859910258979653008282184600830078125,
        213211759337597522759311097217960195848718285560607910156250,
        837559149697938659527574056795629076077602803707122802734375,
        794227318291026437798163506442961079301312565803527832031250,
        444756712931831681897332231301334104500710964202880859375000,
        349645504150741259172516794961893538129515945911407470703125,
        397139751270318642980023948751977513893507421016693115234375,
        1085690366396647114889163985407028882182203233242034912109375,
        1063258373966872310403869334508811855921521782875061035156250,
        405477370672014077804828167228313610539771616458892822265625,
        573095335897085133966857406980551719316281378269195556640625,
        1083703278985689351617024160145709025673568248748779296875000,
        1238874876866256015977847150183691676938906311988830566406250,
        1119139968098708448067157951689495281316339969635009765625000,
        389095400459954428745760324049655148992314934730529785156250,
        541835295317410907330340960714854951365850865840911865234375,
        955762454309403249192175593340087140095420181751251220703125,
        198638692571001726867878466781016562017612159252166748046875,
        546200390447749104299071839691063963109627366065979003906250,
        504729303975815246421387468250960931181907653808593750000000,
        587513047073728353953440839972913569072261452674865722656250,
        353932694265200513191499302677418496459722518920898437500000,
        1000948618748044516337527331925876642344519495964050292968750,
        372639647154544940197172792820006861002184450626373291015625,
        1232779555545498875008827247993948193034157156944274902343750,
        60175564799105149157199354344179772748611867427825927734375,
        562859440919761590823354260044644499151036143302917480468750,
        258493941422821148397315216271863391837105154991149902343750,
        176011381648707415503191908813094518390484154224395751953125,
        335353164275832498564261161702527978603914380073547363281250,
        1102246525043236193115454780913665466561391949653625488281250,
        734716152320058531075017457657752357594005763530731201171875,
        638764506167145194743838873838726611238194704055786132812500,
        608225833692744063484771077566339851186093091964721679687500,
        951637047991589121356816773471962019449031568780508769062500,
        56128916775001662692090642760025410008995964460552193984375,
        70711207697651930258485826494269035467954624906149638203125,
        620785745700233764888290560598116935977940574354946157968750,
        631052008358693060856028020340828326237019414201346171406250,
        1215997652249820931348335031997932737048120166502178170546875,
        372297112848620521928839322356144087943775966982662222421875,
        883331278078608895781330398556600332831225262560070016250000,
        918382918864572291090535425094080815454798179506674540546875,
        1261527591386501914855805085261862262917348346701193583515625,
        597766959210548807389666797121161214032957529934464680546875,
        988511677042920521265891382022936224352611997301139485234375,
        287636008774435984121107288956907117430421630512942086562500,
        81047490230348763043139969305161425576624816730466909921875,
        113982482621061929780090601627470402833154039634590738046875,
        463314911458236910290772473310040379671082168796320908203125,
        537854807767750514641057889659549402527180164407551971328125,
        111677167934025626727971739992284538895228778331525684609375,
        982377029273780168387469635015777516056305218873358803575000,
        1052770841326099765424601541024180431995622600876677376915625,
        728583859910258979653008282184600830091250,
        188528252109392635584049180843676175902713197483251722907625,
        647353439550669237111714904185091355318390531562631016754025,
        595643289139808244726241235745297774826514153357227267292680,
        641446935467126571577069752042325300428646473194811090210411]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 11 103 7
      [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 117, 118, 120, 121]
      [
        158489348971613141575887740685910623732002956746326644645760871238192881522209474940049,
        656598731453825872242963497127344012604012249377638956389580752272513366306296396180203,
        184218323089615329362931234122830674073761275736697090515163814567743033620337625301548,
        502925398109829769325575179921039084456688385274412701501561936765151512259389719163729,
        919737742523389898884085004013592888113532955436963524825740536892006026112127479818735,
        994076816755219561623098622440188999847615855947231722868112526093250386719018192494718,
        1005733595279910536591488975270686365971875489133454848063564836090140143570429412196171,
        1094056146495487717650791369299745192865933116938041424534999582992000419757059449544477,
        743069056729296308868761156368634247054863836219192635502520944035857281935158835887699,
        357306299291931173136881290075851960263754471316270152540680603396997037876002186700228,
        289386761081440051134599697612496734661284044079385281967643325381225405286696131226212,
        546709616592035633934846173973381951096970008707357953131594990228711038887750009086139,
        733304025497392435550404193752055378044256486636332272308913617563574519320500576529283,
        789919547848909507526509509337401199614396124701816277726808831599699788725915396474911,
        126454977487825919981116708138620051380502961690462993884145788973006336658965149976788,
        133560100932701389729152702924729955504082154159985431880912274898607667587007630910494,
        123611419021282933568771184210099788651591764760512602109787477583120037692613658646083,
        92738070764621662220712892737113829986481649884274572735392201653961923332382057809843,
        1011873562193245146414834262485029302727412724581841400841512962797437665119640763148514,
        463596517768611950926157965223016395018093562414332844694950814673108874628957014548822,
        1028258416538647799134240097306638550894693730706525204542419728081614962640516555838882,
        314661962948024475167583368905138177211568718916407072205778660243726425105320279655643,
        162737081764551268949094945614743869898880075780548171846726711559723824133381876683536,
        515473042306400681233493932455555654096760299368994102944305129796910530043633529035817,
        578949066785264962206983155357861049200401532311119109113647220832275720321106945517710,
        83246676710231729207029406255671309211466821527565000729670764636251658109868945023185,
        713178500060672204921846469562106337771692059618167254492084880291090930020503050297184,
        71241569657566819045388434682569351923475000838303723527737522572475906320236926757102,
        443392994026875004598721780988576445798307252022878064762205618291256537542667912434691,
        635441787097222160076089138278342141135921133883876799424395746824815853030070978904441,
        646221659368897566953817329697422634163011592776639297981874562198263121759077073901755,
        132762202840308541633357420310752253571027852612839068991579349623485640999829745299828,
        264054811393470812438054148415248737945590116659474252601569197466600205098512299446959,
        418048795295432331205751848137112416221778179032566501575410834119202844274466391130872,
        412122226206136821342110911910465672635753318511952189874374392826292030181148946052196,
        347185954462687228945195188715757584465576334098284751393010688755730193330516500668742,
        1043559827091126539451896636044641888907027271195157394344729032531999487633116838504615,
        373137362697524344512875604214447192712021886351722433484039794120651487837716145811275,
        363438090784975750313099716600492341016079974234782596971881743113984683683873673531635,
        532930433411143052798765571072352130877201775200963098777358589918063054855598583951619,
        503958460121257462463363324174304080109212172202623278345191078653167707199435597829420,
        165433682875468525679176422216507337289074097952358383623763007951577081294036587355906,
        988708078115423649042047061605702171499315131229181392631258349371594343354494749618254,
        377348242199288691135830604374667322539580174701115843833159250193147983156742823890573,
        869000820336676269394831822468285200388341201340629834639862917732199985833038151633033,
        157716148790066241320636330719605754148341579572546340334232577978165799021687019206146,
        978673705611578662150590966203740364060703728853651162944701621594491830873562382215060,
        517733952248669270634147470591548080826046051533310195216706482794952960802659970887396,
        742533870939282538207235157396446592604593040139876689959666307915528903847748354847583,
        531558697890571832365061377985822840668168467071017025097348238282000950699134913414131,
        396755291674211772390897102872422933688402657002587731884760403133789610274280711058038,
        922598128546668637272987960071492978032625933425981108175028184603432962100739183217061,
        338594139267409270818342711194288184606910774298122929262769823097097733548486250002359,
        476639153202448575555682461605099728420627969093051256445323244786452330270074461879259,
        13887316662766949604740435247517899841264240271963554326762563588031931882649391447653,
        887721945966091767328152732064109657496396523801715217943205667785839749181471003772005,
        1104383043922447793203062268265987521959818578044574810007795819312890894242671256845009,
        1057150304003778947634847094745540203705108982031457566062047281508670890350770817587603,
        326078228355028545654101857543718714041609067295176810714053671869906772601609742131413,
        839370176827560356390574091727712824788828675774976648726159340135363890862762599139266,
        172407753475371096930217706187883028854220094234761238746371068167087165729134874106099,
        703540285463217704440224698669007033382129705945935041621754659278063396581526905950928,
        627205832316863330234509602780276959688757369728836223220175843683305387631810733161721,
        359796579890995091778997379590327525235582752308922226044949384522511232615087472235504,
        339286981543074810665937553615000032080664640338874692636638845069797118732763296473229,
        876097493718888275846406615701482561014120400560665556979735064346311346741484374650025,
        680486781028121001430422618912462370670779932016996308117509002685771795997566106804580,
        936343033108112571057988214589686933935151167149224280572856307943296663453010095745982,
        1003087057243187318517360439998667585618632986504378733819262786850562573621266298568035,
        1077675091174350016945268700479426881653757615360001793998126709308098024680231758131433,
        206515432581211050530485537378740407553653304021026665861466592133228895434514853608522,
        97427440869787276944480825422650449601408396509207059815387495566707058251371843592713,
        125313396833763324402961423749583764727008047170442628132247366631341128328834411683086,
        447084734005024159276026948784806985789925645039610604554152442475537170183005413040062,
        1085345602522987023959856718279711014741785724931472533960400232334954289822410618231876,
        952351694099072142501392156016529126716443586719598086206140745454090113159680415616436,
        842460635391721659791860870452242961016364938474960413945923452715732383491938160702670,
        531114359233222426268361957832220731978776918585086739765054026980055332565400461064090,
        137198059930493626162044707298476055678070106185266161729013658258765023765527059716368,
        357895488356409716570302090409936223422951174600390300360125218623379368122142441529056,
        402304352798857689573456633826631037202521533804170129895886730719313547642761647968207,
        912369993403879309086360866784574531259105501081652071700890393024611827594910397642808,
        1025891375812414121726762084298299579678188503579926641568877723777179338425741194726882,
        1002353204860516786287436531508431508530024537805845194651050736546829845476423459774205,
        1082898434278686216076309577195463199103784602487659551234854533824686010678762351295569,
        305766112672272167649861496650055813296394276088773844194764297930135944450864117192280,
        400935738463256765011247014078418030556216010172548024591764429809902790325434341913604,
        160079075782484102921568270175128582228036099135817152785207951566746039181705208875091,
        1025077762464263224971609565619197720250744291429707936573637963966335049438501828984743,
        1090372495793118201297750281917112929405391527993730085936371274925237056510927961171684,
        494065125486230966334423975927161531013164224126925516468073334662854451580439631352547,
        610144110953843452910754022148603887063491423342392187663024866607060874452127704379796,
        254394946488722799741406573469196657427800504542747703648208209798253184603722585063644,
        18760564342013163584028036058942932550639843762878544736830948580570868182625273745942,
        287429839780888671086697218503860345712817048279577036305698080023310168415972546249650,
        219507824783377008228765451355337338818481791271193682933836374843104263136116033293226,
        822758198305657455741222488658486794836889201744892324192449163292472449872370947447064,
        261343724447092331669561643425572095601035627655301984296615939285004727835978127199598,
        877246357400992401904825188280201566055967859368341220654355809213536164688573443041564,
        270427018298483281708285317246698861593501215203161009059421112440240945939786283114280,
        232782173901896045926001258258422300644473036313118312844755745017130634817813042237930,
        57071994123742387142343629003919714469390312145652554503492150363908430386383579262879,
        954979073470319747374549962822323785358281886208267048714669709301492573884811149669771]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 12 122 5
      [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 125, 126, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140, 141, 142, 144]
      [
        3761581922631320025499956919111186169019729781670680068828005460090935230255126953125,
        8867222205201882271951354444903828490464237251089674174409083207137882709503173828125,
        6267939004008259083770680214142645958182251814116980881408380810171365737915039062500,
        14283900173790983108671292408423936573852648136695453473521411069668829441070556640625,
        7040236911707540660846127369119201812916030575051351547699596267193555831909179687500,
        11190375200618985519700127838146897068450822364249486184917259379290044307708740234375,
        14285826103735370344524348386366521501171186238343668861716651008464395999908447265625,
        10130921138211567076934034371930928550523012647566201138715769047848880290985107421875,
        3317287088408191936500370986196608959271740768581793190605822019279003143310546875000,
        17233542113239286123342794892199493788062015543760541191886659362353384494781494140625,
        14869806452049975737065732692755405420991193614355108110203218529932200908660888671875,
        4931674478879035662751922349661854240814831858152889054736078833229839801788330078125,
        15280471415570897181160781158105141625563774647467152334456841344945132732391357421875,
        9837833014504128550150345242383154234567838210268053700247037340886890888214111328125,
        9682742471197397359297513861985682809835752730964752998943367856554687023162841796875,
        14720859233108990579352321330014481851831400702201868568863574182614684104919433593750,
        5674241066825070151483776003873411476080036719427113212077529169619083404541015625000,
        9836126477334126143775072376861708964388298498393581326126877684146165847778320312500,
        8173218446993280451838155995502351482530443288476718066704052034765481948852539062500,
        15882646360206464586871403677040516228449848652737319554262285237200558185577392578125,
        12919234767202875498095364731983236428677365957573552890380597091279923915863037109375,
        15564025912000956345245954573643060530498800041188101062061832635663449764251708984375,
        10415063601372368800447604423274199384949478819351043057395145297050476074218750000000,
        9068478837207138072982173367293619800429843071098989781830823631025850772857666015625,
        4026962764776185814565639695419902278913731018261668026525512686930596828460693359375,
        1680416327263925483696584959474744808442456256436514649976743385195732116699218750000,
        5979180922558771603313961938661863267915680050790250277259474387392401695251464843750,
        3327454307122007325717903924948980722774213473492252218992421807058155536651611328125,
        12129892447753891277706138957566938877614626307889439115567193586915731430053710937500,
        10958680888882462362269878039432384973778597834504608171872592469014227390289306640625,
        16904596206286742969815625581220520930813342399858029419706829865150153636932373046875,
        11813740684247126103596079183978782111959680807001368591162377673469483852386474609375,
        3198394268693921353069233057255678377456864390794505081200378119550645351409912109375,
        12142102766586034146877767587082417132083376145913816979887590785197913646697998046875,
        17251871247238325441687069786897088333570846114008106863363473896473646163940429687500,
        6126851610269003588489784790815327758731613332077170497314000385813415050506591796875,
        13442588554177560310788849860843593148665177280145380472671402709513902664184570312500,
        2692760162201337651828264382607419213096006954423550506422137184686958789825439453125,
        4851955795059335219274593374122256737586356096515024844055647666834294795989990234375,
        4691929798597820207025406221454399329973633259773682874023305227003991603851318359375,
        8942366787211545818181576841046688923066960353071224997617656119704246520996093750000,
        56115192210927022355894292958410308247097003943254233487942476361989974975585937500,
        1034004238887543495204577543338593041377325240405610496568945743761956691741943359375,
        18516451470496529876932460561071877437386505729233884593103271730512380599975585937500,
        2304887981560022301575723764197459365033884204655650617493784741103649139404296875000,
        17409650602146684961853983215991136277765697895926416404560705634370446205139160156250,
        6484371628253057404998106188597324781370206681676441001567380477629601955413818359375,
        15692786257469350853427411202958225374540540147695672213617902523525059223175048828125,
        16239750867060092725672770556483424947642015245032767972528543647333979606628417968750,
        15300087696501993166581409024767448493064607501236367991620619070321321487426757812500,
        10467336215149365557711141139826644560757710227273603319869772169344127178192138671875,
        6225818583712249037989799576466639544002674083190259962865371311351656913757324218750,
        10580190008643653652856236510842675842700914660976518888446662458591163158416748046875,
        2677159454802628099635412707324853531172394318649717987117315463989973068237304687500,
        3761581922631320025499956919111186176134806538606802917001914465799927711486816406250,
        9287334582531901281565321537772550905937562325011331022156403558015823364257812500000,
        1696330982654200291147131729766019198237786648776553587819699534751474857330322265625,
        18335004643164836310792320815392893336816146782666128950207874619357287883758544921875,
        3753795853718707039340231019496211196020541369967943590896132443718612194061279296875,
        13537322429120096228622197002105421007690203190343414263452359591610729694366455078125,
        7982159195099845499243973116615147220334669664089438934811872238911688327789306640625,
        5121060886581044620218440276886782491524627199721445230746920311778783798217773437500,
        5011808757063491681311864311488960584178558190238791708796912392869591712951660156250,
        12892272099391576412516224896850562092823139656618042504138023284882307052612304687500,
        9227716885030057338374304996819841996356530144374197277556959306821227073669433593750,
        8868354303901374598753697276979102739427110513881888137692572603270411491394042968750,
        3814059258420828107082949374698736772682694855530324601548914619058370590209960937500,
        8346332135990014238208869168659570153106313030479051772542271284922957420349121093750,
        16777571469609495369118216120426131512379366398424185291560206678695976734161376953125,
        9665377358333090912695313742985434189540994521210822275179452844895422458648681640625,
        538509275205601086945383089596374415581077667612659379013874310024082660675048828125,
        8180052993044042602714685931071027401032624292727631474917870946228504180908203125000,
        15938499610352931155578030329369532904492995207013044048093232301019132137298583984375,
        17604387917588105948912186436615879044997459202705066496836212285131216049194335937500,
        5718143373119771492635074116576230501215185229364561627274977832987904548645019531250,
        16390529644980564424365256799361439305816729544726498976327801098071038722991943359375,
        2030768920823655512004219532181874390873720729638090097236070756755769252777099609375,
        17705177745182888232049350315565770988904984369620605403267228032067418098449707031250,
        16106936796767913813212467951740395354239358362309334971658887046657502651214599609375,
        11295227098200735510076339278289674091331463537987847259725577534712851047515869140625,
        7578010268909046625970156671953629440537679144721203189874358940869569778442382812500,
        3327454307122007325717903924948980722774213473492252218810522866703569889068603515625,
        18449806800194825649858655327369581945391472255517234471474508975237607955932617187500,
        7448646352544653679059393477641522095260304575137855932628840673714876174926757812500,
        6385300654291866199605678566045563041471571589007160554102705533571541309356689453125,
        2247739991908170706900818104224640083129428475296341044980709557421505451202392578125,
        14186464937755277843341898398084276163449552438949588232984659769259393215179443359375,
        9608929924061449797856437416783392808643783184483784769440482707299292087554931640625,
        14759943186849203910564753141359933800491068921246715263762679354555904865264892578125,
        6210773964926111982323426723194850909591397872557026369452432730615139007568359375000,
        17679656421487797578660581649844970529209418538267390103585262834191322326660156250000,
        9478286647933957338847735037182501894056118333385361517350703323908150196075439453125,
        3629979265386423386634330287769450410219262066480183648309321142859756946563720703125,
        10683098356120977927024080640427400335896077902545481109720037470020353794097900390625,
        16453782993268372644628096046578900799328116458014519439600203148104250431060791015625,
        18208762844162221789245497731934867063417475883704568750436487294001051279693603515625,
        12143376033811519529964850434829299007105384406177119364042867892575089635040283203125,
        15384161289977630249032404038510651276941776802753337337960394502521523329406738281250,
        13830758967122410820146472575721081602040124672897978293831346336675905884887695312500,
        1746576753872639715291714335774553943102086222553550116929191965568157938293457031250,
        18585825652003638857303201017873495420771665626080522054552013113656131121307373046875,
        95746217527819663698718547752678865970719926151496834235018752398521688751220703125,
        1018612034387870127736510778047775864858985896730318805237802681557010344177246093750,
        1519012634440092341043897097275773054996454724582880552591009328511823410034179687500,
        10606318631709140224605715676769945521430620616338163901204920874009337540771484375000,
        3607104743186858685038750664743640438952317146302113373019427960465390032867431640625,
        1678205002596152572248212575566009159358937967755980414962618324326382210174560546875,
        3761581922631320025499956919111186176134806538606802917001914465799927711614990234375,
        11198522901287162520852388980949703931308958939127165558661590727560655230605208203125,
        10102178902068599722457055215354139796642181731737625268104382015591943361033119531250,
        14068790201921880116742457437663854482036061198398056299602832327641845745933821484375,
        15435315625954448689479475721927192100904783063117674608668317245730963378459909765625,
        16771677670698998841315471985969994688975160447305939250172475630817629843829192578125,
        8994575944222566281958136833827484164313896579687783421954207954762809334770494531250,
        5690843184020984645520297885033398497445377173267471108606069078247362410599934453125,
        12694933200531969340390481545060721778114700283309524364912851143637459719030040809165,
        15906137353253295386541127383505711463809888363328598299944320762451331883847543098930,
        18588636526790038142111541615001460731465816470837596695408697391881001639886188187290,
        16085593160044236502571299827354753065546383474818250028711870929156438298622504052470,
        13891870474713023669053264896319164671911922598635797218360518494083355919275282263665,
        2011743894946214773187731138429973593594073281209326431974371292512746069779146390455,
        11886194313756300489526504963241834775609848493587871847714681429343016042587732632286]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 13 143 5
      [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 125, 126, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140, 141, 142, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 155, 157, 158, 160, 161, 162, 163, 164, 165, 166, 168, 169]
      [
        1793662034335765850782373866611092648038735285601940187849047403378932585837901569902896881103515625,
        3946056475538684871721222506544403825685217628324268413267904287433651688843383453786373138427734375,
        3035966708612991965161052265616868304811547654292128777474800427338408326249918900430202484130859375,
        6499542446211630509148622461033821096915529800671760095732813755642354180963593535125255584716796875,
        3552541374501692530186375939200862987446703416545487551575326079511540910971234552562236785888671875,
        5172749115469052480134691123415196532049500845088577715498619202794117200028267689049243927001953125,
        6497590941918273195902971238266948228114463656681025184808433992067477902310201898217201232910156250,
        4949726613049370822861091382739866561066482930665060954093618927895903425451251678168773651123046875,
        2759821963440720291560537239788709582864919810859642170224742541151385921693872660398483276367187500,
        698408610770439713793106717444468730735873516703274659620827302664025637568556703627109527587890625,
        4990780959836305989958017577579316044697415416105054991537277875313094455123064108192920684814453125,
        6700640906793423790347781895588528341916823891932238039343891489174609432666329666972160339355468750,
        2572546009574216644233292835233663029704007251287534404943398158582823498363723047077655792236328125,
        2844241090288176449870498004383450334566415396288209337495936357420589501998620107769966125488281250,
        2263242289824517226850596065905977284479572433170391210482258470548799778043758124113082885742187500,
        3703041073887665748636908404698734018037228272689859799897058034723329456028295680880546569824218750,
        7895648832851972217016140124053833509201915730167613537713103277759785214584553614258766174316406250,
        4172251237792065544417345342280899668748713849902107011244183076836833379275049082934856414794921875,
        1103770881709604263711810555684786700420803085671310667971456442870703540393151342868804931640625000,
        4307823160304053586393737522342088455601885146371442499913829993207770030494430102407932281494140625,
        780465754185721582309727260395280491439731076015001067359803943457308150755125097930431365966796875,
        396660573247550415534901871435889610238074591854737688300172604449755908717634156346321105957031250,
        8377992207076962694876805350093034172099936091067258391788634408481328819107147864997386932373046875,
        2600118555903054437579737981874596300593345880963918096383247213765343985869549214839935302734375000,
        3891370967126206787832211968133985925900465684592336368038956173620590561768040060997009277343750000,
        3803413296995548235330984347616301626577414473815268790659639697171456873547867871820926666259765625,
        6417694155877498553594450896909287112167432543471778437038470499498288290851633064448833465576171875,
        5055566104016494114271942099285434211162516826565394012504839338362216949462890625,
        4933403343756849333550586313136914083916102802191790734900531112394617139216279610991477966308593750,
        390095627831520923621758103680745939439391370061936293732636482634035246519488282501697540283203125,
        2670577479244530889887770889572568725737923358328629867180017964933824714535148814320564270019531250,
        2973266956153467839931064585746103007272637354449010136303241380595352438831469044089317321777343750,
        92709819395821145720771569307252465860914482604266900300608866825058385074953548610210418701171875,
        8771511083599515131104560429760834282923334058670776036768096384221848893503192812204360961914062500,
        1373126194808640786020876298788549888647593306227033887957807156698919470727560110390186309814453125,
        290478883472172770564981177298203551270407975081113148606640206317308638972463086247444152832031250,
        3109575745591968133971343191862059501045261613591386990097923699522548138091224245727062225341796875,
        320644038248326209691374761595370673540997409584707875118734002181286880455445498228073120117187500,
        640438977018276795720256670820871223826102020051824452890596757398961760671227239072322845458984375,
        5741970566666084392550165254903325594686467024691032088229724646072933016810566186904907226562500000,
        1169732339715420506857819029725103966447926841165928299644302992684930243354756385087966918945312500,
        7557878577178582767746614599910577558067302073495938681796248495422718972418806515634059906005859375,
        6795668814382413249698278782525397101459323010439928797139259606533234491420444101095199584960937500,
        2247516111362944907869585171863427944524743029024098623855091354866713568437262438237667083740234375,
        3392955028616356651113191824697966389731527071312726354069794534725945934565970674157142639160156250,
        6759395317458774050611669285391691283523603557903576830978444370109559370190254412591457366943359375,
        7121729632524882957474686837186165320764921648460767028158442413380091183993499726057052612304687500,
        6819108396650971908582790416369540781191579715470496527161819742138637311567435972392559051513671875,
        2015769280116347897843438313509267405802422114826966063026462177359403990660212002694606781005859375,
        7832651827135622914670513314599877278838287978992318331972241943058821445971261709928512573242187500,
        1851452217609530966528699627319360818236028100631405977536094491847078866296214982867240905761718750,
        6613376523540266382877446596353262278363360660442481808491028971719316587041248567402362823486328125,
        6106743626780842293053627640036034439354580386521438474138391035090373695609741844236850738525390625,
        7305446933024928241652484471741013711017625718657488469880750030854271012824028730392456054687500000,
        1793662034335765850782373866611092651431468266776467760563809616947139602416427806019783020019531250,
        1504727959619321943924867168653071101510916919069652117840010270494739022367866709828376770019531250,
        3865199388258248831937677438084830252040490035841602541413254690016998438295559026300907135009765625,
        2240145486081999511245276179010988384640231243533916708285517489713251795663381926715373992919921875,
        6217427010201864601481624577105688599423012855080847636888735115096588803979102522134780883789062500,
        4435038697780574603814274784988212578339087868782036532715268888698572477689594961702823638916015625,
        4637466590032334415800605841431960487641217549351682687090073545074420392280444502830505371093750000,
        2394661039897006645511473923695671261874993689587409978080039299327597402749233879148960113525390625,
        209161396378039978360140378472254766048222654200725177632253273659801718691596761345863342285156250,
        1480891668156387680637735527395163946655210323808311527493154768908567575635970570147037506103515625,
        2936074755909978180301360004401720747665424954835500874353399518928425091100507415831089019775390625,
        3841665208996958998735503642473183722295191492338055170869398624589052815281320363283157348632812500,
        3079431107677067431342950514682103720456655563171825533772111600711591397455777041614055633544921875,
        3415387893166664508434877828962138983567768314164505037374468848015423414064571261405944824218750000,
        1560955478281701148132164671643819492591886718031355872989684750043825888409628532826900482177734375,
        6335734661255407071014672258239954952381335686933919799284198651053901242063147947192192077636718750,
        7704219447186340241061457591562504159101155469792808479781610640083433227031491696834564208984375000,
        8785055557825395356566800717028812754427009747157638629578992375676238791653304360806941986083984375,
        7208629144329192148945645338342338204309214018051236745035719224857973242775187827646732330322265625,
        6011484427940327046906308622601799798035768917392755420424623507352206838870188221335411071777343750,
        5797322705093231230348420463020995684301715541347846768062239408703106846587616018950939178466796875,
        3789731206866471629941532416158526785683705663943993264359752504155665064899949356913566589355468750,
        8220541425267754579085650289347114744827545330322390347370896390710726109318784438073635101318359375,
        7838368328692060388006156971887362270199041926092434459134681865736060390103375539183616638183593750,
        1572018526188330075129470015395959641421702675794914214475691578638000980688957497477531433105468750,
        6331257709949285596178985932195089702246355052748780616218585753157126869293279014527797698974609375,
        617918454453363841505866098850964531164796899499042889261330216274148708704160526394844055175781250,
        5055566104016494114271942099285434211617881739009305874787969514727592468261718750,
        3456139322460248791063082334117428417985529096426882450595463334300594115033163689076900482177734375,
        3774581137620209143381840557170175061385419608470181075144025435658685243950458243489265441894531250,
        3255342481836474510424590808234592444818520342513670653898509901721569915549480356276035308837890625,
        5127844226673481669916119175825045162126423437999891621338486072242590919428039342164993286132812500,
        783014752068130738017361887562656795530454301911012227416920044381070506598916836082935333251953125,
        3440299005987064155577540104090335555132143199253098043345237575666250850103097036480903625488281250,
        4680787110985397275669467529540690196054184915869210419168825512556042779193376190960407257080078125,
        3954001531894848045861155229186370232244699786345538052518043621514360499830218032002449035644531250,
        4918045146329906192831662835097668080253289010080445205141680080693229062788304872810840606689453125,
        4116619627736149388726863011077780102143781802971387019712095947376335350170847959816455841064453125,
        7710945305451730125414614273208093059954984989441420353329430841367580337784602306783199310302734375,
        97369425675241718396316097902646982736871453176885421989008596839736806170549243688583374023437500,
        6611263481543568300782048595646442794432261618493210957347940323263202344605815596878528594970703125,
        4671099938215944650390772221916971799354089148163645274124349303153886528278235346078872680664062500,
        5410718435217288729022013416475962241262677014039560018649914803391089724143967032432556152343750000,
        5054904170614811794796094661333661093763634954489301199313543434432986482672276906669139862060546875,
        3921262969052039159388710982887342854823652712850390297189205095946473420553957112133502960205078125,
        624435647010750041383710157214209565830637352290778772839098818015055142110213637351989746093750000,
        5441231774061099098354840323500089259329465584893922868573353283457485704188002273440361022949218750,
        4400714364901627465226242967378658887306220611221702349251973539270458331884583458304405212402343750,
        4525266286324977951363633596987376167294841586034421808537442142896708376225433312356472015380859375,
        299915133408493548040842040847551910004548396537116467618799877570428220977191813290119171142578125,
        3543956319393150006121173531850654033048068612426596885829827884899896413116948679089546203613281250,
        4591111723657071803692572806589158634885758715944732304168347297961861646675970405340194702148437500,
        8766182059582932117769728639585401995358368525529885381602358292799439964830526150763034820556640625,
        1793662034335765850782373866611092651431468266776467760563809616947139602477545849978923797607421875,
        330195018227745058432001053487896388331940034382889465958530505532033098154934123158454895019531250,
        2525180234979141056598183324363802452540169983327811985039217989555452236459510773420333862304687500,
        761963326815306167942610082742284143384125750751438949797732251425340251105440594255924224853515625,
        6772894083205874219630358127565951802917836655945093453685992579587623516976544074714183807373046875,
        1409355235043436963958317520811955064542797183515055810424504439684226166072429344058036804199218750,
        3238764502888999750130025998236960855904697882258348022407837298797788238760033063590526580810546875,
        4222412553067164408043822615618081904273720545041295204196233379640459091105031445622444152832031250,
        8280605288118390327988217360190698024845765500351332072468278108024802746459430351853370666503906250,
        3934741242057888275867312358907859312851037614168888177110819688598331776405071652878050468738281250,
        6501322635748621250903814881843028913185244623734084644717319864935115162684181860424504524820312500,
        450691022535604966097658026722398310808140487504119063386087169486275325350974838186030052478515625,
        2534047657808746248831188893023537835009056278941697613357060584990069430005487061358217857654296875,
        1409846704878185322345645119778716681123499292467020136008767078516291562079526825679764992349609375,
        8357981566642178550424560957095827537921921477452907388347105336615778338153211515573487526529296875,
        6552112285112649696961623386058561660271075345991163578747267533976141469515465765685691588763671875,
        1482613991513830405573898872186083760417191022713274971764421695328894910517270826152417251291015625,
        7351533692097868080275000127243226419611781286640546555587705528610464482589526182837890144937500000,
        3912824425418986553419161914721094135119257950350968225996653183538671081072579175320465828531250000,
        1841914816733960229667636307300240585344190878710502853346077946050049156001191853040528777484375000,
        1127045759119003403292721583703138193390121136705533082046967231893118752357070113642859710101562500,
        6810175660207576170136704275049385928848290298638803232009772704647213982578894198113579238595703125,
        3109951478315446971371378148981142085765365508220619869444074382632128964177306295422407751464843750,
        7042818092455508370171412098983367309448856078769823767674805915041401439117761371118916243640625000,
        8133988688885107943373615896827211927082510685537758590646605382799331648907302622131162295654296875,
        7264285336560487922476864482162859220403363029601513247692553564013418492838159651060486867154296875,
        264528837639098855517577381627680543674953221137929766734519543061570179324416630125220629734375000,
        4509149711041508778051206154877810717321830621153391788539198381524641945361508987843990325935937500,
        5422662723264246006792790550906456507983044352876762270945169867459269104169653915664144768309453125,
        2459197631990254327358765043866671046145641316827235121534872046885236340939351024513549897467458050,
        1104831754522053853821642232232414080649497440987621946772384883072568187596302295270839130325634225,
        5432283021224249277295939633934498587792123931297479763414088888752375552333709934376848774899211175,
        7097917966860733921381873382471793607140193302863531119210306386335851868149043548187164415114407775,
        617491177414868861585565280110316152960862501595388994495930424648817972032383203163149303173290050,
        8023102619344571409831762818394652763034751831472276292470017794688142960194863680036786203059671705,
        3280442888965860619658881708180891806450029620212964431246192961554961317248415281615297615156851036]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sliceCert (F := F) 14 166 5
      [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 125, 126, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140, 141, 142, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 155, 157, 158, 160, 161, 162, 163, 164, 165, 166, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 179, 180, 181, 182, 184, 185, 186, 187, 189, 190, 192, 193, 194, 195, 196]
      [
        21382117680737565169124291737211855030521575040840389583695499937283189127897042869363986028474755585193634033203125,
        47040658897622643372073441821866081067147465089848857084130099862023016081373494312600769262644462287425994873046875,
        30790249460262093843538980101585071243951068058810161000521519909687792344171741731884139881003648042678833007812500,
        70304402934265114276080671231952579340354938734283200951190803793787125852525476954468786061624996364116668701171875,
        35442998267590588024340425983602370898592562787697029773933660696040614298402138260257743240799754858016967773437500,
        56611636885403669342816180792109902768489410423329668908025544761949968066046257053613999232766218483448028564453125,
        70322192856175487930301382642677939603740332684717180155324438449734945465879887294136096898000687360763549804687500,
        93767563853062535345243170097219992792603038170185954553187429479247174974460010687948852137196809053421020507812500,
        18846982343110802580124180718349558846847590609620350842107743222899810106238382978460776939755305647850036621093750,
        64498270608805494905324766175372953174579835670632858678995671262378200404644101872975170408608391880989074707031250,
        9601152737962957742225750731657469585769355645981550007720418292148691899109969050130075629567727446556091308593750,
        41071978139830195728617057451952298520637806766350123164467040780102068445699126097991893402650021016597747802734375,
        31478425866988441915826035295019103334003659524709366620198539357726330730445629679792318711406551301479339599609375,
        87950706442960897500988986937351224297446285758962163520372041988872383305037017109384578361641615629196166992187500,
        56478287634045410861658369002925513640442796139105765828397533830754792365247407559536441112868487834930419921875000,
        63472332309880063032552494858310038302574027779269869715278029819923442163970284113361230993177741765975952148437500,
        92546830249565342896834383885101301079131143645772225523979527100213167780697054443095339593128301203250885009765625,
        16259878749223374721825169182289465318823785429327216153074957414550433362938897108307401140336878597736358642578125,
        94281561953430526317758982131378472839460519603654477534223850669623372155493667978731764378608204424381256103515625,
        78357398685007002022390212715937198098000387052566812582296287341925819557378329882624257152201607823371887207031250,
        55958637616268352464945143374065504095799703345346393885303195656866115013060303251535287927254103124141693115234375,
        81618049985002037056633560817688949143114767847500496319721497885341321637878153616441068152198567986488342285156250,
        28567740734101691683975495006940267643622586372248647488066704709681881265911917999744673579698428511619567871093750,
        54073833141051344914963639361391167495759901031450285428850799632078798781856243671484207879984751343727111816406250,
        87076079932462421963304899720999643684209865249077764944860478050590388700118171794173349553602747619152069091796875,
        79055900202243214561378778905884043055102588679765787023354720944092339498729393731935033429181203246116638183593750,
        26033889243811771390970342805301253465464103967356052908366040244011907381187220789087177763576619327068328857421875,
        60267044353681732586287761918132712974101505596225190311727992753532134884153492748737335205078125,
        17636463369238263700744480119319923695779607152587314664337487331300567900208009497475813986966386437416076660156250,
        69281269049653390465120348181825438810547632207323289473659016226373880457077569783308490514173172414302825927734375,
        65696943965031973007990541634179596717515479047895760171629117597233367452716490397790494171204045414924621582031250,
        36789413024002361574896605735961603152475287424370893434152010386282093644394475262515697977505624294281005859375000,
        28921998229982233520569897143300595008532796140298390505253040908919097700009726015224487127852626144886016845703125,
        32850630272493922577925960929285520636099729753347461779039035540238362551566930758184525984688661992549896240234375,
        89806202231889961420067851513797135821253152523011544883808649916435081785558158795623739933944307267665863037109375,
        87950671308005361178818073915559721029787791336684904049635967110342765979194568082277783105382695794105529785156250,
        33540301984886766366692964750768124584024342267309021709846611240891773816387433360119985081837512552738189697265625,
        47405335099863403122162104972605037642114138908612141892705629760553119795597754038141147248097695410251617431640625,
        89641834213710716174043055275229422954515618118175820653143102260905212934349872710981799173168838024139404296875000,
        102477327952278638605518569382449807416019075623775144651721481128600887153604070967105599265778437256813049316406250,
        92573088434446550489505316286202877991109782256769543096714967440985879533477120872930754558183252811431884765625000,
        32185217169403071048155665913322594556154231704319741998419155291106266919901046641427910799393430352210998535156250,
        44819565148350660211363755384579679429944257445310477733011883793437239351629963746148632708354853093624114990234375,
        79058817241083730485769257837864236937555144464280565311647233452825624393407732970473489331197924911975860595703125,
        16431007539761375617566620144105314525098483269932939676722920357676471152068298220427777778240852057933807373046875,
        45180637354727199005973234892189535905532800915645011322493834333625424429584094276890482433373108506202697753906250,
        41750229483617816215098365648606503396487119353166826680046256036740390249484278228919720277190208435058593750000000,
        48597940216134240332476028753386494327742836035102371033540205750448287081236231621517163148382678627967834472656250,
        29276626284483202577491547153061786799295055421687920538244991073629271832734488612004497554153203964233398437500000,
        82796529159011442411929903460024089011726690768310082683617530484965441007691455688188852946041151881217956542968750,
        30824029159484057984458092578066851337644404899413614560499333436833160220803817797019519275636412203311920166015625,
        101973134789897496450744909252215159771867290508644828905230316045036172622681447386128184007247909903526306152343750,
        4977606055124820701712635426841201737330104498839405796429043081027611731236015568669017739011906087398529052734375,
        46558641712126308348263254315523551289509093315307032748200858322930811112813631602591613045660778880119323730468750,
        21382117680737565169124291737211855038610480807266780166530607296139883865757069791868616448482498526573181152343750,
        14559320248848253410895736605967266919715346894317480479120925178052831723725379919898159641888923943042755126953125,
        27739763584727924367210787242265633418363222962355456337514589419333111254897805686425726889865472912788391113281250,
        91175695576971027356154293637233449744920477738514240709543189066411413403259733634342865116195753216743469238281250,
        60774295692870960101848367285619511432164028706999549999165179074934862546268632410573218294302932918071746826171875,
        52837361548847138611706772802059862094833057641405238463633045106506412342400880177706312679219990968704223632812500,
        50311261768453997299652215094887260134270668786316285885867174867886505561925813978518817748408764600753784179687500,
        49620980673633779551825260098330435680272233806802983823020028373670729775896104385424223437439650297164916992187500,
        74784546134526315877973286117513219629179798990173985299808829264731934814008917911110074783209711313247680664062500,
        105046575860670964646583870895508061267966657050544800036891352601411323544264297957795406546210870146751403808593750,
        92396628661225218027036727609638492042892931930952164223141732957937595355213389325399475637823343276977539062500000,
        23102805979625298443169706627253947735656503349033645651218908353755357816192161912738356477348133921623229980468750,
        63816050843459519546284517776673254580095894289719518664167740139000205364279427744378381248679943382740020751953125,
        71874974078388794639435169867961891653303154113353179790773378853843637525077026051434359033009968698024749755859375,
        36291964723005874793359828959642275449189279779409616338115920708973220426898920187852581875631585717201232910156250,
        46870261831883647250263368310895227961351862646918146780716981449199476897522764762271663130377419292926788330078125,
        75288724313635083615815022735276211431050500457309978369010898662782074334046122920938159950310364365577697753906250,
        78541348637182519355385971581947921249105672002384392224432155646247513741328716285750033421209082007408142089843750,
        52712232689869397150119976282661563057030675625480492209433616781227219536334893668083623197162523865699768066406250,
        23792692993034600044193825055578778926238364560468014379733722881561750351481210330462090496439486742019653320312500,
        43474377176295945882583177529723200510033094020753930487545054029898975206554212480369869808782823383808135986328125,
        79562143878280100788742168991147547049356738385535278695572311138164881415442419854144873170298524200916290283203125,
        75100270949444351760830634928130531804632460700734369952491660312034304973309584152474371876451186835765838623046875,
        36784044481948930296190975446050686812227623457776232243434014738452357577355722462186804477823898196220397949218750,
        42610734973096867682526792547662614154461337258903794936566256512762146495265636048088708776049315929412841796875000,
        23109548693660304054787250792168320905599512185959892317218836539381079300120580555244487186428159475326538085937500,
        42601128068483169350154185847050537129094464655353123047211661652187210773401471186616618069820106029510498046875000,
        60267044353681732586287761918132712979529878366104434428071612295241266110679134726524353027343750,
        15594691506339903216233493924702913748068644623916202132671318894249326060010008010436877157189883291721343994140625,
        16779177695024519369759793090493388200452393781608396279137057016945219038717151960327100823633372783660888671875000,
        41590196629386152415652135652731489846961583975179402454966727123650032460835945791188805742422118782997131347656250,
        82114797235088822591539816597133764464702288550454527555470002510171606780950415149789023416815325617790222167968750,
        43650228835972749381147941104585920915496202017979003040752906075520125110667191137281406554393470287322998046875000,
        87763043910749031595236948805546390709624452728996117028515403536830966051834890251370779878925532102584838867187500,
        39345146005682391045946737220105834496854311625723653129714930317296640556803954957842961448477581143379211425781250,
        15571031279346758160686556204256087681442266225312727093156639128107861938868361484367142111295834183692932128906250,
        38669172300504853483903140782484648404275683917522162142041284616857813698220791565063336747698485851287841796875000,
        101463975441345884669136570161441459467100831864916830337144708589114075413493976096646065343520604074001312255859375,
        25856117451021411202544211181196170553459277191391571107264239492512627131143299052951078920159488916397094726562500,
        4281875906655956557955885293369376062066698817962915532196213714878796942342464859621031791903078556060791015625000,
        70848714053620204135051910667557868603046064176039242358408188491349530596825900818913623879780061542987823486328125,
        56792231230199502717918586788754164088204523856207971803879477396402712841179394320789697303553111851215362548828125,
        64008408484844225280946203685644053014438099175795520885144452875858338950811055045875264113419689238071441650390625,
        79214533766378119938747762773206675552043494459270315927712200760916356240444458070015798512031324207782745361328125,
        72550043751194992510775964743911562199373686968570922174595369094524211308651351348686375786201097071170806884765625,
        79033734920111294322165842244123802680993376561466602117066570889641793432045524525619839550927281379699707031250000,
        78364416199317475862690250926770870254353246875744317600803680005160941259706453010380755586083978414535522460937500,
        94453288205442989274475761217214833079795447985390776173196164127232948601146922396054605997051112353801727294921875,
        65523172078170880711240535389594005135664013629637336029714891448548991885469927609619844588451087474822998046875000,
        96660041542524876762079103037420870554395880295650533562122133694246073933042939785309499711729586124420166015625000,
        102648448376156230560863088995736280469704195228312152708394775075813015806185102274383780240896157920360565185546875,
        36292428579539896303113231223404550482710199391897144618502790274766864174124658681819255434675142168998718261718750,
        83494841840671504016699493981983337220656908492086557835004236349885876533605255644943099468946456909179687500000000,
        21382117680737565169124291737211855038610480807266780166530607296139883866485653651778875428135506808757781982421875,
        55943378186298260064805301435011955267490565557029578446996288707219620140669025243340684028225950896739959716796875,
        56299899256203055180887493259572557853439387097767996979140864772163002913549223471534332929877564311027526855468750,
        72721256224019307835097885257514334390042749066414755114635553090178727546631920475306287698913365602493286132812500,
        101471748617261452810500788658523209371544859785731363655637007843458115575208722258793159198830835521221160888671875,
        92342939801476719976843025547517867647541810696421361357209092259399292282421021216265444309101440012454986572265625,
        31989700412936539041594415315019860448350076350858627149596193145617240877659788189646405953681096434593200683593750,
        93437545395393345085429386373797471921802412802772159567633193030493798492109637718993942904635332524776458740234375,
        6755075872301645696190771317014332347570345709647240731188594576784690369192270970658768031280487775802612304687500,
        86107194624349777823476901043715038489537536022546311891558849791854623621709679346491773536545224487781524658203125,
        21004110035744451877068022044839144929346172038062168910713696702063761678253330900608460911898873746395111083984375,
        7402426312104081264020626024696677260646017077499064259242406614694136028004297371052123559056781232357025146484375,
        29325321824356559121552773169386227343686029240722161365171797391688467303345617421756145243416540324687957763671875,
        71462889596549434440926348209892235605012485878747552112340474271860189950521014103336000449489802122116088867187500,
        59453154029973528438614486356236394306556702972561566591646492108342105116074220016842758535058237612247467041015625,
        106604865634176966894636177947641051521184107313034449696697183728020421304461279230042626146459951996803283691406250,
        74979638887225216140621520495583692989433645775464031874598997231820865974419595794064369180123321712017059326171875,
        90289848477605339028018270945925372499415186001210776456251684030199400196109464732846285790437832474708557128906250,
        100820127402493951329210860287510222862648468311317570122850009228058764340956224466922035083407536149024963378906250,
        58017609342362283828180297743560873580142168338151607905579820551891860459919358324304559185402467846870422363281250,
        104300047662764340692525845935566292113250481334395067274176836649038747675218612043778180055669508874416351318359375,
        38899836421912604930537537202067395064777058576146055732489695950317499362162182345513490259763784706592559814453125,
        42382149801330021750054459877103710379609456900487222256888608825743071779416084376832223715609870851039886474609375,
        46247834907697980542963723812396614472129158106495766256942254885507737547594185873647725883638486266136169433593750,
        101422333629796157534555592531280963107878894577997419975278665103556257242256324150757207833812572062015533447265625,
        99984380298577295573592520187089911182746308986286485142038791112571548652099884621587130203703418374061584472656250,
        87705878990830142059288308005351078564545444092208262069150333039176842270114640789109208591701462864875793457031250,
        91539915488393182609360561646869838984739925569258958448524693886024061859237044291859319855673238635063171386718750,
        40057400311032508049995780059953060878978951178110867708811422260607481951107972895188411816033534705638885498046875,
        80819070876939855541267180921161660015112604156394051530770405388592287648377726281437229126139730215072631835937500,
        14945037046675392934634103842829429631318578680616367591025467768475587799460475792093262292529866099357604980468750,
        54896253789373418396753090242418555660861447925057109456410902346982434719659136076875840854885324835777282714843750,
        41848513925501151889059005985985962385683338551559382678760489241782733894256273763110343677935412228107452392578125,
        54784835569160336000261339024762071991050458360323418045858541874402108451965488777813508828698139786720275878906250,
        33758403089243506178525710114843612259339257978414495639643946980201836865320699123232259094130179501786795390156250,
        33509709370750945234733226902163640634232699304882343404963961674892624878628377749346658354536078109674633004531250,
        106689049789830079669204300870624824141051386416265215154131855875882632348503352932875248784259969640985098612812500,
        48777415003464316184139074358030773168032484395270105628693022137080462879197321174181334863931168928808986685312500,
        25234044356522093908060336406694579483012568971733274720940396621153194595440784828129436383545030171170798075703125,
        56386323609988487989400038969324950259522438634736706491980762506845524678094928353146498983895742263040721871718750,
        103186282017377185329507331363745307324318472143635585184513690052848817077316474178161034409395015254835903189218750,
        34804942013130720594239432372787212412247475883708380377057419799606798078688883743659824606602272854723155953750000,
        97757166005071734348100581061291475359697179245953155367565287184471898721576381538876680602100530999540701640156250,
        54514973101012469608334482834528973917447602445617723465342646731963659803347260302922903650972657999983359110859375,
        44187093429787779504247469213631048010945087343709119142176142558694099463290365586345795524845646893890916096562500,
        94220618828354695845336908931935226711601815722885644617979167411498000875365068180166780504628128209287681233281250,
        87942735730375295611071026502136181801015116336834876557476702865879958995949403664781627716187688628803957711562500,
        18697760261290650210974033106948615626202458811144448748832560575333002507006114855322198049829420989826170034921875,
        228528681296523574286760906650638974833954635655758583741621868805162767295289058256165969738816457046394937265625,
        89907230996477159209092773799438125335071350210494998540104387057509148146283447803263312391733452945926447861328125,
        76085632803406136484567021417520900903148276430863507339262659132782223034335899313302632946975198238443196502578125,
        23174727581047044195947163542778162921672077454535540693215219229459354835154765054848979899399319564311750293984375,
        10887425147551680962719907781867707605047196383658010193330342798058161041954455571678154359798400152860022621934375,
        2957776466562184409006385498933216890009028206230294017436817891666759911407142448307644980522885705792296273400000,
        84855926797034616850969400492300008087565361681256109160847733944700878295913648585724331496749073266983032226575625,
        85067524466031380384995281781580265328889973468187623522270588916353398714990972607077464807991985338939855726813875,
        92360512952644981568647857842781172292788040973326795161293570697139893114050492550657636157554761273883645421050900,
        95760534945012071375023208456510219127180918265805037055206647306399587793258324972945380170983600048895557345417680,
        42525237769208871636068480152245138637793324725877969744788065892174836358120917059924840752066674498821947320679161]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

section Exterior
open Matrix
variable {a p b R : ℕ}

private def creation (p : ℕ) (i : Fin a) : Matrix (wedgeIndex a (p+1)) (wedgeIndex a p) ℤ :=
  .of fun u v => if i ∉ v.val ∧ insert i v.val = u.val then
    (-1)^((v.val.filter (· < i)).card) else 0

private def forms (p : ℕ) (x : Fin a → ℂ) := ∑ i, x i • (creation p i).map (Int.castRingHom ℂ)

private def exteriorCheck (a p b : ℕ) : Prop :=
  (∀ (i j : Fin a) (u : wedgeIndex a (p+2)) (v : wedgeIndex a p),
    (creation (p+1) i * creation p j) u v + (creation (p+1) j * creation p i) u v = 0) ∧
  (∀ (l i : Fin a) (u v : wedgeIndex a (p+1)), l ∈ u.val →
      (creation p i * (creation p l)ᵀ) u v = if i = l ∧ u = v then 1 else 0) ∧
  (∀ l : Fin a, (univ.filter fun u : wedgeIndex a (p+1) => l ∉ u.val).card = b)

set_option maxHeartbeats 2000000 in
private lemma exterior5 : exteriorCheck 5 1 6 := by unfold exteriorCheck; decide +kernel

private lemma exterior3 : exteriorCheck 3 0 2 := by unfold exteriorCheck; decide +kernel

private lemma forms_rank (hc : exteriorCheck a p b) (x : Fin a → ℂ) :
    (forms (p+1) x).rank ≤ b := by
  by_cases hz : ∀ i, x i = 0
  · simp [forms,hz]
  push Not at hz
  obtain ⟨l,hl⟩ := hz
  have he : forms (p+1) x * forms p x = 0 := by
    ext u v
    have h (i j : Fin a) := congrArg (Int.castRingHom ℂ) (hc.1 i j u v)
    simp only [map_add,map_zero] at h
    suffices e : (forms (p+1) x * forms p x) u v + (forms (p+1) x * forms p x) u v = 0 by
      exact (mul_eq_zero.mp (by rw [two_mul]; exact e : 2 * _ = (0:ℂ))).resolve_left (by norm_num)
    simp only [forms,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,← Matrix.map_mul,Matrix.map_apply,Finset.mul_sum]
    conv_lhs => lhs; rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_eq_zero; intro i _; rw [← sum_add_distrib]
    apply sum_eq_zero; intro j _
    linear_combination x i * x j * h j i
  let D := x l • (1 : Matrix (wedgeIndex a (p+1)) _ ℂ) -
    forms p x * ((creation p l)ᵀ.map (Int.castRingHom ℂ))
  have hd : D.rank ≤ b := by
    rw [← hc.2.2 l]
    apply rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro u hu
    simp at hu
    ext v
    change D u v = 0
    simp only [D,forms,Matrix.sum_mul,Matrix.smul_mul,← Matrix.map_mul,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Matrix.sum_apply,Matrix.map_apply,hc.2.1 l _ u v hu]
    simp [ite_and]
  have hm : forms (p+1) x * D = x l • forms (p+1) x := by
    simp [D,Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,he]
  rw [← rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hl),← hm]
  exact (rank_mul_le_right _ _).trans hd

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]

private def triAt (i : A) (j : B) (k : C) : (s : Fin 3) → triAxis A B C s
  | 0 => i
  | 1 => j
  | 2 => k

omit [Fintype A] in
private lemma wedge_eq (π : (A → ℂ) →ₗ[ℂ] (Fin a → ℂ))
    (u : wedgeIndex a (p+1)) (v : wedgeIndex a p) (i : A) :
    wedgeEntry π u v i = forms p (π (Pi.single i 1)) u v := by
  simp [wedgeEntry,forms,Matrix.sum_apply,creation,mul_comm]
  congr 1; ext j; congr 3
  apply congrFun; apply congrArg π
  exact congrArg (fun d : DecidableEq A => @Pi.single A (fun _ => ℂ) _ d i 1)
    (Subsingleton.elim _ _)

omit [Fintype C] in
private lemma pureKoszul (hc : exteriorCheck a p b) (π : (A → ℂ) →ₗ[ℂ] (Fin a → ℂ))
    (x : A → ℂ) (y : B → ℂ) (z : C → ℂ) :
    (koszulMap (fun i j k => x i * (y j * z k)) π (p+1)).rank ≤ b := by
  let w := ∑ i, x i • π (Pi.single i 1)
  let U : Matrix (wedgeIndex a (p+2) × C) (wedgeIndex a (p+2)) ℂ :=
    .of fun i j => if i.1 = j then z i.2 else 0
  let V : Matrix (wedgeIndex a (p+1)) (wedgeIndex a (p+1) × B) ℂ :=
    .of fun i j => if i = j.1 then y j.2 else 0
  have he : koszulMap (fun i j k => x i * (y j * z k)) π (p+1) = U * forms (p+1) w * V := by
    ext ⟨u,k⟩ ⟨v,j⟩
    simp [Matrix.mul_apply,U,V,koszulMap,wedge_eq,forms,Matrix.sum_apply,w,Finset.sum_apply,
      Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro l _; apply sum_congr rfl; intro m _; ring
  rw [he]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (forms_rank hc w))

private lemma rankSum_bound {I J : Type} [Fintype J] {r : ℕ} (s : Finset (Fin r))
    (M : Fin r → Matrix I J ℂ) (h : ∀ i, (M i).rank ≤ b) : (∑ i ∈ s, M i).rank ≤ b*s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,mul_add,mul_one,add_comm (b*s.card)]
    refine le_trans ?_ (Nat.add_le_add (h i) ih)
    unfold Matrix.rank
    rw [mulVecLin_add,← Submodule.finrank_sup_add_finrank_inf_eq]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Nat.le_add_right _ _)

set_option maxHeartbeats 1000000 in
private lemma borderKoszul (hc : exteriorCheck a p b) (π : (A → ℂ) →ₗ[ℂ] (Fin a → ℂ))
    (T : A → B → C → ℂ) {r : ℕ} (h : HasBorderRankLe r (ofTri T)) :
    (koszulMap T π (p+1)).rank ≤ b*r := by
  let K := fun S : ((i : Fin 3) → triAxis A B C i) → ℂ =>
    koszulMap (fun i j k => S (triAt i j k)) π (p+1)
  have hcont : Continuous K := by
    apply continuous_matrix
    intro i j; simp only [K,koszulMap,Matrix.of_apply]; fun_prop
  have hcl : IsClosed {S | (K S).rank ≤ b*r} := (isClosed_rank_le ℂ (b*r)).preimage hcont
  change (K (ofTri T)).rank ≤ b*r
  refine closure_minimal (s := { S | HasCPRankLe r S }) ?_ hcl h
  intro S hS
  obtain ⟨v,hv⟩ := (hasCPRankLe_iff_unweighted (by decide : 0 < 3)).mp hS
  let M := fun s => koszulMap (fun (i : A) (j : B) (k : C) =>
    v s 0 i * (v s 1 j * v s 2 k)) π (p+1)
  have he : K S = ∑ s, M s := by
    ext i j
    simp only [K,M,koszulMap,Matrix.sum_apply,Matrix.of_apply,hv,Fin.prod_univ_succ,
      Fin.prod_univ_zero,triAt,mul_one,Finset.mul_sum]
    rw [sum_comm]
    rfl
  change (K S).rank ≤ b*r
  rw [he]
  have hM (s : Fin r) : (M s).rank ≤ b :=
    pureKoszul (B := B) (C := C) hc π (v s 0) (v s 1) (v s 2)
  simpa only [card_univ,Fintype.card_fin] using rankSum_bound univ M hM

theorem koszulMap_rank_le_six_mul_borderRank (T : A → B → C → ℂ)
    (π : (A → ℂ) →ₗ[ℂ] (Fin 5 → ℂ)) :
    ((koszulMap T π 2).rank : ℕ∞) ≤ 6 * borderRank ℂ (ofTri T) := by
  by_cases h : borderRank ℂ (ofTri T) = ⊤
  · simp [h]
  have e := borderKoszul exterior5 π T (borderRank_le_iff_hasBorderRankLe.mp (ENat.natCast_toNat h).ge)
  simpa [ENat.natCast_toNat h] using (Nat.cast_le (α := ℕ∞)).mpr e

def vandermondeProjection (a R : ℕ) : (Fin (R+1) → ℂ) →ₗ[ℂ] (Fin a → ℂ) where
  toFun z j := ∑ i, z i * (i.val : ℂ)^j.val
  map_add' := by intro x y; ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intro x y; ext; simp [Finset.mul_sum,mul_assoc]

def levelTri (k R : ℕ) (i : Fin (R+1)) (j l : levelSet k R) : ℂ :=
  if j.val+l.val+i.val^2 ≤ R^2 then 1 else 0

private lemma triBorder (k R : ℕ) :
    borderRank ℂ (ofTri (levelTri k R)) ≤ borderRank ℂ (ballTensor ℂ (1+k+k) R) := by
  let f := fun j : levelSet k R => (exists_tuple_sum_sq_eq j.property).choose
  let g : (i : Fin 3) → triAxis (Fin (R+1)) (levelSet k R) (levelSet k R) i →
      triAxis (Fin (R+1)) (Fin k → Fin (R+1)) (Fin k → Fin (R+1)) i
    | 0 => id
    | 1 => f
    | 2 => f
  have e : ofTri (levelTri k R) = restrictAxes g
      (group1bc (show 1+k+k=1+k+k from rfl) (redBallTensor ℂ (1+k+k) R)) := by
    funext t
    let i : Fin (R+1) := t 0
    let j : levelSet k R := t 1
    let l : levelSet k R := t 2
    let z := combine3 (show 1+k+k=1+k+k from rfl) (fun _ => i) (f j) (f l)
    have hn : ∑ m, (z m).val^2 = j.val+l.val+i.val^2 := by
      rw [Fin.sum_univ_add,Fin.sum_univ_add]
      have hy (m : Fin k) : z ((m.natAdd 1).castAdd k) = f j m := by
        simp [z,combine3]
      have hz (m : Fin k) : z (m.natAdd (1+k)) = f l m := by
        simp [z,combine3,show ¬ 1+k+m.val < 1 by omega]
      simp only [hy,hz,Fin.sum_univ_one,show z ((0 : Fin 1).castAdd k |>.castAdd k) = i by
        simp [z,combine3],show ∑ m, (f j m).val^2 = j.val from (exists_tuple_sum_sq_eq j.property).choose_spec,
        show ∑ m, (f l m).val^2 = l.val from (exists_tuple_sum_sq_eq l.property).choose_spec]
      omega
    change levelTri k R i j l = redBallTensor ℂ _ _ z
    rw [redBallTensor,hn,levelTri]
  rw [e,borderRank_ballTensor_eq_redBallTensor]
  exact (borderRank_restrictAxes_le _ _ _).trans (borderRank_group1bc_le _ _ _)

def vandermondeKoszul (a p k R : ℕ) := koszulMap (levelTri k R) (vandermondeProjection a R) p

/-- Both the integer minor size and its border-rank consequence. -/
def KoszulBound (a p k R lb : ℕ) : Prop :=
  (if a = 3 then 2*lb else 6*(lb-1)+1) ≤ (vandermondeKoszul a p k R).rank ∧
  (lb : ℕ∞) ≤ borderRank ℂ (ballTensor ℂ (1+k+k) R)

private lemma bound_of_rank {k lb n : ℕ} (hc : exteriorCheck a p b)
    (he : (if a = 3 then 2*lb else 6*(lb-1)+1) = n) (hn : b*(lb-1) < n)
    (h : n ≤ (vandermondeKoszul a (p+1) k R).rank) :
    KoszulBound a (p+1) k R lb := by
  refine ⟨by rw [he]; exact h,?_⟩
  by_cases ht : borderRank ℂ (ballTensor ℂ (1+k+k) R) = ⊤
  · simp [ht]
  rw [← ENat.natCast_toNat ht,Nat.cast_le]
  have ht' := Nat.lt_of_mul_lt_mul_left (hn.trans_le (h.trans (borderKoszul hc (vandermondeProjection a R)
    (levelTri k R) (borderRank_le_iff_hasBorderRankLe.mp ((triBorder k R).trans
      (ENat.natCast_toNat ht).ge)))))
  omega

/- Each minor index encodes a level in the high digits and the exterior
   basis subset in its five low bits. -/
private def mask (a t : ℕ) := univ.filter fun i : Fin a => t / 2^i.val % 2 = 1
private def face (a t : ℕ) := mask a (t%2^a)

private def coeff (a t u : ℕ) (j : Fin a) : ℤ :=
  if j ∉ mask a u ∧ insert j (mask a u) = mask a t then
    (-1)^((mask a u).filter (· < j)).card else 0

private def moment (R z j : ℕ) := ∑ i ∈ range (R+1), if z+i^2 ≤ R^2 then i^j else 0

private def kEntry (a R t u : ℕ) : ℤ :=
  ∑ j : Fin a, coeff a (t%2^a) (u%2^a) j * (moment R (u/32+t/32) j.val : ℤ)

private lemma kEntry_eq {k t u : ℕ} (ht : face a t ∈ (univ : Finset (Fin a)).powersetCard (p+1))
    (hu : face a u ∈ (univ : Finset (Fin a)).powersetCard p)
    (hT : t/32 ∈ levelSet k R) (hU : u/32 ∈ levelSet k R) :
    (kEntry a R t u : ℂ) = vandermondeKoszul a p k R
      (⟨_,ht⟩,⟨_,hT⟩) (⟨_,hu⟩,⟨_,hU⟩) := by
  have h (i : Fin (R+1)) (j : Fin a) :
      vandermondeProjection a R (Pi.single i 1) j = (i.val : ℂ)^j.val := by
    simp [vandermondeProjection,Pi.single_apply]
  simp only [kEntry,vandermondeKoszul,koszulMap,Matrix.of_apply,wedge_eq,forms,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,h,levelTri,creation,Matrix.map_apply,Int.coe_castRingHom,
    Int.cast_sum,Int.cast_mul,Int.cast_natCast,moment,← Fin.sum_univ_eq_sum_range,
    Nat.cast_sum,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  simp only [coeff,face]
  by_cases e : j ∉ mask a (u%2^a) ∧ insert j (mask a (u%2^a)) = mask a (t%2^a)
  · simp [e,mul_comm]
  · simp [e]

private def pos (t u : ℕ) := Nat.log2 (t-u)

private def signAt (a t u : ℕ) : ℤ :=
  let j := pos t u
  if j < a ∧ t = u + 2^j ∧ u / 2^j % 2 = 0 then
    (-1)^fastSum (fun i => u / 2^i % 2) j else 0

private def signsOK (a : ℕ) : Prop := ∀ t u : Fin (2^a),
    (∀ j : Fin a, coeff a t u j = if j.val = pos t u then signAt a t u else 0) ∧
    (a ≤ pos t u → signAt a t u = 0)

set_option maxHeartbeats 2000000 in
private theorem signs3 : signsOK 3 := by unfold signsOK; decide +kernel

set_option maxHeartbeats 2000000 in
private theorem signs5 : signsOK 5 := by unfold signsOK; decide +kernel

private def fastEntry (a R t u : ℕ) : ℤ :=
  let s := signAt a (t%2^a) (u%2^a)
  if s = 0 then 0 else s * (fastSum (fun i =>
    if u/32+t/32+i^2 ≤ R^2 then i^pos (t%2^a) (u%2^a) else 0) (R+1) : ℤ)

private lemma fastEntry_eq (h : signsOK a) (R t u : ℕ) :
    fastEntry a R t u = kEntry a R t u := by
  obtain ⟨hc,hz⟩ := h ⟨t%2^a,Nat.mod_lt _ (by positivity)⟩ ⟨u%2^a,Nat.mod_lt _ (by positivity)⟩
  dsimp only at hc hz
  simp only [fastEntry,fastSum_eq,kEntry,hc,ite_mul,zero_mul,moment]
  split
  · rename_i e; simp [e]
  · rename_i e
    let j : Fin a := ⟨_,lt_of_not_ge (mt hz e)⟩
    rw [sum_eq_single j]
    · simp [j]
    · intro i _ hi; simp [show i.val ≠ pos (t%2^a) (u%2^a) from fun h => hi (Fin.ext h)]
    · simp

private def minorIndex (s : List ℕ) (i : ℕ) := s[i]?.getD 0

private def validMinor (a p k R n : ℕ) (s : List ℕ) :=
  (List.range n).all fun i => let t := minorIndex s i
    decide ((face a t).card = p ∧ t/32 ∈ levels k R)

private def minorEntry (a R q : ℕ) (s t : List ℕ) (i j : ℕ) :=
  (fastEntry a R (minorIndex s i) (minorIndex t j) % (q : ℤ)).toNat

private lemma minorIndex_spec {n k : ℕ} {s : List ℕ} (h : validMinor a p k R n s = true) (i : Fin n) :
    face a (minorIndex s i) ∈ (univ : Finset (Fin a)).powersetCard p ∧
      minorIndex s i / 32 ∈ levelSet k R := by
  simpa only [mem_powersetCard,subset_univ,true_and,levels_eq] using
    of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))

private lemma minorCert (a p k R lb n q : ℕ) (s t W : List ℕ)
    (hc : exteriorCheck a p b) (hsg : signsOK a) (he : (if a = 3 then 2*lb else 6*(lb-1)+1) = n)
    (hn : b*(lb-1) < n) (hq : 1 < q) (hsize : n*(q*q) < radix)
    (hs : validMinor a (p+2) k R n s = true) (ht : validMinor a (p+1) k R n t = true)
    (hw : certCheck n q (minorEntry a R q s t) W = true) : KoszulBound a (p+1) k R lb := by
  let f : Fin n → wedgeIndex a (p+2) × levelSet k R := fun i =>
    (⟨_,(minorIndex_spec hs i).1⟩,⟨_,(minorIndex_spec hs i).2⟩)
  let g : Fin n → wedgeIndex a (p+1) × levelSet k R := fun i =>
    (⟨_,(minorIndex_spec ht i).1⟩,⟨_,(minorIndex_spec ht i).2⟩)
  let M : Matrix (Fin n) (Fin n) ℤ := .of fun i j => kEntry a R (minorIndex s i) (minorIndex t j)
  have hm := certRank (F := ℂ) hq hsize _ _ hw M (by
    intro i j
    rw [minorEntry,fastEntry_eq hsg]
    change (M i j : ZMod q) = (((M i j % (q : ℤ)).toNat : ℕ) : ZMod q)
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),ZMod.intCast_mod])
  have e : (Int.castRingHom ℂ).mapMatrix M = (vandermondeKoszul a (p+1) k R).submatrix f g := by
    ext i j
    exact kEntry_eq (minorIndex_spec hs i).1 (minorIndex_spec ht j).1
      (minorIndex_spec hs i).2 (minorIndex_spec ht j).2
  apply bound_of_rank hc he hn
  rw [← hm,e]; exact rank_submatrix_le _ _ _

end Exterior

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d5_koszul3_2 : KoszulBound 3 1 2 2 4 :=
  minorCert 3 0 2 2 4 8 2
    [3, 5, 35, 6, 67, 69, 131, 133]
    [1, 2, 4, 34, 65, 66, 130, 132]
    [
    32,
    64,
    128,
    248,
    36,
    48,
    69,
    134]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d5_koszul3_3 : KoszulBound 3 1 2 3 8 :=
  minorCert 3 0 2 3 8 16 3
    [5, 3, 37, 163, 6, 165, 131, 133, 259, 67, 69, 134, 35, 291, 166, 261]
    [1, 2, 4, 33, 34, 36, 65, 66, 68, 129, 130, 161, 162, 257, 258, 290]
    [
    4710267,
    1594323,
    40225788,
    10862766,
    1528182,
    10923750,
    1641744,
    4132836,
    11744028,
    59067,
    11088072,
    10216116,
    9864648,
    31782152,
    6085314,
    34146410]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d5_koszul3_4 : KoszulBound 3 1 2 4 8 :=
  minorCert 3 0 2 4 8 16 2
    [259, 3, 5, 261, 419, 131, 133, 291, 262, 67, 38, 163, 134, 165, 515, 517]
    [1, 2, 4, 34, 36, 129, 130, 132, 162, 257, 258, 260, 290, 418, 514, 516]
    [
    16,
    16384,
    32768,
    29464,
    39448,
    13192,
    2209,
    2504,
    10601,
    6720,
    2080,
    8256,
    4192,
    15360,
    16898,
    47620]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d5_koszul3_5 : KoszulBound 3 1 2 5 17 :=
  minorCert 3 0 2 5 17 34 3
    [5, 6, 37, 35, 291, 293, 259, 261, 643, 579, 419, 421, 163, 165, 547, 67, 69, 323, 3, 38, 422, 262, 515, 517, 294, 518, 133, 549, 325, 326, 166, 131, 134, 550]
    [1, 2, 4, 33, 34, 36, 65, 66, 68, 129, 130, 132, 161, 162, 164, 257, 258, 260, 289, 290, 292, 321, 322, 324, 417, 418, 420, 513, 514, 516, 545, 546, 578, 641]
    [
    2497464986627134,
    2612129183055066,
    2542933946617221,
    14700351462978280,
    13990320047608807,
    5576753408759635,
    16271064524410470,
    2410544445527061,
    15971976422435943,
    14806390336984951,
    7588330235472605,
    9411711736252273,
    9822075404963013,
    15858431631361377,
    3589418064594357,
    13676935182509088,
    2825708777322030,
    8445772939706901,
    11440341907914977,
    13866257045511420,
    11394588323004801,
    4330911601862813,
    5854671403335957,
    11330073556541256,
    2471543485246305,
    16616179301173794,
    5083774703379,
    4402813777143334,
    92074095136114,
    137545379649151,
    5149820171914641,
    8323492800487509,
    7701854729449419,
    11674790925594093]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d5_koszul3_6 : KoszulBound 3 1 2 6 20 :=
  minorCert 3 0 2 6 20 40 3
    [5, 3, 37, 643, 6, 421, 323, 325, 835, 259, 261, 547, 515, 517, 1027, 131, 133, 419, 67, 69, 579, 326, 518, 134, 163, 422, 165, 581, 645, 35, 549, 582, 294, 550, 803, 646, 1029, 70, 805, 806]
    [1, 2, 4, 33, 34, 36, 65, 66, 68, 129, 130, 132, 161, 162, 164, 257, 258, 260, 321, 322, 324, 417, 418, 420, 513, 514, 516, 545, 546, 577, 578, 580, 641, 642, 644, 801, 802, 834, 1025, 1026]
    [
    11199521300510033394,
    11040322120318044792,
    4273181136514501083,
    8006115672339361610,
    8269993620523245124,
    5200803777273240106,
    5857816378689680859,
    28634123205539487,
    5860904735210643873,
    9635663862685712995,
    4125833138758203759,
    11173167925990071468,
    2956510024540773949,
    1632150741301300099,
    1481272981092634020,
    11376468536624147059,
    7615486106896452447,
    3525196261854077569,
    11751793292220428637,
    11756536409207221839,
    11751793291058167179,
    2846765898371621723,
    1453141294122506409,
    10972102489613804380,
    2890695323160103002,
    4215050223467104131,
    2890692781208181231,
    8973432294132524759,
    311011562802866030,
    11742947608436095842,
    10500458197340682,
    15441845367612258,
    5436996309939094214,
    3132111927775109725,
    3120785436450481669,
    10903264777567968730,
    8768586086614127247,
    11744442211208257683,
    1351037650709948020,
    10849987552178117178]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d5_koszul3_7 : KoszulBound 3 1 2 7 30 :=
  minorCert 3 0 2 7 30 60 3
    [3, 5, 35, 6, 419, 421, 1027, 1029, 1443, 323, 325, 643, 291, 293, 547, 259, 261, 515, 163, 165, 1155, 131, 133, 517, 38, 37, 579, 326, 518, 549, 262, 550, 803, 422, 805, 166, 931, 645, 646, 835, 806, 933, 582, 837, 1093, 67, 581, 1091, 1187, 1030, 934, 1445, 1094, 1189, 294, 1157, 1315, 1283, 134, 1285]
    [1, 2, 4, 33, 34, 36, 65, 66, 129, 130, 132, 161, 162, 164, 257, 258, 260, 289, 290, 292, 321, 322, 324, 417, 418, 420, 513, 514, 516, 545, 546, 548, 577, 578, 641, 642, 644, 801, 802, 804, 833, 834, 929, 930, 932, 1025, 1026, 1028, 1089, 1090, 1092, 1153, 1154, 1156, 1186, 1188, 1282, 1313, 1442, 1444]
    [
    32894992201238779294012905310,
    40880470645786355523807185088,
    20438521343436133509971640975,
    9971974768025829714957065720,
    18000420509088364702550357787,
    27179976394019066462587586760,
    36055293646677947058865586130,
    37392027429751321636870690482,
    669489434636141234389109863,
    36340707302074777218160334633,
    26004430554003402037049601760,
    18447146864077581612393904220,
    24920835304380923620789923805,
    6998472821124555032479388045,
    4723539164213189961746150127,
    42127442294664838898721054240,
    4723548136121138250172658958,
    30843876192493796136915389552,
    7521169408773120604228069647,
    19863460092465979155577019691,
    36048027844403021589700428108,
    19494850485658015458275843626,
    38283382292815522592306640052,
    10863163685011929824425591573,
    36564025866374810784263725742,
    1435505970235039892470015261,
    2712669271984377443772035345,
    29344330866451664790502378024,
    29344330757033293332386302762,
    28786201232762462448227916555,
    7839279658398653939013258879,
    28786204077655536963661472199,
    36700244664284574736209381751,
    26865658152400632608918980737,
    14881855046698656499125943285,
    11294596488326650163771277515,
    14881846732673819028217354465,
    7513361678783287853528585780,
    14748468234684342209036151427,
    7487219210050831983303293554,
    37416578119364665237959427176,
    537466888039728564185627880,
    37411739530774219239236183808,
    21451174676700615707407835202,
    37411757149032602494424354727,
    15759493726586401221170899012,
    15759499635211814322838296307,
    15759490881693982695297401644,
    28061228309826377592659351743,
    40672853139007037664893334938,
    39303225391594398687519590536,
    445545449007541161944439100,
    25755943793325463901901917448,
    37242831843064559050157015883,
    27771773763780287524118650388,
    13673266916583914899359165086,
    1125294161938223495458812075,
    19281485444013158771092266270,
    15811838166763548956039700465,
    25232104643032683324996132375]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d5_koszul3_8 : KoszulBound 3 1 2 8 24 :=
  minorCert 3 0 2 8 24 48 3
    [35, 37, 515, 3, 5, 2051, 419, 421, 803, 259, 261, 1027, 1283, 643, 645, 131, 133, 517, 294, 422, 805, 1029, 1091, 931, 646, 293, 518, 6, 933, 806, 291, 1093, 579, 550, 1157, 166, 934, 1030, 1285, 1286, 1158, 262, 1155, 1317, 1315, 1443, 1318, 70]
    [1, 2, 4, 33, 34, 36, 129, 130, 132, 257, 258, 260, 289, 290, 292, 417, 418, 420, 513, 514, 516, 545, 546, 641, 642, 644, 801, 802, 804, 929, 930, 932, 1025, 1026, 1028, 1089, 1090, 1153, 1154, 1156, 1281, 1282, 1284, 1313, 1314, 1316, 1441, 2050]
    [
    26588814374208698258412,
    243,
    26588814374208698258247,
    63255435483331961052676,
    30983395635049984778344,
    57694829288075090846885,
    32127786249098480551494,
    14198781335010029491829,
    13917021792198698865810,
    68340861812404175617890,
    3619991590280369446210,
    78523582060223189453331,
    47863566911062661646497,
    24519810668881599714017,
    61229950443818285243920,
    13935613832519754076941,
    38795618712396047261853,
    33357417938063791066184,
    77390259682762726009692,
    6174525145241487742912,
    6174515259872979959710,
    26904971746026844938572,
    56436185012616068827326,
    42030837179048913585271,
    34520102041416241846435,
    34483628632409905721146,
    76127705927557387399141,
    21470532578373929053997,
    62346465767903957833227,
    11749289669216241737197,
    63120027554454619618772,
    44088818719372267867603,
    71337363076751867442638,
    71337366782792245146329,
    71337377903455244085704,
    36587886170817311199,
    6398216345636878973546,
    30095260465903427360958,
    30389048879050812709026,
    45074133976798099752896,
    26131228301140539856340,
    71377771730126688367774,
    71414244726503471733688,
    42080817891908502846513,
    9109658977745760689864,
    21519758583149280143407,
    18803955219773162732665,
    53177628725540604060677]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d5_koszul3_9 : KoszulBound 3 1 2 9 49 :=
  minorCert 3 0 2 9 49 98 5
    [35, 37, 579, 3, 5, 547, 515, 517, 2051, 931, 933, 1699, 419, 421, 1315, 323, 325, 803, 291, 293, 1187, 259, 261, 1155, 163, 165, 643, 67, 69, 549, 38, 518, 934, 6, 1027, 2053, 422, 835, 837, 262, 806, 805, 645, 646, 1283, 131, 133, 550, 581, 1091, 1093, 1189, 1030, 1029, 326, 1285, 2307, 294, 1094, 1286, 838, 1157, 1190, 166, 1317, 1318, 1443, 1445, 1571, 1446, 1573, 1574, 1603, 1605, 1670, 1667, 1669, 1606, 1701, 134, 1702, 1859, 1862, 1955, 1861, 1957, 1958, 70, 582, 2083, 2054, 2179, 2086, 2309, 2181, 1158, 2371, 2339]
    [1, 2, 4, 33, 34, 36, 65, 66, 68, 129, 130, 132, 161, 162, 164, 257, 258, 260, 289, 290, 292, 321, 322, 324, 417, 418, 420, 513, 514, 516, 545, 546, 548, 577, 578, 580, 641, 642, 644, 801, 802, 804, 833, 834, 836, 929, 930, 932, 1025, 1026, 1028, 1089, 1090, 1092, 1153, 1154, 1156, 1185, 1186, 1188, 1281, 1282, 1284, 1313, 1314, 1316, 1441, 1442, 1444, 1569, 1570, 1572, 1601, 1602, 1604, 1665, 1666, 1668, 1697, 1698, 1700, 1857, 1858, 1860, 1953, 1954, 1956, 2049, 2050, 2052, 2081, 2082, 2177, 2178, 2305, 2306, 2338, 2370]
    [
    214657745872954569540938685787206698276911559647710923397527182704115,
    2525259625518761332705888415783858931727087596431386524200441109396,
    7575552694357538983872995076718218058458663656376338031768799890638,
    157532007436070999343616218371019926263744103716294782652432184375935,
    225219485304111547359178064011163450707968497412672040251134897850899,
    218655270721671563873998177384740924005674601938344555808263657016561,
    4105212905322458291652084596517969051127768959526001406969248634404,
    118078066637777479024968505398982478867528869248180757934712112093854,
    249081964301129188977332687949885758446226136428115567753920657906291,
    308635398329801001092781927090953864863339619583232927523800411519642,
    57151836309603987817115993026304484287454266662873542552661378920564,
    39642427311288958388223972673377582101850531920866107989331688277877,
    166613347402981809113827918783338575857917702767494464089665477921930,
    153625696531119656790745026378029600329506118338182568774360086712542,
    255712030962803078654525452853517351288054988424973249507789155959499,
    115303753621368649321519957641815322752600239425305164208103393350077,
    297566625594950599450781511103489105328072584812891662374211912884470,
    272379935344299084690629071105921428030161419978299808884984291025057,
    119384460819370454573827989061653874328797858139808191239805025391600,
    149359928469413359151668214751423116949498001804293772946957702239504,
    48349813886468504132066721189719885194795069630738018686373289834227,
    210756881426593923595023760714736005721384479477607166609915834759422,
    249731747415142821213122178945543397053740610450008392168860528703220,
    296301723162759173856963290300487718810279464108344418238090245212611,
    85710416064932832237957016209733180646259885303688508541722496865695,
    204847869440296777066068968443329214113137708623550549967345479290709,
    241868621760494923265269987981757466757005011167412641776721368259497,
    222229194975907979517744830493036513727154239784480969162450279010285,
    169171857274723200766128060442092501186075323631643985634157692181102,
    222229207900607697679114067410071932781554575668105820866094077838403,
    204919696439802901836735392313849949271709783400675451979525725789002,
    260106336529882897194749755593389867662536848113794148029738227540696,
    4965834206751883337544027758218355081543274412481229812418153134490,
    126493851322746280943367497824791009114466156972398364135437050386732,
    30477310361944405488010490888847299862510530734547198651015897937505,
    220354114240148381934435234973230967756618097156513164218469906831311,
    54242020670253878858727759348205094343003951147648660432297122168868,
    139237851323252392593795563794592999942522513882271491159964885831264,
    125257396583374172801528414855247021643715756509207424933858954790657,
    301930793185905565462141626725260826934001813074231922871333934960254,
    49332007457477723411578341283343163564754824620936948778578318371988,
    216717439681458822479885759061394321263423134658374681787472245206274,
    231222579945761801036591957605635681349859829571865567045832420693829,
    56245657430471629835422573684471067100131843861907328966086325290688,
    114555934733729960130882800602381265995049095799407265370918182715713,
    232067902944845692557710644182592288060499870526013132354423275106344,
    168471308052128809541150972838640757476033916799924945198531059959417,
    23093461997798679025186934494326936540184793241000809972153167081338,
    304235044138446326166241401037125936981965345886543254122198907028166,
    12924699057306602602290812598084812634627424180507659912109393,
    19387046272869117827415685884062668264961935579776763916015637,
    191342029563411878016822298507533344991670843444927678073077631628152,
    207758873674111977950665342916638943142927356963689401090961739343813,
    259365245381009776761483546622006071209017176079675258523148628015738,
    270556248705216712119597592124237533674077244393643682822850302144724,
    138523303195747727469737863568390905678385959045505047094114426850915,
    165205150900323689012987801394423242937101220288641481922255571085286,
    187583231880132292124069676386211604138716464705609822501150952840741,
    58113644696293770263157600964699512308262498242861172821350345415741,
    309478757877637096325610389471183800052823708540523474980907614937616,
    314116190272563769453332471581158682687079138460500518663119897850035,
    311275171130738625407995915454161605110417260414923630850839324996877,
    187539125879990293502193801966467669833139106340613747116275268943860,
    49878224681136744624684859322652453760309951151790554511119335640633,
    43372887750519389587658066259779453275683353809573450168431456153163,
    191555191131348320642138712819602668832529223073134353660610352634388,
    88574011130898074230067739785579816543295916027655573379728131631277,
    162308521012474676307511600669496877783447885670452941455111270606306,
    279652671409474018744278686140542584413696811340682621701602432712506,
    85222707294570930454690126724848363560952756544871083772832679797807,
    192702176441199472723052753024510354460151375355531232973951758883122,
    220348558456952963488644088488632453408141739801235531739803446390481,
    2206005200960327107954443595288123666219633947872183670327295281295,
    222600401979574876966662421242721552112749940157722235063757601562615,
    251109628396959309107865528662480173080994183425691824545574102628243,
    228879626997523568803764762287232951740712067620104894475242246868866,
    86242304921554656527039707241972296123495250065983877019404696681279,
    221111736997211986148992837807937652586773812438955561170999106540670,
    123789571497869468474423970935315213337273142509908014152989922646952,
    102766271304843829332581321039104114861423094773321208503784862390679,
    139774120216669716963696828658239287248121362188158074909333337593853,
    293200954633090363434881925105370454339765972763905223326360886721998,
    136468716266129815784051973482477673737063363732509030950859558593841,
    309186630872019252589893091381476958108174551066697636540860842562586,
    192704579509641950715280750548567356245446548736089847437284327831321,
    208160084792337911406333536993137558202091933830952564158925237096959,
    103248666747856890444596227490008807486921228702235737782072345706325,
    222229304835834407621009689470853194589969941189849714489446128613455,
    275209850666505774889859495124959024407716936795426366005557561614529,
    169171967134648967379012761174059368878865725263423954372713600377902,
    11024105994068834412240616128460522422143430109598725328613640040676,
    134472336298473728891922988447248309996769606756294641428468919040724,
    164627908347350386817371921513611719577611447893017161051867701950059,
    268478954103102330057188245798838152718469806227533290262129695321923,
    225915128079779508092908885661119962021282184866353368855818658978184,
    64417857236074367960548577678357079102123956571504448672765277350025,
    45374724331860837634411741332526822397319460503792572995014675493796,
    193004048824331129448561283283305314994046738430244718737238645893842]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d5_koszul3_10 : KoszulBound 3 1 2 10 49 :=
  minorCert 3 0 2 10 49 98 3
    [3, 5, 35, 1155, 37, 1157, 1603, 579, 581, 1091, 515, 517, 1027, 1029, 2563, 931, 419, 421, 2883, 323, 325, 803, 805, 261, 1158, 163, 133, 643, 645, 2179, 1093, 1094, 69, 1030, 582, 1187, 933, 422, 934, 835, 837, 1605, 838, 294, 259, 646, 131, 1571, 165, 550, 134, 6, 549, 547, 1283, 2051, 2053, 1443, 1285, 1445, 1286, 1446, 1667, 1669, 70, 1670, 1573, 1190, 2371, 1574, 806, 67, 1859, 1699, 1861, 1862, 1957, 1955, 2085, 2086, 2054, 38, 2307, 1958, 2181, 2083, 518, 2309, 2182, 2310, 1189, 1606, 2885, 1702, 2627, 2595, 2374, 2373]
    [1, 2, 4, 33, 34, 36, 65, 66, 68, 129, 130, 132, 161, 162, 164, 257, 258, 260, 321, 322, 324, 417, 418, 420, 513, 514, 516, 545, 546, 548, 577, 578, 580, 641, 642, 644, 801, 802, 804, 833, 834, 836, 929, 930, 932, 1025, 1026, 1028, 1089, 1090, 1092, 1153, 1154, 1156, 1185, 1186, 1188, 1281, 1282, 1284, 1441, 1442, 1444, 1569, 1570, 1572, 1601, 1602, 1604, 1665, 1666, 1668, 1697, 1857, 1858, 1860, 1953, 1954, 1956, 2049, 2050, 2052, 2081, 2082, 2084, 2177, 2178, 2180, 2305, 2306, 2308, 2369, 2370, 2561, 2594, 2626, 2882, 2884]
    [
    244634764103460926745033063881892262495597078,
    471490786587180737852097662543456877100867017,
    235907243961768747898071104691079397954585946,
    12568177382655120263861504320969769688434660024,
    56068692144429593031685727698567872553648902525,
    28279394773423868188045365246998745527847849327,
    25515258930177366421763456444769326358398349510,
    55461490402232565050931774175359474913197180141,
    25462891148765564412843522479008625855285844957,
    19090699450439363361592875319022962748978102212,
    53082718104318236352688795769305852942049092007,
    6650612799154352533224053173884647369802176194,
    39163670164942385229447945687217004755739214905,
    3826659733622077494761668720629033003249489706,
    9498946796806148243149348662092799462692247095,
    50427925053834213865934997488197499733437955447,
    22674946574048699197898195537799447226208786304,
    54947931719040880603657497601051413021572794482,
    40869994978118517282811138006245752147906046162,
    34201368443434056348685228406541028289033566686,
    38202619795434018388502647848892875830111952165,
    37774757699086261200503983853478509935492997661,
    17739486489096916366284427126783472939110941684,
    20513563913818285724509478918447580695707694964,
    55667939671166955921308173293034017950413963732,
    51200923288374861342652830289058711057575162543,
    4493002543739567450840181929591281619555823640,
    10380508357763799694174812310979563898115743993,
    13916907377440352782658419794078061413489966506,
    7361820509150516441594929437322381680781733096,
    26401475674192127653794250671766979409429672366,
    12780649315155635244384177897889464711020619069,
    38176435904728148287197023631611716637395702797,
    23821661009504975231414192647345789801912545141,
    23350458630790481129175515003725350915932687496,
    23586113745735644634862825842030959847200192556,
    39515842957171348728347243173811091726453880074,
    17738255959582778075297762218336751642291289147,
    8933291179327405549652714043519432876305515173,
    43254345422384329102703882425803617883939459222,
    45731919872468901260382106229878279999457611251,
    43228161531680869447440183306573952973280300090,
    14631242297744433625567656766380405955501589295,
    38938841963569315937155969052207605221888789018,
    4318633372666958926737217221823471479534128100,
    235655016338388837602166745783176024452011161,
    235655016473559616392226269200048540350545816,
    135170778790236782179268955074891007,
    42253177668003304867204698925127757380891048487,
    31415845359325176064709934623116997256959981355,
    34686232693508281723567674153343222383045243423,
    253183928257474375717538782776739904074862190,
    235763228892494788777265871270476060116510977,
    235728001121298950865755987817786449394778962,
    4978600990785851041532295091527912300362334024,
    21026834942479426288182605965341374807484756543,
    37501666009201796738317040289162767219646905601,
    50254400988342611823534285686145473273275718991,
    17250703710842462550462672749965716587368274835,
    37308368360756028239339630360862569738468806476,
    56355590313956355932958740560905687449033260833,
    16047612764591507819918940963866726795997771558,
    34247495898974986351605510662743078757399540523,
    56683930167804286933998971437800874248350157801,
    23587094433952784598010609595094369121553103798,
    6725431853926156326335549667789727552181145498,
    9132213226902888198515299425057982801490863623,
    33024475604344409491459576838046206940990216855,
    9132213226905391354020292857129390544448127615,
    22420132585616384413265727354155086242422663202,
    54699191162955919597364920278093798957620007027,
    50682682823800461427601853648243426747524539665,
    41521749953258681215933247188925453168530135446,
    55389283278272611007604766663866795300161526102,
    53757222925127342227686255220540031879506280619,
    55883265281080812086757926724919588144329883170,
    29935317912010397037308813407405199693610255126,
    55857983729576071995891943525515138559538720958,
    7594877052338617090605476198778348721068080883,
    8757723284126610334770513567960404972571851500,
    17456370562756377357008029021853061246080846,
    886853069195540841488349454667949579847,
    17677865900457366134573989413836057062649873357,
    3091497521208456389946029112383957518371697468,
    30934486132869132866372097546195769795972240088,
    10149787806177060566410629259693711797770561643,
    26866742439487815817340560282681587920106332154,
    10149680053540417508200465724916568595381303196,
    55401396619638094803337871383340787914600078964,
    5537902181004553409742932359924146358285292337,
    56098613872198386874129443782005066988316324168,
    52367781411925621537464848782446498330653898,
    54668138733611535103105226317706563357815275391,
    471310032811917550839735631289151722049560763,
    53732232040050539531733496803087522157865133804,
    42890848377737181688953677179586293480705069413,
    6420874968929787004031598428698239908322623490,
    19141070620642052395226763486479918081888506302]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem d5_koszul3_table :
    KoszulBound 3 1 2 2 4 ∧
    KoszulBound 3 1 2 3 8 ∧
    KoszulBound 3 1 2 4 8 ∧
    KoszulBound 3 1 2 5 17 ∧
    KoszulBound 3 1 2 6 20 ∧
    KoszulBound 3 1 2 7 30 ∧
    KoszulBound 3 1 2 8 24 ∧
    KoszulBound 3 1 2 9 49 ∧
    KoszulBound 3 1 2 10 49 :=
  ⟨d5_koszul3_2, d5_koszul3_3, d5_koszul3_4, d5_koszul3_5, d5_koszul3_6, d5_koszul3_7, d5_koszul3_8, d5_koszul3_9, d5_koszul3_10⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul3_2 : KoszulBound 3 1 1 2 3 :=
  minorCert 3 0 1 2 3 6 2
    [3, 5, 35, 6, 131, 133]
    [1, 2, 4, 34, 130, 132]
    [
    4,
    16,
    32,
    56,
    21,
    38]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul3_3 : KoszulBound 3 1 1 3 4 :=
  minorCert 3 0 1 3 4 8 2
    [35, 37, 291, 3, 5, 131, 133, 6]
    [1, 2, 4, 33, 34, 130, 132, 290]
    [
    149,
    4,
    135,
    82,
    227,
    33,
    66,
    152]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul3_4 : KoszulBound 3 1 1 4 6 :=
  minorCert 3 0 1 4 6 12 3
    [3, 35, 6, 5, 293, 515, 291, 131, 133, 134, 37, 294]
    [1, 2, 4, 33, 34, 36, 129, 130, 132, 290, 292, 514]
    [
    529566,
    243,
    470463,
    301692,
    326349,
    242697,
    327327,
    468021,
    503013,
    323676,
    343365,
    529321]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul3_5 : KoszulBound 3 1 1 5 6 :=
  minorCert 3 0 1 5 6 12 3
    [5, 6, 37, 35, 291, 293, 134, 3, 515, 294, 803, 518]
    [1, 2, 4, 33, 34, 36, 289, 290, 292, 513, 516, 802]
    [
    236358,
    59049,
    505197,
    242892,
    295245,
    335340,
    100438,
    124659,
    493536,
    249608,
    66326,
    411046]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul3_6 : KoszulBound 3 1 1 6 9 :=
  minorCert 3 0 1 6 9 18 3
    [5, 3, 37, 6, 517, 291, 293, 803, 131, 134, 515, 294, 35, 805, 518, 133, 1155, 1157]
    [1, 2, 4, 34, 36, 129, 130, 132, 289, 290, 292, 513, 514, 516, 801, 802, 1154, 1156]
    [
    3920796,
    43046721,
    129140163,
    100464291,
    259741431,
    27117423,
    19114587,
    38226375,
    19138536,
    9598959,
    4789611,
    27943191,
    22251735,
    13802292,
    39444939,
    29281779,
    87156327,
    258280345]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul3_7 : KoszulBound 3 1 1 7 9 :=
  minorCert 3 0 1 7 9 18 3
    [3, 5, 35, 6, 517, 1571, 515, 291, 293, 803, 134, 294, 518, 806, 805, 1155, 1157, 37]
    [1, 2, 4, 33, 34, 36, 289, 290, 292, 513, 514, 516, 801, 802, 804, 1154, 1156, 1570]
    [
    129258537,
    243,
    118368,
    286881816,
    14349393,
    47502342,
    37824912,
    42910488,
    6378021,
    70400430,
    106361118,
    11059740,
    24719670,
    18906048,
    118465434,
    29268711,
    224596233,
    129258313]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul3_8 : KoszulBound 3 1 1 8 12 :=
  minorCert 3 0 1 8 12 24 11
    [3, 5, 35, 6, 515, 2051, 803, 805, 1155, 291, 293, 1571, 37, 517, 518, 131, 133, 1573, 134, 1158, 1157, 294, 806, 1574]
    [1, 2, 4, 33, 34, 36, 129, 130, 132, 289, 290, 292, 513, 514, 516, 801, 802, 804, 1153, 1154, 1156, 1569, 1570, 2050]
    [
    987666164249054025166464,
    161051,
    8859374120714215523576041,
    2668295603968871548897819,
    3804300847682757725188325,
    2828548170923669511756516,
    5440833875578012368028495,
    3573920129531560491577103,
    8158117625754081347511534,
    3906784202023201159898732,
    8834265712916628364741262,
    5796170664923767188274390,
    7763180719570433164408973,
    7025977001833376169214423,
    8078567814445267917408147,
    1845229971366051973401281,
    2954766396807864372140253,
    437723131778414387290374,
    7117464626481016255176850,
    274215218332939721365176,
    4780210275045841297382402,
    6691602700217742991946372,
    6713847912680068101654614,
    7879114317764602331600776]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul3_9 : KoszulBound 3 1 1 9 13 :=
  minorCert 3 0 1 9 13 26 3
    [803, 3, 5, 805, 1155, 515, 517, 2051, 291, 293, 1573, 131, 1158, 1157, 518, 6, 1571, 37, 294, 806, 2053, 35, 1574, 134, 2595, 2597]
    [1, 2, 4, 34, 36, 129, 130, 132, 289, 290, 292, 513, 514, 516, 801, 802, 804, 1153, 1154, 1156, 1569, 1570, 2049, 2050, 2594, 2596]
    [
    210061991737,
    282429536481,
    847288609443,
    776145481623,
    1854316039464,
    274130303698,
    221727765097,
    85764774808,
    43291984491,
    223095882906,
    46835076827,
    172598240313,
    82689923763,
    46196801849,
    134897651397,
    99907379397,
    186674367773,
    135495535401,
    264970138304,
    148594107448,
    66592406180,
    11120429169,
    242749009837,
    106456686616,
    585779779371,
    1694835499221]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul3_10 : KoszulBound 3 1 1 10 14 :=
  minorCert 3 0 1 10 14 28 3
    [3, 5, 35, 1155, 37, 1157, 1571, 515, 517, 803, 291, 133, 1573, 518, 1574, 805, 6, 2051, 806, 294, 1158, 38, 2595, 2598, 2053, 3203, 2054, 2597]
    [1, 2, 4, 33, 34, 36, 129, 130, 132, 513, 514, 516, 801, 802, 804, 1153, 1154, 1156, 1569, 1570, 1572, 2049, 2050, 2052, 2593, 2594, 2596, 3202]
    [
    22484685495327,
    847288609443,
    3782580482160,
    16494810042039,
    19482920974545,
    11208313862943,
    14691492888240,
    19305700043358,
    4577097403797,
    7159357032891,
    20584854806352,
    20572069635042,
    2245392325977,
    18211527668145,
    10673007799434,
    2972334708987,
    1049418528381,
    4722150105540,
    6688004562942,
    22665904337283,
    16757462897565,
    14722848394071,
    12841691924712,
    19694511417813,
    13001126011359,
    1997726179932,
    5373580810230,
    12723242209423]
    exterior3 signs3 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem d3_koszul3_table :
    KoszulBound 3 1 1 2 3 ∧
    KoszulBound 3 1 1 3 4 ∧
    KoszulBound 3 1 1 4 6 ∧
    KoszulBound 3 1 1 5 6 ∧
    KoszulBound 3 1 1 6 9 ∧
    KoszulBound 3 1 1 7 9 ∧
    KoszulBound 3 1 1 8 12 ∧
    KoszulBound 3 1 1 9 13 ∧
    KoszulBound 3 1 1 10 14 :=
  ⟨d3_koszul3_2, d3_koszul3_3, d3_koszul3_4, d3_koszul3_5, d3_koszul3_6, d3_koszul3_7, d3_koszul3_8, d3_koszul3_9, d3_koszul3_10⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul5_4 : KoszulBound 5 2 1 4 6 :=
  minorCert 5 1 1 4 6 31 3
    [11, 7, 39, 25, 13, 43, 26, 51, 28, 295, 19, 21, 22, 301, 519, 309, 523, 531, 299, 307, 135, 139, 147, 141, 149, 153, 142, 150, 58, 14, 60]
    [3, 5, 9, 17, 6, 10, 18, 12, 20, 24, 35, 37, 38, 42, 50, 44, 52, 56, 131, 133, 134, 138, 146, 140, 148, 152, 294, 298, 306, 300, 308]
    [
    45982638787767,
    45982643570742,
    45982552694570,
    45982767864507,
    4782969,
    43046721,
    129140163,
    91507222432503,
    274521648179484,
    45753800144256,
    94168020013197,
    282497115457512,
    211023301475661,
    45764131357053,
    142421067644190,
    412038057011086,
    15857025392805,
    1076557720409,
    22898100582342,
    274588921745100,
    508380139299480,
    22897713161853,
    165284042100009,
    320463380849300,
    15816055401066,
    24571369796104,
    391447337684781,
    45753584910408,
    116925828760317,
    480412641618564,
    556668616945716]
    exterior5 signs5 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul5_5 : KoszulBound 5 2 1 5 6 :=
  minorCert 5 1 1 5 6 31 3
    [7, 21, 13, 39, 22, 14, 45, 28, 53, 519, 43, 19, 295, 807, 26, 299, 301, 307, 309, 142, 147, 153, 302, 523, 60, 531, 11, 310, 154, 811, 819]
    [3, 5, 9, 17, 6, 10, 18, 12, 20, 24, 35, 37, 41, 49, 38, 42, 50, 44, 52, 291, 293, 294, 298, 306, 300, 308, 515, 517, 518, 530, 532]
    [
    483955506744140,
    465815247965468,
    555004637261325,
    1763372199295,
    1594323,
    68630377364883,
    205891132094649,
    142408486350848,
    427612918343623,
    322867048571335,
    529596242516898,
    403039085088698,
    600735927510694,
    577861666305706,
    377850790454948,
    140056095124189,
    162917787744262,
    474777742554185,
    466869725099141,
    137293341689072,
    442854560840307,
    395867493524576,
    137354897908593,
    188281781002712,
    435524943071619,
    427888369564513,
    142565344823772,
    421678023898816,
    68724636516965,
    91627003508924,
    206746431160326]
    exterior5 signs5 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul5_6 : KoszulBound 5 2 1 6 9 :=
  minorCert 5 1 1 6 9 49 3
    [7, 21, 13, 519, 22, 14, 39, 28, 53, 45, 19, 11, 525, 25, 533, 807, 295, 299, 307, 301, 309, 811, 313, 819, 135, 149, 153, 150, 154, 523, 142, 531, 302, 147, 58, 43, 813, 310, 821, 526, 534, 51, 139, 537, 1159, 1163, 1171, 1165, 1173]
    [3, 5, 9, 17, 6, 10, 18, 12, 20, 24, 38, 42, 50, 44, 52, 56, 131, 133, 137, 134, 138, 146, 140, 148, 291, 293, 297, 294, 298, 306, 300, 308, 515, 517, 518, 522, 530, 524, 532, 803, 805, 806, 810, 812, 1158, 1162, 1170, 1164, 1172]
    [
    656785345108281261102,
    403621789666877886429,
    31381059609,
    328424362222523612013,
    984770902183611232881,
    2954312706550833698643,
    8862938119652501095929,
    26588814358957503287787,
    79766443076872509863361,
    401204424263597916408,
    2042925383581275719529,
    6565162641559653820995,
    17799259801667455126764,
    53870799726768097178019,
    159606732729750648537537,
    328591751586591444111,
    441924776830458267435,
    13514078503715903001,
    2604627947547,
    370999086305226900813,
    328701628703704905351,
    332726180142847540446,
    404822542509328305870,
    88707174135285222738,
    263460786198691514571,
    24326451016263296514,
    692988011459223089778,
    125651919337762943286,
    226943294460195829023,
    113488679002080632976,
    24360040078607439450,
    12163225084487340255,
    551447601127679931768,
    87366815612531380557,
    728924803433916843699,
    770262293357851882365,
    664973978551000236945,
    87377948420000395500,
    64391849328705651954,
    332399776577523617556,
    48631280356917399798,
    72951560852653309734,
    547190939220569194878,
    693015818906525903352,
    1969541804367222467221,
    5908725476191865573847,
    17798822232059343823713,
    53177628717915006614949,
    159532886153745019739847]
    exterior5 signs5 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul5_7 : KoszulBound 5 2 1 7 9 :=
  minorCert 5 1 1 7 9 49 3
    [7, 11, 19, 39, 21, 25, 43, 28, 51, 519, 14, 13, 807, 57, 525, 1575, 533, 1579, 1587, 523, 531, 1159, 295, 299, 307, 301, 309, 313, 811, 819, 150, 141, 302, 149, 310, 526, 534, 314, 814, 813, 822, 821, 540, 1163, 1165, 1171, 1173, 26, 154]
    [3, 5, 9, 17, 6, 10, 18, 12, 20, 24, 35, 37, 41, 38, 42, 50, 44, 52, 56, 291, 293, 297, 294, 298, 306, 300, 308, 312, 515, 517, 518, 522, 530, 524, 532, 803, 805, 806, 810, 818, 812, 820, 1158, 1162, 1170, 1164, 1172, 1574, 1578]
    [
    223649594463097471779,
    53181687381175900810134,
    133167721389250746246318,
    223649594462322637353,
    14348907,
    129140163,
    387420489,
    79986033390401492553252,
    26808416408281275602181,
    186121700512703168715324,
    767944609917867963810,
    32765377990283931816639,
    186239833516099898084520,
    84802670330109803618634,
    328256967394795357953,
    87756983036682304166847,
    167630191546383858891951,
    62175229403304703434282,
    139947489332220577352994,
    85138088419280463555348,
    3039567011012308779711,
    5142999276064927403235,
    3008526176533370177124,
    667424563416949094181,
    5415967674441647064,
    6006227008242344507118,
    48630661839714538971,
    15251196564297,
    82617490684310054627700,
    23683166082947903656671,
    174495770745899913464130,
    161945310917803342978809,
    159651110711414542433058,
    20717414479428951818979,
    73279747959481834785,
    80646698137139835226020,
    5945432505053368815954,
    88426638778761992653686,
    80317093978316751545403,
    82505672040496147556823,
    3088968409528442007822,
    23658850754564638992192,
    84697912770477279311412,
    656564012087762868264,
    81743299806035849047461,
    6127474861717342579728,
    17786987477609564376639,
    53288103328171735535533,
    132944071794787519635864]
    exterior5 signs5 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul5_8 : KoszulBound 5 2 1 8 12 :=
  minorCert 5 1 1 8 12 67 5
    [7, 11, 19, 39, 21, 25, 43, 28, 51, 519, 14, 13, 523, 53, 531, 2055, 1159, 2059, 2067, 807, 811, 819, 813, 821, 1163, 825, 1171, 1173, 295, 299, 307, 1575, 301, 309, 1579, 313, 1587, 310, 314, 533, 534, 26, 525, 526, 822, 1165, 1177, 22, 60, 135, 538, 540, 139, 147, 1589, 153, 814, 537, 826, 828, 46, 149, 150, 316, 302, 45, 1166]
    [3, 5, 9, 17, 6, 10, 18, 12, 20, 24, 35, 37, 41, 38, 42, 50, 44, 52, 56, 131, 133, 137, 134, 138, 146, 140, 148, 152, 291, 293, 297, 305, 294, 298, 306, 300, 308, 515, 517, 521, 529, 518, 522, 530, 524, 532, 536, 803, 805, 809, 806, 810, 818, 812, 820, 1155, 1157, 1161, 1158, 1162, 1164, 1571, 1573, 1577, 1574, 2054, 2058]
    [
    8592987553153396775704951846550079498818062900,
    22175421563162058956900985464635303864206287625,
    49045282734088182152609995901830449829355097250,
    3091346852782864717443987504728851624527531375,
    30517578125,
    762939453125,
    3814697265625,
    2602085213965210641617886722090179462890625,
    57268080289050311457840193175617820989852604125,
    35738600140391807162898503393361452944897171125,
    49421472455654093724192426900821079737498852725,
    46152769590132683625023232847334377847847305500,
    63271110173162438544992010094663905039914616250,
    24761097579482943219927421895042934854513234375,
    16263802544816765703217242845659964756794645000,
    42649603919779282769825798463087097491743234500,
    27486759577473961480873105301797258580088766125,
    46650782378965531939472141708473194667491578625,
    53155244134782927004420178123341318056712389500,
    25259414928641444972736205923275794995954541250,
    21229859627508311114815828362439385095483937750,
    29563775241694099920831390153940811329625906250,
    20145343642617325832298414290423717809508056125,
    59979423142825669239538885579706097263035717875,
    63531950264355371802385339216144943572398760500,
    28802453067432066228328520483628406839140218875,
    25341273915020700658511961040226040213609973250,
    55800203020767013578161063683601665966670135125,
    45545914722911449217820587046619167798831266125,
    33471792295441640518122823354036808484648390750,
    20030083292668332343935943325354214334061967500,
    4588717973022108055037378001200237290724707625,
    63954117737753280572760208181680488899573790125,
    32833939743627977323414013053427295691179844000,
    41006219009700600328665510307374401258979743500,
    26047061934752925309257078917334252035492811250,
    46629815664296143133170412037738380745928171000,
    23570396032824217418176870524430599839601578500,
    19402918336189868002699270386705952149690734375,
    31935810141075579185420300503814926175541015750,
    10894134529382653672012736620135555600206260250,
    35655138574188900091330451929366131468850260375,
    21684078740509763310910784640796814275739338125,
    46712370660748733796796835203922424344399946625,
    51758621859640758441025348529913597726126155250,
    7574966787757359842508220290261326163805254375,
    25028128225847618721533756880082951224916514750,
    19390446047591913402657304930042629260256265875,
    47834873476807792688129191331309509451872176375,
    2710506541450996564890374429523944858593832500,
    7545555348559356828263961752331886754795633750,
    5677427330916193568633943020228882461231249125,
    62598006426810728526185456819299430859382875375,
    1497268836905532297611425744208526780947321625,
    36755664222683743072784323396118927629731827375,
    48988737283734517154668555334742393815781697625,
    61929741374945054052662826442071876691664265875,
    19173634388013167576870745718596611646643712000,
    35775029344467523533324156105944977268607795625,
    59631953019067704899498494342805576479403696250,
    5555452808973626588634309396147727968945395000,
    58155951217147413654395614304814739380878718750,
    34694513999511400761782228946685791015625000,
    58770108225547847852143392712455654300379749125,
    36126036095490218796621775255033836828022369375,
    46230554948123692184093036727493515320759096901,
    62689958513215822031424663142208213959765478580]
    exterior5 signs5 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul5_9 : KoszulBound 5 2 1 9 15 :=
  minorCert 5 1 1 9 15 85 5
    [19, 21, 25, 51, 22, 26, 53, 28, 57, 819, 39, 43, 807, 45, 811, 2599, 1159, 2603, 2611, 519, 523, 531, 2055, 525, 533, 2059, 537, 2067, 295, 299, 307, 813, 301, 309, 821, 313, 1575, 1579, 135, 139, 149, 1171, 141, 154, 1163, 156, 1165, 2061, 538, 540, 13, 825, 142, 11, 1173, 814, 1177, 1587, 826, 828, 314, 526, 14, 316, 1174, 1166, 1178, 1593, 1180, 822, 302, 1581, 310, 1582, 1589, 1590, 2069, 1594, 1596, 147, 153, 150, 2073, 7, 46]
    [3, 5, 9, 17, 6, 10, 18, 12, 20, 24, 35, 37, 41, 38, 42, 50, 44, 52, 56, 131, 133, 137, 145, 134, 138, 146, 140, 148, 291, 293, 297, 305, 294, 298, 306, 300, 308, 312, 515, 517, 521, 529, 518, 522, 530, 524, 532, 536, 803, 805, 809, 817, 806, 810, 818, 812, 820, 824, 1155, 1157, 1161, 1169, 1158, 1162, 1170, 1164, 1172, 1176, 1571, 1573, 1577, 1585, 1574, 1578, 1586, 1580, 1588, 2051, 2053, 2057, 2054, 2058, 2060, 2598, 2602]
    [
    162647228807083818909411324630698563031899942661896384289121,
    5933007211832998698052048302497460917753030151646323141725,
    58687169421419344099659224328536346637691571025700173424650,
    108768100964425464290195659545756608076576937523041665027155,
    30517578125,
    762939453125,
    3814697265625,
    51698788284564316415636842094727398944087326529815673828125,
    104903045283975034779322577210493182064965367332491582183060,
    104456367753196399834892194068984463228844106201937423758370,
    113650784310243803232335108974557071182976410926975571172124,
    108729572595654613406232677307852590004511545330400973893395,
    58706920017022590937429310885300708476302208485746360794285,
    160620905893028527979209053899742851548493698254228434183530,
    57463822985810661901134652329385161360166161350110233073875,
    4333723980245107062109169284013056460664048400891386480310,
    56051542906185585901987672158162744855817777215175652198875,
    159293104649199381437630855449278486205912974781490712407310,
    51840576619099735001033568820678541377879954490358794143620,
    58820292906554617774265337402412746380895772286087713812870,
    60817780931562614729183832049782677900440935115985149082465,
    52741116315605421681292217511434871932883646202726954082370,
    109430981918043195423814101105548631103587305641178114519780,
    5302933151587628870016469088088806283023558158891387491965,
    109266000823953181422089449690884846754335994720776087667530,
    51849126720398451759371335473769967692476499062204134999935,
    209167589474101977017006387209487333557140191326778053085715,
    159236265838485810639461267023030894744945119114404876773250,
    112395296743221228166876464361026415598576459331847153394840,
    5129175274644860917265533633575624434451418628859781269530,
    162416118999647704549247682659974833463226721420441377597840,
    57282629473172407623968869233691079617263462066981300198780,
    210348924501451094588035230902605642760298240108816389101435,
    208186479475904249943363196550510661247980562706300729358870,
    155317205505522137501791193253234973694228715400699536664215,
    105805255568295651063825478979838214938279444980787982125620,
    61092377259992724807267890341132962675037286148250414382590,
    210174610813783245154016969854424251503687813816548228480370,
    108213274666778784963100965596097835546986300507209279308715,
    53649587624775725953235408285272191884724111652691160366875,
    2311784323894034820009116851230071549707607879820103117340,
    214775394218312307861753130481467846516984941006019586527405,
    104643523952189390577916642511714748960265364761366880117060,
    111033087448942156081075199024541358355510592156072565797215,
    56096365603833057083335759341084794491062244377305710140250,
    2952645354848821700024938367264482398407897739886847620745,
    5733364684515913777604638995775622071445911598838600543060,
    156754034978193848237198858756030557645602927932913661164125,
    112967371612635848295744648106534050405794418449709441351590,
    107037869162776634910594442618589963015644265442203731594030,
    104427948881469092874969906675486408004537260665916075796620,
    113622105496130270206825819936638425839798321113759959066250,
    59553347169009424694426982911233480124585534629987890000215,
    2052262766586195380515427389076540182149554519973752973090,
    107521650895626670282733006027298245845757473964702226176155,
    106182799881824544612100791200740443027280378837917613984655,
    213296852254629759386485624118197498050439489135900724933370,
    211766543539250881871383218309148132454097485580605490015310,
    55695765105400564653880305873150023465627445869926366398715,
    60829842144431962586816795038652739775615992279080338437340,
    158402975540376972899033149069482618489414574375792173030625,
    104337348611329459400880907492244353834840656662474028824000,
    216539707597950943362756849728916126660990953674645861066250,
    55556352594483249725929386807059184241935659466419049906310,
    56743676883252915460983523692126709271934795684990731589995,
    103501405336551363667595254257926198698896301860810086117125,
    6378680309043364883909369748536147555217161064473629855530,
    110473705554907144081044908790555521655900992928016403480495,
    161859120957790431090068867959685695112501097164178125687810,
    9497051763254878180736210292113680852973485889898276128810,
    54076660314620659496875713869494191802381146278688248116935,
    208778102572439258990512765911717457988052095165261320426000,
    156498822309276466461016493630912109297315895958426736031215,
    161656204211908076070654555983223120709778380909430396437780,
    208150369546042979898024757682888459977673256569385052808340,
    104380979792881370122945714527321202536453390121622765382530,
    9185951886260190473732244632235255943633663749709014902465,
    207453615847909846220897872724082545285411454773101914664000,
    1829777388514460455981851762995994582250905704805996914060,
    1995213511025065990956311051364956588894320202181485804745,
    211243278462184331564785534200531489270469677849138773402495,
    158135489888455005145834573029834579819773424777989222625530,
    162866806031443329463419911323033213583287849407360245406495,
    115242802940887880715215185861367717734538018703463252041934,
    104456367753196399834903296299230714794248342514040644851971]
    exterior5 signs5 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem d3_koszul5_10 : KoszulBound 5 2 1 10 16 :=
  minorCert 5 1 1 10 16 91 11
    [39, 43, 51, 807, 45, 53, 811, 57, 819, 1575, 7, 11, 19, 1159, 22, 25, 1163, 13, 1171, 2055, 519, 523, 531, 1587, 525, 533, 1579, 537, 1581, 2599, 295, 299, 307, 813, 309, 313, 821, 316, 1165, 1166, 150, 526, 534, 1589, 538, 14, 1582, 1593, 2059, 2067, 26, 301, 302, 825, 828, 1173, 1174, 1177, 1178, 1590, 21, 46, 58, 314, 822, 814, 826, 1180, 1594, 2061, 54, 1596, 28, 540, 2069, 2073, 2062, 2070, 2076, 2603, 60, 2074, 2611, 2605, 2617, 2613, 2606, 2614, 3207, 3219, 3211]
    [3, 5, 9, 17, 6, 10, 18, 12, 20, 24, 35, 37, 41, 49, 38, 42, 50, 44, 52, 56, 131, 133, 137, 145, 134, 138, 146, 140, 148, 152, 515, 517, 521, 529, 518, 522, 530, 524, 532, 536, 803, 805, 809, 817, 806, 810, 818, 812, 820, 824, 1155, 1157, 1161, 1169, 1158, 1162, 1170, 1164, 1172, 1176, 1571, 1573, 1577, 1585, 1574, 1578, 1586, 1580, 1588, 1592, 2051, 2053, 2057, 2065, 2054, 2058, 2066, 2060, 2068, 2072, 2595, 2597, 2601, 2598, 2602, 2610, 2604, 2612, 3206, 3210, 3212]
    [
    30866793142344316063114903885268342148516611328032374159397690133402144928703097420415227736649,
    29416569613035370598178920278919748858850269287939895536260252870245372276582908750663696285099,
    12068038434419754021733468378664457942582993673483877230361308829417390934041131956072221917411,
    22830706779092496676244267698508421312523772251525176720608235001448473715837501241467173622890,
    43909277783870034878569768760415886733743786946105343887995366053338664170638348798300219681,
    5313022611848274220306942020010322294782998220478746610447439292453978364647240204594326581401,
    483002055622570383664267456364574754071181656407158782767949026586725305877021836781302416491,
    53572950216163103495761428739678254774792629139414318457868863489667290007780773288620448445634,
    4914144439981338916956334306077104451146684642680342757270106534178953715192276104495505594054,
    5810738931022939055314790578003497031120885318104096384017973254489877595765139286137275853129,
    19861040052947723627960244730166268565896124208713122713782747214230002746500834325065581310778,
    35217586569949726073732390743947830836895649330772320091657411938008698888107451124322157070888,
    57334207968135018321545268877954880734857198967956821166591519505396028627902093346873379637996,
    14239252318027279107621469601888382854760669341634060616618754015580453906939690827795313599057,
    54622540462134183204429185052442044109142219407683307963476755042123236555782250774769048792700,
    23502364477341928995565790414965656312154918174390148562094696215793805426475420728516344179455,
    9292580470271694423786286876649470500989504722267088494873329808789962071854891017515176114813,
    15035305256638639408665985465041223382632181975671318926682288375149362646633233318041226362752,
    30458673926505601152509487567695576802767410406305399575999942906664808949023212957180565401952,
    29441711886962161798633521962440340687533872249935807905462627576229556920215446106245456040596,
    9678976882876695906547076316116694441528007535654353103633813006996680386098980804027685105413,
    2857110667404014326129362578532886068543677584879157451355581010624693437531238754632008863150,
    30890443647965807276550573074213678493201423549203462653136462070492084860820172507650634183526,
    54532593921977361370200475608458665723183216990126027414309987965318174522963515677799687415814,
    48130843643239673887692856029364130580564299562799608401042341932843799859246154263945355965366,
    26342877558230143186123910668140185572690771350959588547079343924832521558503499975098193164116,
    25734088946026469444275218713001639484600315971076286927868413384950379833475412394181196122073,
    39002977163389421525505790114669068394776550553493440639847061023944640010918793471460650714941,
    57819623429645312031727425017378839175106667376126592915679628885575716725202644430300691103574,
    53591185904138564448058816680444473011195411867692041979321644352829400496914543415991836204134,
    36708730030803826467369581107048682894304262763636133217745046260234865536366444830996977147288,
    55920759653587833431454107019065282519350622241402758775705754457448742935479796727400008368028,
    40148592984463254287548250802371258886355688532680053575049328470356062269254190555919365962531,
    2064248819113059427961446276385748423346269684325898917067912061472738616283964352583898693223,
    47384651675012859516527224960105280004214686190902697586071903964677405350152633303403593143758,
    2233005843015999108168386474256069257153614960742577447519221066862502764853317851084026849161,
    32549119661770056023424926761189181875930780275794723544982004897727517626428015225289146614846,
    53395859662437948541906022603316368985310137009563235337258082944689611947877990877885251080044,
    39262466931694413148673559400674281212556700307254040484049832017225917977644881988834295309590,
    20036475687397756264345527507725080768185884578933767586009721541815490957069637797878698906662,
    50874417882318158006647391613895833079406121701967523342812117803360468950595898778194829901588,
    56936054236474626097550104775117819046262099830425612798992211536315904186684673635911894055990,
    54505705513922387155277913054815160215749468099537446845797585394775768237175305896420732008966,
    8831201846062341752592407752478362985308742503134593434164340916353978648153741198343037686318,
    30027187837580675671050620162999638948180913789834762216851934153151423338867440689800289896560,
    47443276146905721816110220119154254359328114383024725507323103961949799137750912573087957054093,
    37943437276867519611968593733305373964065699550359978633263288250210016989708561557911686610,
    33302838164196808144281404932502368316344488986679698947962746569462957557248342878591185562108,
    9995986641148021333748521481762581622798018256231743082112231858330878107033589106618403214141,
    17318472336637828049705611308431169336942914062888040641872593002715008697583577884456070800357,
    17187852197095800822545865866524521695465065918272435006864772913490641208628967211359167988179,
    45566723743580343369467831257550413534267865729192539257048521155163341803554049488268639750605,
    57269987916726050600415590610330200908784022025090797598656378784096261231206405745178347171500,
    14332982055472667053562741548294788945281116117040925544645712340316792700801745192205819926116,
    16479895138565019423192316064505197763095495224003312861036871197532374398828129242333737487146,
    53620670904549325808066455405938236003406503442905329988152266811636111142152702303104005548604,
    44298242853422041223679377927441050126985857386340183378249130653186838859106132114808510236619,
    33914587803819553162391751731943777489222274508787167225564472361113819777084314971187735630455,
    40216390418209539105606287719186692194334500050915323609967552439461697414608536092338634376754,
    50070826587827891033603294630521617504596049009640372185700372962149546563989562169250934758583,
    16742213651094706871496175848592026741538446376565538482572831222327195465435565634295080652504,
    51365684265968715626346465041878436060771176295888234637872177415245072840454260734217669396986,
    39382060228780021409031046065195176982956408917725052497820401317218915845277172796811153504702,
    14372911372451610671268837195885513715417613725909222916621476377388520367862017627617761619843,
    35370062678309541105899914819501099218790143139179393232020712715816756871601096543121021490116,
    212575479340007685983444205444665995589061946270805097670849622491759861402460970343460521217,
    3329046789573791090286090459006263304871672080301647606856466854973941075230565131633358312982,
    42198293740913041037320605330575816245211730852072799073587319541709915902342418234859882030098,
    56261835241688560807867763095673813974090380146979216012705972917558174036311083956572388653917,
    19239176203702108088384351811068847396517377988769910375033595982578578506713290998630845904641,
    28407096693783943381906062307226714375827062446323654402459208702654904793238052575937842830567,
    56150801241388091603566312660402665620333072728002752241502865859340898063544142750758313087275,
    45788974761452800774745878217765844135475893772562673961238549319127170541647145073216942248923,
    23718036270015571955667648749237418990371323370640764645341919192741120414342322452275196665098,
    15327631748023207389804277838251517825953120939913866192499415793453697951819928040111679866525,
    43570044375255052232306265660944399068380607440904826322382171159146715485247662928381566236419,
    54720976919567696851213991734247802642426643786801456377620094269614478977266936678519664892485,
    13006169893503613514701766921133682879144316011952571970085295377724545127098189362666158662236,
    55257398209298785035616222308232634100096127883135719620955156724200813567713356032794435098492,
    1491987681094742005160361829904358672988716957697285820915644883542006207820551395757629619602,
    37032853816808126191353833924287558420638819558912463653619161077836384503110046539395251853520,
    50767575235431962819323947052936827643569300662144253793219791722342729044676216974633082197281,
    53985861018349410943222798809955636489674921361472365123557525868219282418895352336082165015889,
    40180008888673312919667544212669965787050865019180776637676329210106489827727522244365272598749,
    44462586441808536711218399987566749992857566725760977692747396155615675332056890064043587627877,
    35041689717699174633747531127478307488242348488841773855679195034992900887728359985280066028051,
    427864532535609024780620947008438792970271645558933516495279318322533999694168212763265216375,
    58117099193007548102403904851611776276301574752818715110597987134403097138983398115580802295297,
    6109938266247385633388094228879069611810765837398317749655073753543726205988578761599936672137,
    23260606326981862449764565200876246402136405892437699253234726379475515381409040145149423621527,
    37647069573518642982857731314551321606334914141007317853613792917140501816159908540128410127725]
    exterior5 signs5 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem d3_koszul5_table :
    KoszulBound 5 2 1 4 6 ∧
    KoszulBound 5 2 1 5 6 ∧
    KoszulBound 5 2 1 6 9 ∧
    KoszulBound 5 2 1 7 9 ∧
    KoszulBound 5 2 1 8 12 ∧
    KoszulBound 5 2 1 9 15 ∧
    KoszulBound 5 2 1 10 16 :=
  ⟨d3_koszul5_4, d3_koszul5_5, d3_koszul5_6, d3_koszul5_7, d3_koszul5_8, d3_koszul5_9, d3_koszul5_10⟩

end
end LatticeBall
