module

public import P.Framework.SubmoduleSystems.MeasuredSystems.RealValuedLattice
import P.Framework.SubmoduleSystems.MeasuredSystems.CardDistBoundCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
namespace RealValuedLattice
variable {L : Type*} [Lattice L] [RealValuedLattice L]
theorem strictMonotoneLe {a b : L} (h : a ≤ b) : val a ≤ val b := RealValuedLattice.strict.monotone h
theorem aEqB_3 {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_of_not_lt fun hlt => absurd h' (not_le.mpr (RealValuedLattice.strict hlt))
private theorem key_le {x y z : L} (h : z ≤ x ⊓ y) : val (x ⊔ y) + val z ≤ val x + val y := by
  linarith [RealValuedLattice.val_sup_add_val_inf x y, strictMonotoneLe h]
private theorem addBound_659 {x y w : L} (h : x ⊔ y ≤ w) : val x + val y ≤ val w + val (x ⊓ y) := by
  linarith [RealValuedLattice.val_sup_add_val_inf x y, strictMonotoneLe h]
theorem isModularLatticeInProof : IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz => ?_⟩
  refine (aEqB_3 (by order : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z) ?_).ge
  linarith [RealValuedLattice.val_sup_add_val_inf (x ⊔ y) z, RealValuedLattice.val_sup_add_val_inf x (y ⊓ z), RealValuedLattice.val_sup_add_val_inf x y,
    RealValuedLattice.val_sup_add_val_inf y z, strictMonotoneLe (by order : x ⊓ (y ⊓ z) ≤ x ⊓ y),
    strictMonotoneLe (by order : y ⊔ z ≤ x ⊔ y ⊔ z)]
instance (priority := 100) priorityIsModularLattice : IsModularLattice L := isModularLatticeInProof
theorem relNonneg (a b : L) : 0 ≤ rel a b := by
  unfold rel; linarith [strictMonotoneLe (inf_le_left : a ⊓ b ≤ a)]
theorem relEqSub_2 (a b : L) : rel a b = val (a ⊔ b) - val b := by
  unfold rel; linarith [RealValuedLattice.val_sup_add_val_inf a b]
theorem relEqZero {a b : L} (h : a ≤ b) : rel a b = 0 := by
  unfold rel; rw [inf_eq_left.mpr h, sub_self]
theorem aLeB {a b : L} (h : rel a b ≤ 0) : a ≤ b := by
  unfold rel at h
  exact inf_eq_left.mp (aEqB_3 inf_le_left (by linarith))
theorem relBound_3 {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [relEqSub_2, relEqSub_2]; linarith [strictMonotoneLe (sup_le_sup_right h b)]
theorem relBound (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b := by
  unfold rel; linarith [strictMonotoneLe (inf_le_inf_left a h)]
theorem relBound_7 (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  unfold rel
  linarith [addBound_659 (by order : (a ⊓ c) ⊔ (a ⊓ b) ≤ a),
    strictMonotoneLe (by order : (a ⊓ c) ⊓ (a ⊓ b) ≤ (a ⊓ c) ⊓ (b ⊓ c))]
theorem relLeENNReal (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  rw [relEqSub_2, relEqSub_2]
  linarith [key_le (by order : b ≤ (a ⊔ b) ⊓ (b ⊔ c)),
    strictMonotoneLe (by order : (a ⊔ c) ⊔ (b ⊔ c) ≤ (a ⊔ b) ⊔ (b ⊔ c))]
theorem relBound_2 (a b c : L) : rel a c ≤ rel a b + rel b c := by
  unfold rel
  linarith [addBound_659 (by order : (a ⊓ b) ⊔ (b ⊓ c) ≤ b),
    strictMonotoneLe (by order : (a ⊓ b) ⊓ (b ⊓ c) ≤ a ⊓ c)]
theorem relBound_13 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  rw [relEqSub_2, relEqSub_2, relEqSub_2]
  linarith [key_le (by order : b ≤ (a ⊔ b) ⊓ (a' ⊔ b)),
    strictMonotoneLe (by order : a ⊔ a' ⊔ b ≤ (a ⊔ b) ⊔ (a' ⊔ b))]
theorem relBound_14 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  unfold rel
  linarith [addBound_659 (by order : (a ⊓ b) ⊔ (a ⊓ b') ≤ a),
    strictMonotoneLe (by order : (a ⊓ b) ⊓ (a ⊓ b') ≤ a ⊓ (b ⊓ b'))]
theorem relIdentity_2 (a b : L) : rankDistance a b = rel a b + rel b a := by
  unfold rankDistance rel; rw [inf_comm b a]; linarith [RealValuedLattice.val_sup_add_val_inf a b]
theorem valueNonneg_8 (a b : L) : 0 ≤ rankDistance a b := by
  rw [relIdentity_2]; linarith [relNonneg a b, relNonneg b a]
theorem subIdentity_3 {a b : L} (h : a ≤ b) : rankDistance a b = val b - val a := by
  unfold rankDistance; rw [sup_eq_right.mpr h, inf_eq_left.mpr h]
theorem subEqRel (a b : L) : val a - val b = rel a b - rel b a := by
  unfold rel; rw [inf_comm b a]; ring
theorem subBound (a b : L) : |val a - val b| ≤ rankDistance a b := by
  rw [abs_le, relIdentity_2, subEqRel]
  constructor <;> linarith [relNonneg a b, relNonneg b a]
theorem relIdentityAddLeAddLe_2 (a b c : L) : rankDistance (a ⊔ c) (b ⊔ c) ≤ rankDistance a b := by
  rw [relIdentity_2, relIdentity_2]; linarith [relLeENNReal a b c, relLeENNReal b a c]
theorem relIdentityAddLeAddLe (a b c : L) : rankDistance (a ⊓ c) (b ⊓ c) ≤ rankDistance a b := by
  rw [relIdentity_2, relIdentity_2]; linarith [relBound_7 a b c, relBound_7 b a c]
theorem relBound_5 {L' : Type*} [Lattice L'] [RealValuedLattice L'] {f : L → L'} (hf : Monotone f)
    (hvImpl : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  unfold rel
  linarith [hvImpl a, hvImpl (a ⊓ b), strictMonotoneLe (le_inf (hf inf_le_left) (hf inf_le_right) :
    f (a ⊓ b) ≤ f a ⊓ f b)]
theorem subBound_4 {L' : Type*} [Lattice L'] [RealValuedLattice L'] {f : L → L'} (hf : Monotone f)
    (hvImpl : ∀ a, val (f a) = val a) (a b : L) : rankDistance (f a) (f b) ≤ rankDistance a b := by
  rw [relIdentity_2, relIdentity_2]; linarith [relBound_5 hf hvImpl a b, relBound_5 hf hvImpl b a]
theorem valueEqZero_30 (a : L) : rankDistance a a = 0 := by simp [rankDistance]
theorem supCommInfCommEq (a b : L) : rankDistance a b = rankDistance b a := by unfold rankDistance; rw [sup_comm, inf_comm]
theorem relBound_4 (a b c : L) : rankDistance a c ≤ rankDistance a b + rankDistance b c := by
  rw [relIdentity_2, relIdentity_2, relIdentity_2]; linarith [relBound_2 a b c, relBound_2 c b a]
theorem aEqB_5 {a b : L} (h : rankDistance a b = 0) : a = b := by
  rw [relIdentity_2] at h
  exact le_antisymm (aLeB (by linarith [relNonneg b a]))
    (aLeB (by linarith [relNonneg a b]))
@[reducible] def metricSpaceInProof : MetricSpace L where
  dist := rankDistance
  dist_self := valueEqZero_30
  dist_comm := supCommInfCommEq
  dist_triangle := relBound_4
  eq_of_dist_eq_zero := fun h => aEqB_5 h
private theorem relEqSub_4 {a b : L} (h : b ≤ a) : rel a b = val a - val b := by
  unfold rel; rw [inf_eq_right.mpr h]
private theorem relBound_10 (a b : L) : rel a b ≤ rankDistance a b := by
  rw [relIdentity_2]; linarith [relNonneg b a]
private theorem eventuallyAtTopLeAddLeft {S : ℕ → L} {b c : L} (hSb : ∀ k, S k ≤ b)
    (hvImpl : Tendsto (fun k => val (S k)) atTop (𝓝 (val b))) (hc : ∀ k, S k ≤ c) : b ≤ c := by
  suffices h : ∀ k, val (S k) ≤ val b - rel b c from aLeB (by linarith [le_of_tendsto' hvImpl h])
  exact fun k => by linarith [relBound b (hc k), relEqSub_4 (hSb k)]
private theorem differentialEqAevalAeval {s : Set L} (hs : DirectedOn (· ≤ ·) s) {w : ℕ → L} (hw : ∀ n, w n ∈ s) :
    ∃ t : ℕ → L, (∀ n, t n ∈ s) ∧ (∀ n, t n ≤ t (n + 1)) ∧ ∀ n, w n ≤ t n := by
  choose! g hgs hgl hgr using hs
  let t : ℕ → L := fun n => Nat.rec (w 0) (fun n p => g p (w (n + 1))) n
  have ht : ∀ n, t n ∈ s := fun n => by
    induction n with
    | zero => exact hw 0
    | succ n ih => exact hgs _ ih _ (hw _)
  exact ⟨t, ht, fun n => hgl _ (ht n) _ (hw _),
    fun n => n.casesOn le_rfl fun n => hgr _ (ht n) _ (hw _)⟩
theorem existsIsLUB {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  obtain ⟨w, -, hwt, hws⟩ := exists_seq_tendsto_sSup (ne.image val) hb
  choose w' hAlgebraicClosure_13 hDown_9 using hws
  obtain ⟨t, htsImpl, httImpl, hwt'⟩ := differentialEqAevalAeval hs hAlgebraicClosure_13
  have hupImpl : ∀ n, val (t n) ≤ sSup (val '' s) := fun n => hM.1 ⟨_, htsImpl n, rfl⟩
  have hvt : Tendsto (fun n => val (t n)) atTop (𝓝 (sSup (val '' s))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hwt tendsto_const_nhds
      (fun n => (hDown_9 n) ▸ strictMonotoneLe (hwt' n)) hupImpl
  obtain ⟨b, htbImpl, hvb⟩ := RealValuedLattice.up t (monotone_nat_of_le_succ httImpl)
    ⟨_, by rintro _ ⟨n, rfl⟩; exact hupImpl n⟩
  refine ⟨b, ⟨fun x hx => ?_, fun c hc => eventuallyAtTopLeAddLeft htbImpl hvb fun n => hc (htsImpl n)⟩,
    by rwa [tendsto_nhds_unique hvb hvt]⟩
  suffices h : ∀ n, val (t n) ≤ sSup (val '' s) - rel x b from
    aLeB (by linarith [le_of_tendsto' hvt h])
  intro n
  obtain ⟨u, hu, hxu, htu⟩ := hs x hx (t n) (htsImpl n)
  linarith [relBound x (htbImpl n), relEqSub_2 x (t n), strictMonotoneLe (sup_le hxu htu),
    hM.1 ⟨u, hu, rfl⟩]
@[reducible] private def ofDualNegAdd : RealValuedLattice Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  val_sup_add_val_inf a b := (neg_add_rev _ _).symm.trans <|
    (congrArg Neg.neg (RealValuedLattice.val_sup_add_val_inf (L := L) a b)).trans (neg_add _ _)
  strict a b h := neg_lt_neg (RealValuedLattice.strict (L := L) h)
  up a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, hvImpl⟩ := RealValuedLattice.down (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact neg_le.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, hvImpl.neg⟩
  down a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, hvImpl⟩ := RealValuedLattice.up (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact le_neg.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, hvImpl.neg⟩
theorem existsIsGLB {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty)
    (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  let _ := ofDualNegAdd (L := L)
  obtain ⟨c, hc⟩ := hb
  obtain ⟨b, hb, hvImpl⟩ := existsIsLUB (L := Lᵒᵈ) (s := OrderDual.ofDual ⁻¹' s) hs ne
    ⟨-c, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hc ⟨x, hx, rfl⟩)⟩
  exact ⟨OrderDual.ofDual b, hb, fun _ ⟨x, hx, e⟩ => e ▸ strictMonotoneLe (hb.1 hx), fun d hd =>
    neg_le_neg_iff.mp (hvImpl.2 (by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hd ⟨x, hx, rfl⟩)))⟩
private theorem isLUBLeAdd (v : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (v (k + 1)) (v k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range v) b ∧ val b ≤ val (v 0) + 2 * ε := by
  have bound : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := relBound (v (k + 1)) (le_partialSups v k)
      rw [relEqSub_2, sup_comm] at h1
      rw [show partialSups v (k + 1) = partialSups v k ⊔ v (k + 1) from partialSups_succ v k,
        pow_succ]
      linarith [h k]
  have bound' : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε := fun k => by
    linarith [bound k, (by positivity : 0 ≤ 2 * ε * (1 / 2 : ℝ) ^ k)]
  obtain ⟨b, hjb, hvb⟩ := RealValuedLattice.up (partialSups v) (partialSups v).monotone
    ⟨_, by rintro _ ⟨k, rfl⟩; exact bound' k⟩
  refine ⟨b, ⟨?_, fun c hc => eventuallyAtTopLeAddLeft hjb hvb fun k =>
    partialSups_le v k c fun j _ => hc ⟨j, rfl⟩⟩, le_of_tendsto' hvb bound'⟩
  rintro _ ⟨k, rfl⟩
  exact (le_partialSups v k).trans (hjb k)
theorem isAdicCompleteIdeal_3 : @CompleteSpace L (metricSpaceInProof (L := L)).toUniformSpace := by
  let _ := metricSpaceInProof (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun N => by positivity) fun u hu => ?_
  change ∀ N n m, N ≤ n → N ≤ m → rankDistance (u n) (u m) < _ at hu
  have tail : ∀ N, ∃ j, IsLUB (Set.range fun k => u (N + k)) j ∧
      val j ≤ val (u N) + 2 * (1 / 2) ^ N := fun N =>
    isLUBLeAdd (fun k => u (N + k)) (by positivity) fun k => by
      refine (relBound_10 _ _).trans (le_of_lt ?_)
      rw [← pow_add]
      exact hu (N + k) _ _ (by omega) le_rfl
  choose j hj using tail
  have hanti : Antitone j := antitone_nat_of_succ_le fun N => (hj (N + 1)).1.2 (by
    rintro _ ⟨k, rfl⟩
    exact (hj N).1.1 ⟨k + 1, by dsimp only; congr 1; omega⟩)
  have hujImpl : ∀ n, u n ≤ j n := fun n => by simpa using (hj n).1.1 ⟨0, rfl⟩
  have hlowImpl : ∀ n, val (u 0) - 1 ≤ val (j n) := fun n => by
    linarith [hu 0 n 0 n.zero_le le_rfl, pow_zero (1 / 2 : ℝ),
      (abs_le.mp (subBound (u n) (u 0))).1, strictMonotoneLe (hujImpl n)]
  obtain ⟨x, hxj, hvx⟩ := RealValuedLattice.down j hanti ⟨_, by rintro _ ⟨n, rfl⟩; exact hlowImpl n⟩
  have hg : Tendsto (fun n => 2 * (1 / 2 : ℝ) ^ n + (val (j n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).add (hvx.sub_const (val x))
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun n => valueNonneg_8 _ _) (fun n => ?_) hg⟩
  change rankDistance _ _ ≤ _
  linarith [relBound_4 (u n) (j n) x, subIdentity_3 (hujImpl n), supCommInfCommEq (j n) x, subIdentity_3 (hxj n),
    (hj n).2]
theorem existsLimSig (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, rankDistance (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => rankDistance (a n) b) atTop (𝓝 0) := by
  let _ := metricSpaceInProof (L := L)
  have _ : CompleteSpace L := isAdicCompleteIdeal_3
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr h : CauchySeq a)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.mp hb⟩
theorem xLeY_2 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => rankDistance (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => rankDistance (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine aLeB (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  linarith [relBound_2 x (a i) y, relBound_2 (a i) (b i) y, relEqZero hi, relBound_10 x (a i),
    supCommInfCommEq x (a i), relBound_10 (b i) y]
theorem existsIsLUB_2 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  classical
  have hm : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := existsIsLUB (directedOn_range.mpr hm.directed_le) (Set.range_nonempty _)
    ⟨val ⊤, by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact strictMonotoneLe le_top⟩
  refine ⟨b, fun x hx => hb.1 ⟨{⟨x, hx⟩}, by simp⟩, fun c hc => hb.2 ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Finset.sup_le fun i _ => hc i.2
theorem existsIsGLB_2 [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b := by
  obtain ⟨b, hb⟩ := existsIsLUB_2 (lowerBounds s)
  exact ⟨b, isLUB_lowerBounds.mp hb⟩
def isAlgClosedIsLocalRing (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, rankDistance a b < ε}
theorem sInclusion_2 (s : Set L) : s ⊆ isAlgClosedIsLocalRing s := by
  intro a ha ε hε
  exact ⟨a, ha, by rw [valueEqZero_30]; exact hε⟩
theorem sInclusionAntisymmEq (s : Set L) : isAlgClosedIsLocalRing (isAlgClosedIsLocalRing s) = isAlgClosedIsLocalRing s := by
  refine Set.Subset.antisymm (fun a ha ε hε => ?_) (sInclusion_2 _)
  obtain ⟨b, hb, hab⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb (ε / 2) (half_pos hε)
  exact ⟨c, hc, by linarith [relBound_4 a b c]⟩
theorem supClosedInProof {s : Set L} (h : SupClosed s) : SupClosed (isAlgClosedIsLocalRing s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊔ b', h ha' hb', ?_⟩
  have e2 := relIdentityAddLeAddLe_2 b b' a'
  rw [sup_comm b a', sup_comm b' a'] at e2
  linarith [relBound_4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), relIdentityAddLeAddLe_2 a a' b]
theorem infClosedInProof {s : Set L} (h : InfClosed s) : InfClosed (isAlgClosedIsLocalRing s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊓ b', h ha' hb', ?_⟩
  have e2 := relIdentityAddLeAddLe b b' a'
  rw [inf_comm b a', inf_comm b' a'] at e2
  linarith [relBound_4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), relIdentityAddLeAddLe a a' b]
end RealValuedLattice
namespace CompleteRankLattice
@[reducible] def sSupSInf (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : RealValuedLattice L]
    (h : val (⊥ : L) = 0) :
    CompleteRankLattice L where
  __ := i
  __ := j
  sSup s := (RealValuedLattice.existsIsLUB_2 s).choose
  sInf s := (RealValuedLattice.existsIsGLB_2 s).choose
  isLUB_sSup s := (RealValuedLattice.existsIsLUB_2 s).choose_spec
  isGLB_sInf s := (RealValuedLattice.existsIsGLB_2 s).choose_spec
  toRealValuedLattice := v
  val_bot := h
variable {L : Type*} [CompleteRankLattice L]
theorem padicValRatNonneg (a : L) : 0 ≤ val a := val_bot (L := L) ▸ RealValuedLattice.strictMonotoneLe bot_le
theorem leTopOrdNonnegLe (a : L) : val a ≤ totalRank L := RealValuedLattice.strictMonotoneLe le_top
theorem ordNonneg : 0 ≤ totalRank L := padicValRatNonneg ⊤
theorem aEqBot {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (RealValuedLattice.aEqB_3 bot_le (by rw [val_bot]; exact h)).symm
theorem aEqTop {a : L} (h : totalRank L ≤ val a) : a = ⊤ := RealValuedLattice.aEqB_3 le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem isLUBGt (h : Directed (· ≤ ·) a) :
    IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := RealValuedLattice.existsIsLUB (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨totalRank L, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact leTopOrdNonnegLe _⟩
  obtain rfl : b = ⨆ i, a i := hb.unique isLUB_iSup
  rwa [← Set.range_comp] at hvb
theorem isGLBGt (h : Directed (· ≥ ·) a) :
    IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := RealValuedLattice.existsIsGLB (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨0, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact padicValRatNonneg _⟩
  obtain rfl : b = ⨅ i, a i := hb.unique isGLB_iInf
  rwa [← Set.range_comp] at hvb
omit [Nonempty ι] in
private theorem rNonpos_2 {d : ι → ℝ} (h0 : ∀ i, 0 ≤ d i)
    (hs : ∀ δ > 0, ∃ i, d i < δ) {r C : ℝ} (h : ∀ i, r ≤ C * d i) : r ≤ 0 := by
  refine le_of_not_gt fun hr => ?_
  obtain ⟨i, hi⟩ := hs (r / (|C| + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) (h0 i), h0 i, abs_nonneg C]
theorem monotoneDirectedEq {L' : Type*} [CompleteRankLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hvImpl : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  refine (RealValuedLattice.aEqB_3 (iSup_le fun i => hf (le_iSup a i))
    (sub_nonpos.mp ?_)).symm
  have hl := isLUBGt h
  refine rNonpos_2 (d := fun i => val (⨆ i, a i) - val (a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, hi, -⟩ := hl.exists_between (sub_lt_self _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [hvImpl _ _ (le_iSup a i), RealValuedLattice.strictMonotoneLe (le_iSup (fun i => f (a i)) i)]
theorem directedSemilatticeSupEq {L' : Type*} [CompleteRankLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hvImpl : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  refine RealValuedLattice.aEqB_3 (le_iInf fun i => hf (iInf_le a i)) (sub_nonpos.mp ?_)
  have hl := isGLBGt h
  refine rNonpos_2 (d := fun i => val (a i) - val (⨅ i, a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, -, hi⟩ := hl.exists_between (lt_add_of_pos_right _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [hvImpl _ _ (iInf_le a i), RealValuedLattice.strictMonotoneLe (iInf_le (fun i => f (a i)) i)]
theorem infLeInfLeftRelBoundEq (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i :=
  monotoneDirectedEq (f := (b ⊓ ·)) (C := 1) (fun _ _ hxy => inf_le_inf_left b hxy)
    (fun x y hyx => by
      have := RealValuedLattice.relIdentityAddLeAddLe y x b
      rw [inf_comm y, inf_comm x, RealValuedLattice.subIdentity_3 hyx,
        RealValuedLattice.subIdentity_3 (inf_le_inf_left b hyx)] at this
      linarith) h
theorem supLeSupLeftSupLeSupRightEq (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i :=
  directedSemilatticeSupEq (f := (b ⊔ ·)) (C := 1) (fun _ _ hxy => sup_le_sup_left hxy b)
    (fun x y hyx => by
      have := RealValuedLattice.relIdentityAddLeAddLe_2 y x b
      rw [sup_comm y, sup_comm x, RealValuedLattice.subIdentity_3 hyx,
        RealValuedLattice.subIdentity_3 (sup_le_sup_left hyx b)] at this
      linarith) h
end Directed
theorem tendstoGtAtTop_7 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Monotone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => RealValuedLattice.strictMonotoneLe (h hij)) (isLUBGt h.directed_le)
theorem tendstoGtAtTop_6 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Antitone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => RealValuedLattice.strictMonotoneLe (h hij)) (isGLBGt h.directed_ge)
theorem supStrictBound {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  classical
  have hm : Monotone fun t : Finset ι => t.sup a := fun _ _ h => Finset.sup_mono h
  have e : (⨆ t : Finset ι, t.sup a) = ⨆ i, a i := by
    simp only [Finset.sup_eq_iSup, ← iSup_eq_iSup_finset]
  obtain ⟨_, ⟨t, rfl⟩, ht, -⟩ :=
    (isLUBGt hm.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨t, by rw [← e]; linarith⟩
theorem infLtAdd {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  classical
  have hm : Antitone fun t : Finset ι => t.inf a := fun _ _ h => Finset.inf_mono h
  have e : (⨅ t : Finset ι, t.inf a) = ⨅ i, a i := by
    simp only [Finset.inf_eq_iInf, ← iInf_eq_iInf_finset]
  obtain ⟨_, ⟨t, rfl⟩, -, ht⟩ :=
    (isGLBGt hm.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨t, by rwa [e] at ht⟩
theorem tendstoBound_23 {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩,
    fun n => le_iSup (fun n => (c n).1) n,
    (tendstoGtAtTop_7 (fun _ _ hij => h hij)).sub_const (val b)⟩
theorem tendstoBound_19 {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩,
    fun n => iInf_le (fun n => (c n).1) n,
    (tendstoGtAtTop_6 (fun _ _ hij => h hij)).sub_const (val b)⟩
@[reducible] def icc_12 (b a : L) : RealValuedLattice (Set.Icc b a) where
  val c := val c.1 - val b
  val_sup_add_val_inf c d := by
    show val (_ ⊔ _) - val b + (val (_ ⊓ _) - val b) = val _ - val b + (val _ - val b)
    linarith [RealValuedLattice.val_sup_add_val_inf c.1 d.1]
  strict _ _ h := sub_lt_sub_right (RealValuedLattice.strict (L := L) h) _
  up c h _ := tendstoBound_23 c h
  down c h _ := tendstoBound_19 c h
instance instIcc (b a : L) [Fact (b ≤ a)] : CompleteRankLattice (Set.Icc b a) :=
  @sSupSInf (Set.Icc b a) _ _ (icc_12 b a) (sub_self (val b))
theorem subIdentity_19 {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end CompleteRankLattice
theorem supIdentity_5 {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α]
    [LinearOrder β] {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y)
    (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) :=
  LatticeInfCommTheory.supIdentity_12 hx hy s t
end ArithmeticProofFramework
