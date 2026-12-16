module

public import P.GaussianGeometryEstimates.Ultralimits.FinBound
public import P.GaussianGeometryEstimates.Ultralimits.Isomorphic
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction RealValuedLattice

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.subalgebraInProof_3}
variable {V V' : S.arithmeticActionSubring} {w : S.TorCondition}

private theorem redIdentity_9 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := by
  simpa only [FiniteMassSubmoduleSystem.subCardEq] using S.A.rank_red P U

private theorem redBound_4 (P : Nat.Primes) {U U' : S.A.M.Sub Unit}
    (h : S.A.IsStepGenerated U) (h' : S.A.IsStepGenerated U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.localJoinDefect P U U' := by
  have key := ArithmeticProofFramework.ArithmeticGaussianGeometry.resLeRel (A := S.A) P {true, false} fun b => cond b U U'
  simp only [Finset.sup_insert, Finset.sup_singleton, Bool.cond_true, Bool.cond_false] at key
  rw [FiniteMassSubmoduleSystem.relEqENNReal_2, RealValuedLattice.relEqSub_2,
    sup_eq_left.mpr ((S.A.red P).mono.le_map_sup U U')] at key
  refine (ENNReal.ofReal_le_iff_le_toReal ?_).mp key
  rw [← ArithmeticProofFramework.ArithmeticGaussianGeometry.matrixEqRel]
  exact ArithmeticProofFramework.ArithmeticGaussianGeometry.matrixDistinct P (S.d.summable _ _ (SubmoduleSystem.GeneratedBy.directSumSubmodules h h'))

theorem redBound_8 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.IsStepGenerated U) (h' : S.A.IsStepGenerated U') :
    rankDistance (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.localJoinDefect P U U' ∧
    rankDistance (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.localJoinDefect P U U' := by
  constructor
  · rw [supCommInfCommEq, subIdentity_3 ((S.A.red P).mono.le_map_sup U U')]
    exact redBound_4 P h h'
  · rw [subIdentity_3 ((S.A.red P).mono.map_inf_le U U')]
    linarith [RealValuedLattice.val_sup_add_val_inf (S.A.red P U) (S.A.red P U'), RealValuedLattice.val_sup_add_val_inf U U',
      redIdentity_9 P (U ⊓ U'), redIdentity_9 P (U ⊔ U'), redIdentity_9 P U, redIdentity_9 P U',
      redBound_4 P h h']

private theorem matrixInProof_24.primesLePow (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.localJoinDefect P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendstoGtPrimes h').eventually_lt_const (lt_add_one _), R.hU S.lamLeExp,
    TransIsBigOCeilLtAddOneTheory.oneBound_6 R, TransIsBigOCeilLtAddOneTheory.lamBound_3 S,
    R.tendstoFilter.eventually_ge_atTop (S.withZeroMultiplicative T T' + 1)] with i hi hl hJImpl h1 hι s
  rw [div_lt_iff₀ (by positivity)] at hi
  have hJlImpl := hl.trans (Real.rpow_le_self_of_one_le hJImpl (by norm_num))
  have := mul_le_mul hι (mul_le_mul_of_nonneg_right hJlImpl (by linarith : (0 : ℝ) ≤ R.J i))
    (by positivity) (by linarith)
  simp only [mul_comm (S.A.localJoinDefect _ _ _)]
  linarith [logLePrimes_2 (h.word i) (h'.word i) s,
    pow_le_pow_right₀ hJImpl (show 3 ≤ 4 by norm_num)]

private theorem matrixInProof_24.tendstoGtFilterPrimes_2 (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.localJoinDefect p.2 (T p.1) (T' p.1)) R.filterPrimes (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ => ENNReal.toReal_nonneg)
    (R.powBoundInProof_58 _ (.of_forall fun _ _ => ENNReal.toReal_nonneg) (h.primesLePow h'))
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop two_ne_zero).comp (R.tendstoFilter.comp R.tendstoFilterPrimes))

private theorem addBound_39 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    rankDistance (a ⊔ a') (b ⊔ b') ≤ rankDistance a b + rankDistance a' b' := by
  refine (relBound_4 _ (b ⊔ a') _).trans (add_le_add (relIdentityAddLeAddLe_2 a b a') ?_)
  rw [sup_comm b a', sup_comm b b']
  exact relIdentityAddLeAddLe_2 a' b' b

private theorem addBound_31 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    rankDistance (a ⊓ a') (b ⊓ b') ≤ rankDistance a b + rankDistance a' b' := by
  refine (relBound_4 _ (b ⊓ a') _).trans (add_le_add (relIdentityAddLeAddLe a b a') ?_)
  rw [inf_comm b a', inf_comm b b']
  exact relIdentityAddLeAddLe a' b' b

theorem SubalgebraMatrixTendstoLamData.submoduleEqTop (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊔ T') (V ⊔ V') := by
  exact ⟨h.tm.submoduleEqTop h'.tm, squeeze_zero (fun _ => valueNonneg_8 _ _) (fun p => (relBound_4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word _) (h'.tm.word _)).1 (addBound_39 _ _ _ _)))
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.isOpenMemTarget.add h'.isOpenMemTarget))⟩

theorem SubalgebraMatrixTendstoLamData.degreeOfLeN (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊓ T') (V ⊓ V') := by
  exact ⟨h.tm.degreeOfLeN h'.tm, squeeze_zero (fun _ => valueNonneg_8 _ _) (fun p => (relBound_4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word _) (h'.tm.word _)).2 (addBound_31 _ _ _ _)))
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.isOpenMemTarget.add h'.isOpenMemTarget))⟩

private theorem tendstoGtRed (T : S.subalgebraInProof_3) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 (val (S.idealInclusion T))) := by
  exact ((S.hyperfilterNeMul.tendstoGtAtTop_8 T).comp R.tendstoFilterPrimes).congr fun p => (redIdentity_9 p.2 (T p.1)).symm

private theorem SubalgebraMatrixTendstoLamData.tendstoGtAtTop_8 (h : S.SubalgebraMatrixTendstoLamData T V) :
    Tendsto (fun p => val (V p)) R.filterPrimes (𝓝 (val (S.idealInclusion T))) := by
  exact (tendstoGtRed T).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => subBound _ _) h.isOpenMemTarget)

theorem SubalgebraMatrixTendstoLamData.tendstoGtRel (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.filterPrimes (𝓝 (rel (S.idealInclusion T) (S.idealInclusion T'))) := by
  have := h.tendstoGtAtTop_8.sub (h.degreeOfLeN h').tendstoGtAtTop_8
  rw [S.idealInclusionIdentity_2] at this
  exact this

private theorem lamStrictBound : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 := by
  exact R.tendstoFilterPrimes.eventually ((TransIsBigOCeilLtAddOneTheory.lamBound_3 S).mono fun _ => zero_lt_one.trans_le)

private theorem tendstoGtLam_6 (c : ℝ) :
    Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) := by
  refine tendsto_const_nhds.congr' ((TransIsBigOCeilLtAddOneTheory.lamBound_3 S).mono fun i h => ?_)
  exact (mul_div_cancel_right₀ c (zero_lt_one.trans_le h).ne').symm

private theorem CondSuccCondition.tendstoGtRel_4 {w' : S.TorCondition} (e : S.CondSuccCondition w w') {a b : ℕ × Nat.Primes → ℝ}
    {α β : ℝ} (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.filterPrimes (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.filterPrimes (𝓝 0) := by
  have hq := (e.tendsto_div_nhds_zero.pow 2).div_const (((α - β) / 2) ^ 2)
  rw [zero_pow two_ne_zero, zero_div] at hq
  refine squeeze_zero' (.of_forall fun _ => relNonneg _ _) ?_ hq
  filter_upwards [(ha.sub hb).eventually (lt_mem_nhds (by linarith : (α - β) / 2 < α - β)),
    lamStrictBound] with p hp hl
  rw [← sub_div, lt_div_iff₀ hl] at hp
  have hr : 0 < (S.lam p.1 : ℝ) * ((α - β) / 2) := mul_pos hl (by linarith)
  calc _ ≤ rel ((w p).step (a p)) ((w' p).step (a p - S.lam p.1 * ((α - β) / 2))) :=
        relBound _ ((w' p).anti (by linarith))
    _ ≤ _ := by
      rw [div_pow, div_div, ← mul_pow, le_div_iff₀ (pow_pos hr 2)]
      linarith [L2Filtration.relLeDist (w p) (w' p) (a p) hr]

private theorem relStrictBound {ε : ℝ} (h : rel (S.idealInclusion T) (S.idealInclusion T') < ε)
    {e : ℕ × Nat.Primes → ℝ} (he : Tendsto e R.filterPrimes (𝓝 0)) :
    ∀ᶠ p in R.filterPrimes, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have hT := ((tendstoGtRed T).sub (tendstoGtRed (T ⊓ T'))).add he
  filter_upwards [hT.eventually (gt_mem_nhds (by simpa [rel] using h))] with p hp
  have : val (S.A.red p.2 ((T ⊓ T') p.1)) ≤ _ :=
    RealValuedLattice.strict.monotone ((S.A.red p.2).monotone.map_inf_le (T p.1) (T' p.1))
  unfold rel; linarith

section PerfectRingOnePointTheory
variable (h : S.KillingFormToSubmoduleCondition x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β))
include h hb

private theorem KillingFormToSubmoduleCondition.tendstoGtRel_13 (lt : β < γ) (hT : S.idealInclusion T ≤ (S.supIdentity x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (tendstoGtLam_6 (S := S) ((β + γ) / 2)).comp R.tendstoFilterPrimes
  have hle := hT.trans (InlCondition.supIdentityLeIdealInclusion (S := S) hy (tendstoGtLam_6 ((β + γ) / 2)) (by linarith))
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (relNonneg _ _),
    fun ε hε => ?_⟩
  refine (relStrictBound ((relEqZero hle).trans_lt hε)
    (CondSuccCondition.tendstoGtRel_4 (a := fun p => (β + γ) / 2 * S.lam p.1) hn hc hb
      (by linarith))).mono
    fun p hp => (relBound_2 _ _ _).trans_lt hp

private theorem KillingFormToSubmoduleCondition.tendstoGtRel_16 (lt : γ < β) (hT : (S.supIdentity x).step γ ≤ S.idealInclusion T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (tendstoGtLam_6 (S := S) ((β + γ) / 2)).comp R.tendstoFilterPrimes
  have hle := (InlCondition.idealInclusionLeCls (S := S) hy (tendstoGtLam_6 ((β + γ) / 2)) (by linarith)).trans hT
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (relNonneg _ _),
    fun ε hε => ?_⟩
  refine (relStrictBound ((relEqZero hle).trans_lt hε)
    (CondSuccCondition.tendstoGtRel_4 (b := fun p => (β + γ) / 2 * S.lam p.1) (CondSuccCondition.symm hn) hb hc
      (by linarith))).mono fun p hp => ?_
  exact (relBound_2 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem KillingFormToSubmoduleCondition.supIdentityLeG (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) :
    val ((S.supIdentity x).step γ) ≤ G := by
  have e := h.tendstoGtRel_13 hb lt (S.idealInclusionEqT ((S.supIdentity x).step γ)).le
  have := le_of_tendsto_of_tendsto ((tendstoGtRed (S.matrixAckMembership ((S.supIdentity x).step γ))).sub e)
    hG (.of_forall fun p => by simp only [rel, sub_sub_cancel]; exact strictMonotoneLe inf_le_right)
  rwa [sub_zero, S.idealInclusionEqT] at this

private theorem KillingFormToSubmoduleCondition.gLeSupIdentity (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) :
    G ≤ val ((S.supIdentity x).step γ) := by
  have e := h.tendstoGtRel_16 hb lt (S.idealInclusionEqT ((S.supIdentity x).step γ)).ge
  have := le_of_tendsto_of_tendsto hG ((tendstoGtRed (S.matrixAckMembership ((S.supIdentity x).step γ))).add e)
    (.of_forall fun p => by
      dsimp only [rel]; rw [add_sub_left_comm]
      exact le_add_of_nonneg_right (sub_nonneg.2 (strictMonotoneLe inf_le_right)))
  rwa [add_zero, S.idealInclusionEqT] at this

end PerfectRingOnePointTheory

theorem KillingFormToSubmoduleCondition.stepGt_5 (h : S.KillingFormToSubmoduleCondition x w) {β : ℝ}
    (hc : ContinuousAt (fun c => val ((S.supIdentity x).step c)) β) (hT : S.matrixInProof_24 T)
    (e : S.idealInclusion T = (S.supIdentity x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) :
    S.SubalgebraMatrixTendstoLamData T fun p => (w p).step (b p) := by
  refine ⟨hT, tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le
    (valueNonneg_8 _ _), fun ε hε => ?_⟩⟩
  have hvImpl := hc.eventually_mem (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨γ, lt, hγ⟩ := hvImpl.exists_gt
  obtain ⟨γ', nonnegativeLtOne, hγ'⟩ := hvImpl.exists_lt
  simp only [Metric.mem_ball, Real.dist_eq] at hγ hγ'
  filter_upwards [relStrictBound (T' := S.matrixAckMembership ((S.supIdentity x).step γ)) (ε := ε / 2) (by
      rw [e, S.idealInclusionEqT, relEqSub_2, sup_eq_left.2 ((S.supIdentity x).anti lt.le)]
      linarith [(abs_lt.1 hγ).1]) (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le),
    relStrictBound (T := S.matrixAckMembership ((S.supIdentity x).step γ')) (T' := T) (ε := ε / 2) (by
      rw [e, S.idealInclusionEqT, relEqSub_2, sup_eq_left.2 ((S.supIdentity x).anti nonnegativeLtOne.le)]
      linarith [(abs_lt.1 hγ').2]) (h.tendstoGtRel_16 hb nonnegativeLtOne (S.idealInclusionEqT _).ge)] with p p1 p2
  rw [relIdentity_2, ← add_halves ε]
  exact add_lt_add ((relBound_2 _ _ _).trans_lt p1)
    ((relBound_2 _ _ _).trans_lt ((add_comm _ _).trans_lt p2))

private theorem stepIdentity_35 {L : Type*} [CompleteRankLattice L] {y : L2Filtration L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMeasure = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gaussianRealReal (d / t) c := by
  have hg : ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal =
      (ProbabilityTheory.gaussianReal 0 1).map (d * ·) := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [sq_nonneg]
  rw [← L2Filtration.rankMeasure_Ici_eq_val_step, law, hg, map_measureReal_apply (measurable_const_mul d) measurableSet_Ici,
    gaussianRealReal]
  congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div,
    le_div_iff₀ pos]

theorem KillingFormToSubmoduleCondition.continuousGtSupIdentity (h : S.KillingFormToSubmoduleCondition x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.filterPrimes,
      (w p).rankMeasure = ProbabilityTheory.gaussianReal 0 (RadialMetricAction.radius (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.supIdentity x).step c) := by
  have hN : Continuous fun c => gaussianRealReal (idealEqLog x) c := continuous_iff_continuousAt.2 fun c =>
    (CongrDistLimUnderTheory.continuousAtGt_2 (dist_ne_zero.2 hx) c).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hG (c : ℝ) : Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.filterPrimes
      (𝓝 (gaussianRealReal (idealEqLog x) c)) :=
    ((CongrDistLimUnderTheory.continuousAtGt_2 (dist_ne_zero.2 hx) c).tendsto.comp
      (h.tendstoGtLam.prodMk_nhds tendsto_const_nhds)).congr'
      (by filter_upwards [hw, lamStrictBound] with p hp hl using (stepIdentity_35 hl hp c).symm)
  convert hN using 1
  funext γ
  exact le_antisymm
    (ge_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.supIdentityLeG ((tendstoGtLam_6 c).comp R.tendstoFilterPrimes) hc (hG c)))
    (le_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.gLeSupIdentity ((tendstoGtLam_6 c).comp R.tendstoFilterPrimes) hc (hG c)))

end IndepCondition
end ArithmeticProofFramework.Ultralimits
