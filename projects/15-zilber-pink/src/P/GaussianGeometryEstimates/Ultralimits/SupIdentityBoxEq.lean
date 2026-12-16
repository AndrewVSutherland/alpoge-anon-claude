module

public import P.GaussianGeometryEstimates.Ultralimits.Length
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L] {T K : L} {x : L2Filtration L} {c : ℝ}

theorem matrixLeMul_2 (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    conePairing (ofLatticeElement T) x - conePairing (ofLatticeElement K) x ≤ c * (val T - val K) := by
  haveI := Fact.mk h
  rw [← finrankBoundEqMatrix K T x, ← show totalRank (Set.Icc K T) = val T - val K from CompleteRankLattice.subIdentity_19 ⊤,
      ← cardEqC]
  refine cardBound_15 (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [constEqTop_2 ha]
    exact le_top
  · rw [constEqBot_3 ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = K from sup_eq_right.2
      ((inf_comm _ _).trans_le ((inf_le_inf_left T (x.anti ha.le)).trans hc)))).le
theorem mulLeMatrix_2 (h : K ≤ T) (hc : T ≤ x.step c) :
    c * (val T - val K) ≤ conePairing (ofLatticeElement T) x - conePairing (ofLatticeElement K) x := by
  haveI := Fact.mk h
  rw [← finrankBoundEqMatrix K T x, ← show totalRank (Set.Icc K T) = val T - val K from CompleteRankLattice.subIdentity_19 ⊤,
      ← cardEqC]
  refine cardBound_15 (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [constEqTop_2 ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = T by
      rw [inf_eq_right.2 (hc.trans (x.anti ha)), sup_eq_left.2 h])).ge
  · rw [constEqBot_3 ha]
    exact bot_le
private theorem stepBoundInProof_41 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (ofLatticeElement T).step a ⊓ (ofLatticeElement K).step b ≤ (ofLatticeElement (T ⊔ K)).step a ⊓ (ofLatticeElement (T ⊓ K)).step b := by
  simp only [stepEqBot_2]
  split_ifs <;> first
    | (simp; done)
    | linarith
    | exact le_inf (inf_le_left.trans le_sup_left) le_rfl
theorem iInfMonoEq (T K : L) : ofLatticeElement T ⊞₂ ofLatticeElement K = ofLatticeElement (T ⊔ K) ⊞₂ ofLatticeElement (T ⊓ K) := by
  refine zIdentity_6 (fun a b => ?_) (by simp only [addIdentity, matrixIdentityEq, RealValuedLattice.val_sup_add_val_inf,
      le_refl])
  rcases le_total b a with hab | hab
  · exact (stepBoundInProof_41 T K hab).trans (stepBoundInProof_3 _ _ a b)
  · simpa only [inf_comm, sup_comm, add_comm] using
      (stepBoundInProof_41 K T hab).trans (stepBoundInProof_3 _ _ b a)
theorem stepBoundInProof_6 (x y : L2Filtration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  stepBoundInProof_3 x y a b
end ArithmeticProofFramework.L2Filtration

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction RealValuedLattice

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.subalgebraInProof_3}

theorem oneIdentity_61 : ArithmeticProofFramework.totalRank S.SubGtCarrier = 1 :=
  tendsto_nhds_unique S.hyperfilterNeMul.tendstoGtLam_4 (tendsto_const_nhds.congr fun _ => S.A.mass.symm)
private theorem matrixIdentity_551 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    RadialMetricAction.conePairing (S.hySumMem y i) (S.hySumMem y' i) = RadialMetricAction.conePairing (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [hySumMem, hySumMem, RadialMetricAction.matrixIdentity_9, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem stepIdentity_64 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.hySumMem y i).step a = (y i).step (a * S.lam i) := by
  rw [hySumMem, L2Filtration.stepBoundInProof (inv_ne_zero (by exact_mod_cast (by linarith : (0 : ℝ) < S.lam i).ne')),
    NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
private theorem InlCondition.lamGt (h : S.InlCondition y x.1) : L2Filtration.FilterDistCondition R.U (S.hySumMem y) := by
  refine L2Filtration.FilterDistCondition.rootFilter fun ε hε => ?_
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, y', h', hb⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.hySumMem y', L2Filtration.FilterDistCondition.lowInt (a + 1) ?_, ?_⟩
  · filter_upwards [hb, TransIsBigOCeilLtAddOneTheory.lamBound_3 S] with i hi hl
    refine L2Filtration.LowStepFtopData.lamIdentity_2 ((hi.existsComputableEffectiveCase.smul ((S.lam i : ℝ≥0)⁻¹)).mono ?_)
    have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
    rw [NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
      inv_mul_le_iff₀ (by linarith)]
    nlinarith
  · filter_upwards [(h.tendstoGtDist h').eventually_lt_const hd] with i hi
    rw [hySumMem, hySumMem, RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
    linarith
theorem InlCondition.supIdentityIdentity_11 (h : S.InlCondition y x.1) :
    L2Filtration.FilterDistCondition R.U (S.hySumMem y) ∧ S.hyperfilterNeMul.mvPolynomialIffHyperfilter (S.hySumMem y) = S.supIdentity x := by
  refine ⟨InlCondition.lamGt h, ?_⟩
  have hr := S.inlConditionRep x
  rw [supIdentity, ← dist_eq_zero]
  refine tendsto_nhds_unique (S.hyperfilterNeMul.tendstoGtDist (InlCondition.lamGt h) (InlCondition.lamGt hr)) ?_
  simpa only [hySumMem, hySumMem, RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div,
      dist_self] using h.tendstoGtDist hr
theorem supIdentity_8 : MetricSpaceMatrixSlData S.supIdentity :=
  ⟨fun x z => show _ = RadialMetricAction.conePairing x.1 z.1 from tendsto_nhds_unique
    (S.hyperfilterNeMul.tendstoGtLim (InlCondition.lamGt (S.inlConditionRep x)) (InlCondition.lamGt (S.inlConditionRep z)))
    (by simpa only [matrixIdentity_551] using (S.inlConditionRep x).tendstoGtLim (S.inlConditionRep z))⟩
theorem supIdentityEqZero (x : S.X) : (S.supIdentity x).firstMoment = 0 :=
  tendsto_nhds_unique (S.hyperfilterNeMul.tendstoGtLim_2 (InlCondition.lamGt (S.inlConditionRep x))) (by
    simpa only [hySumMem, L2Filtration.mulIdentity_2, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div] using
      (S.inlConditionRep x).1.mean.tendsto_div_nhds_zero)
theorem injectiveSupIdentity : Function.Injective S.supIdentity :=
  fun x z e => dist_eq_zero.1 (by rw [← (supIdentity_8 (S := S)).distIdentity_32 x z, e, dist_self])
private theorem monotoneIdealInclusion (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.idealInclusion T ≤ S.idealInclusion T' := by
  have e : S.idealInclusion T = S.idealInclusion (T ⊓ T') := S.hyperfilterNeMul.clsIdentity (h.mono fun i hi => (inf_eq_left.2
      hi).symm)
  rw [e, S.idealInclusionIdentity_2]
  exact inf_le_right
theorem InlCondition.idealInclusionLeCls (h : S.InlCondition y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.idealInclusion (fun i => (y i).step (b i)) ≤ (S.supIdentity x).step β := by
  rw [← (InlCondition.supIdentityIdentity_11 h).2, S.hyperfilterNeMul.stepEqIio (InlCondition.supIdentityIdentity_11 h).1]
  refine le_iInf₂ fun c hc => monotoneIdealInclusion ?_
  filter_upwards [hb.eventually (lt_mem_nhds (hc.trans_le le)),
    TransIsBigOCeilLtAddOneTheory.lamBound_3 S] with i hi hl
  rw [stepIdentity_64 y hl]
  exact (y i).anti ((lt_div_iff₀ (by linarith)).1 hi).le
theorem InlCondition.supIdentityLeIdealInclusion (h : S.InlCondition y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.supIdentity x).step β ≤ S.idealInclusion fun i => (y i).step (b i) := by
  obtain ⟨c, h₁, h₂⟩ := exists_between lt
  rw [← (InlCondition.supIdentityIdentity_11 h).2, S.hyperfilterNeMul.stepEqIio (InlCondition.supIdentityIdentity_11 h).1]
  refine (iInf₂_le c h₂).trans (monotoneIdealInclusion ?_)
  filter_upwards [hb.eventually (gt_mem_nhds h₁), TransIsBigOCeilLtAddOneTheory.lamBound_3 S] with i hi hl
  rw [stepIdentity_64 y hl]
  exact (y i).anti ((div_lt_iff₀ (by linarith)).1 hi).le
private theorem matrixInProof_24.filterLeDeg (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 4, ?_⟩
  filter_upwards [hC, hC', TransIsBigOCeilLtAddOneTheory.lamBound_3 S, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i h₁ h₂
      h₃ h₄
  have sup := S.d.degBoundInProof (h.word i) (h'.word i)
  have : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (by positivity) ENNReal.toReal_nonneg
  norm_num at sup
  nlinarith
theorem matrixInProof_24.submoduleEqTop (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : S.matrixInProof_24 (T ⊔ T') :=
  let ⟨C, hC⟩ := matrixInProof_24.filterLeDeg h h'
  ⟨fun i => (h.word i).sup (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ ((h.word i).inf (h'.word i))))⟩
theorem matrixInProof_24.degreeOfLeN (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : S.matrixInProof_24 (T ⊓ T') :=
  let ⟨C, hC⟩ := matrixInProof_24.filterLeDeg h h'
  ⟨fun i => (h.word i).inf (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ ((h.word i).sup (h'.word i))))⟩
private theorem matrixInProof_24.filterLeLam (h : S.matrixInProof_24 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  let ⟨C, hC⟩ := h.deg
  ⟨C, hC.mono fun i hi => abs_le.2 ⟨hi, by linarith [S.d.nonpos _ (h.word i)]⟩⟩
theorem matrixInProof_24.tendstoGtDeg (h : S.matrixInProof_24 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ringHomEqSupport T)) := by
  obtain ⟨C, hC⟩ := matrixInProof_24.filterLeLam h
  refine tendstoTendstoGt R.U (C := C) ?_
  filter_upwards [hC, TransIsBigOCeilLtAddOneTheory.lamBound_3 S, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i h₁ h₂ h₃
  rw [abs_div, abs_of_pos (show (0 : ℝ) < S.lam i * R.J i by nlinarith), div_le_iff₀ (by nlinarith)]
  exact h₁
private theorem ceilNonposCastOne (U : S.A.M.Sub Unit) : BinaryForms.IsIntegerStepWithin (L2Filtration.ofLatticeElement U) 1 := by
  refine ⟨fun a => ?_, L2Filtration.stepEqTop U (by simp), L2Filtration.stepEqBot_3 U (by simp)⟩
  have e : ∀ z : ℤ, ((⌈a⌉ : ℤ) : ℝ) ≤ z ↔ a ≤ z := fun z => by exact_mod_cast Int.ceil_le
  simp only [L2Filtration.stepEqBot_2, ← Int.cast_zero (R := ℝ), ← Int.cast_one (R := ℝ), e]
private theorem lamMemIcc (T : S.subalgebraInProof_3) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * FiniteMassSubmoduleSystem.rank (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) :=
  ⟨by exact_mod_cast Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _)),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      rw [← FiniteMassSubmoduleSystem.subCardEq, ← TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A]
      exact CompleteRankLattice.leTopOrdNonnegLe _))⟩
theorem supportMonomialLam (T : S.subalgebraInProof_3) (i : ℕ) : BinaryForms.IsIntegerStepWithin (S.lamNatAbs T i) (S.lam i) := by
  rcases Nat.eq_zero_or_pos (S.lam i) with h0 | hpos
  · simpa [lamNatAbs, h0, RadialMetricAction.zero_smul'] using BinaryForms.IsIntegerStepWithin.aevalIff
  have hl : (0 : ℝ) < S.lam i := by exact_mod_cast hpos
  obtain ⟨s0, s1⟩ := lamMemIcc T i
  have base := ((ceilNonposCastOne (T i)).smul (S.lam i)).natAbsInProof (-⌊(S.lam i : ℝ) * FiniteMassSubmoduleSystem.rank (T i)⌋)
  simp only [lamNatAbs, BinaryForms.IsIntegerStepWithin, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof (by exact_mod_cast hpos.ne' :
    (S.lam i : ℝ≥0) ≠ 0), NNReal.coe_natCast, Int.cast_neg, sub_neg_eq_add] at base ⊢
  refine ⟨base.1, L2Filtration.stepEqTop _ ?_, L2Filtration.stepEqBot_3 _ ?_⟩
  · rw [div_le_iff₀ hl]
    linarith
  · rw [lt_div_iff₀ hl]
    linarith
private theorem lamIdentity_47 (T : S.subalgebraInProof_3) (i : ℕ) : S.d.D (S.lamNatAbs T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [lamNatAbs, S.d.natAbsEqMul_2, S.d.degIdentity, NNReal.coe_natCast]
  ring
private theorem matrixInProof_24.wordSmul (h : S.matrixInProof_24 T) : S.IntegralIdentityLogCondition (S.lamNatAbs T) := by
  obtain ⟨C, hC⟩ := matrixInProof_24.filterLeLam h
  refine ⟨fun i => ((ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop (h.word i)).smul _).natAbsInProof _,
    ⟨S.lam, fun i => supportMonomialLam T i, TransIsBigOCeilLtAddOneTheory.lamEqFilter S⟩,
    TransIsBigOCeilLtAddOneTheory.fEqFilter S
      (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [lamNatAbs, L2Filtration.natAbsEqAdd, L2Filtration.mulIdentity_2, L2Filtration.matrixIdentityEq, TransIsBigOCeilLtAddOneTheory.matrixIdentity_7,
      FiniteMassSubmoduleSystem.subCardEq, NNReal.coe_natCast, mul_one, ← sub_eq_add_neg, ← Int.fract,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i h₁ h₂
    have hAlgebraMapNeZero : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
    rw [lamIdentity_47, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hAlgebraMapNeZero,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.J i)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hAlgebraMapNeZero]
theorem matrixInProof_24.inlCondition_3 (h : S.matrixInProof_24 T) : S.InlCondition (S.lamNatAbs T) (S.isAlgClosedIsLocalRing T).1 := by
  obtain ⟨x, hx⟩ := (matrixInProof_24.wordSmul h).idealBound_2 ⟨1, .of_forall fun i => by
    simpa using (supportMonomialLam T i).existsComputableEffectiveCase.filterLeB (Nat.cast_nonneg _)
      (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A).le⟩
  have ex : ∃ x : S.X, S.InlCondition (S.lamNatAbs T) x.1 :=
    ⟨⟨x, lamInProof_5.powDvdIdeal (a := 1) ⟨_, hx, .of_forall fun i => by simpa using supportMonomialLam T i⟩⟩, hx⟩
  rw [isAlgClosedIsLocalRing, dif_pos ex]
  exact ex.choose_spec
theorem matrixInProof_24.negCongrEq (h : S.matrixInProof_24 T) : S.ht (S.lamNatAbs T) = -S.ringHomEqSupport T := by
  refine subEqZeroAbsNonposIffGt ((matrixInProof_24.tendstoGtDeg h).neg.congr' ?_)
  filter_upwards [TransIsBigOCeilLtAddOneTheory.lamBound_3 S, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i h₁ h₂
  rw [lamIdentity_47]
  field_simp
theorem matrixInProof_24.inlConditionTransEqLe (h : S.matrixInProof_24 T) : S.D (S.isAlgClosedIsLocalRing T) ≤ -S.ringHomEqSupport T :=
  (S.csInfLeInlConditionLe (matrixInProof_24.inlCondition_3 h)).trans_eq (matrixInProof_24.negCongrEq h)
private theorem natAbsIdentity_27 (T : S.subalgebraInProof_3) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.hySumMem (S.lamNatAbs T) i =
    (L2Filtration.ofLatticeElement (T i)).shift (-(((⌊(S.lam i : ℝ) * FiniteMassSubmoduleSystem.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have hl : (0 : ℝ) < S.lam i := by linarith
  have hNeInProof : (S.lam i : ℝ≥0) ≠ 0 := by exact_mod_cast hl.ne'
  ext a
  rw [stepIdentity_64 _ hi]
  simp only [lamNatAbs, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hNeInProof, NNReal.coe_natCast,
    sub_neg_eq_add]
  congr 1
  field_simp
theorem matrixInProof_24.supIdentityEqIdealInclusion (h : S.matrixInProof_24 T) : S.supIdentity (S.isAlgClosedIsLocalRing T) = (L2Filtration.ofLatticeElement (S.idealInclusion T)).shiftByNegFirstMoment := by
  obtain ⟨γ, e⟩ : ∃ γ, S.supIdentity (S.isAlgClosedIsLocalRing T) = (L2Filtration.ofLatticeElement (S.idealInclusion T)).shift γ := ⟨_, by
    rw [← (InlCondition.supIdentityIdentity_11 (matrixInProof_24.inlCondition_3 h)).2,
      S.hyperfilterNeMul.limsupCongrMonoEq ((TransIsBigOCeilLtAddOneTheory.lamBound_3 S).mono fun i hi => natAbsIdentity_27 T hi),
      (S.hyperfilterNeMul.natAbsIdentity_18 (S.hyperfilterNeMul.clsIdentity_3 T).1 (tendstoTendstoGt R.U (C := 1) ?_)).2,
      (S.hyperfilterNeMul.clsIdentity_3 T).2]
    filter_upwards [TransIsBigOCeilLtAddOneTheory.lamBound_3 S] with i hi
    rw [abs_neg, abs_div, abs_of_nonneg (lamMemIcc T i).1, Nat.abs_cast, div_le_one (by linarith)]
    exact (lamMemIcc T i).2⟩
  rw [← L2Filtration.natAbsIdentity_6 oneIdentity_61 _ γ, ← e, L2Filtration.shiftByNegFirstMoment, supIdentityEqZero, neg_zero, L2Filtration.natAbsEqX]
theorem matrixInProof_24.matrixIdentity_370 (h : S.matrixInProof_24 T) (x : S.X) :
    MetricSpaceZeroMulActionCombClass.matrixInProof (S.isAlgClosedIsLocalRing T) x = RadialMetricAction.conePairing (L2Filtration.ofLatticeElement (S.idealInclusion T)) (S.supIdentity x) := by
  rw [← (supIdentity_8 (S := S)).matrixInProof, matrixInProof_24.supIdentityEqIdealInclusion h, L2Filtration.shiftByNegFirstMoment, L2Filtration.matrixIdentity_33, supIdentityEqZero, mul_zero,
    add_zero]
theorem matrixInProof_24.distLeIdealInclusion (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') :
    dist (S.isAlgClosedIsLocalRing T) (S.isAlgClosedIsLocalRing T') ^ 2 ≤ rankDistance (S.idealInclusion T) (S.idealInclusion T') := by
  rw [← (supIdentity_8 (S := S)).distIdentity_32, matrixInProof_24.supIdentityEqIdealInclusion h, matrixInProof_24.supIdentityEqIdealInclusion h', ← L2Filtration.distIdentity_19]
  exact pow_le_pow_left₀ dist_nonneg (L2Filtration.distBound_2 (oneIdentity_61 (S := S)) _ _) 2
private theorem addIdentityNegAddRevEq {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) : u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  have e : ∀ (a b : L2Filtration L) (c : ℝ), a ⊞₂ b.shift c = (a ⊞₂ b).shift c := fun a b c => by
    rw [RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq]
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, e, L2Filtration.natAbsIdentity, L2Filtration.addIdentity]
  congr 1
  ring
theorem matrixInProof_24.supIdentityBoxEq (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') :
    (S.isAlgClosedIsLocalRing T ⊞ S.isAlgClosedIsLocalRing T' : S.X) = S.isAlgClosedIsLocalRing (T ⊔ T') ⊞ S.isAlgClosedIsLocalRing (T ⊓ T') := by
  refine injectiveSupIdentity ?_
  rw [(supIdentity_8 (S := S)).box, (supIdentity_8 (S := S)).box, matrixInProof_24.supIdentityEqIdealInclusion h, matrixInProof_24.supIdentityEqIdealInclusion h',
    matrixInProof_24.supIdentityEqIdealInclusion (h.submoduleEqTop h'), matrixInProof_24.supIdentityEqIdealInclusion (h.degreeOfLeN h'), addIdentityNegAddRevEq, addIdentityNegAddRevEq, S.idealInclusionIdentity, S.idealInclusionIdentity_2,
    L2Filtration.iInfMonoEq]
end IndepCondition
end ArithmeticProofFramework.Ultralimits
