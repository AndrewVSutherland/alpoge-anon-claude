module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.ResidueGeometry.GroupActionModules.DomLCongrSingleK
public import P.WittLinearExtension.TeichmullerWords.PowBoundEqSpan
public import P.ResidueGeometry.GroupActionModules.Low
public import P.ResidueGeometry.FiltrationSystems.SubmoduleSubfield

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ProjectiveLineCones.GaussianRealAbsolutelyContinuousToTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

theorem addEqSpan (v : VectorModPow p m) : isHomogeneousMemAlgebraMap v (m + 1) = aevalIdentity_2 v := by
  unfold isHomogeneousMemAlgebraMap
  simp

theorem botIdentity_11 (v : VectorModPow p m) : isHomogeneousMemAlgebraMap v 0 = ⊥ := by
  unfold isHomogeneousMemAlgebraMap
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

theorem subgroupZModAevalIdentity (l : ℕ) : ArithmeticCondition (1 : stableGLModPow p m) (aevalIdentity_2 (basisVec l : VectorModPow p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold wittVector_3
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [finrankLeTotalDegree, addEqSpan]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, finrankLeTotalDegree, addEqSpan]
    · simp [h, botIdentity_11]

theorem subgroupZMod_97 (l : ℕ) : ArithmeticCondition (1 : stableGLModPow p m) (hyp 1 l) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then 0 else m + 1, fun i => by dsimp only; split_ifs <;> omega,
    Or.inr ?_⟩
  unfold wittVector_3 signIdentity hyp
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have hilImpl : i ≠ l := hi
    rcases lt_or_gt_of_ne hilImpl with h | h
    · refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨i, by omega⟩ ?_)
      simp [hilImpl, finrankLeTotalDegree, addEqSpan, Submodule.mem_span_singleton_self]
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, Set.mem_Ici.2 h, rfl⟩)
  · refine sup_le (iSup_le fun i => ?_) (Submodule.span_mono (Set.image_mono fun i hi => ?_))
    · by_cases h : (i : ℕ) = l
      · simp [h, botIdentity_11]
      · simp only [h, if_false, finrankLeTotalDegree, addEqSpan]
        exact (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨i, h, finrankLeTotalDegree i⟩)
    · simp only [Set.mem_Ici] at hi
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      omega

theorem powBoundEqSubMembership_2 (k : ℕ →₀ ℤ) : (X.powBoundInProof_16 k).totalDegreeIffEval = X.C.subMembership (-((X.measurableSumMeasurablePiApply k).mem.toLp (ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval k))) := rfl

theorem powBoundIdentity_14 (l n : ℕ) :
    (X.powBoundInProof_16 (Finsupp.single l (n : ℤ))).totalDegreeIffEval = (n : ℝ≥0) • X.ζ (hyp 1 l) := by
  have hlinImpl : ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval (Finsupp.single l 1) := by
    funext x
    unfold ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval
    simp [Finsupp.sum_single_index]
  rw [powBoundEqSubMembership_2, MemLp.toLp_congr _ ((X.measurableSumMeasurablePiApply (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun hlinImpl x),
    MemLp.toLp_const_smul _ (X.measurableSumMeasurablePiApply (Finsupp.single l 1)).mem, ← smul_neg, X.C.subMembershipIdentity_2, ← powBoundEqSubMembership_2,
    show X.powBoundInProof_16 (Finsupp.single l 1) = X.nlImpl l from rfl, X.submoduleIdentityPowBoundEq]

theorem coneGt_5 (s : Finset ℕ) (c : ℕ → ℝ≥0) (N : ℕ → subringInProof_5 p m) (hN : ∀ l, ArithmeticCondition (1 : stableGLModPow p m) (N l)) :
    Cone (X.ζ '' {N | ArithmeticCondition (1 : stableGLModPow p m) N}) (boxSum s fun l => c l • X.ζ (N l)) := by
  unfold boxSum
  induction s.toList with
  | nil => exact Cone.zero
  | cons l L ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Cone.box (Cone.smul _ (Cone.gen ⟨N l, hN l, rfl⟩)) ih

theorem coneSubgroupZMod (k : ℕ →₀ ℤ) : Cone (X.ζ '' {N | ArithmeticCondition (1 : stableGLModPow p m) N}) (X.powBoundInProof_16 k).up := by
  induction k using Finsupp.induction with
  | zero =>
    rw [ToLpZeroToLpConstSmulTheory.powBoundEqSpan X (k := 0) (fun l => le_refl _)]
    exact coneGt_5 X _ _ _ fun l => subgroupZModAevalIdentity l
  | single_add a b f _ _ ih =>
    rw [ToLpZeroToLpConstSmulTheory.powBoundIdentity_3]
    refine Cone.box ?_ ih
    rcases le_or_gt 0 b with hb | hb
    · rw [ToLpZeroToLpConstSmulTheory.powBoundEqSpan X (k := Finsupp.single a b) fun l => by
        by_cases h : a = l <;> simp [Finsupp.single_apply, h, hb]]
      exact coneGt_5 X _ _ _ fun l => subgroupZModAevalIdentity l
    · have hs : Finsupp.single a b = -Finsupp.single a (((-b).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega), Finsupp.single_neg, neg_neg]
      rw [hs, X.powBoundIdentity]
      show Cone _ (X.powBoundInProof_16 (Finsupp.single a (((-b).toNat : ℕ) : ℤ))).totalDegreeIffEval
      rw [powBoundIdentity_14]
      exact Cone.smul _ (Cone.gen ⟨hyp 1 a, subgroupZMod_97 a, rfl⟩)

def memToLp (k : ℕ →₀ ℤ) : Lp ℝ 2 X.C.ν := (X.measurableSumMeasurablePiApply k).mem.toLp (ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval k)

theorem addEqBox (k k' : ℕ →₀ ℤ) : ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval (k + k') = ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval k + ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval k' := by
  funext x
  unfold ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem addIdentity_980 (k k' : ℕ →₀ ℤ) : memToLp X (k + k') = memToLp X k + memToLp X k' := by
  unfold memToLp
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (addEqBox k k') x)

theorem finsuppIdentity_117 (a : ℕ) (b : ℤ) : memToLp X (Finsupp.single a b) = (b : ℝ) • memToLp X (Finsupp.single a 1) := by
  have hlinImpl : ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval (Finsupp.single a b) = (b : ℝ) • ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval (Finsupp.single a 1) := by
    funext x
    unfold ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval
    simp [Finsupp.sum_single_index]
  unfold memToLp
  rw [MemLp.toLp_congr _ ((X.measurableSumMeasurablePiApply (Finsupp.single a 1)).mem.const_smul (b : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun hlinImpl x), MemLp.toLp_const_smul]

theorem aevalIdentityEqBot_2 {a l : ℕ} (halImpl : a ≠ l) : aevalIdentity_2 (basisVec a : VectorModPow p m) ⊓ aevalIdentity_2 (basisVec l) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨h1, h2⟩
  rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
  have h := congrArg (fun v : VectorModPow p m => v a) hd
  simp [Finsupp.single_apply, Ne.symm halImpl] at h
  simp [← h]

theorem aevalIdentityPos_4 (l : ℕ) : 0 < logbToAddSubgroup (aevalIdentity_2 (basisVec l : VectorModPow p m)) ⊥ := by
  rw [← addEqSpan, botEqI (isUnitOneDFunLike (l := l) (by simp)) le_rfl]
  positivity

theorem innerEqAevalIdentity (a l : ℕ) :
    inner ℝ (memToLp X (Finsupp.single a 1)) (memToLp X (Finsupp.single l 1)) =
      κ * logbToAddSubgroup (aevalIdentity_2 (basisVec a : VectorModPow p m) ⊓ aevalIdentity_2 (basisVec l)) ⊥ := by
  rw [← X.C.matrixEqInner]
  show conePairing (X.nlImpl a).up (X.nlImpl l).up = _
  rw [X.aevalIdentityIdentity_2, X.aevalIdentityIdentity_2]
  exact X.bGt.hMatrixEqBot _ _ (Submodule.fg_span_singleton _) (Submodule.fg_span_singleton _)

theorem innerEqAevalIdentity_2 (k : ℕ →₀ ℤ) (l : ℕ) :
    inner ℝ (memToLp X k) (memToLp X (Finsupp.single l 1)) = (k l : ℝ) * (κ * logbToAddSubgroup (aevalIdentity_2 (basisVec l : VectorModPow p m)) ⊥) := by
  induction k using Finsupp.induction with
  | zero =>
    have h0 : memToLp X 0 = 0 := by
      have h := addIdentity_980 X 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    simp [h0]
  | single_add a b f _ _ ih =>
    rw [addIdentity_980, inner_add_left, finsuppIdentity_117, real_inner_smul_left, innerEqAevalIdentity, ih]
    by_cases halImpl : a = l
    · subst halImpl
      simp only [inf_idem, Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast
      ring
    · rw [aevalIdentityEqBot_2 halImpl, Finsupp.add_apply, Finsupp.single_apply, if_neg halImpl]
      have hr : logbToAddSubgroup (⊥ : subringInProof_5 p m) ⊥ = 0 := by
        unfold logbToAddSubgroup
        simp
      rw [hr]
      push_cast
      ring

theorem powBoundEqZero (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.powBoundInProof_16 k).up.rankMeasure {a} = 0 := by
  have hN : SubMatrixLowRelEqCases (X.powBoundInProof_16 k).up := X.bGt.normal 1 _ (coneSubgroupZMod X k)
  have hNeInProof : (radius (X.powBoundInProof_16 k).up ^ 2).toNNReal ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ : ∃ l, k l ≠ 0 := by
      by_contra hallImpl
      push_neg at hallImpl
      exact hk (Finsupp.ext hallImpl)
    have h1 : radius (X.powBoundInProof_16 k).up ^ 2 = 0 := le_antisymm (Real.toNNReal_eq_zero.1 h0) (sq_nonneg _)
    have hF : memToLp X k = 0 := by
      have h2 : inner ℝ (memToLp X k) (memToLp X k) = 0 := by
        rw [← X.C.matrixEqInner]
        show conePairing (X.powBoundInProof_16 k).up (X.powBoundInProof_16 k).up = 0
        rw [matrixEqPow, h1]
      exact inner_self_eq_zero.1 h2
    have h3 := innerEqAevalIdentity_2 X k l
    rw [hF, inner_zero_left] at h3
    have hr := aevalIdentityPos_4 (p := p) (m := m) l
    have existsDenCast : (k l : ℝ) ≠ 0 := by exact_mod_cast hl
    exact mul_ne_zero existsDenCast (by positivity) h3.symm
  rw [show (X.powBoundInProof_16 k).up.rankMeasure = _ from hN]
  exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 hNeInProof Real.volume_singleton

end ArtinLSeries.ProjectiveLineCones.GaussianRealAbsolutelyContinuousToTheory
