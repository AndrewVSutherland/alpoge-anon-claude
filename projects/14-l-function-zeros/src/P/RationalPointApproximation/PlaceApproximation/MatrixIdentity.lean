module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
import P.IntegralSubmoduleSystems.PrimeIdealComponents.GrpOverXMembership
import P.GaloisReductionEstimates.FiltrationReduction.DistBound
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.SubmoduleSystems.L2Filtrations.StrictMonoGtStep
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

theorem closedNIdentityEq {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {X Y : T.Sub Unit} (hX : T.IsPure X) (hY : T.IsPure Y) :
    T.limUnderAtTop_2 X (T.o ⊔ T.scale (-1) Y) = T.localRank (T.subInProof 1 X ⊓ T.subInProof 1 Y) := by
  have hPrimrecSuccIdentity_3 : T.o ∈ T.C Unit := by
    simpa only [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using ArithmeticProofFramework.ClosedSubmoduleSystem.hSSIdentityMem (T := T) (ι := Unit)
  have hXC : X ∈ T.C Unit := hX.1
  have hClosedBallMembership_2 : Y ∈ T.C Unit := hY.1
  have hPrimrecSuccEqZero_3 : X ≤ T.o := by simpa only [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using hX.2.1
  have hYSubsetMulAction : Y ≤ T.o := by simpa only [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using hY.2.1
  have hpX : T.scale (-1) X ∈ T.C Unit := T.scale_mem_C _ _ hXC
  have hSubLeMul : T.scale (-1) Y ∈ T.C Unit := T.scale_mem_C _ _ hClosedBallMembership_2
  have hn : T.o ⊔ T.scale (-1) Y ∈ T.L Unit := by
    have h := T.sup_scale_mem_L 0 _ hSubLeMul
    rwa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity, ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3, sup_comm] at h
  have hnCImpl : T.o ⊔ T.scale (-1) Y ∈ T.C Unit := T.L_le_C Unit hn
  have hupImpl : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → V ≤ T.scale (-1) V := fun hV => by
    have h := ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (s := -1) (t := 0) (by norm_num) hV
    rwa [ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hV] at h
  have hle : T.o ⊔ T.scale (-1) Y ≤ T.scale (-1) T.o :=
    sup_le (hupImpl hPrimrecSuccIdentity_3) ((ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ hClosedBallMembership_2 hPrimrecSuccIdentity_3).2 hYSubsetMulAction)
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinctIdentity hX hn hle, ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity, ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinct]
  have eqvInProof_52 : X ≤ (T.o ⊔ T.scale (-1) Y) ⊓ T.scale (-1) X := le_inf (hPrimrecSuccEqZero_3.trans le_sup_left) (hupImpl hXC)
  have h0 : T.rel X ((T.o ⊔ T.scale (-1) Y) ⊓ T.scale (-1) X) = 0 := by
    rw [MeasuredSubmoduleSystem.relIdentity_3 _ (B' := X) (by rw [inf_eq_left.2 eqvInProof_52, inf_idem]), MeasuredSubmoduleSystem.relEqZero_2]
  have e : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → T.scale 1 (T.scale (-1) V) = V := fun hV => by
    rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hV, show (1 : ℝ) + -1 = 0 by norm_num, ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hV]
  have hA' : T.scale 1 ((T.o ⊔ T.scale (-1) Y) ⊓ T.scale (-1) X) = (T.scale 1 T.o ⊔ Y) ⊓ X := by
    rw [ArithmeticProofFramework.ClosedSubmoduleSystem.infMemHSEq _ hnCImpl hpX, ArithmeticProofFramework.ClosedSubmoduleSystem.supMemHSEq _ hPrimrecSuccIdentity_3 hSubLeMul, e hClosedBallMembership_2, e hXC]
  have hpure : X ⊓ T.scale 1 T.o = T.scale 1 X := by
    simpa only [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using hX.2.2 1 zero_le_one
  have hrel : T.rel ((T.o ⊔ T.scale (-1) Y) ⊓ T.scale (-1) X) X =
      T.rel ((T.scale 1 T.o ⊔ Y) ⊓ X) (T.scale 1 T.o) := by
    rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.relEqENNReal 1 ((T.C Unit).inf_mem hnCImpl hpX) hXC, hA', ← hpure]
    exact MeasuredSubmoduleSystem.relIdentity_3 _ (by rw [← inf_assoc, inf_eq_left.2 (inf_le_right : (T.scale 1 T.o ⊔ Y) ⊓ X ≤ X)])
  have hIcoInclusion : T.subInProof 1 X ⊓ T.subInProof 1 Y = (T.scale 1 T.o ⊔ Y) ⊓ X ⊔ T.scale 1 T.o := by
    simp only [ArithmeticProofFramework.ClosedSubmoduleSystem.subInProof, ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity]
    rw [inf_sup_assoc_of_le X (le_sup_left : T.scale 1 T.o ≤ T.scale 1 T.o ⊔ Y)]
    ac_rfl
  rw [h0, ENNReal.toReal_zero, sub_zero, hrel, ← MeasuredSubmoduleSystem.relIdentity, ← hIcoInclusion]
  simp only [ArithmeticProofFramework.ClosedSubmoduleSystem.localRank, ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity]

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}

theorem relNeGrpOver (Z : DepSubalgebraEndDegreeDepData B ι R) (S U : M.Sub Unit) :
    B.T.limUnderAtTop_2 (B.grpOver S) (B.T.o ⊔ B.T.scale (-1) (B.grpOver U)) = FiniteMassSubmoduleSystem.rank (M := R) (Z.red S ⊓ Z.red U) := by
  rw [← PairCondition.grpOverXMembership Z S U]
  exact closedNIdentityEq (B.hGrpOverIdentity S).1 (B.hGrpOverIdentity U).1

theorem grpOverIdentity_45 (U : M.Sub Unit) :
    (B.surjectiveIffValuation.realizeFiltration (L2Filtration.ofLatticeElement U)).pt.1 = B.T.o ⊔ B.T.scale (-1) (B.grpOver U) := by
  have hPrimrecSuccIdentity_3 : B.T.o ∈ B.T.C Unit := by
    simpa only [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using ArithmeticProofFramework.ClosedSubmoduleSystem.hSSIdentityMem (T := B.T) (ι := Unit)
  have boundInProof_9 : B.grpOver U ∈ B.T.C Unit := (B.hGrpOverIdentity U).1.1
  have hGrpOverEqSubIdentity : B.grpOver (⊤ : M.Sub Unit) = B.T.o := B.surjectiveIffValuation.subIdentity_2
  have hGrpOverEqBot : B.grpOver (⊥ : M.Sub Unit) = ⊥ := B.surjectiveIffValuation.subEqBot
  have hfin : (Set.range (L2Filtration.ofLatticeElement U).step).Finite := by
    refine (Set.toFinite ({⊤, U, ⊥} : Set (M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [L2Filtration.stepEqBot_2]
    split_ifs <;> simp
  refine (B.surjectiveIffValuation.isLUB_realizeFiltration (L2Filtration.ofLatticeElement U) hfin).unique ⟨?_, fun b hb => sup_le ?_ ?_⟩
  · rintro _ ⟨β, rfl⟩
    show B.T.scale (-β) (B.grpOver ((L2Filtration.ofLatticeElement U).step β)) ≤ B.T.o ⊔ B.T.scale (-1) (B.grpOver U)
    rw [L2Filtration.stepEqBot_2]
    split_ifs with h1 h2
    · rw [hGrpOverEqSubIdentity]
      exact (B.T.scale_le (-β) (by linarith) B.T.o hPrimrecSuccIdentity_3).trans le_sup_left
    · exact (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith : (-1 : ℝ) ≤ -β) boundInProof_9).trans le_sup_right
    · rw [hGrpOverEqBot, ArithmeticProofFramework.ClosedSubmoduleSystem.subEqBot_4]
      exact bot_le
  · have h0 : B.T.scale (-0) (B.grpOver ((L2Filtration.ofLatticeElement U).step 0)) ≤ b := hb ⟨0, rfl⟩
    rwa [neg_zero, L2Filtration.stepEqTop U le_rfl, hGrpOverEqSubIdentity, ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3] at h0
  · have h1 : B.T.scale (-1) (B.grpOver ((L2Filtration.ofLatticeElement U).step 1)) ≤ b := hb ⟨1, rfl⟩
    rwa [L2Filtration.stepEqS_2] at h1

theorem matrixIdentity_1139 (Z : DepSubalgebraEndDegreeDepData B ι R) {y : M.F} (hy : (Set.range y.step).Finite) (U : M.Sub Unit) :
    B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) = conePairing (Z.resInProof y).shiftByNegFirstMoment (L2Filtration.ofLatticeElement (Z.red U)).shiftByNegFirstMoment := by
  have hn := grpOverIdentity_45 (B := B) U
  have hn0Impl : B.T.o ⊔ B.T.scale (-1) (B.grpOver U) ∈ B.T.L Unit := hn ▸ (B.surjectiveIffValuation.realizeFiltration (L2Filtration.ofLatticeElement U)).pt.2
  have hptImpl : (B.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)).pt.1 =
      B.T.scale (-(-FiniteMassSubmoduleSystem.rank U)) (B.T.o ⊔ B.T.scale (-1) (B.grpOver U)) := by
    rw [neg_neg, ← hn, ← FiniteMassSubmoduleSystem.subCardEq, ← L2Filtration.matrixIdentityEq]
    exact B.surjectiveIffValuation.negNegPreStepEq _
  have h0 : B.surjectiveIffValuation.integralIdentity (B.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) = 0 := (B.surjectiveIffValuation.integralIdentityIdentity (L2Filtration.ofLatticeElement U) 0).2.1
  have key : ∀ β : ℝ, B.T.limUnderAtTop_2 (B.grpOver (y.step β))
      (B.T.scale (-(-FiniteMassSubmoduleSystem.rank U)) (B.T.o ⊔ B.T.scale (-1) (B.grpOver U))) =
      (ArithmeticProofFramework.val (Z.red U ⊓ (Z.resInProof y).step β) - if β ≤ 0 then ArithmeticProofFramework.val (Z.red U) else 0) -
        FiniteMassSubmoduleSystem.rank U * (ArithmeticProofFramework.val (y.step β) - if β ≤ 0 then ArithmeticProofFramework.totalRank (M.Sub Unit) else 0) := by
    intro β
    rw [ArithmeticProofFramework.ClosedSubmoduleSystem.addIdentity_30 (B.hGrpOverIdentity _).1 hn0Impl, relNeGrpOver Z, (B.hGrpOverIdentity _).2, DepSubalgebraEndDegreeDepData.resEqRed]
    simp only [FiniteMassSubmoduleSystem.subCardEq, Z.finrankBoundPolynomialIdentity, FiniteMassSubmoduleSystem.matrixEqRange, B.matrixIdentity_7, inf_comm]
    split_ifs <;> ring
  have hihImpl : MeasureTheory.Integrable fun a : ℝ =>
      ArithmeticProofFramework.val (y.step a) - if a ≤ 0 then ArithmeticProofFramework.totalRank (M.Sub Unit) else 0 := by
    simpa only [top_inf_eq, ArithmeticProofFramework.totalRank] using L2Filtration.integrableGtStep (⊤ : M.Sub Unit) y
  rw [B.surjectiveIffValuation.grpOverIdentity_2 y hy _ h0, hptImpl]
  rw [show (fun β => B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize (y.step β))
      (B.T.scale (-(-FiniteMassSubmoduleSystem.rank U)) (B.T.o ⊔ B.T.scale (-1) (B.grpOver U)))) = _ from funext key]
  rw [MeasureTheory.integral_sub (L2Filtration.integrableGtStep _ _) (hihImpl.const_mul _),
    MeasureTheory.integral_const_mul, L2Filtration.matrixIdentity_23 (by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact Z.hOneIdentity_5), matrixIdentity, L2Filtration.stepIdentity_3, (Z.resIdentity_2 y).1,
    L2Filtration.matrixIdentityEq, ← L2Filtration.stepIdentity_16 y, FiniteMassSubmoduleSystem.subCardEq, Z.finrankBoundPolynomialIdentity]
  ring

theorem matrixIdentity_336 (Z : DepSubalgebraEndDegreeDepData B ι R) (y : M.F) (U : M.Sub Unit) :
    B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) = conePairing (Z.resInProof y).shiftByNegFirstMoment (L2Filtration.ofLatticeElement (Z.red U)).shiftByNegFirstMoment := by
  have h0 : B.surjectiveIffValuation.integralIdentity (B.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) = 0 := (B.surjectiveIffValuation.integralIdentityIdentity (L2Filtration.ofLatticeElement U) 0).2.1
  have hf : Continuous fun y : M.F => B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) := by
    have hL : LipschitzWith (Real.toNNReal (dist (B.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) L2Point.o))
        fun y : M.F => B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) := by
      refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      have h := (B.surjectiveIffValuation.integralIdentityIdentity y y').2.2.2.2 (B.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) L2Point.o h0 B.surjectiveIffValuation.integralIdentityEqZero
      rw [B.surjectiveIffValuation.valueEqZero_16, B.surjectiveIffValuation.valueEqZero_16, sub_zero, sub_zero] at h
      rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_right (L2Filtration.distBound_2 (by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact B.matrixIdentity_7) _ _) dist_nonneg)
    exact hL.continuous
  have hg : Continuous fun y : M.F => conePairing (Z.resInProof y).shiftByNegFirstMoment (L2Filtration.ofLatticeElement (Z.red U)).shiftByNegFirstMoment := by
    have hr : LipschitzWith 1 fun y : M.F => (Z.resInProof y).shiftByNegFirstMoment :=
      LipschitzWith.of_dist_le_mul fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (L2Filtration.distBound_2 (by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact Z.hOneIdentity_5) _ _).trans (Z.distBound_9 y y')
    exact continuousGtMatrix.comp (hr.continuous.prodMk continuous_const)
  have hclImpl : IsClosed {y : M.F | B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) =
      conePairing (Z.resInProof y).shiftByNegFirstMoment (L2Filtration.ofLatticeElement (Z.red U)).shiftByNegFirstMoment} := isClosed_eq hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆ {y : M.F | B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) =
      conePairing (Z.resInProof y).shiftByNegFirstMoment (L2Filtration.ofLatticeElement (Z.red U)).shiftByNegFirstMoment} := fun y hy => matrixIdentity_1139 Z hy U
  exact hclImpl.closure_subset_iff.2 hsub (L2Filtration.dense_finiteRange y)

end ArtinLSeries.LamDenseIsDenseLamData
