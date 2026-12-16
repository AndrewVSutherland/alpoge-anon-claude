module
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound3
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound
public import P.GaloisReductionEstimates.RationalBoxSums.DistBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.GaloisReductionEstimates.LiftingModels.HuMove
import P.GaloisGeometryBaseChange.ResidueStepBounds.StepCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn
import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addBound_95 {h : SubmoduleMaskElimMaskData L} (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {Γ addBoundPrimes_3 addBoundPrimes addBoundPrimes_2 carrierInProof_23 addBoundPrimes_4 : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype addBoundPrimes_3] [Fintype addBoundPrimes] [Fintype addBoundPrimes_2] [Fintype carrierInProof_23] [Fintype addBoundPrimes_4]
    (m : (MixedSampleSpace → Γ) → h.W.M.F) (hm : IsCenteredEquivariant m) {s : ℝ≥0} (hle : Le m fun E => s • entropyFiltration h.W E)
    (hmp : ∀ E, IsUniformLocal E → QuantitativeCondition h (m E)) (castAddInProof : (MixedSampleSpace → Γ) → h.W.M.F) (hBj : Eqv castAddInProof)
    (castAddInProof_8 : ∀ E, IsUniformLocal E → IsPolarToInvariants (castAddInProof E))
    (Z : MixedSampleSpace → Γ) (G : MixedSampleSpace → addBoundPrimes_3) (Y₀ : MixedSampleSpace → addBoundPrimes) (U : MixedSampleSpace → addBoundPrimes_2) (Yv : MixedSampleSpace → carrierInProof_23) (W : MixedSampleSpace → addBoundPrimes_4)
    (topInProof_68 : IsUniformLocal (pairVariables Z (pairVariables G Y₀))) (hZU : IsUniformLocal (pairVariables Z (pairVariables U (pairVariables Yv W)))) (topInProof_66 : IsDeterminedBy U G)
    (topInProof_64 : IsDeterminedBy Yv (pairVariables G Y₀)) (hW : IsDeterminedBy W (pairVariables G Y₀))
    {toFunFinsupp e₀ spanUniv_34 spanUnivSubmoduleZMod_2 spanUnivSubmoduleZMod : h.W.M.F} (heU : IsFixedByStabilizer U toFunFinsupp) (he₀ : IsFixedByStabilizer (pairVariables U Yv) e₀) (submoduleMatrix_221 : IsFixedByStabilizer Yv spanUniv_34)
    (submoduleMatrix_220 : IsFixedByStabilizer (pairVariables Yv W) spanUnivSubmoduleZMod_2) (submoduleMatrix_222 : IsFixedByStabilizer G spanUnivSubmoduleZMod) (hValueEqZero_39 : IsPolarToInvariants toFunFinsupp) (hValueNonneg_51 : IsPolarToInvariants e₀)
    (hValueEqZero_45 : IsPolarToInvariants spanUniv_34) (hValueEqZero_40 : IsPolarToInvariants spanUnivSubmoduleZMod_2) (hValueEqZero_41 : IsPolarToInvariants spanUnivSubmoduleZMod)
    (κ : addBoundPrimes_2 × carrierInProof_23 → Γ) (κ' : addBoundPrimes_3 → Γ) (σ : mixedRenamingGroup) (hLocEqZ : moveVar σ Z = Z) (hLocEqU : moveVar σ U = U) (hLocGt_2 : moveVar σ W = W)
    (valuationCondition_93 : σ • spanUniv_34 = spanUnivSubmoduleZMod_2) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((h.surjectiveIffValuation p).isUnitIffEval (toFunFinsupp ⊞₂ spanUniv_34)) ((h.surjectiveIffValuation p).isUnitIffEval (e₀ ⊞₂ spanUniv_34)) ≤ η)
    (hSymplecticGroupMembership : γ₁ ≤ conePairing (castAddInProof fun ω => Z ω + κ (U ω, Yv ω)) ((e₀ ⊞₂ spanUniv_34) ⊞₂ m Z))
    (ho : dist (castAddInProof (moveVar σ fun ω => Z ω + κ (U ω, Yv ω)) ⊞₂ entropyFiltration h.W W)
      (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω)) ⊞₂ entropyFiltration h.W W) ≤ o)
    (ho' : dist spanUnivSubmoduleZMod_2 spanUnivSubmoduleZMod ≤ o') (hMatrixBound_11 : ∀ B : FamElimInrDepNilData, B.Is W → -γ₂ ≤ conePairing spanUnivSubmoduleZMod_2 (B.existsCharZeroIsAlgClosed h.W))
    (hLamBound_3 : radius ((toFunFinsupp ⊞₂ spanUnivSubmoduleZMod_2) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - radius (castAddInProof fun ω => Z ω + κ (U ω, Yv ω)) * (η + o') - o * ϱ ≤
      (h.surjectiveIffValuation p).b (castAddInProof fun ω => Z ω + κ (U ω, Yv ω))
        ((h.surjectiveIffValuation p).isUnitIffEval (m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((toFunFinsupp ⊞₂ spanUnivSubmoduleZMod) ⊞₂ s • entropyFiltration h.W G))) := by
  classical
  haveI : h.W.IsDense := h.isDense
  have hValueEqZero_39 : toFunFinsupp.firstMoment = 0 := hValueEqZero_39.eNNRealLeBall
  have hValueNonneg_51 : e₀.firstMoment = 0 := hValueNonneg_51.eNNRealLeBall
  have hValueEqZero_45 : spanUniv_34.firstMoment = 0 := hValueEqZero_45.eNNRealLeBall
  have hValueEqZero_40 : spanUnivSubmoduleZMod_2.firstMoment = 0 := hValueEqZero_40.eNNRealLeBall
  have hValueEqZero_41 : spanUnivSubmoduleZMod.firstMoment = 0 := hValueEqZero_41.eNNRealLeBall
  obtain ⟨hZu, hMulNeMulNeZero_5, hAddEqBy_27⟩ := indepIff.1 hZU
  obtain ⟨-, evalAlgebraMapInProof_5, hIndepIff_14⟩ := indepIff.1 topInProof_68
  obtain ⟨hIdealIdentityNotMem, -, -⟩ := indepIff.1 evalAlgebraMapInProof_5
  have hTopInProof_6 : IsDeterminedBy (pairVariables U Yv) (pairVariables U (pairVariables Yv W)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢; exact ⟨hh.1, hh.2.1⟩
  have hIndepEqMono_6 : Indep Z (pairVariables U Yv) := hAddEqBy_27.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Z) hTopInProof_6
  have hIndepEqMono_7 : Indep Z G := hIndepIff_14.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Z) (ExportDependsOnTheory.submoduleInjective G Y₀)
  obtain ⟨-, hYW, hIndepIff_3⟩ := indepIff.1 hMulNeMulNeZero_5
  obtain ⟨-, -, hIndepIff_15⟩ := indepIff.1 hYW
  have hIndepIdentity_34 : Indep (pairVariables U Yv) W := (Indep.elimInProof hIndepIff_3 hIndepIff_15).1
  have hfr : IsDeterminedBy (pairVariables (pairVariables U Yv) W) (pairVariables U (pairVariables Yv W)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢; exact ⟨⟨hh.1, hh.2.1⟩, hh.2.2⟩
  have hIndepEqMono_3 : Indep Z (pairVariables (pairVariables U Yv) W) := hAddEqBy_27.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Z) hfr
  have hIndepIdentity_38 : Indep (pairVariables Z (pairVariables U Yv)) W := (Indep.elimInProof hIndepEqMono_3 hIndepIdentity_34).1
  obtain ⟨-, hIsUnitEqBy, -⟩ := indepIff.1 hYW
  have hIndepIdentity_6 : Indep W (pairVariables Z (pairVariables U Yv)) := hIndepIdentity_38.symm
  have hfunImpl : IsDeterminedBy (pairVariables U Yv) (pairVariables G Y₀) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢
    exact ⟨topInProof_66 ω ω' hh.1, topInProof_64 ω ω' (by simp [hh.1, hh.2])⟩
  let f : addBoundPrimes_3 × addBoundPrimes → Γ := fun c => if hc : ∃ ω, (G ω, Y₀ ω) = c then κ (U hc.choose, Yv hc.choose) else 0
  have hf : ∀ ω, κ (U ω, Yv ω) = f (G ω, Y₀ ω) := by
    intro ω
    have hc : ∃ ω', (G ω', Y₀ ω') = (G ω, Y₀ ω) := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos hc]
    exact (congrArg κ (hfunImpl _ _ hc.choose_spec)).symm
  have hsh := Indep.mvPolynomialDvdAeval hZu hIndepIff_14 (fun c => Equiv.addRight (f c))
  have hXEqCore : (fun ω => Equiv.addRight (f (G ω, Y₀ ω)) (Z ω)) = (fun ω => Z ω + κ (U ω, Yv ω)) := by
    funext ω; simp [hf ω]
  rw [hXEqCore] at hsh
  obtain ⟨hXLeExp, hTopInProof_43⟩ := hsh
  have hIndepEqMono_9 : Indep (fun ω => Z ω + κ (U ω, Yv ω)) G := hTopInProof_43.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule (fun ω => Z ω + κ (U ω, Yv ω))) (ExportDependsOnTheory.submoduleInjective G Y₀)
  have hIndepIdentity_42 := Indep.mvPolynomialDvdAeval hZu hIndepEqMono_7 (fun c => Equiv.addRight (κ' c))
  obtain ⟨hXEqIndepIff, hTopInProof_47⟩ := hIndepIdentity_42
  have minpolyInProof_4 : IsPolarToInvariants (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) := castAddInProof_8 (fun ω => Z ω + κ (U ω, Yv ω)) hXLeExp
  have hy0 : (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))).firstMoment = 0 := minpolyInProof_4.eNNRealLeBall
  have distInProof_15 : IsFixedByStabilizer (fun ω => Z ω + κ (U ω, Yv ω)) (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) := hBj.aevalEqU hXLeExp
  have realInProof_34 : QuantitativeCondition h (m Z) := hmp Z hZu
  have hTopInProof_7 : (m Z).firstMoment = 0 := realInProof_34.valueEqZero_6
  have hMatrixConditionIdentity_6 : IsPolarToInvariants (m Z) := realInProof_34.topInProof_2
  have hSubmoduleMatrixEqEqv_3 : IsFixedByStabilizer Z (m Z) := hm.eqv.aevalEqU hZu
  have hFDivisibility : IsDeterminedBy (fun ω => Z ω + κ (U ω, Yv ω)) (pairVariables Z (pairVariables U Yv)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh; simp [hh.1, hh.2.1, hh.2.2]
  have hvol : ∀ u0 : h.W.M.F, (h.surjectiveIffValuation p).integralIdentity ((h.surjectiveIffValuation p).isUnitIffEval u0) = 0 := fun u0 => ((h.surjectiveIffValuation p).integralIdentityIdentity u0 u0).2.1
  have hbnd : ∀ a u0 : h.W.M.F, a.firstMoment = 0 → u0.firstMoment = 0 → conePairing a u0 ≤ (h.surjectiveIffValuation p).b a ((h.surjectiveIffValuation p).isUnitIffEval u0) := fun a u0 ha hp => by
    have := ((h.surjectiveIffValuation p).matrixEqDist a u0).1; rwa [xIdentity_3 ha, xIdentity_3 hp] at this
  have hm2Impl : ∀ a b : h.W.M.F, (a ⊞₂ b).firstMoment = a.firstMoment + b.firstMoment := fun a b => L2Filtration.addIdentity a b
  have hq0Impl : ((e₀ ⊞₂ spanUniv_34) ⊞₂ m Z).firstMoment = 0 := by simp only [hm2Impl, hm2Impl, hValueNonneg_51, hValueEqZero_45, hTopInProof_7, add_zero, zero_add]
  have c1 : γ₁ ≤ (h.surjectiveIffValuation p).b (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ((h.surjectiveIffValuation p).isUnitIffEval ((e₀ ⊞₂ spanUniv_34) ⊞₂ m Z)) := hSymplecticGroupMembership.trans (hbnd _ _ hy0 hq0Impl)
  have hp0 : (toFunFinsupp ⊞₂ spanUniv_34).firstMoment = 0 := by simp only [hm2Impl, hValueEqZero_39, hValueEqZero_45, add_zero, zero_add]
  have hHpDistinct : (e₀ ⊞₂ spanUniv_34).firstMoment = 0 := by simp only [hm2Impl, hValueNonneg_51, hValueEqZero_45, add_zero, zero_add]
  have hpf : IsFixedByStabilizer (pairVariables U Yv) (toFunFinsupp ⊞₂ spanUniv_34) :=
    (submoduleMatrixIsClosed _).1.box _ (heU.mono (ExportDependsOnTheory.submoduleInjective U Yv)) _ (submoduleMatrix_221.mono (ExportDependsOnTheory.submoduleInjective_2 U Yv))
  have hSubmoduleMatrixIdentity_17 : IsFixedByStabilizer (pairVariables U Yv) (e₀ ⊞₂ spanUniv_34) :=
    (submoduleMatrixIsClosed _).1.box _ he₀ _ (submoduleMatrix_221.mono (ExportDependsOnTheory.submoduleInjective_2 U Yv))
  obtain ⟨primrecGtEncode, hpz, hTopInProof_42⟩ := realInProof_34
  have hd1Impl : polynomialMvPolynomial_2 (h.surjectiveIffValuation p) (m Z) (toFunFinsupp ⊞₂ spanUniv_34) = 0 := by
    rw [← hTopInProof_42]; exact valueEqZero_131 hI p hIndepEqMono_6 hpz (hTopInProof_42 ▸ hSubmoduleMatrixEqEqv_3) hpf hp0
  have hd2Impl : polynomialMvPolynomial_2 (h.surjectiveIffValuation p) (m Z) (e₀ ⊞₂ spanUniv_34) = 0 := by
    rw [← hTopInProof_42]; exact valueEqZero_131 hI p hIndepEqMono_6 hpz (hTopInProof_42 ▸ hSubmoduleMatrixEqEqv_3) hSubmoduleMatrixIdentity_17 hHpDistinct
  have c2 : dist ((h.surjectiveIffValuation p).isUnitIffEval ((toFunFinsupp ⊞₂ spanUniv_34) ⊞₂ m Z)) ((h.surjectiveIffValuation p).isUnitIffEval ((e₀ ⊞₂ spanUniv_34) ⊞₂ m Z)) ≤ η :=
    (distBound_90 (h.surjectiveIffValuation p) hp0 hHpDistinct hTopInProof_7 hd1Impl hd2Impl).trans hη
  have c3Impl : γ₁ - radius (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) * η ≤ (h.surjectiveIffValuation p).b (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ((h.surjectiveIffValuation p).isUnitIffEval ((toFunFinsupp ⊞₂ spanUniv_34) ⊞₂ m Z)) := by
    have hh := subLeDist_4 (h.surjectiveIffValuation p) hy0 (hvol ((toFunFinsupp ⊞₂ spanUniv_34) ⊞₂ m Z)) (hvol ((e₀ ⊞₂ spanUniv_34) ⊞₂ m Z))
    have hn : 0 ≤ radius (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) := valueNonneg (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω)))
    have := mul_le_mul_of_nonneg_left c2 hn
    linarith [abs_le.1 hh]
  obtain ⟨B, hBMemW, hByIdentity_3⟩ := hIsUnitEqBy.rangeIdentity hIndepIdentity_6
  have hTopIdentity_11 : B.top h.W = entropyFiltration h.W W := FamElimInrDepNilData.Is.top (W := h.W) hBMemW
  have ihInProof_2 : L2Filtration.IsOpposite (B.top h.W) (B.existsCharZeroIsAlgClosed h.W) := FamElimInrDepNilData.topInProof (W := h.W) B
  have hsum : B.top h.W ⊞₂ B.existsCharZeroIsAlgClosed h.W = 0 := ihInProof_2
  have hsum' : B.existsCharZeroIsAlgClosed h.W ⊞₂ B.top h.W = 0 := by rw [boxMidIdentityEq]; exact hsum
  have hTopEqDetLog : QuantitativeCondition h (B.top h.W) := hTopIdentity_11 ▸ setoidKer_2 hBMemW.detLog
  have hMulEqMono : QuantitativeCondition h (B.existsCharZeroIsAlgClosed h.W) := renamingConditionSubmodule B
  have hTopEqPosOfNeZero : (B.top h.W).firstMoment = 0 := hTopEqDetLog.valueEqZero_6
  have hTopInProof : (B.existsCharZeroIsAlgClosed h.W).firstMoment = 0 := hMulEqMono.valueEqZero_6
  have hMatrixConditionIdentity := FamElimInrDepNilData.topInProof_2 (W := h.W) B
  have hon := FamElimInrDepNilData.subringTop (W := h.W) B
  have hoff : ∀ u0 : h.W.M.F, IsFixedByStabilizer (pairVariables Z (pairVariables U Yv)) u0 → B.subalgebraMvPolynomial h.W u0 := fun u0 hp => IsFixedByStabilizer.existsMvPolynomialAeval (W := h.W) hp hByIdentity_3
  have hFinSuccEquivEqBy : B.subalgebraMvPolynomial h.W (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) := hoff (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) (distInProof_15.mono hFDivisibility)
  have hyk := matrixIdentity_58 ihInProof_2 ⟨hMatrixConditionIdentity.1, hon.1⟩ ⟨hMatrixConditionIdentity.2, hon.2⟩ hFinSuccEquivEqBy
  set pt := (toFunFinsupp ⊞₂ spanUniv_34) ⊞₂ m Z with rInProof_5
  have hSubmoduleMatrixIdentity_16 : IsFixedByStabilizer (pairVariables Z (pairVariables U Yv)) pt :=
    (submoduleMatrixIsClosed _).1.box _ (hpf.mono (ExportDependsOnTheory.submoduleInjective_2 Z (pairVariables U Yv))) _
      (hSubmoduleMatrixEqEqv_3.mono (ExportDependsOnTheory.submoduleInjective Z (pairVariables U Yv)))
  have hAddZeroIdentity : pt.firstMoment = 0 := by simp only [rInProof_5, hm2Impl, hValueEqZero_39, hValueEqZero_45, hTopInProof_7, add_zero, zero_add]
  have hMatrixIdentityIdentity := matrixIdentity_58 ihInProof_2 ⟨hMatrixConditionIdentity.1, hon.1⟩ ⟨hMatrixConditionIdentity.2, hon.2⟩ (hoff pt hSubmoduleMatrixIdentity_16)
  have d1 : (h.surjectiveIffValuation p).b (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ((h.surjectiveIffValuation p).isUnitIffEval pt) + (h.surjectiveIffValuation p).b (B.top h.W) ((h.surjectiveIffValuation p).isUnitIffEval pt) ≤ (h.surjectiveIffValuation p).b ((castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) ((h.surjectiveIffValuation p).isUnitIffEval pt) :=
    addBound_48 (h.surjectiveIffValuation p) hy0 hTopEqPosOfNeZero hTopInProof hsum (hTopEqDetLog.distIdentity_36 hI p hMulEqMono)
      (by rw [matrixIdentity, hyk.2.1, matrixIdentity, hyk.2.2]; ring) (hvol pt)
  have d2 : 0 ≤ (h.surjectiveIffValuation p).b (B.top h.W) ((h.surjectiveIffValuation p).isUnitIffEval pt) := by
    have := hbnd _ _ hTopEqPosOfNeZero hAddZeroIdentity; rwa [hMatrixIdentityIdentity.2.1] at this
  have ofNatCond : γ₁ - radius (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) * η ≤ (h.surjectiveIffValuation p).b ((castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) ((h.surjectiveIffValuation p).isUnitIffEval pt) := by linarith
  set pt' := (toFunFinsupp ⊞₂ spanUnivSubmoduleZMod_2) ⊞₂ m Z with ptInProof
  have hPtIdentity : σ • pt = pt' := by
    rw [rInProof_5, ptInProof, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, heU σ hLocEqU, valuationCondition_93, hSubmoduleMatrixEqEqv_3 σ hLocEqZ]
  have powersInProof : σ • ((castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) = castAddInProof (moveVar σ (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W := by
    rw [isometrySmulLipschitzWithEq, hBj σ (fun ω => Z ω + κ (U ω, Yv ω)) hXLeExp, hTopIdentity_11, locIdentity (W := h.W) σ hBMemW.detLog, hLocGt_2]
  have ofNatCond_2 : γ₁ - radius (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) * η ≤ (h.surjectiveIffValuation p).b (castAddInProof (moveVar σ (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) ((h.surjectiveIffValuation p).isUnitIffEval pt') := by
    have h1 := TendstoOrderLeOfForallPosLeAddTheory.artinLSeriesEq h p σ pt
    have h2 := TendstoOrderLeOfForallPosLeAddTheory.sumCongrEq h p σ ((castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) ((h.surjectiveIffValuation p).isUnitIffEval pt)
    rw [← GaussianGeometry.arithmeticActionLeftMulMatrix] at h1
    rw [← GaussianGeometry.arithmeticActionLeftMulMatrix, ← h1] at h2
    rw [hPtIdentity] at h2
    rw [powersInProof] at h2
    rw [h2]; exact ofNatCond
  have hPtEqAddZero : pt'.firstMoment = 0 := by simp only [ptInProof, hm2Impl, hm2Impl, hValueEqZero_39, hValueEqZero_40, hTopInProof_7, add_zero, zero_add]
  have hLocIdentity_15 : (castAddInProof (moveVar σ (fun ω => Z ω + κ (U ω, Yv ω)))).firstMoment = 0 := (castAddInProof_8 _ (hXLeExp.locInProof σ)).eNNRealLeBall
  have dvdRflAlg : γ₁ - radius (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) * η - o * ϱ ≤ (h.surjectiveIffValuation p).b ((castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) ((h.surjectiveIffValuation p).isUnitIffEval pt') := by
    have hh := subLeDist_6 (h.surjectiveIffValuation p) (y := castAddInProof (moveVar σ (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) (y' := (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) (by simp only [hm2Impl, hLocIdentity_15, hTopEqPosOfNeZero, add_zero, zero_add]) (by simp only [hm2Impl, hy0, hTopEqPosOfNeZero, add_zero, zero_add]) (hvol pt')
    have hd : dist ((h.surjectiveIffValuation p).isUnitIffEval pt') L2Point.o = radius pt' := by rw [(h.surjectiveIffValuation p).distIdentity_5, xIdentity_3 hPtEqAddZero]
    have hONonneg_2 : 0 ≤ o := dist_nonneg.trans ho
    have hdist : dist (castAddInProof (moveVar σ (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) ((castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) ≤ o := by rw [hTopIdentity_11]; exact ho
    have := mul_le_mul hdist (hd ▸ hLamBound_3) dist_nonneg hONonneg_2
    linarith [abs_le.1 hh]
  have hparImpl : RadialMetricAction.IdealIndRenameBindData (B.top h.W) (B.existsCharZeroIsAlgClosed h.W) (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) := (L2Filtration.IsOpposite.iffStepAddComm ihInProof_2).1 (FamElimInrDepNilData.lamInProof_4 (W := h.W) hFinSuccEquivEqBy)
  have hTopEqBox : RadialMetricAction.IdealIndRenameBindData (B.top h.W) (B.existsCharZeroIsAlgClosed h.W) ((castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) := RadialMetricAction.IdealIndRenameBindData.box hsum hparImpl (RadialMetricAction.matrixIdentitySmul hsum)
  have hkx := (L2Filtration.IsOpposite.sEqStep ihInProof_2 ((castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W)).1 ((L2Filtration.IsOpposite.iffStepAddComm ihInProof_2).2 hTopEqBox)
  have g1 : (h.surjectiveIffValuation p).b ((castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) ((h.surjectiveIffValuation p).isUnitIffEval pt') + (h.surjectiveIffValuation p).b (B.existsCharZeroIsAlgClosed h.W) ((h.surjectiveIffValuation p).isUnitIffEval pt') ≤ (h.surjectiveIffValuation p).b (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ((h.surjectiveIffValuation p).isUnitIffEval pt') := by
    have hh := addBound_48 (h.surjectiveIffValuation p) (x := (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ⊞₂ B.top h.W) (by simp only [hm2Impl, hy0, hTopEqPosOfNeZero, add_zero, zero_add]) hTopInProof hTopEqPosOfNeZero hsum' (hMulEqMono.distIdentity_36 hI p hTopEqDetLog)
      (by linarith) (hvol pt')
    rwa [RadialMetricAction.IdealIndRenameBindData.equivEqZero hsum hparImpl] at hh
  have hSubmoduleMatrixIdentity_20 : ∀ u0 : h.W.M.F, IsFixedByStabilizer U u0 → IsFixedByStabilizer (pairVariables Z (pairVariables U Yv)) u0 := fun u0 hp =>
    hp.mono (fun ω ω' hh => ExportDependsOnTheory.submoduleInjective U Yv ω ω' (ExportDependsOnTheory.submoduleInjective_2 Z (pairVariables U Yv) ω ω' hh))
  have hLeRflIdentity := matrixIdentity_58 ihInProof_2 ⟨hMatrixConditionIdentity.1, hon.1⟩ ⟨hMatrixConditionIdentity.2, hon.2⟩ (hoff toFunFinsupp (hSubmoduleMatrixIdentity_20 toFunFinsupp heU))
  have injRingHom := matrixIdentity_58 ihInProof_2 ⟨hMatrixConditionIdentity.1, hon.1⟩ ⟨hMatrixConditionIdentity.2, hon.2⟩
    (hoff (m Z) (hSubmoduleMatrixEqEqv_3.mono (ExportDependsOnTheory.submoduleInjective Z (pairVariables U Yv))))
  have g2 : -γ₂ ≤ (h.surjectiveIffValuation p).b (B.existsCharZeroIsAlgClosed h.W) ((h.surjectiveIffValuation p).isUnitIffEval pt') := by
    have h1 := hbnd _ _ hTopInProof hPtEqAddZero
    have h2 := matrixBound (B.existsCharZeroIsAlgClosed h.W) (toFunFinsupp ⊞₂ spanUnivSubmoduleZMod_2) (m Z)
    have h3 := matrixBound (B.existsCharZeroIsAlgClosed h.W) toFunFinsupp spanUnivSubmoduleZMod_2
    have h4 := hMatrixBound_11 B hBMemW
    rw [matrixIdentity] at h4
    rw [hLeRflIdentity.2.2] at h3; rw [injRingHom.2.2] at h2
    linarith
  have dvdRflMk : γ₁ - γ₂ - radius (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) * η - o * ϱ ≤ (h.surjectiveIffValuation p).b (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ((h.surjectiveIffValuation p).isUnitIffEval pt') := by linarith
  set topInProof_135 := (toFunFinsupp ⊞₂ spanUnivSubmoduleZMod) ⊞₂ m Z with topInProof_136
  have hAddZeroIdentity_2 : topInProof_135.firstMoment = 0 := by simp only [topInProof_136, hm2Impl, hm2Impl, hValueEqZero_39, hValueEqZero_41, hTopInProof_7, add_zero, zero_add]
  have htFinrankBound : γ₁ - γ₂ - radius (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) * (η + o') - o * ϱ ≤ (h.surjectiveIffValuation p).b (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) ((h.surjectiveIffValuation p).isUnitIffEval topInProof_135) := by
    have hh := subLeDist_4 (h.surjectiveIffValuation p) hy0 (hvol pt') (hvol topInProof_135)
    have hν : dist ((h.surjectiveIffValuation p).isUnitIffEval pt') ((h.surjectiveIffValuation p).isUnitIffEval topInProof_135) ≤ dist pt' topInProof_135 := by
      have := ((h.surjectiveIffValuation p).integralIdentityIdentity pt' topInProof_135).1; rwa [xIdentity_3 hPtEqAddZero, xIdentity_3 hAddZeroIdentity_2] at this
    have hd : dist pt' topInProof_135 ≤ o' := by
      have h1 := distBound (toFunFinsupp ⊞₂ spanUnivSubmoduleZMod_2) (m Z) (toFunFinsupp ⊞₂ spanUnivSubmoduleZMod) (m Z)
      have h2 := distBound toFunFinsupp spanUnivSubmoduleZMod_2 toFunFinsupp spanUnivSubmoduleZMod
      simp only [dist_self] at h1 h2
      linarith
    have := mul_le_mul_of_nonneg_left (hν.trans hd) (valueNonneg (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))))
    linarith [abs_le.1 hh]
  obtain ⟨B', hReindexEqIsLocalRing, hRangeIdentity_59⟩ := hIdealIdentityNotMem.rangeIdentity hIndepEqMono_7.symm
  have hTopIdentity_12 : B'.top h.W = entropyFiltration h.W G := FamElimInrDepNilData.Is.top (W := h.W) hReindexEqIsLocalRing
  have uInProof_3 : L2Filtration.IsOpposite (B'.top h.W) (B'.existsCharZeroIsAlgClosed h.W) := FamElimInrDepNilData.topInProof (W := h.W) B'
  have hsum2 : s • B'.top h.W ⊞₂ s • B'.existsCharZeroIsAlgClosed h.W = 0 := RadialMetricAction.valueEqZero_12 uInProof_3 s
  have hTopEqDetLog_2 : QuantitativeCondition h (B'.top h.W) := hTopIdentity_12 ▸ setoidKer_2 hReindexEqIsLocalRing.detLog
  have hTopInProof_5 : QuantitativeCondition h (B'.existsCharZeroIsAlgClosed h.W) := renamingConditionSubmodule B'
  have ha : IsFixedByStabilizer G (toFunFinsupp ⊞₂ spanUnivSubmoduleZMod) := (submoduleMatrixIsClosed _).1.box _ (heU.mono topInProof_66) _ submoduleMatrix_222
  have hpa : RadialMetricAction.IdealIndRenameBindData (B'.top h.W) (B'.existsCharZeroIsAlgClosed h.W) (toFunFinsupp ⊞₂ spanUnivSubmoduleZMod) :=
    (L2Filtration.IsOpposite.iffStepAddComm uInProof_3).1 (FamElimInrDepNilData.topInProof_3 (W := h.W) (IsFixedByStabilizer.on ha (le_of_eq (Eq.symm hReindexEqIsLocalRing))))
  have hpmImpl : RadialMetricAction.IdealIndRenameBindData (B'.top h.W) (B'.existsCharZeroIsAlgClosed h.W) (m Z) :=
    (L2Filtration.IsOpposite.iffStepAddComm uInProof_3).1 (FamElimInrDepNilData.lamInProof_4 (W := h.W) (IsFixedByStabilizer.existsMvPolynomialAeval (W := h.W) hSubmoduleMatrixEqEqv_3 hRangeIdentity_59))
  have hBoxIdentity_3 := (L2Filtration.IsOpposite.sEqStep uInProof_3 topInProof_135).1 ((L2Filtration.IsOpposite.iffStepAddComm uInProof_3).2 (RadialMetricAction.IdealIndRenameBindData.box uInProof_3 hpa hpmImpl))
  have logInProof_154 := matrixBound_7 (h.surjectiveIffValuation p) hAddZeroIdentity_2 (by rw [L2Filtration.mulIdentity_2, hTopEqDetLog_2.valueEqZero_6, mul_zero])
    (by rw [L2Filtration.mulIdentity_2, hTopInProof_5.valueEqZero_6, mul_zero]) hy0 hsum2
    ((hTopEqDetLog_2.smul s).distIdentity_36 hI p (hTopInProof_5.smul s))
    (by rw [matrixIdentity_2, matrixIdentity_2, ← mul_add, hBoxIdentity_3, mul_zero])
  have equationInProof : conePairing (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω))) (s • B'.top h.W) = 0 := by
    rw [matrixIdentity_2, hTopIdentity_12, matrixEqZero_3 hIndepEqMono_9 minpolyInProof_4 distInProof_15 (submoduleMatrix_3 (W := h.W) hReindexEqIsLocalRing.detLog), mul_zero]
  have hc : IsFixedByStabilizer G (s • entropyFiltration h.W G) := (submoduleMatrixIsClosed _).1.smul s _ (submoduleMatrix_3 (W := h.W) hReindexEqIsLocalRing.detLog)
  have hAddIdentity_85 : IsUniformLocal (fun ω => Z ω + κ' (G ω)) := hXEqIndepIff
  have hIndepIdentity_26 : Indep (fun ω => Z ω + κ' (G ω)) G := hTopInProof_47
  have hAddIdentity_62 : (m fun ω => Z ω + κ' (G ω)).firstMoment = 0 := (hmp _ hAddIdentity_85).valueEqZero_6
  have e1 : topInProof_135 ⊞₂ s • entropyFiltration h.W G = m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((toFunFinsupp ⊞₂ spanUnivSubmoduleZMod) ⊞₂ s • entropyFiltration h.W G) := by
    have n1 := (distIdentity_3 hIndepEqMono_7 hMatrixConditionIdentity_6 hSubmoduleMatrixEqEqv_3 ha hc).2
    have n2Impl := (distIdentity_3 hIndepEqMono_7 hMatrixConditionIdentity_6 hSubmoduleMatrixEqEqv_3 hc ha).2
    have toNNRealSubmodule := (distIdentity_3 hIndepIdentity_26 (hmp _ hAddIdentity_85).topInProof_2 (hm.eqv.aevalEqU hAddIdentity_85) hc ha).2
    have powBoundInProof_3 := addIdentity_10 hm.eqv hle hZu hIndepEqMono_7 κ'
    rw [topInProof_136, boxMidIdentityEq (toFunFinsupp ⊞₂ spanUnivSubmoduleZMod) (m Z), ← n1, boxMidIdentityEq (toFunFinsupp ⊞₂ spanUnivSubmoduleZMod), n2Impl, ← powBoundInProof_3, ← toNNRealSubmodule]
  rw [hTopIdentity_12, e1] at logInProof_154
  rw [hTopIdentity_12] at equationInProof
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
