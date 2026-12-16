module

public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeMatrix
public import P.GaloisReductionEstimates.EquivariantFamilies.XIdentity
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.SqrtSqBTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0

variable (A : ArithmeticGaussianGeometry) {castAddSubmodule elimZMod_3 carrierInProof_27 finiteSet_4 bInProof_7 bInProof_10 bInProof_9 bInProof_6 : Type} [Fintype castAddSubmodule] [Fintype elimZMod_3] [Fintype carrierInProof_27] [Fintype finiteSet_4]

set_option maxHeartbeats 800000 in
theorem distLeB_3 {r : MixedSampleSpace → castAddSubmodule} {B'' : MixedSampleSpace → elimZMod_3} {X' : MixedSampleSpace → carrierInProof_27} {c : MixedSampleSpace → finiteSet_4} {B' : MixedSampleSpace → bInProof_7}
    {X : MixedSampleSpace → bInProof_10} {V : MixedSampleSpace → bInProof_9} {W : MixedSampleSpace → bInProof_6}
    (hU : IsUniformLocal (fun o => (r o, B'' o, X' o, c o)))
    (bInProof_4 : IsDeterminedBy B' (pairVariables r (pairVariables B'' c))) (bInProof_3 : IsDeterminedBy (pairVariables r (pairVariables B'' c)) (pairVariables B' c))
    (indepInProof_55 : Indep B' (pairVariables X' c)) (hFDivisibility : IsDeterminedBy X (pairVariables X' c)) (hVfImpl : IsDeterminedBy V (pairVariables B'' X'))
    (hWcImpl : Indep W c)
    {f x y z : A.M.F} (rEqZero : f.firstMoment = 0) (hx0 : x.firstMoment = 0) (hy0 : y.firstMoment = 0) (hz0Impl : z.firstMoment = 0)
    (hff : IsFixedByStabilizer W f) (hxf : IsFixedByStabilizer V x) (hyf : IsFixedByStabilizer X y) (hzf : IsFixedByStabilizer X' z)
    {ε o δ ℓ Λ T : ℝ} (hε : 0 ≤ ε) (ho : 0 ≤ o) (hΛ : 1 ≤ Λ) (hHc : H c ≤ T) (hTBound_11 : H B' ≤ T)
    (h1 : dist (f ⊞₂ entropyFiltration A.toGaussianGeometry B') (y ⊞₂ entropyFiltration A.toGaussianGeometry B') ≤ ε)
    (h2 : dist (f ⊞₂ entropyFiltration A.toGaussianGeometry r) (x ⊞₂ entropyFiltration A.toGaussianGeometry r) ≤ ε)
    (h3 : conePairing x (entropyFiltration A.toGaussianGeometry B'') ≤ o)
    (hC : dist (x ⊞₂ entropyFiltration A.toGaussianGeometry B'') (z ⊞₂ entropyFiltration A.toGaussianGeometry B'') ≤ δ)
    (hlowImpl : -ℓ ≤ conePairing f (entropyFiltration A.toGaussianGeometry (pairVariables B'' c))) :
    dist (y ⊞₂ entropyFiltration A.toGaussianGeometry c) (z ⊞₂ entropyFiltration A.toGaussianGeometry c) ≤
      δ + 2 * ε +
        √(2 * (2 * Λ * (o + ε * √(H (pairVariables r (pairVariables B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T +
          ε * √(H c))) +
        √(2 * (o + ε * √(H (pairVariables B'' c))) + 2 * ℓ) := by
  classical
  let eA : castAddSubmodule × elimZMod_3 × carrierInProof_27 × finiteSet_4 ≃ finiteSet_4 × ((elimZMod_3 × carrierInProof_27) × castAddSubmodule) :=
    { toFun := fun t => (t.2.2.2, ((t.2.1, t.2.2.1), t.1))
      invFun := fun s => (s.2.2, s.2.1.1, s.2.1.2, s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eB : castAddSubmodule × elimZMod_3 × carrierInProof_27 × finiteSet_4 ≃ ((elimZMod_3 × carrierInProof_27) × finiteSet_4) × castAddSubmodule :=
    { toFun := fun t => (((t.2.1, t.2.2.1), t.2.2.2), t.1)
      invFun := fun s => (s.2, s.1.1.1, s.1.1.2, s.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eCImpl : castAddSubmodule × elimZMod_3 × carrierInProof_27 × finiteSet_4 ≃ (elimZMod_3 × carrierInProof_27) × (castAddSubmodule × finiteSet_4) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eD : castAddSubmodule × elimZMod_3 × carrierInProof_27 × finiteSet_4 ≃ elimZMod_3 × ((castAddSubmodule × carrierInProof_27) × finiteSet_4) :=
    { toFun := fun t => (t.2.1, ((t.1, t.2.2.1), t.2.2.2))
      invFun := fun s => (s.2.1.1, s.1, s.2.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hSuppLogBound : IsUniformLocal (pairVariables c (pairVariables (pairVariables B'' X') r)) := submoduleIndep hU eA
  have hPolynomialIdentity_2 : IsUniformLocal (pairVariables (pairVariables (pairVariables B'' X') c) r) := submoduleIndep hU eB
  have boundInProof_9 : IsUniformLocal (pairVariables (pairVariables B'' X') (pairVariables r c)) := submoduleIndep hU eCImpl
  have hUD : IsUniformLocal (pairVariables B'' (pairVariables (pairVariables r X') c)) := submoduleIndep hU eD
  have LamAlgebraicNumbersCondition : Indep c (pairVariables (pairVariables B'' X') r) := (indepIff.1 hSuppLogBound).2.2
  have countInProof : Indep (pairVariables (pairVariables B'' X') c) r := (indepIff.1 hPolynomialIdentity_2).2.2
  have IndepConditionColIdentityCondition : Indep (pairVariables B'' X') (pairVariables r c) := (indepIff.1 boundInProof_9).2.2
  have IdealCondition : Indep B'' (pairVariables (pairVariables r X') c) := (indepIff.1 hUD).2.2
  have hBEqBy : IsDeterminedBy (pairVariables B'' c) (pairVariables (pairVariables B'' X') c) := by
    intro ω ω' h; simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have SubDegCondition : Indep r (pairVariables B'' c) := countInProof.symm.mono (submoduleInjectiveSubmodule _) hBEqBy
  have matrixFromBlocks : Indep c (pairVariables B'' X') := LamAlgebraicNumbersCondition.mono (submoduleInjectiveSubmodule _) (submoduleInjective _ _)
  have hIndepEqIdealCondition : Indep B'' c := IdealCondition.mono (submoduleInjectiveSubmodule _) (submoduleInjective_2 _ _)
  have hByIdentity_763 : IsDeterminedBy (pairVariables r c) (pairVariables (pairVariables r X') c) := by
    intro ω ω' h; simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have hIndepEqIdealCondition_2 : Indep B'' (pairVariables r c) := IdealCondition.mono (submoduleInjectiveSubmodule _) hByIdentity_763
  have OverCondition_2 : Indep (pairVariables X' c) B' := indepInProof_55.symm
  have countInProof_3 : Indep B' c := indepInProof_55.mono (submoduleInjectiveSubmodule _) (submoduleInjective_2 _ _)
  have hIndepEqMono_24 : Indep r c := SubDegCondition.mono (submoduleInjectiveSubmodule _) (submoduleInjective_2 _ _)
  have hLr : Loc r := countInProof.2.1
  have hLc : Loc c := LamAlgebraicNumbersCondition.1
  have hLocEqIdealCondition : Loc B'' := IdealCondition.1
  have hLocIdentity_39 : Loc B' := indepInProof_55.1
  have hLocIdentity_61 : Loc (pairVariables X' c) := indepInProof_55.2.1
  have hLocIdentity_68 : Loc (pairVariables (pairVariables B'' X') c) := countInProof.1
  have hLocIdentity_58 : Loc (pairVariables B'' X') := IndepConditionColIdentityCondition.1
  have hLocIdentity_72 : Loc (pairVariables r c) := IndepConditionColIdentityCondition.2.1
  have hLocEqLocGt : Loc (pairVariables B'' c) := AbsSubLeExpectEqSumDivCardTheory.locGt hLocEqIdealCondition hLc Prod.mk
  have hBaseChangeIdentity_2 : Loc (pairVariables r (pairVariables B'' c)) := AbsSubLeExpectEqSumDivCardTheory.locGt hLr hLocEqLocGt Prod.mk
  have hMatrixConditionIdentity_46 : IsPolarToInvariants (entropyFiltration A.toGaussianGeometry r) := matrixCondition hLr
  have hMatrixConditionIdentity_40 : IsPolarToInvariants (entropyFiltration A.toGaussianGeometry c) := matrixCondition hLc
  have hMatrixConditionIdentity_51 : IsPolarToInvariants (entropyFiltration A.toGaussianGeometry B'') := matrixCondition hLocEqIdealCondition
  have hMatrixConditionIdentity_31 : IsPolarToInvariants (entropyFiltration A.toGaussianGeometry B') := matrixCondition hLocIdentity_39
  have realInProof_41 : IsPolarToInvariants (entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) := matrixCondition hLocEqLocGt
  have hAbsNormMulFinprodFinitePlaceEqOne : IsPolarToInvariants (entropyFiltration A.toGaussianGeometry (pairVariables r c)) := matrixCondition hLocIdentity_72
  have hSubmoduleMatrixIdentity_65 : IsFixedByStabilizer r (entropyFiltration A.toGaussianGeometry r) := submoduleMatrix_3 hLr
  have hSubmoduleMatrixIdentity_97 : IsFixedByStabilizer c (entropyFiltration A.toGaussianGeometry c) := submoduleMatrix_3 hLc
  have hSubmoduleMatrixIdentity_93 : IsFixedByStabilizer B' (entropyFiltration A.toGaussianGeometry B') := submoduleMatrix_3 hLocIdentity_39
  have submoduleZMod_8 : IsFixedByStabilizer (pairVariables r c) (entropyFiltration A.toGaussianGeometry (pairVariables r c)) := submoduleMatrix_3 hLocIdentity_72
  have hSubmoduleMatrixEqMono_18 : IsFixedByStabilizer (pairVariables X' c) (entropyFiltration A.toGaussianGeometry c) := hSubmoduleMatrixIdentity_97.mono (submoduleInjective_2 _ _)
  have hSubmoduleMatrixIdentity_90 : IsFixedByStabilizer (pairVariables B'' X') (entropyFiltration A.toGaussianGeometry B'') := (submoduleMatrix_3 hLocEqIdealCondition).mono (submoduleInjective _ _)
  have hSubmoduleMatrixIdentity_74 : IsFixedByStabilizer (pairVariables (pairVariables B'' X') c) (entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) := (submoduleMatrix_3 hLocEqLocGt).mono hBEqBy
  have hBEqBy_3 : IsDeterminedBy V (pairVariables (pairVariables B'' X') c) := by
    intro ω ω' h; simp only [pairVariables, Prod.mk.injEq] at h; exact hVfImpl ω ω' (by simp only [pairVariables, Prod.mk.injEq]; exact h.1)
  have hSubmoduleMatrixEqMono_17 : IsFixedByStabilizer (pairVariables (pairVariables B'' X') c) x := hxf.mono hBEqBy_3
  have hSubmoduleMatrixEqMono_7 : IsFixedByStabilizer (pairVariables B'' X') x := hxf.mono hVfImpl
  have hSubmoduleMatrixEqMono_9 : IsFixedByStabilizer (pairVariables B'' X') z := hzf.mono (submoduleInjective_2 _ _)
  have hSubmoduleMatrixEqMono_8 : IsFixedByStabilizer (pairVariables X' c) y := hyf.mono hFDivisibility
  have hSubmoduleMatrixEqMono_19 : IsFixedByStabilizer (pairVariables X' c) z := hzf.mono (submoduleInjective _ _)
  have existsNumberFieldFinrank : IsPolarToInvariants f := matrixCondition_2 rEqZero
  have casesZero : IsPolarToInvariants x := matrixCondition_2 hx0
  have ny : IsPolarToInvariants y := matrixCondition_2 hy0
  have nz : IsPolarToInvariants z := matrixCondition_2 hz0Impl
  have hMatrixConditionIdentity_57 : IsPolarToInvariants (x ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) :=
    matrixCondition_2 (by rw [L2Filtration.addIdentity, hx0, realInProof_41.eNNRealLeBall, add_zero])
  have hMatrixConditionIdentity_36 : IsPolarToInvariants (x ⊞₂ entropyFiltration A.toGaussianGeometry B'') := matrixCondition_2 (by rw [L2Filtration.addIdentity, hx0, hMatrixConditionIdentity_51.eNNRealLeBall, add_zero])
  have hMatrixConditionIdentity_42 : IsPolarToInvariants (z ⊞₂ entropyFiltration A.toGaussianGeometry B'') := matrixCondition_2 (by rw [L2Filtration.addIdentity, hz0Impl, hMatrixConditionIdentity_51.eNNRealLeBall, add_zero])
  have hMatrixConditionIdentity_55 : IsPolarToInvariants (y ⊞₂ entropyFiltration A.toGaussianGeometry c) := matrixCondition_2 (by rw [L2Filtration.addIdentity, hy0, hMatrixConditionIdentity_40.eNNRealLeBall, add_zero])
  have valueNeZero_286 : IsPolarToInvariants (z ⊞₂ entropyFiltration A.toGaussianGeometry c) := matrixCondition_2 (by rw [L2Filtration.addIdentity, hz0Impl, hMatrixConditionIdentity_40.eNNRealLeBall, add_zero])
  have hG := entropyFiltration_pair_and_orthogonal_of_indep (W := A.toGaussianGeometry) hIndepEqIdealCondition
  have hFs := entropyFiltration_pair_and_orthogonal_of_indep (W := A.toGaussianGeometry) SubDegCondition
  have hMatrixIdentityIdentity_8 := entropyFiltration_pair_and_orthogonal_of_indep (W := A.toGaussianGeometry) countInProof_3
  have hKLeF := entropyFiltration_pair_and_orthogonal_of_indep (W := A.toGaussianGeometry) hIndepEqMono_24
  have h1s : IsDeterminedBy (pairVariables B' c) (pairVariables r (pairVariables B'' c)) := by
    intro ω ω' h
    have hc : c ω = c ω' := by simp only [pairVariables, Prod.mk.injEq] at h; exact h.2.2
    simp only [pairVariables, Prod.mk.injEq]; exact ⟨bInProof_4 ω ω' h, hc⟩
  have hbc : entropyFiltration A.toGaussianGeometry (pairVariables B' c) = entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c)) := leAntisymmSetoidBoundEq h1s bInProof_3
  have hByIdentity_853 : IsDeterminedBy (pairVariables c B') (pairVariables B' c) := by
    intro ω ω' h; simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have hByIdentity_751 : IsDeterminedBy (pairVariables B' c) (pairVariables c B') := by
    intro ω ω' h; simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have hCBound_2 : entropyFiltration A.toGaussianGeometry (pairVariables c B') = entropyFiltration A.toGaussianGeometry (pairVariables B' c) := leAntisymmSetoidBoundEq hByIdentity_853 hByIdentity_751
  have hs1 : IsDeterminedBy (pairVariables r (pairVariables B'' c)) (pairVariables B'' (pairVariables r c)) := by
    intro ω ω' h; simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have hs2Impl : IsDeterminedBy (pairVariables B'' (pairVariables r c)) (pairVariables r (pairVariables B'' c)) := by
    intro ω ω' h; simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have hBIdentity_3 : entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c)) =
      entropyFiltration A.toGaussianGeometry B'' ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r c) := by
    rw [leAntisymmSetoidBoundEq hs1 hs2Impl]; exact (entropyFiltration_pair_and_orthogonal_of_indep (W := A.toGaussianGeometry) hIndepEqIdealCondition_2).1
  have sqrtLog_7 : ∀ {Γ : Type} {Z : MixedSampleSpace → Γ}, Loc Z → radius (entropyFiltration A.toGaussianGeometry Z) = √(H Z) := by
    intro Γ Z hZImpl
    rw [← radius_sq_entropyFiltration_eq_entropy (W := A.toGaussianGeometry) hZImpl, Real.sqrt_sq (valueNonneg _)]
  have hMatrixIdentity_97 : conePairing (entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) (entropyFiltration A.toGaussianGeometry r) = H r :=
    conePairing_eq_entropy_of_isDeterminedBy hBaseChangeIdentity_2 (submoduleInjective _ _)
  have hMatrixBoundIdentity_3 := matrixBound (entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) f (entropyFiltration A.toGaussianGeometry r)
  have hAbsLeIdentity_8 := (abs_le.1 (matrixLeDist_2 (entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c)))
    (f ⊞₂ entropyFiltration A.toGaussianGeometry r) (x ⊞₂ entropyFiltration A.toGaussianGeometry r))).2
  have hMaxSynthPendingDepth := (distIdentity_2 (W := A.toGaussianGeometry) countInProof casesZero realInProof_41 hMatrixConditionIdentity_57 hSubmoduleMatrixEqMono_17 hSubmoduleMatrixIdentity_74 hSubmoduleMatrixIdentity_65 hSubmoduleMatrixIdentity_65).2.1
  have hMatrixEqMatrixIdentity : conePairing (entropyFiltration A.toGaussianGeometry r) (entropyFiltration A.toGaussianGeometry r) = H r := conePairing_eq_entropy_of_isDeterminedBy hLr (submoduleInjectiveSubmodule _)
  have hMatrixIdentity_200 : conePairing x (entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) = conePairing x (entropyFiltration A.toGaussianGeometry B'') := by
    rw [hG.1, matrixIdentity, boxMidIdentityEq, IndepIsDenseTheory.matrixIdentity_51 matrixFromBlocks hMatrixConditionIdentity_40 hSubmoduleMatrixIdentity_97 hSubmoduleMatrixIdentity_90 hSubmoduleMatrixEqMono_7, matrixIdentity]
  have hMatrixIdentity_127 : conePairing (entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) (x ⊞₂ entropyFiltration A.toGaussianGeometry r) =
      conePairing x (entropyFiltration A.toGaussianGeometry B'') + H r := by
    rw [hFs.1, boxMidIdentityEq, matrixIdentity, hMaxSynthPendingDepth, hMatrixEqMatrixIdentity, hMatrixIdentity_200]
  have hBDist : radius (entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) * dist (f ⊞₂ entropyFiltration A.toGaussianGeometry r)
      (x ⊞₂ entropyFiltration A.toGaussianGeometry r) ≤ √(H (pairVariables r (pairVariables B'' c))) * ε := by
    rw [sqrtLog_7 hBaseChangeIdentity_2]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have s4Impl : conePairing f (entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) ≤ o + ε * √(H (pairVariables r (pairVariables B'' c))) := by
    have c1 := matrixIdentity f (entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c)))
    have c2 := matrixIdentity (entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) (entropyFiltration A.toGaussianGeometry r)
    linarith
  have hAlgebraMapNeSubNeZero : conePairing f (entropyFiltration A.toGaussianGeometry c) = 0 := by
    have := IndepIsDenseTheory.matrixIdentity_51 hWcImpl.symm hMatrixConditionIdentity_40 hSubmoduleMatrixIdentity_97 (ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 W) hff
    rw [boxEqTop, matrixEqZero_2] at this
    rw [matrixIdentity]; exact this
  have heImpl : 0 ≤ o + ε * √(H (pairVariables r (pairVariables B'' c))) := by positivity
  have pairInProof_27 : conePairing f (entropyFiltration A.toGaussianGeometry (pairVariables c B')) ≤ o + ε * √(H (pairVariables r (pairVariables B'' c))) := by
    rw [hCBound_2, hbc]; exact s4Impl
  have hByIdentity_709 : IsDeterminedBy (pairVariables (pairVariables X' c) c) (pairVariables X' c) := by
    intro ω ω' h; simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2⟩, h.2⟩
  have cardGt := RationalPointInProof.matrixLeSqrt A (U := c) (V := B') (Z := pairVariables X' c) hLc hLocIdentity_39 hLocIdentity_61
    (countInProof_3.symm) (OverCondition_2.mono hByIdentity_709 (submoduleInjectiveSubmodule _)) rEqZero hy0 hSubmoduleMatrixEqMono_8 hΛ heImpl hHc hTBound_11 h1 pairInProof_27
    (by rw [hAlgebraMapNeSubNeZero]; linarith)
  have hideal := distLeMatrix_14 A countInProof_3 f
  have hMatrixIdentity_226 : conePairing (y ⊞₂ entropyFiltration A.toGaussianGeometry B') (entropyFiltration A.toGaussianGeometry c) = conePairing y (entropyFiltration A.toGaussianGeometry c) := by
    rw [boxMidIdentityEq]; exact IndepIsDenseTheory.matrixIdentity_51 indepInProof_55 hMatrixConditionIdentity_31 hSubmoduleMatrixIdentity_93 hSubmoduleMatrixEqMono_8 hSubmoduleMatrixEqMono_18
  have hAbsLeIdentity_10 := (abs_le.1 (matrixLeDist_2 (entropyFiltration A.toGaussianGeometry c)
    (f ⊞₂ entropyFiltration A.toGaussianGeometry B') (y ⊞₂ entropyFiltration A.toGaussianGeometry B'))).2
  have hDistBound_24 : radius (entropyFiltration A.toGaussianGeometry c) * dist (f ⊞₂ entropyFiltration A.toGaussianGeometry B') (y ⊞₂ entropyFiltration A.toGaussianGeometry B') ≤
      √(H c) * ε := by
    rw [sqrtLog_7 hLc]; exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have hDistBound_19 : dist ((f ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry c) (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' c)) ^ 2 ≤
      2 * (2 * Λ * (o + ε * √(H (pairVariables r (pairVariables B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T + ε * √(H c)) := by
    have c1 := matrixIdentity (entropyFiltration A.toGaussianGeometry c) (f ⊞₂ entropyFiltration A.toGaussianGeometry B')
    have c2 := matrixIdentity (entropyFiltration A.toGaussianGeometry c) (y ⊞₂ entropyFiltration A.toGaussianGeometry B')
    rw [hAlgebraMapNeSubNeZero] at hideal
    linarith
  have valueEqZero_18 := le_trans (le_abs_self _) (Real.abs_le_sqrt hDistBound_19)
  have hDistIdentityIdentity_11 := (distIdentity_2 (W := A.toGaussianGeometry) OverCondition_2 ny hMatrixConditionIdentity_40 hMatrixConditionIdentity_55 hSubmoduleMatrixEqMono_8 hSubmoduleMatrixEqMono_18 hSubmoduleMatrixIdentity_93 (ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 B')).2.2
  simp only [boxEqTop] at hDistIdentityIdentity_11
  have e6 : dist ((y ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry c)
      ((f ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry c) ≤ ε := by
    have := distBound (y ⊞₂ entropyFiltration A.toGaussianGeometry B') (entropyFiltration A.toGaussianGeometry c) (f ⊞₂ entropyFiltration A.toGaussianGeometry B')
      (entropyFiltration A.toGaussianGeometry c)
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact h1)
  have baseInProof_2 := distLeMatrix_14 A SubDegCondition f
  have hMatrixIdentity_191 : conePairing (x ⊞₂ entropyFiltration A.toGaussianGeometry r) (entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) =
      conePairing x (entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) := by
    rw [boxMidIdentityEq]; exact IndepIsDenseTheory.matrixIdentity_51 countInProof.symm hMatrixConditionIdentity_46 hSubmoduleMatrixIdentity_65 hSubmoduleMatrixEqMono_17 hSubmoduleMatrixIdentity_74
  have hAbsLeIdentity_12 := (abs_le.1 (matrixLeDist_2 (entropyFiltration A.toGaussianGeometry (pairVariables B'' c))
    (f ⊞₂ entropyFiltration A.toGaussianGeometry r) (x ⊞₂ entropyFiltration A.toGaussianGeometry r))).2
  have hBBound_17 : radius (entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) * dist (f ⊞₂ entropyFiltration A.toGaussianGeometry r) (x ⊞₂ entropyFiltration A.toGaussianGeometry r) ≤
      √(H (pairVariables B'' c)) * ε := by
    rw [sqrtLog_7 hLocEqLocGt]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have hDistB_2 : dist ((f ⊞₂ entropyFiltration A.toGaussianGeometry r) ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B'' c))
      (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) ^ 2 ≤ 2 * (o + ε * √(H (pairVariables B'' c))) + 2 * ℓ := by
    have c1 := matrixIdentity (entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) (f ⊞₂ entropyFiltration A.toGaussianGeometry r)
    have c2 := matrixIdentity (entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) (x ⊞₂ entropyFiltration A.toGaussianGeometry r)
    linarith
  have hPrimrecGtZip := le_trans (le_abs_self _) (Real.abs_le_sqrt hDistB_2)
  have e7Impl : dist ((f ⊞₂ entropyFiltration A.toGaussianGeometry r) ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B'' c))
      ((x ⊞₂ entropyFiltration A.toGaussianGeometry r) ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) ≤ ε := by
    have := distBound (f ⊞₂ entropyFiltration A.toGaussianGeometry r) (entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) (x ⊞₂ entropyFiltration A.toGaussianGeometry r)
      (entropyFiltration A.toGaussianGeometry (pairVariables B'' c))
    rw [dist_self, add_zero] at this
    exact this.trans h2
  have hBInProof_7 := distLeMatrix_14 A SubDegCondition x
  rw [hMatrixIdentity_191, sub_self] at hBInProof_7
  have hDistB : dist ((x ⊞₂ entropyFiltration A.toGaussianGeometry r) ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B'' c))
      (x ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) = 0 := by
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hBInProof_7 (sq_nonneg _))
  have hDistIdentityIdentity := (distIdentity_2 (W := A.toGaussianGeometry) IndepConditionColIdentityCondition casesZero hMatrixConditionIdentity_51 hMatrixConditionIdentity_36 hSubmoduleMatrixEqMono_7 hSubmoduleMatrixIdentity_90 (ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) submoduleZMod_8).2.2
  have hDistIdentityIdentity_10 := (distIdentity_2 (W := A.toGaussianGeometry) IndepConditionColIdentityCondition nz hMatrixConditionIdentity_51 hMatrixConditionIdentity_42 hSubmoduleMatrixEqMono_9 hSubmoduleMatrixIdentity_90 (ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) submoduleZMod_8).2.2
  simp only [boxEqTop, xIdentity] at hDistIdentityIdentity hDistIdentityIdentity_10
  have hDistEqBy_30 : dist (x ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) (z ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) ≤ δ := by
    rw [hBIdentity_3, hDistIdentityIdentity, hDistIdentityIdentity_10]
    have := distBound (x ⊞₂ entropyFiltration A.toGaussianGeometry B'') (entropyFiltration A.toGaussianGeometry (pairVariables r c)) (z ⊞₂ entropyFiltration A.toGaussianGeometry B'')
      (entropyFiltration A.toGaussianGeometry (pairVariables r c))
    rw [dist_self, add_zero] at this
    exact this.trans hC
  have hDistIdentityIdentity_6 := (distIdentity_2 (W := A.toGaussianGeometry) OverCondition_2 nz hMatrixConditionIdentity_40 valueNeZero_286 hSubmoduleMatrixEqMono_19 hSubmoduleMatrixEqMono_18 (ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 B') hSubmoduleMatrixIdentity_93).2.2
  simp only [boxEqTop, xIdentity] at hDistIdentityIdentity_6
  have hZBound_5 : z ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c)) = (z ⊞₂ entropyFiltration A.toGaussianGeometry c) ⊞₂ entropyFiltration A.toGaussianGeometry B' := by
    rw [← hbc, hMatrixIdentityIdentity_8.1, boxMidIdentityEq (entropyFiltration A.toGaussianGeometry B'), hDistIdentityIdentity_6]
  have hPowEqOne_4 := RationalPointInProof.distIdentity_73 A (X := pairVariables X' c) (c := B') hLocIdentity_61 hLocIdentity_39 OverCondition_2
    (by rw [L2Filtration.addIdentity, hy0, hMatrixConditionIdentity_40.eNNRealLeBall, add_zero]) (by rw [L2Filtration.addIdentity, hz0Impl, hMatrixConditionIdentity_40.eNNRealLeBall, add_zero])
    (ENNRealIsDenseTheory.submoduleMatrixGt hSubmoduleMatrixEqMono_8 hSubmoduleMatrixEqMono_18) (ENNRealIsDenseTheory.submoduleMatrixGt hSubmoduleMatrixEqMono_19 hSubmoduleMatrixEqMono_18) 1
  simp only [one_smul] at hPowEqOne_4
  rw [← hPowEqOne_4, ← hDistIdentityIdentity_11, ← hZBound_5]
  rw [hbc] at valueEqZero_18
  have t1 := dist_triangle ((y ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry c)
    ((f ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry c) (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c)))
  have t2 := dist_triangle (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c)))
    ((f ⊞₂ entropyFiltration A.toGaussianGeometry r) ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B'' c))
    ((x ⊞₂ entropyFiltration A.toGaussianGeometry r) ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B'' c))
  have t3Impl := dist_triangle ((x ⊞₂ entropyFiltration A.toGaussianGeometry r) ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B'' c))
    (x ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) (z ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c)))
  have univPiFinset := dist_triangle ((y ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry c)
    (f ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c))) ((x ⊞₂ entropyFiltration A.toGaussianGeometry r) ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B'' c))
  have ltOfLeOfNeSubAddCancel := dist_triangle ((y ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry c)
    ((x ⊞₂ entropyFiltration A.toGaussianGeometry r) ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B'' c)) (z ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables r (pairVariables B'' c)))
  rw [dist_comm] at hPrimrecGtZip
  linarith

end ArtinLSeries.MatrixDimDimData.SqrtSqBTheory
