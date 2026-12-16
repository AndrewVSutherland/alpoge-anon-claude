module

public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

theorem matrixBound_227 {u : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (hu : Eqv u)
    (spanUniv_33 : ∀ E, IsUniformLocal E → (u E).firstMoment = 0) (hN : ∀ E, IsUniformLocal E → IsPolarToInvariants (u E))
    (hfix : ∀ E, IsUniformLocal E → IsFixedByStabilizer E (u E)) {η : ℕ → ℝ → ℝ≥0} (hη : MeasurableCondition n η) {ρ : ℝ≥0}
    (hLe_114 : ∀ m μ, η m μ ≤ ρ) {δ : ℝ}
    (hshift : ∀ E D' : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (pairVariables E D') →
      dist (u E ⊞₂ spanRange S n η D') (u (fun o => E o - D' o) ⊞₂ spanRange S n η D') ≤ δ)
    {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) {Γ : Type} {V : MixedSampleSpace → Γ} (hV : Loc V) :
    conePairing (u E) (entropyFiltration W V) ≤ conePairing (spanRange S n η E) (entropyFiltration W V) + δ * radius (entropyFiltration W V) := by
  clear hu spanUniv_33
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have hEV : DependsOn (pairVariables E V) ((I₁ ∪ I₂ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    ExportDependsOnTheory.dependsOnInProof hI₁ hI₂
  obtain ⟨C, J, hDMemJ, hC, hMulEqMulLeMulOfNonnegRight⟩ := finsuppIdentity (ZMod (p ^ n)) (I₁ ∪ I₂)
  have hDependsOnEqMemUniv : DependsOn C (J : Set MixedAlphabetIndex) := ExportDependsOnTheory.dependsOnInProof_2 hMulEqMulLeMulOfNonnegRight
  have hIndepIdentity_11 : Indep C (pairVariables E V) := indepInProof hDependsOnEqMemUniv hEV hDMemJ.symm
  have hCE : Indep C E :=
    hIndepIdentity_11.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule C) (ExportDependsOnTheory.submoduleInjective E V)
  have hCV : Indep C V :=
    hIndepIdentity_11.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule C) (ExportDependsOnTheory.submoduleInjective_2 E V)
  have hIndepIffIdentity_7 : IsUniformLocal (pairVariables C E) := indepIff.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, hAEqAdd⟩ : ∃ A : MixedSampleSpace → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hMulLeExp_5 : IsUniformLocal (pairVariables A E) := by
    have h := IsUniformLocal.mvPolynomialDvdAeval hIndepIffIdentity_7 (fun e => Equiv.subLeft e)
    rw [hAEqAdd]
    simpa only [Equiv.subLeft_apply] using h
  have hEAImpl : IsUniformLocal (pairVariables E A) := hMulLeExp_5.swap
  have hAC : IsUniformLocal (pairVariables A C) := by
    have h := IsUniformLocal.addGt hIndepIffIdentity_7.swap (fun c => -c)
    rw [hAEqAdd]
    simpa only [sub_eq_add_neg] using h
  have hA : IsUniformLocal A := hAC.computableGt
  have hIndepIdentity_8 : Indep A C := hAC.pEqZero
  have hIndepIdentity_10 : Indep E C := hCE.symm
  have hSubIdentity_16 : (fun ω => E ω - A ω) = C := by
    funext ω
    rw [hAEqAdd]
    exact sub_sub_cancel (E ω) (C ω)
  have hAddIdentity_28 : (fun ω => A ω + id (C ω)) = E := by
    funext ω
    rw [hAEqAdd]
    exact sub_add_cancel (E ω) (C ω)
  have hSqrtEqMulLeMulOfNonnegLeft := spanRange_4 S hη
  have hMatrixConditionEqTop_2 : IsPolarToInvariants (spanRange S n η A) := hSqrtEqMulLeMulOfNonnegLeft.isCentered A hA
  have hSubmoduleMatrixEqEqv : IsFixedByStabilizer A (spanRange S n η A) := hSqrtEqMulLeMulOfNonnegLeft.eqv.aevalEqU hA
  have hMatrixConditionEqTop : IsPolarToInvariants (spanRange S n η E) := hSqrtEqMulLeMulOfNonnegLeft.isCentered E hE
  have hSubmoduleMatrixEqEqv_2 : IsFixedByStabilizer E (spanRange S n η E) := hSqrtEqMulLeMulOfNonnegLeft.eqv.aevalEqU hE
  have hFV : IsFixedByStabilizer V (entropyFiltration W V) := submoduleMatrix_3 ⟨I₂, hI₂⟩
  have hNCImpl : IsPolarToInvariants (u C) := hN C hC
  have hfC : IsFixedByStabilizer C (u C) := hfix C hC
  have hclosureImpl : IsFixedByStabilizer C (ρ • entropyFiltration W C) := ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hC.1) ρ
  have h1 : conePairing (u E) (entropyFiltration W V) ≤ conePairing (u E ⊞₂ spanRange S n η A) (entropyFiltration W V) := by
    have hb := RadialMetricAction.matrixBound (entropyFiltration W V) (u E) (spanRange S n η A)
    have hp := valuePos_11 S hη hA (u := entropyFiltration W V) (hFV.impMono ⟨I₂, hI₂⟩)
    rw [RadialMetricAction.matrixIdentity (entropyFiltration W V) (u E), RadialMetricAction.matrixIdentity (entropyFiltration W V) (spanRange S n η A),
      RadialMetricAction.matrixIdentity (entropyFiltration W V)] at hb
    linarith
  have h2 : conePairing (u E ⊞₂ spanRange S n η A) (entropyFiltration W V) ≤
      conePairing (u C ⊞₂ spanRange S n η A) (entropyFiltration W V) + δ * radius (entropyFiltration W V) := by
    have hd := hshift E A hEAImpl
    rw [hSubIdentity_16] at hd
    have hl := RadialMetricAction.matrixLeDist (entropyFiltration W V) (u E ⊞₂ spanRange S n η A) (u C ⊞₂ spanRange S n η A)
    rw [RadialMetricAction.matrixIdentity (entropyFiltration W V), RadialMetricAction.matrixIdentity (entropyFiltration W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd (RadialMetricAction.valueNonneg (entropyFiltration W V))
    linarith
  have h0 : conePairing (ρ • entropyFiltration W C) (entropyFiltration W V) = 0 :=
    matrixEqZero_3 hCV (IsPolarToInvariants.smul (matrixCondition hC.1) ρ) hclosureImpl hFV
  have h3 : conePairing (u C ⊞₂ spanRange S n η A) (entropyFiltration W V) ≤
      conePairing ((u C ⊞₂ spanRange S n η A) ⊞₂ ρ • entropyFiltration W C) (entropyFiltration W V) := by
    have hb := RadialMetricAction.matrixBound (entropyFiltration W V) (u C ⊞₂ spanRange S n η A) (ρ • entropyFiltration W C)
    rw [RadialMetricAction.matrixIdentity (entropyFiltration W V) (u C ⊞₂ spanRange S n η A), RadialMetricAction.matrixIdentity (entropyFiltration W V) (ρ • entropyFiltration W C),
      RadialMetricAction.matrixIdentity (entropyFiltration W V)] at hb
    linarith
  have e1 : (u C ⊞₂ spanRange S n η A) ⊞₂ ρ • entropyFiltration W C = u C ⊞₂ (spanRange S n η A ⊞₂ ρ • entropyFiltration W C) := by
    rw [RadialMetricAction.boxMidIdentityEq (u C) (spanRange S n η A), ← (distIdentity_3 hIndepIdentity_8 hMatrixConditionEqTop_2 hSubmoduleMatrixEqEqv hfC hclosureImpl).2]
    exact ENNRealIsDenseTheory.indepIndepGtEq hIndepIdentity_8 hMatrixConditionEqTop_2 hSubmoduleMatrixEqEqv hfC hclosureImpl
  have e2 : spanRange S n η A ⊞₂ ρ • entropyFiltration W C = spanRange S n η E ⊞₂ ρ • entropyFiltration W C := by
    have h := spanRangeIdentity_3 S id hη (fun μ _ => hLe_114 0 μ) hA hIndepIdentity_8
    rw [hAddIdentity_28] at h
    exact h.symm
  have e3Impl : u C ⊞₂ (spanRange S n η E ⊞₂ ρ • entropyFiltration W C) = spanRange S n η E ⊞₂ (u C ⊞₂ ρ • entropyFiltration W C) :=
    (ENNRealIsDenseTheory.indepIndepGtEq hIndepIdentity_10 hMatrixConditionEqTop hSubmoduleMatrixEqEqv_2 hfC hclosureImpl).symm
  have onePointZMod_41 : entropyFiltration W C = entropyFiltration W (submoduleSize J) :=
    (FamElimInrDepNilData.Is.top hMulEqMulLeMulOfNonnegRight).symm.trans
      (FamElimInrDepNilData.Is.top ((ExportDependsOnTheory.setoidIff).2 (setoidIdentity J)))
  have hX : IsPolarToInvariants (u C ⊞₂ ρ • entropyFiltration W C) := by
    have hk := RenamingDisjointCondition.comapBound (W := W) (hfC.renamingZIdentity hDependsOnEqMemUniv)
    have hSubmoduleSizeIdentity : SubmoduleMatrixSubmoduleSize_2 (entropyFiltration W (submoduleSize J)) :=
      ⟨J, (submoduleMatrix_3 (ExportDependsOnTheory.locSubmoduleSize J)).renamingZIdentity (ExportDependsOnTheory.dependsOnSubmoduleSize J)⟩
    have h := (matrixCondition_5 (submoduleSize_3 J) ⟨matrixCondition (ExportDependsOnTheory.locSubmoduleSize J), hSubmoduleSizeIdentity⟩
      ⟨UnionSdiffOfSubsetDisjointSdiffTheory.matrixCondition_11 J, ⟨J, UnionSdiffOfSubsetDisjointSdiffTheory.leTopMatrixCondition J⟩⟩ hNCImpl hk ρ).1
    rw [onePointZMod_41]
    exact h
  have hSubmoduleMatrixEqHclosure : IsFixedByStabilizer C (u C ⊞₂ ρ • entropyFiltration W C) := ENNRealIsDenseTheory.submoduleMatrixGt hfC hclosureImpl
  have h5 : conePairing (spanRange S n η E ⊞₂ (u C ⊞₂ ρ • entropyFiltration W C)) (entropyFiltration W V) = conePairing (spanRange S n η E) (entropyFiltration W V) := by
    rw [RadialMetricAction.boxMidIdentityEq]
    exact LevelLift.matrixIdentity_27 hIndepIdentity_11 hX hSubmoduleMatrixEqHclosure (hSubmoduleMatrixEqEqv_2.mono (ExportDependsOnTheory.submoduleInjective E V))
      (hFV.mono (ExportDependsOnTheory.submoduleInjective_2 E V))
  rw [e1, e2, e3Impl, h5] at h3
  linarith

theorem matrixBound_190 {ξ η : ℕ → ℝ → ℝ≥0} (hξ : MeasurableCondition n ξ) (hη : MeasurableCondition n η)
    (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) {Γ : Type} {V : MixedSampleSpace → Γ}
    (hV : Loc V) :
    conePairing (spanRange S n ξ E) (entropyFiltration W V) ≤ conePairing (spanRange S n η E) (entropyFiltration W V) := by
  obtain ⟨B, hB⟩ := hη.2.1
  have hL := toSubmoduleBound S hξ hη (fun i μ _ => hle i μ)
  have homogeneousInProof_2 := spanRange_4 S hξ
  have h := matrixBound_227 S homogeneousInProof_2.eqv (fun E' hEImpl => (homogeneousInProof_2.isCentered E' hEImpl).eNNRealLeBall) homogeneousInProof_2.isCentered
    (fun E' hEImpl => homogeneousInProof_2.eqv.aevalEqU hEImpl) hη hB (δ := 0) ?_ hE hV
  · simpa using h
  · intro E' D' hWittVectorGt
    have pairInProof_27 : IsUniformLocal (pairVariables (fun o => E' o - D' o) D') := by
      have h' := IsUniformLocal.addGt hWittVectorGt (fun d => -d)
      simpa only [sub_eq_add_neg] using h'
    have h' := hL _ _ pairInProof_27
    simp only [sub_add_cancel] at h'
    rw [h', dist_self]

end ArtinLSeries.MatrixDimDimData
