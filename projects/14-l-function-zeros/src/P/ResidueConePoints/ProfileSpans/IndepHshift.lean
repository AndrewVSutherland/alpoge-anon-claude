module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileSpans.SumLeMatrix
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

namespace ArtinLSeries.IndicatorProfiles.ColIdentityBallData

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem matrixBound_244 {u : (MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) → W.M.F}
    (hN : ∀ E, IsUniformLocal E → IsPolarToInvariants (u E)) (hfix : ∀ E, IsUniformLocal E → IsFixedByStabilizer E (u E)) {η : ℕ → ℝ → ℝ≥0}
    (hη : MeasurableCondition n η) {ρ : ℝ≥0} (hLe_114 : ∀ m μ, η m μ ≤ ρ)
    (hshift : ∀ E D' : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), IsUniformLocal (pairVariables E D') →
      u E ⊞₂ lNeCard S n (fun _ => η) D' = u (fun o => E o - D' o) ⊞₂ lNeCard S n (fun _ => η) D')
    {E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hE : IsUniformLocal E) {Γ : Type} {V : MixedSampleSpace → Γ} (hV : Loc V)
    {Y : W.M.F} (hY : IsFixedByStabilizer V Y) :
    conePairing (u E) Y ≤ conePairing (lNeCard S n (fun _ => η) E) Y := by
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have hEV : DependsOn (pairVariables E V) ((I₁ ∪ I₂ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    ExportDependsOnTheory.dependsOnInProof hI₁ hI₂
  obtain ⟨C, J, hDMemJ, hC, hMulEqMulLeMulOfNonnegRight⟩ := finsuppIdentity (Fin (r + 1) → ZMod (p ^ n)) (I₁ ∪ I₂)
  have hDependsOnEqMemUniv : DependsOn C (J : Set MixedAlphabetIndex) := ExportDependsOnTheory.dependsOnInProof_2 hMulEqMulLeMulOfNonnegRight
  have hIndepIdentity_11 : Indep C (pairVariables E V) := indepInProof hDependsOnEqMemUniv hEV hDMemJ.symm
  have hCE : Indep C E :=
    hIndepIdentity_11.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule C) (ExportDependsOnTheory.submoduleInjective E V)
  have hCV : Indep C V :=
    hIndepIdentity_11.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule C) (ExportDependsOnTheory.submoduleInjective_2 E V)
  have hIndepIffIdentity_7 : IsUniformLocal (pairVariables C E) := indepIff.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, hAEqAdd⟩ : ∃ A : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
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
  have hAddIdentity_28 : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [hAEqAdd]
    exact sub_add_cancel (E ω) (C ω)
  have hSqrtEqMulLeMulOfNonnegLeft := spanIdentityEqv S (fun _ : Fin (r + 1) => hη)
  have hMatrixConditionEqTop_2 : IsPolarToInvariants (lNeCard S n (fun _ => η) A) := hSqrtEqMulLeMulOfNonnegLeft.isCentered A hA
  have hSubmoduleMatrixEqEqv : IsFixedByStabilizer A (lNeCard S n (fun _ => η) A) := hSqrtEqMulLeMulOfNonnegLeft.eqv.aevalEqU hA
  have hMatrixConditionEqTop : IsPolarToInvariants (lNeCard S n (fun _ => η) E) := hSqrtEqMulLeMulOfNonnegLeft.isCentered E hE
  have hSubmoduleMatrixEqEqv_2 : IsFixedByStabilizer E (lNeCard S n (fun _ => η) E) := hSqrtEqMulLeMulOfNonnegLeft.eqv.aevalEqU hE
  have hNCImpl : IsPolarToInvariants (u C) := hN C hC
  have hfC : IsFixedByStabilizer C (u C) := hfix C hC
  have hclosureImpl : IsFixedByStabilizer C (ρ • entropyFiltration W C) := ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hC.1) ρ
  have hPowEqDrop : ∀ α, IsUniformLocal fun ω => A ω α :=
    fun α => ((iffCardSubmoduleIndep (E := fun α ω => A ω α)).1 hA).1 α
  have hpos : 0 ≤ conePairing (lNeCard S n (fun _ => η) A) Y := by
    rw [RadialMetricAction.matrixIdentity]
    refine le_trans ?_ (matrixBound_2 _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [RadialMetricAction.matrixIdentity]
    exact valuePos_11 S hη (hPowEqDrop α) (hY.impMono ⟨I₂, hI₂⟩)
  have h1 : conePairing (u E) Y ≤ conePairing (u E ⊞₂ lNeCard S n (fun _ => η) A) Y := by
    have hb := RadialMetricAction.matrixBound Y (u E) (lNeCard S n (fun _ => η) A)
    rw [RadialMetricAction.matrixIdentity Y (u E), RadialMetricAction.matrixIdentity Y (lNeCard S n (fun _ => η) A), RadialMetricAction.matrixIdentity Y] at hb
    linarith
  have h2 : u E ⊞₂ lNeCard S n (fun _ => η) A = u C ⊞₂ lNeCard S n (fun _ => η) A := by
    have hd := hshift E A hEAImpl
    rw [hSubIdentity_16] at hd
    exact hd
  have h3 : conePairing (u C ⊞₂ lNeCard S n (fun _ => η) A) Y ≤
      conePairing ((u C ⊞₂ lNeCard S n (fun _ => η) A) ⊞₂ ρ • entropyFiltration W C) Y := by
    have hb := RadialMetricAction.matrixBound Y (u C ⊞₂ lNeCard S n (fun _ => η) A) (ρ • entropyFiltration W C)
    have h0 : conePairing (ρ • entropyFiltration W C) Y = 0 := matrixEqZero_3 hCV (IsPolarToInvariants.smul (matrixCondition hC.1) ρ) hclosureImpl hY
    rw [RadialMetricAction.matrixIdentity Y (u C ⊞₂ lNeCard S n (fun _ => η) A), RadialMetricAction.matrixIdentity Y (ρ • entropyFiltration W C),
      RadialMetricAction.matrixIdentity Y] at hb
    linarith
  have e1 : (u C ⊞₂ lNeCard S n (fun _ => η) A) ⊞₂ ρ • entropyFiltration W C =
      u C ⊞₂ (lNeCard S n (fun _ => η) A ⊞₂ ρ • entropyFiltration W C) := by
    rw [RadialMetricAction.boxMidIdentityEq (u C) (lNeCard S n (fun _ => η) A), ← (distIdentity_3 hIndepIdentity_8 hMatrixConditionEqTop_2 hSubmoduleMatrixEqEqv hfC hclosureImpl).2]
    exact ENNRealIsDenseTheory.indepIndepGtEq hIndepIdentity_8 hMatrixConditionEqTop_2 hSubmoduleMatrixEqEqv hfC hclosureImpl
  have e2 : lNeCard S n (fun _ => η) A ⊞₂ ρ • entropyFiltration W C = lNeCard S n (fun _ => η) E ⊞₂ ρ • entropyFiltration W C := by
    have h := hEAddMonoidHomGt S (fun _ : Fin (r + 1) => hη) (fun _ μ _ => hLe_114 0 μ) A C hAC
    rw [hAddIdentity_28] at h
    exact h.symm
  have e3Impl : u C ⊞₂ (lNeCard S n (fun _ => η) E ⊞₂ ρ • entropyFiltration W C) =
      lNeCard S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • entropyFiltration W C) :=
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
  have h5 : conePairing (lNeCard S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • entropyFiltration W C)) Y = conePairing (lNeCard S n (fun _ => η) E) Y := by
    rw [RadialMetricAction.boxMidIdentityEq]
    exact LevelLift.matrixIdentity_27 hIndepIdentity_11 hX hSubmoduleMatrixEqHclosure (hSubmoduleMatrixEqEqv_2.mono (ExportDependsOnTheory.submoduleInjective E V))
      (hY.mono (ExportDependsOnTheory.submoduleInjective_2 E V))
  rw [e1, e2, e3Impl, h5] at h3
  rw [h2] at h1
  linarith

def zMod_69 (s : ZMod (p ^ n)) : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) where
  toFun := aevalIdentity_6 s
  invFun := aevalIdentity_6 (-s)
  left_inv x := by
    simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, neg_add_cancel, matrixEqOne_7, Matrix.one_mulVec]
  right_inv x := by
    simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, add_neg_cancel, matrixEqOne_7, Matrix.one_mulVec]

theorem swapGt_2 (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)))
    {E E' : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal (pairVariables (fun ω => e (E ω)) fun ω => e (E' ω)) := by
  have h1 := IsUniformLocal.mvPolynomialDvdAeval h (fun _ => e)
  have h2 := IsUniformLocal.mvPolynomialDvdAeval h1.swap (fun _ => e)
  exact h2.swap

theorem coneRevIdentity_3 {t : FinSignTypeAttributeData r} (ht : MeasurableConditionCondition n t) {η : ℕ → ℝ → ℝ≥0} (hη : MeasurableCondition n η)
    (hle : ∀ i m μ, t i m μ ≤ η m μ) (v : SpecAlgebraicClosureCarrier) (E D' : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n))
    (hWittVectorGt : IsUniformLocal (pairVariables E D')) :
    coneRev S n t E v ⊞₂ lNeCard S n (fun _ => η) D' =
      coneRev S n t (fun o => E o - D' o) v ⊞₂ lNeCard S n (fun _ => η) D' := by
  have pairInProof_27 : IsUniformLocal (pairVariables (fun o => E o - D' o) D') := by
    have h' := IsUniformLocal.addGt hWittVectorGt (fun d => -d)
    simpa only [sub_eq_add_neg] using h'
  have hD : IsUniformLocal D' := pairInProof_27.swap.computableGt
  cases v with
  | none =>
    have hL := towerBoundInProof_3 S (A := t ∘ Fin.rev) (B := fun _ => η) (fun i => ht _) (fun _ => hη)
      (fun α i μ _ => hle _ i μ) _ _ pairInProof_27
    simp only [sub_add_cancel] at hL
    simp only [coneRev, coneRev_2]
    exact hL
  | some v =>
    have hSubBound_2 : MeasurableConditionCondition n (fun _ : Fin (r + 1) => η) := fun _ => hη
    have hc := coneIdentity_7 S hSubBound_2 (fun _ => rfl) hD (some v)
    have hp := swapGt_2 (zMod_69 (r := r) (v : ZMod (p ^ n))) pairInProof_27
    have hL := towerBoundInProof_3 S (A := t) (B := fun _ => η) ht (fun _ => hη) (fun α i μ _ => hle α i μ) _ _ hp
    simp only [zMod_69, Equiv.coe_fn_mk, aevalIdentity_6, ← Matrix.mulVec_add, sub_add_cancel] at hL
    simp only [coneRev, coneAevalIdentity, aevalIdentity_6] at hc ⊢
    rw [← hc]
    exact hL

theorem matrixBound_119 (hZImpl : IsUniformLocal Z) {t : FinSignTypeAttributeData r} (ht : MeasurableConditionCondition n t) {η : ℕ → ℝ → ℝ≥0}
    (hη : ZeroFreeHalfPlane.MeasurableCondition n η) (hle : ∀ i m μ, t i m μ ≤ η m μ) (u : SpecAlgebraicClosureCarrier) {Γ : Type} {V : MixedSampleSpace → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : IsFixedByStabilizer V Y) :
    conePairing (coneRev S n t Z u) Y ≤ conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n (fun _ => η) Z) Y := by
  obtain ⟨ρ, hρ⟩ := hη.2.1
  exact matrixBound_244 S (u := fun E => coneRev S n t E u) (fun E hE => matrixCondition_10 S ht hE u)
    (fun E hE => submoduleMatrix_22 S ht hE u) hη hρ (coneRevIdentity_3 S ht hη hle u) hZImpl hV hY

end ArtinLSeries.IndicatorProfiles.ColIdentityBallData
