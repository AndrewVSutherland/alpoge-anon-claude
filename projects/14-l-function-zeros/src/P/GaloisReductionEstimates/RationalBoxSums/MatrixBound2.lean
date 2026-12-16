module

public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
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

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem artinLSeriesCutOutInWeightGt {F : MixedSampleSpace → σ → ZMod (p ^ n)} (hF : IsUniformLocal F) (α : σ) :
    IsUniformLocal fun ω => F ω α :=
  ((iffCardSubmoduleIndep (E := fun α ω => F ω α)).1 hF).1 α

theorem matrixBound_187 {s : ℕ → ℝ → ℝ≥0} (hs : MeasurableCondition n s) {u u₀ : (MixedSampleSpace → σ → ZMod (p ^ n)) → W.M.F}
    {δ δ₀ : ℝ} (hu : Eqv u) (hfix : ∀ E, IsUniformLocal E → IsFixedByStabilizer E (u E))
    (hle : DistSubmoduleCondition δ u fun E => lNeCard S n (fun _ => s) E)
    (minimalPeriodInProof : Eqv u₀) (hc₀ : ∀ E, IsUniformLocal E → polynomialIff (u₀ E) = 0) (hN₀ : ∀ E, IsUniformLocal E → IsPolarToInvariants (u₀ E))
    (hf₀ : ∀ E, IsUniformLocal E → IsFixedByStabilizer E (u₀ E)) (hd₀ : ∀ E, IsUniformLocal E → dist (u E) (u₀ E) ≤ δ₀)
    {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E) {Γ : Type} {V : MixedSampleSpace → Γ} (hV : Loc V) :
    conePairing (u E) (entropyFiltration W V) ≤ conePairing (lNeCard S n (fun _ => s) E) (entropyFiltration W V) + (δ + 3 * δ₀) * radius (entropyFiltration W V) := by
  clear hu hfix minimalPeriodInProof hc₀
  obtain ⟨ρ, hρ⟩ := hs.2.1
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have hDependsOnIdentity_16 : DependsOn (pairVariables E V) ((I₁ ∪ I₂ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    ExportDependsOnTheory.dependsOnInProof hI₁ hI₂
  obtain ⟨C, J, hDMemJ, hC, hMulEqMulLeMulOfNonnegRight⟩ := finsuppIdentity (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have hDependsOnEqMemUniv : DependsOn C (J : Set MixedAlphabetIndex) := ExportDependsOnTheory.dependsOnInProof_2 hMulEqMulLeMulOfNonnegRight
  have hIndepIdentity_11 : Indep C (pairVariables E V) := indepInProof hDependsOnEqMemUniv hDependsOnIdentity_16 hDMemJ.symm
  have hCE : Indep C E :=
    hIndepIdentity_11.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule C) (ExportDependsOnTheory.submoduleInjective E V)
  have hCV : Indep C V :=
    hIndepIdentity_11.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule C) (ExportDependsOnTheory.submoduleInjective_2 E V)
  have hIndepIffIdentity_7 : IsUniformLocal (pairVariables C E) := indepIff.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, hAEqAdd⟩ : ∃ A : MixedSampleSpace → σ → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : IsUniformLocal (pairVariables A C) := by
    have h := IsUniformLocal.addGt hIndepIffIdentity_7.swap (fun c => -c)
    rw [hAEqAdd]
    simpa only [sub_eq_add_neg] using h
  have hCA : IsUniformLocal (pairVariables C A) := hAC.swap
  have hA : IsUniformLocal A := hAC.computableGt
  have hIndepIdentity_8 : Indep A C := hAC.pEqZero
  have hIndepIdentity_10 : Indep E C := hCE.symm
  have hAddIdentity_28 : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [hAEqAdd]
    exact sub_add_cancel (E ω) (C ω)
  have hAddIdentity_189 : (fun ω => C ω + A ω) = E := by
    funext ω
    rw [hAEqAdd]
    exact add_sub_cancel (C ω) (E ω)
  have hB : ∀ _ : σ, MeasurableCondition n s := fun _ => hs
  have hNB := spanIdentityEqv S hB
  have hMatrixConditionEqTop_13 : IsPolarToInvariants (lNeCard S n (fun _ => s) A) := hNB.isCentered A hA
  have hSubmoduleMatrixIdentity_56 : IsFixedByStabilizer A (lNeCard S n (fun _ => s) A) := submoduleMatrix_15 S hB hA
  have hMatrixConditionEqTop_12 : IsPolarToInvariants (lNeCard S n (fun _ => s) E) := hNB.isCentered E hE
  have hSubmoduleMatrixIdentity_104 : IsFixedByStabilizer E (lNeCard S n (fun _ => s) E) := submoduleMatrix_15 S hB hE
  have hFV : IsFixedByStabilizer V (entropyFiltration W V) := submoduleMatrix_3 ⟨I₂, hI₂⟩
  have hNCImpl : IsPolarToInvariants (u₀ C) := hN₀ C hC
  have hfC : IsFixedByStabilizer C (u₀ C) := hf₀ C hC
  have hclosureImpl : IsFixedByStabilizer C (ρ • entropyFiltration W C) := ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hC.1) ρ
  have hδ₀ : 0 ≤ δ₀ := dist_nonneg.trans (hd₀ C hC)
  have hSupportIdentity_3 : 0 ≤ radius (entropyFiltration W V) := RadialMetricAction.valueNonneg (entropyFiltration W V)
  have hpos : 0 ≤ conePairing (lNeCard S n (fun _ => s) A) (entropyFiltration W V) := by
    rw [RadialMetricAction.matrixIdentity]
    show 0 ≤ conePairing (entropyFiltration W V) (boxSum Finset.univ fun α => spanRange S n s fun ω => A ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (matrixBound_2 (entropyFiltration W V) Finset.univ _)
    rw [RadialMetricAction.matrixIdentity]
    exact valuePos_11 S hs (artinLSeriesCutOutInWeightGt hA α) (hFV.impMono ⟨I₂, hI₂⟩)
  have h1 : conePairing (u E) (entropyFiltration W V) ≤ conePairing (u E ⊞₂ lNeCard S n (fun _ => s) A) (entropyFiltration W V) := by
    have hb := RadialMetricAction.matrixBound (entropyFiltration W V) (u E) (lNeCard S n (fun _ => s) A)
    rw [RadialMetricAction.matrixIdentity (entropyFiltration W V) (u E), RadialMetricAction.matrixIdentity (entropyFiltration W V) (lNeCard S n (fun _ => s) A),
      RadialMetricAction.matrixIdentity (entropyFiltration W V)] at hb
    linarith
  have h2 : conePairing (u E ⊞₂ lNeCard S n (fun _ => s) A) (entropyFiltration W V) ≤
      conePairing (u C ⊞₂ lNeCard S n (fun _ => s) A) (entropyFiltration W V) + δ * radius (entropyFiltration W V) := by
    have hd : dist (u E ⊞₂ lNeCard S n (fun _ => s) A) (u C ⊞₂ lNeCard S n (fun _ => s) A) ≤ δ := by
      have h := hle C A hCA
      rw [hAddIdentity_189] at h
      exact h
    have hl := RadialMetricAction.matrixLeDist (entropyFiltration W V) (u E ⊞₂ lNeCard S n (fun _ => s) A)
      (u C ⊞₂ lNeCard S n (fun _ => s) A)
    rw [RadialMetricAction.matrixIdentity (entropyFiltration W V), RadialMetricAction.matrixIdentity (entropyFiltration W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd hSupportIdentity_3
    linarith
  have h2' : conePairing (u C ⊞₂ lNeCard S n (fun _ => s) A) (entropyFiltration W V) ≤
      conePairing (u₀ C ⊞₂ lNeCard S n (fun _ => s) A) (entropyFiltration W V) + δ₀ * radius (entropyFiltration W V) := by
    have hd : dist (u C ⊞₂ lNeCard S n (fun _ => s) A) (u₀ C ⊞₂ lNeCard S n (fun _ => s) A) ≤ δ₀ := by
      have h := RadialMetricAction.distBound (u C) (lNeCard S n (fun _ => s) A) (u₀ C) (lNeCard S n (fun _ => s) A)
      rw [dist_self, add_zero] at h
      exact h.trans (hd₀ C hC)
    have hl := RadialMetricAction.matrixLeDist (entropyFiltration W V) (u C ⊞₂ lNeCard S n (fun _ => s) A)
      (u₀ C ⊞₂ lNeCard S n (fun _ => s) A)
    rw [RadialMetricAction.matrixIdentity (entropyFiltration W V), RadialMetricAction.matrixIdentity (entropyFiltration W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd hSupportIdentity_3
    linarith
  have h0 : conePairing (ρ • entropyFiltration W C) (entropyFiltration W V) = 0 :=
    matrixEqZero_3 hCV (IsPolarToInvariants.smul (matrixCondition hC.1) ρ) hclosureImpl hFV
  have h3 : conePairing (u₀ C ⊞₂ lNeCard S n (fun _ => s) A) (entropyFiltration W V) ≤
      conePairing ((u₀ C ⊞₂ lNeCard S n (fun _ => s) A) ⊞₂ ρ • entropyFiltration W C) (entropyFiltration W V) := by
    have hb := RadialMetricAction.matrixBound (entropyFiltration W V) (u₀ C ⊞₂ lNeCard S n (fun _ => s) A) (ρ • entropyFiltration W C)
    rw [RadialMetricAction.matrixIdentity (entropyFiltration W V) (u₀ C ⊞₂ lNeCard S n (fun _ => s) A), RadialMetricAction.matrixIdentity (entropyFiltration W V) (ρ • entropyFiltration W C),
      RadialMetricAction.matrixIdentity (entropyFiltration W V)] at hb
    linarith
  have e1 : (u₀ C ⊞₂ lNeCard S n (fun _ => s) A) ⊞₂ ρ • entropyFiltration W C =
      u₀ C ⊞₂ (lNeCard S n (fun _ => s) A ⊞₂ ρ • entropyFiltration W C) := by
    rw [RadialMetricAction.boxMidIdentityEq (u₀ C) (lNeCard S n (fun _ => s) A), ← (distIdentity_3 hIndepIdentity_8 hMatrixConditionEqTop_13 hSubmoduleMatrixIdentity_56 hfC hclosureImpl).2]
    exact ENNRealIsDenseTheory.indepIndepGtEq hIndepIdentity_8 hMatrixConditionEqTop_13 hSubmoduleMatrixIdentity_56 hfC hclosureImpl
  have e2 : lNeCard S n (fun _ => s) A ⊞₂ ρ • entropyFiltration W C = lNeCard S n (fun _ => s) E ⊞₂ ρ • entropyFiltration W C := by
    have h := hEAddMonoidHomGt S hB (fun _ μ _ => hρ 0 μ) A C hAC
    rw [hAddIdentity_28] at h
    exact h.symm
  have e3Impl : u₀ C ⊞₂ (lNeCard S n (fun _ => s) E ⊞₂ ρ • entropyFiltration W C) =
      lNeCard S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • entropyFiltration W C) :=
    (ENNRealIsDenseTheory.indepIndepGtEq hIndepIdentity_10 hMatrixConditionEqTop_12 hSubmoduleMatrixIdentity_104 hfC hclosureImpl).symm
  have onePointZMod_41 : entropyFiltration W C = entropyFiltration W (submoduleSize J) :=
    (FamElimInrDepNilData.Is.top hMulEqMulLeMulOfNonnegRight).symm.trans
      (FamElimInrDepNilData.Is.top ((ExportDependsOnTheory.setoidIff).2 (setoidIdentity J)))
  have hX : IsPolarToInvariants (u₀ C ⊞₂ ρ • entropyFiltration W C) := by
    have hk := RenamingDisjointCondition.comapBound (W := W) (hfC.renamingZIdentity hDependsOnEqMemUniv)
    have hSubmoduleSizeIdentity : SubmoduleMatrixSubmoduleSize_2 (entropyFiltration W (submoduleSize J)) :=
      ⟨J, (submoduleMatrix_3 (ExportDependsOnTheory.locSubmoduleSize J)).renamingZIdentity (ExportDependsOnTheory.dependsOnSubmoduleSize J)⟩
    have h := (matrixCondition_5 (submoduleSize_3 J) ⟨matrixCondition (ExportDependsOnTheory.locSubmoduleSize J), hSubmoduleSizeIdentity⟩
      ⟨UnionSdiffOfSubsetDisjointSdiffTheory.matrixCondition_11 J, ⟨J, UnionSdiffOfSubsetDisjointSdiffTheory.leTopMatrixCondition J⟩⟩ hNCImpl hk ρ).1
    rw [onePointZMod_41]
    exact h
  have hSubmoduleMatrixEqHclosure : IsFixedByStabilizer C (u₀ C ⊞₂ ρ • entropyFiltration W C) := ENNRealIsDenseTheory.submoduleMatrixGt hfC hclosureImpl
  have h5 : conePairing (lNeCard S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • entropyFiltration W C)) (entropyFiltration W V) =
      conePairing (lNeCard S n (fun _ => s) E) (entropyFiltration W V) := by
    rw [RadialMetricAction.boxMidIdentityEq]
    exact LevelLift.matrixIdentity_27 hIndepIdentity_11 hX hSubmoduleMatrixEqHclosure (hSubmoduleMatrixIdentity_104.mono (ExportDependsOnTheory.submoduleInjective E V))
      (hFV.mono (ExportDependsOnTheory.submoduleInjective_2 E V))
  rw [e1, e2, e3Impl, h5] at h3
  have hprodImpl : 0 ≤ δ₀ * radius (entropyFiltration W V) := mul_nonneg hδ₀ hSupportIdentity_3
  have hsplit : (δ + 3 * δ₀) * radius (entropyFiltration W V) = δ * radius (entropyFiltration W V) + δ₀ * radius (entropyFiltration W V) + 2 * (δ₀ * radius (entropyFiltration W V)) := by
    ring
  rw [hsplit]
  linarith

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102
