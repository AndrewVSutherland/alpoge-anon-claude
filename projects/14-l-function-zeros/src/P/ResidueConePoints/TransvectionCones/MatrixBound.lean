module

public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.ResidueConePoints.TransvectionCones.TransvectionCone
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.BoxTileEstimates.RationalApproximation.MatrixBound3
public import P.BoxTileEstimates.RationalApproximation.ZModLeCard
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModNeSubmodule

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

section CharP

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem artinLSeriesGt_2 {F : MixedSampleSpace → σ → ZMod (p ^ n)} (hF : IsUniformLocal F) (α : σ) : IsUniformLocal fun ω => F ω α :=
  ((iffCardSubmoduleIndep (E := fun α ω => F ω α)).1 hF).1 α

private theorem matrixBound_242 {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α))
    (hB : ∀ α, MeasurableCondition n (B α)) (hle : ∀ α m μ, A α m μ ≤ B α m μ) {F : MixedSampleSpace → σ → ZMod (p ^ n)}
    (hF : IsUniformLocal F) {Γ : Type} {V : MixedSampleSpace → Γ} (hV : Loc V) :
    conePairing (lNeCard S n A F) (entropyFiltration W V) ≤ conePairing (lNeCard S n B F) (entropyFiltration W V) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ α m μ, B α m μ ≤ ρ := by
    choose b hb using fun α => (hB α).2.1
    exact ⟨∑ α, b α, fun α m μ =>
      (hb α m μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  obtain ⟨I₁, hI₁⟩ := hF.1
  obtain ⟨I₂, hI₂⟩ := hV
  have hDependsOnIdentity_5 : DependsOn (pairVariables F V) ((I₁ ∪ I₂ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    ExportDependsOnTheory.dependsOnInProof hI₁ hI₂
  obtain ⟨C, J, hDMemJ, hC, hMulEqMulLeMulOfNonnegRight⟩ := finsuppIdentity (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have hDependsOnEqMemUniv : DependsOn C (J : Set MixedAlphabetIndex) := ExportDependsOnTheory.dependsOnInProof_2 hMulEqMulLeMulOfNonnegRight
  have hIndepIdentity_157 : Indep C (pairVariables F V) := indepInProof hDependsOnEqMemUniv hDependsOnIdentity_5 hDMemJ.symm
  have hCF : Indep C F :=
    hIndepIdentity_157.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule C) (ExportDependsOnTheory.submoduleInjective F V)
  have hCV : Indep C V :=
    hIndepIdentity_157.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule C) (ExportDependsOnTheory.submoduleInjective_2 F V)
  have hIndepIffIdentity_27 : IsUniformLocal (pairVariables C F) := indepIff.2 ⟨hC, hF, hCF⟩
  obtain ⟨G, hGdef⟩ : ∃ G : MixedSampleSpace → σ → ZMod (p ^ n), G = fun ω => F ω - C ω := ⟨_, rfl⟩
  have conjInProof : IsUniformLocal (pairVariables G C) := by
    have h := IsUniformLocal.addGt hIndepIffIdentity_27.swap (fun c => -c)
    rw [hGdef]
    simpa only [sub_eq_add_neg] using h
  have inclInProof_2 : IsUniformLocal (pairVariables C G) := conjInProof.swap
  have hG : IsUniformLocal G := conjInProof.computableGt
  have hIndepIdentity_132 : Indep G C := conjInProof.pEqZero
  have hIndepIdentity_146 : Indep F C := hCF.symm
  have hAddIdentity_393 : (fun ω => G ω + C ω) = F := by
    funext ω
    rw [hGdef]
    exact sub_add_cancel (F ω) (C ω)
  have hAddIdentity_429 : (fun ω => C ω + G ω) = F := by
    funext ω
    rw [hGdef]
    exact add_sub_cancel (C ω) (F ω)
  have hNoetherian := spanIdentityEqv S hA
  have hNB := spanIdentityEqv S hB
  have hMatrixConditionEqTop_11 : IsPolarToInvariants (lNeCard S n B G) := hNB.isCentered G hG
  have hSubmoduleMatrixIdentity_128 : IsFixedByStabilizer G (lNeCard S n B G) := submoduleMatrix_15 S hB hG
  have hMatrixConditionEqTop_8 : IsPolarToInvariants (lNeCard S n B F) := hNB.isCentered F hF
  have hSubmoduleMatrixIdentity_103 : IsFixedByStabilizer F (lNeCard S n B F) := submoduleMatrix_15 S hB hF
  have hFV : IsFixedByStabilizer V (entropyFiltration W V) := submoduleMatrix_3 ⟨I₂, hI₂⟩
  have hNCImpl : IsPolarToInvariants (lNeCard S n A C) := hNoetherian.isCentered C hC
  have hfC : IsFixedByStabilizer C (lNeCard S n A C) := submoduleMatrix_15 S hA hC
  have hclosureImpl : IsFixedByStabilizer C (ρ • entropyFiltration W C) := ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hC.1) ρ
  have hpos : 0 ≤ conePairing (lNeCard S n B G) (entropyFiltration W V) := by
    rw [RadialMetricAction.matrixIdentity]
    show 0 ≤ conePairing (entropyFiltration W V) (boxSum Finset.univ fun α => spanRange S n (B α) fun ω => G ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (matrixBound_2 (entropyFiltration W V) Finset.univ _)
    rw [RadialMetricAction.matrixIdentity]
    exact valuePos_11 S (hB α) (artinLSeriesGt_2 hG α) (hFV.impMono ⟨I₂, hI₂⟩)
  have h1 : conePairing (lNeCard S n A F) (entropyFiltration W V) ≤ conePairing (lNeCard S n A F ⊞₂ lNeCard S n B G) (entropyFiltration W V) := by
    have hb := RadialMetricAction.matrixBound (entropyFiltration W V) (lNeCard S n A F) (lNeCard S n B G)
    rw [RadialMetricAction.matrixIdentity (entropyFiltration W V) (lNeCard S n A F), RadialMetricAction.matrixIdentity (entropyFiltration W V) (lNeCard S n B G),
      RadialMetricAction.matrixIdentity (entropyFiltration W V)] at hb
    linarith
  have h2 : lNeCard S n A F ⊞₂ lNeCard S n B G = lNeCard S n A C ⊞₂ lNeCard S n B G := by
    have h := towerBoundInProof_3 S hA hB (fun α i μ _ => hle α i μ) C G inclInProof_2
    rw [hAddIdentity_429] at h
    exact h
  have h0 : conePairing (ρ • entropyFiltration W C) (entropyFiltration W V) = 0 :=
    matrixEqZero_3 hCV (IsPolarToInvariants.smul (matrixCondition hC.1) ρ) hclosureImpl hFV
  have h3 : conePairing (lNeCard S n A C ⊞₂ lNeCard S n B G) (entropyFiltration W V) ≤
      conePairing ((lNeCard S n A C ⊞₂ lNeCard S n B G) ⊞₂ ρ • entropyFiltration W C) (entropyFiltration W V) := by
    have hb := RadialMetricAction.matrixBound (entropyFiltration W V) (lNeCard S n A C ⊞₂ lNeCard S n B G) (ρ • entropyFiltration W C)
    rw [RadialMetricAction.matrixIdentity (entropyFiltration W V) (lNeCard S n A C ⊞₂ lNeCard S n B G), RadialMetricAction.matrixIdentity (entropyFiltration W V) (ρ • entropyFiltration W C),
      RadialMetricAction.matrixIdentity (entropyFiltration W V)] at hb
    linarith
  have e1 : (lNeCard S n A C ⊞₂ lNeCard S n B G) ⊞₂ ρ • entropyFiltration W C =
      lNeCard S n A C ⊞₂ (lNeCard S n B G ⊞₂ ρ • entropyFiltration W C) := by
    rw [RadialMetricAction.boxMidIdentityEq (lNeCard S n A C) (lNeCard S n B G), ← (distIdentity_3 hIndepIdentity_132 hMatrixConditionEqTop_11 hSubmoduleMatrixIdentity_128 hfC hclosureImpl).2]
    exact ENNRealIsDenseTheory.indepIndepGtEq hIndepIdentity_132 hMatrixConditionEqTop_11 hSubmoduleMatrixIdentity_128 hfC hclosureImpl
  have e2 : lNeCard S n B G ⊞₂ ρ • entropyFiltration W C = lNeCard S n B F ⊞₂ ρ • entropyFiltration W C := by
    have h := hEAddMonoidHomGt S hB (fun α μ _ => hρ α 0 μ) G C conjInProof
    rw [hAddIdentity_393] at h
    exact h.symm
  have e3Impl : lNeCard S n A C ⊞₂ (lNeCard S n B F ⊞₂ ρ • entropyFiltration W C) =
      lNeCard S n B F ⊞₂ (lNeCard S n A C ⊞₂ ρ • entropyFiltration W C) :=
    (ENNRealIsDenseTheory.indepIndepGtEq hIndepIdentity_146 hMatrixConditionEqTop_8 hSubmoduleMatrixIdentity_103 hfC hclosureImpl).symm
  have onePointZMod_41 : entropyFiltration W C = entropyFiltration W (submoduleSize J) :=
    (FamElimInrDepNilData.Is.top hMulEqMulLeMulOfNonnegRight).symm.trans
      (FamElimInrDepNilData.Is.top ((ExportDependsOnTheory.setoidIff).2 (setoidIdentity J)))
  have hX : IsPolarToInvariants (lNeCard S n A C ⊞₂ ρ • entropyFiltration W C) := by
    have hk := RenamingDisjointCondition.comapBound (W := W) (hfC.renamingZIdentity hDependsOnEqMemUniv)
    have hSubmoduleSizeIdentity : SubmoduleMatrixSubmoduleSize_2 (entropyFiltration W (submoduleSize J)) :=
      ⟨J, (submoduleMatrix_3 (ExportDependsOnTheory.locSubmoduleSize J)).renamingZIdentity (ExportDependsOnTheory.dependsOnSubmoduleSize J)⟩
    have h := (matrixCondition_5 (submoduleSize_3 J) ⟨matrixCondition (ExportDependsOnTheory.locSubmoduleSize J), hSubmoduleSizeIdentity⟩
      ⟨UnionSdiffOfSubsetDisjointSdiffTheory.matrixCondition_11 J, ⟨J, UnionSdiffOfSubsetDisjointSdiffTheory.leTopMatrixCondition J⟩⟩ hNCImpl hk ρ).1
    rw [onePointZMod_41]
    exact h
  have hSubmoduleMatrixEqHclosure : IsFixedByStabilizer C (lNeCard S n A C ⊞₂ ρ • entropyFiltration W C) := ENNRealIsDenseTheory.submoduleMatrixGt hfC hclosureImpl
  have h5 : conePairing (lNeCard S n B F ⊞₂ (lNeCard S n A C ⊞₂ ρ • entropyFiltration W C)) (entropyFiltration W V) = conePairing (lNeCard S n B F) (entropyFiltration W V) := by
    rw [RadialMetricAction.boxMidIdentityEq]
    exact LevelLift.matrixIdentity_27 hIndepIdentity_157 hX hSubmoduleMatrixEqHclosure (hSubmoduleMatrixIdentity_103.mono (ExportDependsOnTheory.submoduleInjective F V))
      (hFV.mono (ExportDependsOnTheory.submoduleInjective_2 F V))
  rw [e1, e2, e3Impl, h5] at h3
  rw [h2] at h1
  linarith

theorem zModLeMatrix_6 {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α))
    (hs : MeasurableCondition n s) (hle : ∀ α m μ, a α m μ ≤ s m μ) (g : Matrix σ σ ℤ)
    (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E) {Γ : Type}
    {V : MixedSampleSpace → Γ} (hV : Loc V) :
    conePairing (lNeCard S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (entropyFiltration W V) ≤
      conePairing (lNeCard S n (fun _ => s) E) (entropyFiltration W V) := by
  have hdetImpl : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have hZModEqBy_6 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [hdetImpl, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  have boundedDegree_139 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))) := (Matrix.isUnit_iff_isUnit_det _).2 hZModEqBy_6
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hZModEqBy_6]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hZModEqBy_6] }
  have hgEImpl : IsUniformLocal fun ω => e (E ω) := hE.comp (uniqueApplySymmApply e)
  have hZMod_17 : ∀ v : σ → ZMod (p ^ n),
      ArtinLSeries.GaloisConjugateShifts.transvectionInProof_5 (fun x : Unit × σ => x.2) (boundedDegree_139.unit : Matrix σ σ (ZMod (p ^ n))) v =
        g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v := by
    intro v
    funext t
    simp only [ArtinLSeries.GaloisConjugateShifts.transvectionInProof_5]
    split_ifs with h
    · have hc : h.choose.2 = t := h.choose_spec
      simp only [hc, IsUnit.unit_spec, Matrix.mulVec, dotProduct]
    · exact absurd ⟨((), t), rfl⟩ h
  have hgl := ArtinLSeries.GaloisConjugateShifts.coneIdentity_48 S (κ := Unit) (e := fun x : Unit × σ => x.2)
    (fun x y h => Prod.ext (Subsingleton.elim _ _) h) (A := fun _ => s) (fun _ => hs)
    (fun _ _ _ => rfl) boundedDegree_139.unit hE
  simp only [hZMod_17] at hgl
  calc conePairing (lNeCard S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (entropyFiltration W V)
      ≤ conePairing (lNeCard S n (fun _ => s) fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (entropyFiltration W V) :=
        matrixBound_242 S ha (fun _ => hs) hle hgEImpl hV
    _ = conePairing (lNeCard S n (fun _ => s) E) (entropyFiltration W V) := by rw [hgl]

end CharP

section Frame

private theorem castZMod {p : ℕ} [Fact p.Prime] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (g : Matrix σ σ ℤ) (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    IsUniformLocal fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω := by
  have hdetImpl : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have hZModEqBy_6 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [hdetImpl, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hZModEqBy_6]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hZModEqBy_6] }
  exact hE.comp (uniqueApplySymmApply e)

end Frame

section Rat

variable (w : ZeroFreeHalfPlane.PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ]

theorem matrixBound_249 {sc : UltrafilterTendstoAtTopRepData} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (hle : ∀ α m μ, a α m μ ≤ s m μ)
    (J : ∀ α, w.AtTopMeasureCondition sc (q' α) (a α)) (J' : ∀ α, w.AtTopMeasureCondition sc (q α) s) (g : Matrix σ σ ℤ)
    (hgPImpl : ∀ P ∈ sc.ω.S, IsUnit ((g.det : ℤ) : ZMod (P : ℕ))) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    {X' : ∀ α, MixedSampleSpace → ZMod (q' α)} (hX : IsUniformLocal fun ω α => X α ω) (hX' : IsUniformLocal fun ω α => X' α ω)
    (ecInProof_2 : ∀ α, eventProbability (fun ω => lieLeNorm (X' α) ω ≠ ∑ β, g α β * lieLeNorm (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : MixedSampleSpace → Γ}
    (hV : Loc V) (hHV : H V ≤ sc.T) :
    conePairing (w.spanUniv_2 J X') (entropyFiltration w.A.toGaussianGeometry V) ≤
      conePairing (w.spanUniv_2 J' X) (entropyFiltration w.A.toGaussianGeometry V) + 1000 * sc.e * sc.T * Fintype.card σ := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have h1 : w.spanUniv_2 J X' = 0 := by
      unfold PairMemDomUpperData.spanUniv_2 boxSum
      simp [Finset.univ_eq_empty]
    have h2 : w.spanUniv_2 J' X = 0 := by
      unfold PairMemDomUpperData.spanUniv_2 boxSum
      simp [Finset.univ_eq_empty]
    rw [h1, h2]
    simp
  obtain ⟨α₀⟩ := hσ
  have hs : MeasurableCondition sc.n s := (J' α₀).of_applyInProof
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have he : 0 < sc.e := sc.valuePos
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hPowEqSqSqrt : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have hSqrtEqSqrtPos : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hsTImpl : 1 ≤ √sc.T := by nlinarith only [hPowEqSqSqrt, hSqrtEqSqrtPos, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [hsTImpl, hSqrtEqSqrtPos, hPowEqSqSqrt]
  have hPowEqPowIdentity_4 : radius (entropyFiltration w.A.toGaussianGeometry V) ^ 2 = H V := radius_sq_entropyFiltration_eq_entropy hV
  have polyMemSymplecticGroup : 0 ≤ radius (entropyFiltration w.A.toGaussianGeometry V) := valueNonneg _
  have hnfImpl : radius (entropyFiltration w.A.toGaussianGeometry V) ≤ √sc.T := by nlinarith only [hPowEqPowIdentity_4, hHV, hPowEqSqSqrt, polyMemSymplecticGroup, hSqrtEqSqrtPos]
  have inlInr : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨δ, mvPolynomialEval_50⟩ : ∃ d : ℝ, d = 66 * (Fintype.card σ : ℝ) * sc.e * radius (entropyFiltration w.A.toGaussianGeometry V) :=
    ⟨_, rfl⟩
  have hδ : 0 ≤ δ := by rw [mvPolynomialEval_50]; positivity
  have hA := ArtinLSeries.MatrixDimDimData.OneDivLeOneDivOfLeUnivEqEmptyTheory.zModLeCard_4 w J hX' hN
  have hB := ArtinLSeries.MatrixDimDimData.OneDivLeOneDivOfLeUnivEqEmptyTheory.zModLeCard_4 w J' hX hN
  have hP : sc.ω.EvalGtNcardCondition (1 / 4) fun P =>
      ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω α => E α ω) →
        (∀ α, eventProbability (fun ω => E α ω ≠ submoduleInProof_2 _ (lieLeNorm (X α)) ω) ≤ sc.τ) →
        conePairing (w.A.reduceFiltration P (w.spanUniv_2 J X')) (entropyFiltration (w.A.res P) V) ≤
          1 * conePairing (boxSum Finset.univ fun α => w.coneImpl P sc.n s (E α)) (entropyFiltration (w.A.res P) V) + δ := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hA hB) (by norm_num) ?_
    rintro P errInProof_14 ⟨absoluteValueInProof_13, logHeightInProof_8⟩ E squarefreeInProof_10 hOneLeMul_5
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P errInProof_14
    obtain ⟨Ê, hArtinLSeries, hArtinLSeries_2, hArtinLSeries_3⟩ := ArtinLSeries.MatrixDimDimData.OneDivLeOneDivOfLeUnivEqEmptyTheory.zModNeSubmodule g errInProof_14 hX ecInProof_2 hq
    obtain ⟨G, hG⟩ : ∃ G : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
        G = fun α ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) α := ⟨_, rfl⟩
    have hIdealIdentityNotMem : IsUniformLocal fun ω α => G α ω := by
      rw [hG]
      exact castZMod g (hgPImpl P errInProof_14) hArtinLSeries
    have logSc : ∀ α, eventProbability (fun ω => G α ω ≠ submoduleInProof_2 _ (lieLeNorm (X' α)) ω) ≤ sc.τ := by
      rw [hG]
      exact hArtinLSeries_3
    have hSubmoduleIdentity_97 : ∀ α, eventProbability (fun ω => Ê α ω ≠ submoduleInProof_2 _ (lieLeNorm (X α)) ω) ≤ sc.τ := fun α =>
      (hArtinLSeries_2 α).trans (by linarith)
    have d1 := absoluteValueInProof_13 G hIdealIdentityNotMem logSc
    have d2 := logHeightInProof_8 Ê hArtinLSeries hSubmoduleIdentity_97
    have d3 := logHeightInProof_8 E squarefreeInProof_10 hOneLeMul_5
    have hrf : w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry V) = entropyFiltration (w.A.res P) V := resIdentity_4 P hV
    have hResIdentity_9 : radius (entropyFiltration (w.A.res P) V) = radius (entropyFiltration w.A.toGaussianGeometry V) := by
      rw [← hrf, ArithmeticGaussianGeometry.resIdentity_3]
    have hCNotMemAdjoin : (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (G α)) =
        (w.core P).evalEqZero_2 (lNeCard (w.sys P h7) sc.n a fun ω =>
          g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) := by
      rw [hG]
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7, lNeCard, ZeroFreeHalfPlane.spanIdentity_10]
    have hcSImpl : (boxSum Finset.univ fun α => w.coneImpl P sc.n s (Ê α)) =
        (w.core P).evalEqZero_2 (lNeCard (w.sys P h7) sc.n (fun _ => s) fun ω β => Ê β ω) := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7, lNeCard, ZeroFreeHalfPlane.spanIdentity_10]
    have hmono := zModLeMatrix_6 (w.sys P h7) (fun α => (J α).of_applyInProof) hs hle g (hgPImpl P errInProof_14) hArtinLSeries hV
    have hSubmoduleIdentity_8 : conePairing (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (G α)) (entropyFiltration (w.A.res P) V) ≤
        conePairing (boxSum Finset.univ fun α => w.coneImpl P sc.n s (Ê α)) (entropyFiltration (w.A.res P) V) := by
      rw [hCNotMemAdjoin, hcSImpl, ← (w.core P).rangeStepEq hV, ((w.core P).isometryDistEqEq_2 _ _).1, ((w.core P).isometryDistEqEq_2 _ _).1]
      exact hmono
    have L : ∀ x y : (w.A.res P).M.F, conePairing x (entropyFiltration (w.A.res P) V) ≤
        conePairing y (entropyFiltration (w.A.res P) V) + radius (entropyFiltration (w.A.res P) V) * dist x y := fun x y => by
      have h1 := matrixLeDist (entropyFiltration (w.A.res P) V) x y
      rw [RadialMetricAction.matrixIdentity (entropyFiltration (w.A.res P) V), RadialMetricAction.matrixIdentity (entropyFiltration (w.A.res P) V)] at h1
      exact sub_le_iff_le_add'.mp h1
    have l1 := L (w.A.reduceFiltration P (w.spanUniv_2 J X')) (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (G α))
    have l2Impl := L (boxSum Finset.univ fun α => w.coneImpl P sc.n s (Ê α)) (w.A.reduceFiltration P (w.spanUniv_2 J' X))
    have expLeNorm := L (w.A.reduceFiltration P (w.spanUniv_2 J' X)) (boxSum Finset.univ fun α => w.coneImpl P sc.n s (E α))
    rw [hResIdentity_9] at l1 l2Impl expLeNorm
    rw [dist_comm] at l2Impl
    have m1 := mul_le_mul_of_nonneg_left d1 polyMemSymplecticGroup
    have prodEqMul := mul_le_mul_of_nonneg_left d2 polyMemSymplecticGroup
    have maxLeMaxRightMap := mul_le_mul_of_nonneg_left d3 polyMemSymplecticGroup
    rw [mvPolynomialEval_50]
    nlinarith only [l1, l2Impl, expLeNorm, m1, prodEqMul, maxLeMaxRightMap, hSubmoduleIdentity_8]
  have key := ArtinLSeries.MatrixDimDimData.OneDivLeOneDivOfLeUnivEqEmptyTheory.matrixBound_149 w J' hX hq hN hV hHV (w.spanUniv_2 J X') zero_le_one hδ hP
  have hb : (Fintype.card σ : ℝ) * sc.e * radius (entropyFiltration w.A.toGaussianGeometry V) ≤ (Fintype.card σ : ℝ) * sc.e * sc.T :=
    mul_le_mul_of_nonneg_left (hnfImpl.trans hsq) (by positivity)
  have hp : 0 ≤ sc.e * sc.T * (Fintype.card σ : ℝ) := by positivity
  rw [mvPolynomialEval_50] at key
  nlinarith only [key, hb, hp]

end Rat

end ArtinLSeries.MatrixDimDimData
