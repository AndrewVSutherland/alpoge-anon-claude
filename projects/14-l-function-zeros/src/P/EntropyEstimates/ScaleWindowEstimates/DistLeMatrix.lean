module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.SqEqSqDistLeMulTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem distConvLhsEq (g : mixedRenamingGroup) (x : W.M.F) : radius (g • x) = radius x := by
  unfold radius
  conv_lhs => rw [← valueEqZero_4 (X := W.M.F) g]
  exact dist_smul g x 0

theorem existsSubmoduleSizeTop {A : MixedSampleSpace → Γ} {A₀ : MixedSampleSpace → Δ} (hu : IsUniformLocal (pairVariables A A₀)) :
    ∃ N : W.M.F, entropyFiltration W A = entropyFiltration W (pairVariables A A₀) ⊞₂ N ∧ radius N = radius (entropyFiltration W A₀) := by
  obtain ⟨B, hB⟩ := IsUniformLocal.existsIndRangeIdentity hu
  obtain ⟨B₁, B₂, hS, h1, h2⟩ := FamElimInrDepNilData.fEqCoeff hB hu
  obtain ⟨g, I₁, I₂, hd, v1, _c1, v2, c2, v, _c⟩ := hS
  have e1 : entropyFiltration W A = g • entropyFiltration W (submoduleSize I₁) := by
    rw [← h1.top, ← FamElimInrDepNilData.topEqSubmoduleSize (W := W) (⟨g, I₁⟩ : FamElimInrDepNilData)]
    unfold FamElimInrDepNilData.top; rw [v1]
  have e2 : entropyFiltration W A₀ = g • entropyFiltration W (submoduleSize I₂) := by
    rw [← h2.top, ← FamElimInrDepNilData.topEqSubmoduleSize (W := W) (⟨g, I₂⟩ : FamElimInrDepNilData)]
    unfold FamElimInrDepNilData.top; rw [v2]
  have e : entropyFiltration W (pairVariables A A₀) = g • entropyFiltration W (submoduleSize (I₁ ∪ I₂)) := by
    rw [← hB.top, ← FamElimInrDepNilData.topEqSubmoduleSize (W := W) (⟨g, I₁ ∪ I₂⟩ : FamElimInrDepNilData)]
    unfold FamElimInrDepNilData.top; rw [v]
  refine ⟨g • negCoordinateFiltration W I₂, ?_, ?_⟩
  · rw [e1, e, ← isometrySmulLipschitzWithEq, ← topEqSubmoduleSize hd]
  · rw [distConvLhsEq, e2, distConvLhsEq]
    have h1 := (powEqSubmoduleSize (W := W) I₂).2
    have h2 := radius_sq_entropyFiltration_eq_entropy (W := W) (locSubmoduleSize I₂)
    exact (sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 (h1.trans h2.symm)

theorem distLeMatrix_19 {A : MixedSampleSpace → Γ} {A₀ : MixedSampleSpace → Δ} (hu : IsUniformLocal (pairVariables A A₀)) (G : W.M.F) {ρ : ℝ≥0}
    (hρ : 0 < ρ) :
    dist (projFixedByStabilizer A (G ⊞₂ ρ • entropyFiltration W A₀)) (entropyFiltration W A) ^ 2 ≤
      radius G ^ 2 + radius (entropyFiltration W A) ^ 2 - 2 * (conePairing G (entropyFiltration W (pairVariables A A₀)) - conePairing G (entropyFiltration W A₀)) + radius G ^ 2 / ρ := by
  obtain ⟨hA, hA₀, hi⟩ := indepIff.1 hu
  have hl : Loc A := hA.1
  have hl₀ : Loc A₀ := hA₀.1
  obtain ⟨N, hN, hNBound_4⟩ := existsSubmoduleSizeTop (W := W) hu
  obtain ⟨hP, hP0⟩ := entropyFiltration_pair_and_orthogonal_of_indep (W := W) hi
  set F₀ := entropyFiltration W A₀ with hF₀
  set z := G ⊞₂ ρ • F₀ with hz
  have hc := submoduleMatrixIsClosed (X := W.M.F) A
  have hcc := SmulBoxSpanDisjointUnionRightData.projIdentitySmul hc.1 hc.2
  have hpr : ∀ u, projFixedByStabilizer A u = proj {y : W.M.F | IsFixedByStabilizer A y} u := fun u => rfl
  have hfix : IsFixedByStabilizer A₀ (ρ • F₀) := fun g hg => by
    rw [sMulCommClassGe, submoduleMatrix_3 hl₀ g hg]
  have h0 : projFixedByStabilizer A (0 ⊞₂ ρ • F₀) = 0 := by
    rw [xIdentity, polynomialIffIdentity_4 hi hfix]
    exact (matrixConditionIffPolynomialIff _).1 (IsPolarToInvariants.smul (matrixCondition hl₀) ρ)
  have hy : radius (projFixedByStabilizer A z) ≤ radius G := by
    have h1 := (lipschitzWithProj hcc).dist_le_mul z (0 ⊞₂ ρ • F₀)
    rw [← hpr, ← hpr, h0] at h1
    have h2 := distBound G (ρ • F₀) 0 (ρ • F₀)
    rw [dist_self, add_zero] at h2
    unfold radius
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans h2
  have overInProof_24 : conePairing (entropyFiltration W (pairVariables A A₀)) F₀ = radius F₀ ^ 2 := by
    have h3 : conePairing F₀ (entropyFiltration W A) = 0 := by rw [matrixIdentity]; exact hP0
    rw [hP, matrixIdentity, boxMidIdentityEq, show conePairing F₀ (F₀ ⊞₂ entropyFiltration W A) = (radius F₀ ^ 2 + radius (F₀ ⊞₂ entropyFiltration W A) ^ 2 -
      dist F₀ (F₀ ⊞₂ entropyFiltration W A) ^ 2) / 2 from rfl, powEqMatrix, h3, distIdentity_4]
    ring
  have hzPImpl : conePairing G (entropyFiltration W (pairVariables A A₀)) + ρ * radius F₀ ^ 2 ≤ conePairing z (entropyFiltration W (pairVariables A A₀)) := by
    have h := matrixBound (entropyFiltration W (pairVariables A A₀)) G (ρ • F₀)
    rw [matrixIdentity_2, overInProof_24] at h
    rw [matrixIdentity z, matrixIdentity G]; exact h
  set g := radius G with hg
  set s := radius F₀ with hs
  set i := conePairing G F₀ with hi'
  have hg0 : 0 ≤ g := valueNonneg _
  have hs0 : 0 ≤ s := valueNonneg _
  have kInProof : (0 : ℝ) < ρ := hρ
  have hig : |i| ≤ g * s := matrixLeMul _ _
  have hz2 : radius z ^ 2 = g ^ 2 + ρ ^ 2 * s ^ 2 + 2 * ρ * i := by
    rw [hz, powEqMatrix, valuationIdentity_3, matrixIdentity_2]; ring
  set t := g ^ 2 / (2 * ρ) with ht
  have ht2Impl : t * (2 * ρ) = g ^ 2 := by rw [ht]; field_simp
  have ht0Impl : 0 ≤ t := by positivity
  have hR0Impl : 0 ≤ ρ * s ^ 2 + i + t := by
    have hi0Impl : -(g * s) ≤ i := (abs_le.1 hig).1
    nlinarith [sq_nonneg ((ρ : ℝ) * s - g), mul_pos kInProof kInProof]
  have hzs : radius z * s ≤ ρ * s ^ 2 + i + t := by
    have hsq : (radius z * s) ^ 2 ≤ (ρ * s ^ 2 + i + t) ^ 2 := by
      have : (ρ * s ^ 2 + i + t) ^ 2 - (radius z * s) ^ 2 = (i + t) ^ 2 := by
        rw [mul_pow, hz2]; nlinarith [ht2Impl]
      nlinarith [sq_nonneg (i + t)]
    nlinarith [valueNonneg z, sq_nonneg (radius z * s - (ρ * s ^ 2 + i + t)), mul_nonneg (valueNonneg z) hs0]
  have integerInProof_16 : -(ρ * s ^ 2 + i + t) ≤ conePairing z N := by
    have h := matrixLeMul z N
    rw [hNBound_4] at h
    linarith [(abs_le.1 h).1]
  have hzAImpl : conePairing G (entropyFiltration W (pairVariables A A₀)) - i - t ≤ conePairing z (entropyFiltration W A) := by
    have h := matrixBound z (entropyFiltration W (pairVariables A A₀)) N
    rw [← hN] at h
    linarith
  have hpc := (projIdentity hc.1 hc.2 z).2.2.2.2 (entropyFiltration W A) (submoduleMatrix_3 hl)
  rw [← hpr, dist_comm] at hpc
  have hy2 : radius (projFixedByStabilizer A z) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (valueNonneg _) hy 2
  have httImpl : g ^ 2 / ρ = 2 * t := by rw [ht]; field_simp
  rw [httImpl]
  nlinarith [hpc, hy2, hzAImpl]

end ArtinLSeries.Filter.SqEqSqDistLeMulTheory
