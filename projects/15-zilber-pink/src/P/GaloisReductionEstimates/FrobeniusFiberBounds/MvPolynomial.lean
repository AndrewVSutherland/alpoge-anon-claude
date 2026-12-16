module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem mvPolynomialInProof_4 (s : OnePoint K) (θ ε : ℝ≥0) (hValuePos_26 : 0 < θ) (hOneLeExp : θ < 1) (hε : 0 < ε) {m o curInProof : ℝ}
    {z₀ y : M.F} {ζ : MonotoneCharZeroCondition p M}
    (h1 : m / θ - o ≤ submonoidEnd.isIntegralToSubring s (θ⁻¹ • z₀) ζ)
    (h2 : (ε / (1 - θ) : ℝ≥0) * radius y ^ 2 - o ≤ submonoidEnd.isIntegralToSubring s ((ε / (1 - θ)) • y) ζ)
    (h3 : conePairing z₀ y ≤ m) (h4 : dist (ζ.ringHomBound s) y ≤ curInProof) :
    ε * radius y ^ 2 - o - radius z₀ * curInProof ≤ submonoidEnd.isIntegralToSubring s (z₀ ⊞₂ ε • y) ζ - submonoidEnd.isIntegralToSubring s z₀ ζ := by
  have hNNRealIdentity_6 : (θ : ℝ) < 1 := by exact_mod_cast hOneLeExp
  have hToNNRealCoe : (0 : ℝ) < θ := by exact_mod_cast hValuePos_26
  have hsub : ((1 - θ : ℝ≥0) : ℝ) = 1 - θ := NNReal.coe_sub hOneLeExp.le
  have hNeInProof : (1 - θ : ℝ≥0) ≠ 0 := by
    intro h
    have := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    simp only [hsub, NNReal.coe_zero] at this
    linarith
  have ht : (1 - (θ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA : (1 - (1 - (θ : ℝ))).toNNReal = θ := by
    rw [sub_sub_cancel]; exact Real.toNNReal_coe
  have hB : (1 - (θ : ℝ)).toNNReal = 1 - θ := by
    rw [← hsub]; exact Real.toNNReal_coe
  have hExpIdentity_4 : IsCompleteCAT0.geodesicPoint (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) = z₀ ⊞₂ ε • y := by
    rw [RadialMetricAction.toNNRealIdentity_2 _ _ ht, hA, hB, smul_smul, smul_smul, mul_inv_cancel₀ hValuePos_26.ne',
      mul_div_cancel₀ _ hNeInProof, one_smul]
  have hcon := submonoidEnd.leOfTendstoOfTendstoConstMul (ξ := ζ) (s := s) (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) ht
  simp only [sub_sub_cancel] at hcon
  rw [hExpIdentity_4] at hcon
  have hSLeUniv := submonoidEnd.matrixBound_3 (ξ := ζ) (s := s) (z := z₀)
  have hlip := RadialMetricAction.matrixLeDist z₀ (ζ.ringHomBound s) y
  have hAbsLeIdentity : radius z₀ * dist (ζ.ringHomBound s) y ≤ radius z₀ * curInProof :=
    mul_le_mul_of_nonneg_left h4 (RadialMetricAction.valueNonneg z₀)
  have hc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = (ε : ℝ) / (1 - θ) := by
    rw [NNReal.coe_div, hsub]
  rw [hc] at h2
  have e1 : (θ : ℝ) * (m / θ - o) = m - θ * o := by
    field_simp
  have e2 : (1 - (θ : ℝ)) * ((ε : ℝ) / (1 - θ) * radius y ^ 2 - o) = ε * radius y ^ 2 - (1 - θ) * o := by
    have : (1 - (θ : ℝ)) ≠ 0 := by linarith
    field_simp
  have k1Impl := mul_le_mul_of_nonneg_left h1 hToNNRealCoe.le
  have k2Impl := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - θ)
  rw [e1] at k1Impl
  rw [e2] at k2Impl
  linarith

end ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
