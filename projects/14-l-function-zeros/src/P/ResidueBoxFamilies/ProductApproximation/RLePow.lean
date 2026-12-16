module

public import P.ResidueBoxFamilies.ProductApproximation.Matrix
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.UniformVariables.RpowOneZMod
public import P.ResidueBoxFamilies.OrderReduction.DBound
public import P.ResidueBoxFamilies.ProductApproximation.MatrixLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem rLePow_3 : ∃ c : ℕ, ∀ {h₀ : ℕ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : σ × Fin (2 ^ h₀) → ℕ} [∀ x, NeZero (q x)]
    {D R o ε S S₁ realInProof_39 : ℝ},
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    (∀ x, zc ≤ Real.log (q x)) → (∀ x, Real.log (q x) ≤ z) → 1 ≤ z →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → R ≤ S₁ / 2 →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ x, Real.log (q x) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : mvPolynomialInProof_2 w sc h η (matrixInProof_374 h₀ P) q D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η (matrixInProof_171 h₀ P) q D R o (ε + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        s'.y = s.y ∧ ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_374 h₀ P)) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_171 h₀ P)) s'.y lo (U - 5 * Real.log sc.T) (2 * δ + ResidueFamilyEstimates.artinLSeries_4 sc) := by
  obtain ⟨c, hc⟩ := dBound_6
  refine ⟨c, ?_⟩
  intro h₀ w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ realInProof_39 hT he hS hP hh hη hk hzcImpl hz hz1Impl hcard
    hCardLeR hR hS₁ hD hLogLeU hlo hLogBound_56 cardInProof_127 extInProof hU s
  have hCardIdentity_6 : (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) = 2 ^ h₀ * (Fintype.card σ : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hk' : (0 : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hk
  have hX : (0 : ℝ) ≤ m * ((k₁ - k₀ : ℤ) * η) := by positivity
  have hsum : ∑ x : σ × Fin (2 ^ h₀),
      ResidueFamilyEstimates.rangeIoi_14 sc.n (ofApply h η (matrixInProof_374 h₀ P) x) (ofApply h η (matrixInProof_171 h₀ P) x) ≤
        (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) * Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), hCardIdentity_6, Fintype.sum_prod_type]
    calc _ ≤ ∑ _α : σ, (m * ((k₁ - k₀ : ℤ) * η) : ℝ) :=
          Finset.sum_le_sum fun α _ => matrixLeMul_7 sc.n h₀ hP hh hη hk α
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  have hCardIdentity_12 : 1 ≤ Fintype.card (σ × Fin (2 ^ h₀)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos cardInProof_127 (Nat.two_pow_pos _)
  obtain ⟨s', hs'⟩ := hc (matrixInProof_171 h₀ P) (Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀)) hT he hS
    (matrixInProof_474 h₀ hP) hzcImpl hz hz1Impl (by rw [hCardIdentity_6]; exact hcard) hCardLeR hR (by rw [hCardIdentity_6]; exact hS₁) hD hLogLeU
    hlo hLogBound_56 hCardIdentity_12 extInProof (Real.sqrt_nonneg _) (matrixInProof_405 h₀ hP) hsum s
  refine ⟨s', hs', fun δ hδ => ?_⟩
  rw [hs']
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1)
  refine ResidueFamilyEstimates.logInProof_104 hT ?_ ?_ hU s.y ?_ hδ
  · rw [hCardIdentity_6]
    have h0 : (0 : ℝ) ≤ 2 ^ h₀ * (Fintype.card σ : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_right h0 hz1Impl) hcard
  · intro x j μ
    simp only [ofApply, MatrixInProof.of_applyInProof]
    split_ifs
    · exact matrixBound_192 h₀ P x j _
    · exact le_rfl
  · intro Q _ _ hQ x
    exact ⟨(hS _ (matrixInProof_474 h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2]),
      (hS _ (matrixInProof_405 h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2])⟩

end ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData
