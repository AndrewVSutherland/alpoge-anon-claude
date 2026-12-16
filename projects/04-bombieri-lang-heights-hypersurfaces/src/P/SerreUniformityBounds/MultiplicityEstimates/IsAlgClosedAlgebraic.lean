module
public import P.SerreUniformityBounds.MultiplicityEstimates.CorollariesCondition
import P.DiophantineApplications.SuperellipticHeights.LogBound

public section

namespace Corollaries.EllipticTranscendence.ToAffinePointTheory

open AbcStatement Module Matrix Polynomial

private lemma addEqZero_31 {W : WeierstrassCurve AlgebraicImpl} {u v : AlgebraicImpl}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    2 * v + W.a₁ * u + W.a₃ = 0 := by
  rw [two_smul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some] at h2
  have hy := (WeierstrassCurve.Affine.Point.some.inj h2).2
  simp only [WeierstrassCurve.Affine.negY] at hy
  linear_combination hy

private lemma twoTorsionPolynomialToPoly {W : WeierstrassCurve AlgebraicImpl} {u v : AlgebraicImpl}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    W.twoTorsionPolynomial.toPoly.IsRoot u :=
  WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hT
    (by rwa [two_smul] at h2)

theorem isAlgClosedAlgebraic : CorollariesCondition_120 := by
  intro hU rpowNonneg_2 hCompInProof_13 argumentInProof_2 argumentInProof_26 twoTorsionPolynomialInProof_2 F _ _ W p _ hΔ hValueNonneg_31 hp containsSpecialLinearLog
  have : IsAlgClosed AlgebraicImpl := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ι⟩ : Nonempty (F →+* AlgebraicImpl) := inferInstance
  set Wa := W.map ι with hWa
  have hWeierstrassCurveDistinct_4 : Wa.Δ ≠ 0 := by rw [hWa, WeierstrassCurve.map_Δ]; exact (map_ne_zero ι).2 hΔ
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq Wa.Δ (n := 12) (by norm_num)
  have hValueNonneg : δ ≠ 0 := by rintro rfl; exact hWeierstrassCurveDistinct_4 (by rw [← hδ]; ring)
  have hd0Impl : (δ : ℂ) ≠ 0 := (map_ne_zero (algebraMap AlgebraicImpl ℂ)).2 hValueNonneg
  set StdElimCondition := Wa.map (algebraMap AlgebraicImpl ℂ) with hWC
  have hWeierstrassCurveIdentity : StdElimCondition.Δ = (δ : ℂ) ^ 12 := by rw [hWC, WeierstrassCurve.map_Δ, ← hδ, map_pow]; rfl
  have submoduleMatrix_21 : StdElimCondition.c₄ = ((Wa.c₄ : AlgebraicImpl) : ℂ) := by rw [hWC, WeierstrassCurve.map_c₄]; rfl
  have toAffineInProof_5 : StdElimCondition.c₆ = ((Wa.c₆ : AlgebraicImpl) : ℂ) := by rw [hWC, WeierstrassCurve.map_c₆]; rfl
  have hrel : 1728 * (δ : ℂ) ^ 12 = (Wa.c₄ : ℂ) ^ 3 - (Wa.c₆ : ℂ) ^ 2 := by
    rw [← hWeierstrassCurveIdentity, ← submoduleMatrix_21, ← toAffineInProof_5]; exact StdElimCondition.c_relation
  obtain ⟨L₀, hnGe⟩ := hU StdElimCondition (by rw [hWeierstrassCurveIdentity]; exact pow_ne_zero _ hd0Impl)
  set c : ℂ := (δ : ℂ) / 6 with hc
  have hc0 : c ≠ 0 := div_ne_zero hd0Impl (by norm_num)
  obtain ⟨Λ₁, -, -, -, -, -, hAlgebraicClosureEqBy_2, hAlgebraicClosureEqBy_3⟩ := rpowNonneg_2 L₀ c hc0
  obtain ⟨Λ, hred, -, -, -, hg₂, hg₃⟩ := hCompInProof_13 Λ₁
  obtain ⟨L₀', hω₁, hω₂, hmemImpl, hP', hD', hPeriodPairIdentity_3, hPeriodPairIdentity_5⟩ := rpowNonneg_2 Λ c⁻¹ (inv_ne_zero hc0)
  have hSubmoduleMatrixIdentity_50 : Λ.g₂ = c⁻¹ ^ 4 * ((Wa.c₄ : ℂ) / 12) := by rw [hg₂, hAlgebraicClosureEqBy_2, hnGe.1, submoduleMatrix_21]
  have hPowIdentity_795 : Λ.g₃ = c⁻¹ ^ 6 * ((Wa.c₆ : ℂ) / 216) := by rw [hg₃, hAlgebraicClosureEqBy_3, hnGe.2, toAffineInProof_5]
  have hper : CorollariesCondition_2 StdElimCondition L₀' := by
    refine ⟨?_, ?_⟩
    · rw [hPeriodPairIdentity_3, hSubmoduleMatrixIdentity_50, submoduleMatrix_21]; field_simp
    · rw [hPeriodPairIdentity_5, hPowIdentity_795, toAffineInProof_5]; field_simp
  obtain ⟨e, x, y, he, hcov, hxy, hMem_20⟩ := twoTorsionPolynomialInProof_2 Wa L₀' p hWeierstrassCurveDistinct_4 (by omega) hper
  obtain ⟨K, A, hTwoTorsionPolynomial_2, hFiniteDimensionalIdentity_2, hTwoTorsionPolynomial, hA, hFIdentityHcomap⟩ := argumentInProof_2 F ι W p e hp he hcov containsSpecialLinearLog
  have hf : Wa.twoTorsionPolynomial.toPoly = W.twoTorsionPolynomial.toPoly.map ι := by
    simp [hWa, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
  have h4 : Wa.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have hcast : ∀ n : ℕ, ((n : AlgebraicImpl) : ℂ) = n := fun n => map_natCast (algebraMap AlgebraicImpl ℂ) n
  have hTrdegEqBy : δ ^ 12 ∈ K := by rw [hδ, hWa, WeierstrassCurve.map_Δ]; exact hTwoTorsionPolynomial_2 _
  obtain ⟨L, hKL, hFiniteDimensionalEqIntermediate, hCastRingHomEqBy, hMvPolynomialIdentity_30, hroots⟩ := argumentInProof_26 K δ Wa.twoTorsionPolynomial.toPoly hFiniteDimensionalIdentity_2 hTrdegEqBy
    (Cubic.ne_zero_of_a_ne_zero h4) (Cubic.natDegree_of_a_ne_zero h4).le
    (fun i => by rw [hf, Polynomial.coeff_map]; exact hTwoTorsionPolynomial_2 _)
  have hAlgebraMapIdentity_149 : ∀ t, ι t ∈ L := fun t => hKL (hTwoTorsionPolynomial_2 t)
  have : FiniteDimensional ℚ L := hFiniteDimensionalEqIntermediate
  have hNF : NumberField L := ⟨⟩
  have hDivMemIdentity : 6 / δ ∈ L := div_mem (ofNat_mem L 6) hMvPolynomialIdentity_30
  have hBaseChangeEqAlgebraMap_4 : Wa.c₄ ∈ L := by rw [hWa, WeierstrassCurve.map_c₄]; exact hAlgebraMapIdentity_149 _
  have hBaseChangeEqAlgebraMap_5 : Wa.c₆ ∈ L := by rw [hWa, WeierstrassCurve.map_c₆]; exact hAlgebraMapIdentity_149 _
  have hj : ι (jInv W) = Wa.c₄ ^ 3 / δ ^ 12 := by
    rw [hδ, hWa, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]; simp only [jInv, map_div₀, map_pow]
  refine ⟨L, hNF, ⟨ι (jInv W), hAlgebraMapIdentity_149 _⟩, Λ, A, by omega, ?_, hred, ?_, hA, ?_⟩
  · let _ : Algebra F L := (ι.codRestrict L hAlgebraMapIdentity_149).toAlgebra
    exact Corollaries.algebraMapIdentity_10 (L := L) (jInv W)
  · intro α hα
    refine hValueNonneg_31 ((algebraMap AlgebraicImpl ℂ).comp ι) L₀' (by rw [← WeierstrassCurve.map_map]; exact hper)
      α fun ω hω => ?_
    rw [hmemImpl] at hω ⊢
    rw [mul_left_comm]
    exact hα _ hω
  refine ⟨?_, ?_, ⟨⟨(6 / δ) ^ 4 * Wa.c₄ / 12, div_mem (mul_mem (pow_mem hDivMemIdentity 4) hBaseChangeEqAlgebraMap_4) (ofNat_mem L 12)⟩,
    ⟨(6 / δ) ^ 6 * Wa.c₆ / 216, div_mem (mul_mem (pow_mem hDivMemIdentity 6) hBaseChangeEqAlgebraMap_5) (ofNat_mem L 216)⟩, ?_, ?_⟩,
    fun h a => (6 / δ) ^ 2 * x h a, fun h a => (6 / δ) ^ 3 * y h a, ?_, ?_⟩
  · rw [hSubmoduleMatrixIdentity_50, hPowIdentity_795]
    calc _ = (6 / (δ : ℂ)) ^ 12 * (((Wa.c₄ : ℂ) ^ 3 - (Wa.c₆ : ℂ) ^ 2) / 1728) := by rw [hc]; ring
      _ = 6 ^ 12 := by rw [← hrel]; field_simp
  · show ((ι (jInv W) : AlgebraicImpl) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3
    rw [hj, hSubmoduleMatrixIdentity_50, hc]
    push_cast
    field_simp
    ring
  · show (((6 / δ) ^ 4 * Wa.c₄ / 12 : AlgebraicImpl) : ℂ) = Λ.g₂
    rw [hSubmoduleMatrixIdentity_50, hc]; push_cast; rw [show ((6 : AlgebraicImpl) : ℂ) = 6 from hcast 6,
      show ((12 : AlgebraicImpl) : ℂ) = 12 from hcast 12]; field_simp
  · show (((6 / δ) ^ 6 * Wa.c₆ / 216 : AlgebraicImpl) : ℂ) = Λ.g₃
    rw [hPowIdentity_795, hc]; push_cast; rw [show ((6 : AlgebraicImpl) : ℂ) = 6 from hcast 6,
      show ((216 : AlgebraicImpl) : ℂ) = 216 from hcast 216]; field_simp
  · intro h a
    have hdpImpl : elimCexp_2 L₀' h a = c⁻¹ * elimCexp_2 Λ h a := by
      simp only [elimCexp_2, elimCexp, hω₁, hω₂]; ring
    have hcc : c⁻¹⁻¹ * (c⁻¹ * elimCexp_2 Λ h a) = elimCexp_2 Λ h a := by field_simp
    obtain ⟨hx, hy⟩ := hxy h a
    rw [hdpImpl, hP', hcc] at hx
    rw [hdpImpl, hD', hcc] at hy
    constructor
    · push_cast; rw [hx, hc, show ((6 : AlgebraicImpl) : ℂ) = 6 from hcast 6]; field_simp
    · push_cast; rw [hy, hc, show ((6 : AlgebraicImpl) : ℂ) = 6 from hcast 6]; field_simp
  · intro σ hσ
    have hfσ : ∀ z ∈ L, σ z = z := (IntermediateField.mem_fixingSubgroup_iff L σ).1 hσ
    obtain ⟨g, hgA, hgU, hsend⟩ := hFIdentityHcomap σ (IntermediateField.fixingSubgroup_antitone hKL hσ)
    have etaleCoordinatesAeval : Wa.map (σ : AlgebraicImpl →+* AlgebraicImpl) = Wa := by
      rw [hWa, WeierstrassCurve.map_map]
      congr 1
      exact RingHom.ext fun t => hfσ _ (hAlgebraMapIdentity_149 t)
    have h2 : ∀ (u v : AlgebraicImpl) (hT : Wa.toAffine.Nonsingular u v),
        2 • (.some u v hT : Wa.toAffine.Point) = 0 → σ u = u ∧ σ v = v := by
      intro u v hT hT2Impl
      have hIntegrableIdentity : u ∈ L := hroots u (twoTorsionPolynomialToPoly hT hT2Impl)
      have hvImpl : v = -(Wa.a₁ * u + Wa.a₃) / 2 := by
        rw [eq_div_iff two_ne_zero]; linear_combination addEqZero_31 hT hT2Impl
      have ha₁ : Wa.a₁ ∈ L := by rw [hWa, WeierstrassCurve.map_a₁]; exact hAlgebraMapIdentity_149 _
      have ha₃ : Wa.a₃ ∈ L := by rw [hWa, WeierstrassCurve.map_a₃]; exact hAlgebraMapIdentity_149 _
      refine ⟨hfσ u hIntegrableIdentity, hfσ v ?_⟩
      rw [hvImpl]
      exact div_mem (neg_mem (add_mem (mul_mem ha₁ hIntegrableIdentity) ha₃)) (ofNat_mem L 2)
    refine ⟨g, hgA, hgU, fun h a => ?_⟩
    obtain ⟨hx, hy⟩ := hMem_20 σ g etaleCoordinatesAeval h2 hsend h a
    exact ⟨by rw [map_mul, hfσ _ (pow_mem hDivMemIdentity 2), hx], by rw [map_mul, hfσ _ (pow_mem hDivMemIdentity 3), hy]⟩

end Corollaries.EllipticTranscendence.ToAffinePointTheory
