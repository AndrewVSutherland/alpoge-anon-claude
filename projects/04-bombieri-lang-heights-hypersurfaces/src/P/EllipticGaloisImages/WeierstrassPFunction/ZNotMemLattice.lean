module
public import P.EllipticGaloisImages.WeierstrassPFunction.DerivWeierstrassP
public import P.EllipticGaloisImages.QExpansionPrinciple.ValuationMembership
import P.EllipticGaloisImages.LatticeIsogenies.IsAlgebraic
import P.EllipticGaloisImages.WeierstrassPFunction.ToAffinePoint
import P.SzpiroConjecture.MinimalDiscriminants.CRelationLinearCombination
import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass
import P.EllipticGaloisImages.WeierstrassPFunction.LatticeDivTwoNotMemLattice

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section Torsion

open WeierstrassCurve WeierstrassCurve.Affine

private noncomputable def toAffinePoint_4 {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some x _ _ => x

private noncomputable def toAffinePoint_5 {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some _ y _ => y

private def weierstrassCurve_17 {F : Type} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, -(a / 4), -(b / 4)⟩

private lemma weierstrassCurveIdentity_19 {F : Type} [Field F] (σ : F →+* ℂ) (a b : F) :
    (weierstrassCurve_17 a b).map σ = weierstrassCurve_17 (σ a) (σ b) := by
  ext <;> simp [weierstrassCurve_17, map_div₀, map_ofNat]

private lemma weierstrassCurve_22 (M : PeriodPair) :
    CorollariesCondition_2 (weierstrassCurve_17 M.g₂ M.g₃) M := by
  refine ⟨?_, ?_⟩ <;> simp only [weierstrassCurve_17, c₄, c₆, b₂, b₄, b₆] <;> ring

end Torsion

open WeierstrassCurve WeierstrassCurve.Affine in
theorem zNotMemLattice_2 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (M : PeriodPair) (hg₂ : IsAlgebraic ℚ M.g₂)
    (hg₃ : IsAlgebraic ℚ M.g₃) {m : ℕ} (hm : 0 < m) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v : Valuation K ℝ≥0), VAddCondition ι w K hK v ∧
      M.g₂ ∈ K ∧ M.g₃ ∈ K ∧ ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
        M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K := by
  have hF := derivWeierstrassPDerivWeierstrass
  set E := IntermediateField.adjoin ℚ ({M.g₂, M.g₃} : Set ℂ)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    rintro s (rfl | rfl)
    exacts [hg₂.isIntegral, hg₃.isIntegral])
  have : NumberField E := ⟨⟩
  let a : E := ⟨M.g₂, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let b : E := ⟨M.g₃, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let σ : E →+* ℂ := E.val.toRingHom
  set C := (weierstrassCurve_17 a b).map σ with hCdef
  have hCeq : C = weierstrassCurve_17 M.g₂ M.g₃ := weierstrassCurveIdentity_19 σ a b
  have hL : CorollariesCondition_2 C M := hCeq ▸ weierstrassCurve_22 M
  have hΔ : (weierstrassCurve_17 a b).Δ ≠ 0 := by
    intro h
    apply ((latticeDivTwoNotMemLattice hF) M).1
    have hC : C.Δ = 0 := by rw [hCdef, WeierstrassCurve.map_Δ, h, map_zero]
    rw [corollariesInProof_11, hL.1, hL.2, ← hC]
    linear_combination -C.c_relation / 1728
  set T := {P : C.toAffine.Point | m • P = 0}
  have hT : T.Finite := toAffineIdentity_6 hF hL hm
  have hEqInProof_37 : ∀ P ∈ T, IsAlgebraic ℚ (toAffinePoint_4 P) ∧ IsAlgebraic ℚ (toAffinePoint_5 P) := by
    rintro (_ | ⟨x, y, h⟩) hP
    · exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
    · exact isAlgebraicInProof_7 cRelationLinearCombination hF (weierstrassCurve_17 a b) σ hΔ hm h hP
  set S := toAffinePoint_4 '' T ∪ toAffinePoint_5 '' T ∪ {M.g₂, M.g₃}
  have hS : S.Finite := ((hT.image _).union (hT.image _)).union (by simp)
  have hIsRatBound : ∀ s ∈ S, IsAlgebraic ℚ s := by
    rintro s ((⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩) | (rfl | rfl))
    exacts [(hEqInProof_37 P hP).1, (hEqInProof_37 P hP).2, hg₂, hg₃]
  obtain ⟨K, hK, v, hSK, fIdentity⟩ := valuationMembership_2 ι w S hS hIsRatBound
  refine ⟨K, hK, v, fIdentity, hSK (by simp [S]), hSK (by simp [S]), fun z mulRightInProof hz => ?_⟩
  obtain ⟨h, hP⟩ := existsToAffineNonsingular_2 hF hL hz
  have hPdimT : toAffinePoint_3 C M z ∈ T := by
    change m • toAffinePoint_3 C M z = 0
    rw [← show toAffinePoint_13 hF hL z = toAffinePoint_3 C M z from rfl, ← map_nsmul, nsmul_eq_mul]
    exact (latticeIff_2 hF hL _).2 mulRightInProof
  have hx : toAffinePoint_4 (toAffinePoint_3 C M z) = M.weierstrassP z := by
    rw [hP]
    change weierstrassPInProof C M z = _
    rw [weierstrassPInProof, hCeq]
    simp [weierstrassCurve_17, b₂]
  have hy : 2 * toAffinePoint_5 (toAffinePoint_3 C M z) = M.derivWeierstrassP z := by
    rw [hP]
    change 2 * derivWeierstrassPWeierstrassP C M z = _
    rw [derivWeierstrassPWeierstrassP, hCeq]
    simp [weierstrassCurve_17]
    ring
  refine ⟨hx ▸ hSK (Or.inl (Or.inl ⟨_, hPdimT, rfl⟩)), hy ▸ K.mul_mem (ofNat_mem K 2) ?_⟩
  exact hSK (Or.inl (Or.inr ⟨_, hPdimT, rfl⟩))

end Corollaries.LargeModPImage
