import P.MilnorWoodMethod.GenericSimpleBranching.CentralTransport
import P.MilnorWoodMethod.GenericSimpleBranching.PolynomialIdentity
import P.MilnorWoodMethod.GenericSimpleBranching.HBBGt

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
open GenusImpl (MvPolynomialPolynomialConstBallData)
open PointedCurveAlgebra (IsCompositumAlgebraMapCondition shift arithmeticInProof_45)

private def subsetAdjoin {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem rankIdentity_8 {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ}
    (h : x ≠ x') : Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (AlgHom.equalizer x x')) = (1 : ℕ) := by
  have hkerImpl : Subalgebra.toSubmodule (AlgHom.equalizer x x') =
      LinearMap.ker (x.toLinearMap - x'.toLinearMap) := by
    ext y
    simp [sub_eq_zero]
  have hNeInProof : x.toLinearMap - x'.toLinearMap ≠ 0 := fun e =>
    h (AlgHom.toLinearMap_injective (sub_eq_zero.1 e))
  rw [hkerImpl, (LinearMap.quotKerEquivOfSurjective _ (LinearMap.surjective hNeInProof)).rank_eq]
  simp

private theorem xEqY_14 (cl : PointedCurveAlgebra.CardInjectiveSupportMonomialPrimes) (existsCastSubmatrix : PointedCurveAlgebra.IsAdmissibleSubalgebraCondition) {g k : ℕ} {C : MvPolynomialPolynomialConstBallData ℂ g}
    (hC : C.IsAdmissibleImpl) (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ}
    (h : ∀ j : Fin k, x (subsetAdjoin C j) = x' (subsetAdjoin C j)) : x = x' := by
  by_contra hNeInProof
  refine hNeInProof (AlgHom.ext fun y => ?_)
  obtain ⟨y', hy', a, e⟩ := PointedCurveAlgebra.polynomialIdentity_28 cl existsCastSubmatrix hC _ (rankIdentity_8 hNeInProof) (k := k)
    (by omega) (by omega) y
  have e' : y = y' + ∑ j, a j • subsetAdjoin C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, PointedCurveAlgebra.smulDefSubalgebraEq, subsetAdjoin] using e)
  simp only [e', map_add, map_sum, map_smul, h, (AlgHom.mem_equalizer _ _ _).1 hy']

private def mvPolynomialInProof_376 {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (k : ℕ) (x x' : C.ring →ₐ[ℂ] ℂ) : MvPolynomial (Fin k) ℂ :=
  MvPolynomial.C (x (subsetAdjoin C k) - x' (subsetAdjoin C k)) +
    ∑ j : Fin k, MvPolynomial.C (x (subsetAdjoin C j) - x' (subsetAdjoin C j)) * MvPolynomial.X j

private theorem mvPolynomialEqSubsetAdjoin {g k : ℕ} {C : MvPolynomialPolynomialConstBallData ℂ g} (x x' : C.ring →ₐ[ℂ] ℂ) (a : Fin k → ℂ) :
    MvPolynomial.eval a (mvPolynomialInProof_376 C k x x') = x (subsetAdjoin C k) - x' (subsetAdjoin C k) +
      ∑ j : Fin k, (x (subsetAdjoin C j) - x' (subsetAdjoin C j)) * a j := by
  simp only [mvPolynomialInProof_376, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem mvPolynomialNeZero_35 (cl : PointedCurveAlgebra.CardInjectiveSupportMonomialPrimes) (existsCastSubmatrix : PointedCurveAlgebra.IsAdmissibleSubalgebraCondition) {g k : ℕ} {C : MvPolynomialPolynomialConstBallData ℂ g}
    (hC : C.IsAdmissibleImpl) (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ} (h : x ≠ x') :
    mvPolynomialInProof_376 C k x x' ≠ 0 := fun e =>
  h (xEqY_14 cl existsCastSubmatrix hC hk fun j => by
    have h0 := mvPolynomialEqSubsetAdjoin x x' (0 : Fin k → ℂ)
    have h1 := mvPolynomialEqSubsetAdjoin x x' (Pi.single j 1 : Fin k → ℂ)
    rw [e, map_zero] at h0 h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact sub_eq_zero.1 (Eq.symm (by simpa [← h0, Pi.single_apply] using h1)))

theorem finiteDimensionalExistsIs : ArithmeticCondition_109 := by
  classical
  intro e g k C hC hk
  refine ⟨fun x x' h => xEqY_14 e.leadingInProof e.arithmeticCondition_3 hC hk fun j => h j _ rfl, fun B Z hB hZImpl => ?_⟩
  have hfin : (arithmeticInProof_45 C.ring B ∪ Z).Finite :=
    (PointedCurveAlgebra.hBBGt e.arithmeticCondition_3 e.leadingInProof_2 e.arithmeticCondition_6 (e.arithmeticCondition_3.1 g C hC) hB).union hZImpl
  refine ⟨∏ p ∈ hfin.toFinset.offDiag, mvPolynomialInProof_376 C k p.1 p.2, Finset.prod_ne_zero_iff.2 fun p hp =>
    mvPolynomialNeZero_35 e.leadingInProof e.arithmeticCondition_3 hC hk (Finset.mem_offDiag.1 hp).2.2,
    fun a φ hQ hφ x hx x' hx' hxx => ?_⟩
  by_contra hNeInProof
  rw [map_prod] at hQ
  refine Finset.prod_ne_zero_iff.1 hQ (x, x')
    (Finset.mem_offDiag.2 ⟨hfin.mem_toFinset.2 hx, hfin.mem_toFinset.2 hx', hNeInProof⟩) ?_
  have e' : φ = subsetAdjoin C k + ∑ j, a j • subsetAdjoin C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, PointedCurveAlgebra.smulDefSubalgebraEq, subsetAdjoin, shift]
      using hφ)
  simp only [e', map_add, map_sum, map_smul, smul_eq_mul] at hxx
  simp only [mvPolynomialEqSubsetAdjoin, mul_comm _ (a _), mul_sub, Finset.sum_sub_distrib]
  linear_combination hxx

end Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
