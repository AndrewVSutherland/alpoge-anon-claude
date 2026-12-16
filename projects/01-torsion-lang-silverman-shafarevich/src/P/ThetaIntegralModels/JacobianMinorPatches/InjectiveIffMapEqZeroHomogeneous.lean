module
public import P.ThetaIntegralModels.JacobianMinorPatches.LinearOrderChartCondition
import P.ThetaIntegralModels.JacobianMinorPatches.MvPolynomialRingHom

public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition Arithmetic.AbelianHeights TensorProduct

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private def mvPolynomialIteratedPreimage_2 (y : ι → K) (m : ℕ) : MvPolynomial ι B →ₗ[B] iteratedPreimage B y m :=
  LinearMap.codRestrict _ ((aeval y).toLinearMap ∘ₗ homogeneousComponent m) fun G =>
    degreeEqTwist.2 ⟨_, homogeneousComponent_isHomogeneous m G, rfl⟩

variable (B) (T : Type) [CommRing T] [Algebra B T]

private def mvPolynomialIteratedPreimage (y : ι → K) (m : ℕ) : MvPolynomial ι T →ₗ[T] T ⊗[B] iteratedPreimage B y m :=
  (mvPolynomialIteratedPreimage_2 y m).baseChange T ∘ₗ (algebraTensorAlgEquiv B T).symm.toLinearMap

variable {B T}

private theorem algebraMapIdentity_115 (y : ι → K) (m : ℕ) (H : MvPolynomial ι B) :
    mvPolynomialIteratedPreimage B T y m (map (algebraMap B T) H) = 1 ⊗ₜ mvPolynomialIteratedPreimage_2 y m H := by
  simp [mvPolynomialIteratedPreimage, algebraTensorAlgEquiv_symm_map]

private theorem valueEqZero_1381 {y : ι → K} (hg : MvPolynomialAevalCondition_11 B y) (m : ℕ)
    {G : MvPolynomial ι T} (hG : G ∈ idealMvPolynomial_18 B T y) : mvPolynomialIteratedPreimage B T y m G = 0 := by
  suffices ∀ P, mvPolynomialIteratedPreimage B T y m (P * G) = 0 by simpa using this 1
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨H, hH, rfl⟩ := hx
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial d t =>
      have h0 : mvPolynomialIteratedPreimage_2 y m (monomial d 1 * H) = 0 :=
        Subtype.ext (hg _ (by rw [map_mul, RingHom.mem_ker.1 hH, mul_zero]) m)
      rw [show monomial d t * map (algebraMap B T) H =
          t • map (algebraMap B T) (monomial d 1 * H) by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one],
        map_smul, algebraMapIdentity_115, h0, tmul_zero, smul_zero]
    | add P Q hP hQ => rw [add_mul, map_add, hP, hQ, add_zero]
  | zero => simp
  | add x z _ _ hx hz => exact fun P => by rw [mul_add, map_add, hx, hz, add_zero]
  | smul a x _ hx => exact fun P => by rw [smul_eq_mul, ← mul_assoc]; exact hx _

private theorem isHomogeneousEqZ (y : ι → K) (m : ℕ) (z : T ⊗[B] iteratedPreimage B y m) :
    ∃ G : MvPolynomial ι T, G.IsHomogeneous m ∧ mvPolynomialIteratedPreimage B T y m G = z := by
  induction z using TensorProduct.inductionOn with
  | tmul t s =>
    obtain ⟨H, hH, hs⟩ := degreeEqTwist.1 s.2
    refine ⟨t • map (algebraMap B T) H, ?_, ?_⟩
    · rw [smul_eq_C_mul]
      exact (hH.map _).C_mul t
    · rw [map_smul, algebraMapIdentity_115, smul_tmul', smul_eq_mul, mul_one]
      congr 1
      exact Subtype.ext (by simp [mvPolynomialIteratedPreimage_2, homogeneousComponent_eq_self hH, hs])
  | add z w hz hw =>
    obtain ⟨G, hG, rfl⟩ := hz
    obtain ⟨H, hH, rfl⟩ := hw
    exact ⟨G + H, hG.add hH, map_add _ _ _⟩

private theorem baseChangeEqAeval {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ)
    (G : MvPolynomial ι T) : (iteratedPreimage_2 B y o m).baseChange T (mvPolynomialIteratedPreimage B T y m G) =
      aeval (fun a => (unitsTensorProduct B T hy o a : T ⊗[B] submoduleLeSum B y))
        (homogeneousComponent m G) := by
  obtain ⟨x, rfl⟩ := (algebraTensorAlgEquiv (σ := ι) B T).surjective G
  induction x using TensorProduct.inductionOn with
  | tmul t H =>
    have hc : homogeneousComponent m (map (algebraMap B T) H) =
        map (algebraMap B T) (homogeneousComponent m H) := by
      ext d
      simp only [coeff_homogeneousComponent, coeff_map]
      split_ifs <;> simp
    have hvImpl : aeval (R := B) (fun a => (valInvSubtype B hy o a : submoduleLeSum B y))
        (homogeneousComponent m H) = iteratedPreimage_2 B y o m (mvPolynomialIteratedPreimage_2 y m H) := by
      refine Subtype.ext ?_
      have h := comp_aeval_apply (R := B) (f := fun a => (valInvSubtype B hy o a : submoduleLeSum B y))
        (submoduleLeSum B y).val (homogeneousComponent m H)
      simp only [Subalgebra.coe_val] at h
      rw [h]
      simp only [iteratedPreimage_2, mvPolynomialIteratedPreimage_2, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, valInvSubtype, div_eq_inv_mul (y _)]
      rw [aevalEqAlgebraMap_3 (homogeneousComponent_isHomogeneous m H), inv_pow,
        inv_mul_eq_div]
    rw [algebraTensorAlgEquiv_tmul]
    simp only [map_smul]
    rw [hc, algebraMapIdentity_115, aeval_map_algebraMap, LinearMap.baseChange_tmul, ← hvImpl,
      ← Algebra.TensorProduct.includeRight_apply, comp_aeval_apply]
    rfl
  | add x w hx hw => simp only [map_add, hx, hw]

theorem injectiveIffMapEqZeroHomogeneous : MvPolynomialIsHomogeneousCondition_78 := by
  intro B K ι T _ _ _ _ _ y hy o m hg hG
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨G, monicInProof_33, rfl⟩ := isHomogeneousEqZ y m z
  refine valueEqZero_1381 hg m (hG G monicInProof_33 ?_)
  rwa [baseChangeEqAeval hy, homogeneousComponent_eq_self monicInProof_33] at hz

end Arithmetic.AbelianHeights.MinorPatches
