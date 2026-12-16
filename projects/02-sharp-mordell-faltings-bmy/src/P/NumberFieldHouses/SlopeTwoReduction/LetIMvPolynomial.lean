import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldHeightOneSpectrum

noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial TensorProduct

namespace KaehlerDifferentialCondition
variable {R : Type} [CommRing R] {r : ℕ}

theorem mvPolynomialEqAeval_50 (s : Fin r → R) (P : MvPolynomial (Fin r) ℤ) :
    (aeval (fun i => C (s i) + X i : Fin r → MvPolynomial (Fin r) R) P).coeff 0 = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_intCast, eq_intCast, ← map_intCast (C : R →+* MvPolynomial (Fin r) R), coeff_zero_C]
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, mul_add, MvPolynomial.coeff_add, mul_comm _ (C (s i)), coeff_C_mul, hp, coeff_mul_X']
    simp [mul_comm]

theorem coeffIdentity_187 (i : Fin r) (A B : MvPolynomial (Fin r) R) :
    (A * B).coeff (Finsupp.single i 1) =
      A.coeff 0 * B.coeff (Finsupp.single i 1) + A.coeff (Finsupp.single i 1) * B.coeff 0 := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

theorem finsuppIdentity_53 {μ : Fin r →₀ ℕ} (hμ : μ.degree < 2) :
    μ = 0 ∨ ∃ i, μ = Finsupp.single i 1 := by
  by_cases h : μ = 0
  · exact Or.inl h
  right
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h
  have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  obtain ⟨ν, rfl⟩ := exists_add_of_le hle
  rw [map_add, Finsupp.degree_single] at hμ
  have hν : ν.degree = 0 := by omega
  rw [(Finsupp.degree_eq_zero_iff ν).mp hν, add_zero]
  exact ⟨i, rfl⟩

end KaehlerDifferentialCondition

open KaehlerDifferentialCondition in
theorem letIMvPolynomial : KaehlerDifferentialCondition := by
  intro R _ x hx r s hs
  letI : Algebra (MvPolynomial (Fin r) ℤ) R := (aeval s).toRingHom.toAlgebra
  have hmapImpl : ∀ P : MvPolynomial (Fin r) ℤ, algebraMap (MvPolynomial (Fin r) ℤ) R P = aeval s P := fun _ => rfl
  have hsurj : Function.Surjective (algebraMap (MvPolynomial (Fin r) ℤ) R) := hs
  set T := (aeval (fun i => C (s i) + X i : Fin r → MvPolynomial (Fin r) R) :
    MvPolynomial (Fin r) ℤ →ₐ[ℤ] MvPolynomial (Fin r) R) with hT
  let d : Fin r → Derivation ℤ (MvPolynomial (Fin r) ℤ) R := fun i =>
    Derivation.mk'
      { toFun := fun P => (T P).coeff (Finsupp.single i 1)
        map_add' := fun P Q => by rw [map_add, MvPolynomial.coeff_add]
        map_smul' := fun c P => by rw [map_zsmul, MvPolynomial.coeff_smul, RingHom.id_apply] }
      (fun a b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, coeffIdentity_187, Algebra.smul_def, hmapImpl, hT,
          mvPolynomialEqAeval_50]
        ring)
  have hd : ∀ i P, d i P = (T P).coeff (Finsupp.single i 1) := fun _ _ => rfl
  obtain ⟨P₀, hP₀⟩ := hs x
  replace hP₀ : aeval s P₀ = x := hP₀
  have h1 : KaehlerDifferential.mapBaseChange ℤ (MvPolynomial (Fin r) ℤ) R
      (1 ⊗ₜ KaehlerDifferential.D ℤ (MvPolynomial (Fin r) ℤ) P₀) = 0 := by
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, hmapImpl]
    exact (congrArg _ hP₀).trans hx
  obtain ⟨c, hc⟩ :=
    (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange ℤ (MvPolynomial (Fin r) ℤ) R hsurj _).mp h1
  obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ c
  rw [KaehlerDifferential.kerCotangentToTensor_toCotangent] at hc
  have rEqZero : aeval s f.1 = 0 := RingHom.mem_ker.mp f.2
  have evalPderiv_4 : ∀ i, d i f.1 = d i P₀ := by
    intro i
    have := congrArg (LinearMap.liftBaseChange R (d i).liftKaehlerDifferential) hc
    simpa only [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, one_smul] using this
  refine ⟨P₀ - f.1, fun μ hμ => ?_⟩
  rcases finsuppIdentity_53 hμ with rfl | ⟨i, rfl⟩
  · rw [mvPolynomialEqAeval_50, map_sub, hP₀, rEqZero, sub_zero, coeff_zero_C]
  · rw [coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero), map_sub, coeff_sub, ← hd, ← hd,
      evalPderiv_4, sub_self]

end Arithmetic.AllDegreesForm
