import P.ArithmeticMiyaokaYau.FunctionDegrees.EquivPerm
noncomputable section
namespace Arithmetic.EffectiveFormImpl.DegreeOfDegreeOfCTheory
open MvPolynomial IntermediateField

theorem small {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hu : Transcendental ℂ u)
    [FiniteDimensional ℂ⟮u⟯ K] : ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧ aeval ![u, v] Q = 0 ∧
      Q.degreeOf 1 ≤ Module.finrank ℂ⟮u⟯ K := by
  let F := ℂ⟮u⟯
  let w : F := ⟨u, mem_adjoin_simple_self ℂ u⟩
  let φ : Polynomial ℂ →+* F := (Polynomial.aeval w).toRingHom
  letI : Algebra (Polynomial ℂ) F := φ.toAlgebra
  have hcomp : (algebraMap F K).comp (algebraMap (Polynomial ℂ) F) = (Polynomial.aeval u).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [RingHom.algebraMap_toAlgebra, φ]
    · simp [RingHom.algebraMap_toAlgebra, φ, w]
  have hInjectiveEqAlgebraMap : Function.Injective ((algebraMap F K).comp (algebraMap (Polynomial ℂ) F)) := by
    rw [hcomp]; exact (transcendental_iff_injective.1 hu)
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) F) := fun a b h =>
    hInjectiveEqAlgebraMap (by simp only [RingHom.comp_apply, h])
  haveI : FaithfulSMul (Polynomial ℂ) F := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have surj : ∀ z : F, ∃ x y, z = algebraMap (Polynomial ℂ) F x / algebraMap (Polynomial ℂ) F y := by
    intro z
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℂ) (α := u) z.1).1 z.2
    refine ⟨r, s, (algebraMap F K).injective ?_⟩
    rw [map_div₀]
    have h1 := RingHom.congr_fun hcomp r
    have h2 := RingHom.congr_fun hcomp s
    simp only [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
    exact hrs
  haveI : IsFractionRing (Polynomial ℂ) F := IsFractionRing.of_field (R := Polynomial ℂ) (K := F) surj
  have hviImpl : IsIntegral F v := IsIntegral.of_finite F v
  let m := minpoly F v
  have hm0 : m ≠ 0 := minpoly.ne_zero hviImpl
  obtain ⟨b, hb, hQp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℂ)) m
  set ToRToRIdentityCondition := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℂ)) m
  have hb0Impl : algebraMap (Polynomial ℂ) F b ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hb)
  have hsmImpl : b • m = Polynomial.C (algebraMap (Polynomial ℂ) F b) * m := by
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  have hdegImpl : ToRToRIdentityCondition.natDegree = m.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hQp, hsmImpl, Polynomial.natDegree_C_mul hb0Impl]
  have hFinSuccEquiv : ToRToRIdentityCondition ≠ 0 := by
    intro h
    have : b • m = 0 := by rw [← hQp, h, Polynomial.map_zero]
    rw [hsmImpl] at this
    exact hm0 ((mul_eq_zero.1 this).resolve_left (Polynomial.C_ne_zero.2 hb0Impl))
  have logHeightLeFinrank : ToRToRIdentityCondition.eval₂ (Polynomial.aeval u).toRingHom v = 0 := by
    rw [← hcomp, ← Polynomial.eval₂_map, hQp, hsmImpl]
    rw [← Polynomial.aeval_def, map_mul, minpoly.aeval, mul_zero]
  let ι : Polynomial ℂ →+* MvPolynomial (Fin 1) ℂ := (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℂ)).toRingHom
  have hι : (aeval fun _ : Fin 1 => u).toRingHom.comp ι = (Polynomial.aeval u).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [ι]
    · simp [ι]
  have hInjectiveIdentity_42 : Function.Injective ι := fun a b h => by
    have := congrArg (aeval fun _ : Fin 1 => u) h
    have h1 := RingHom.congr_fun hι a
    have h2 := RingHom.congr_fun hι b
    simp only [RingHom.comp_apply] at h1 h2
    exact (transcendental_iff_injective.1 hu) (h1.symm.trans (Eq.trans this h2))
  let LatticeSubmoduleCondition := (finSuccEquiv ℂ 1).symm (ToRToRIdentityCondition.map ι)
  refine ⟨rename equivPerm LatticeSubmoduleCondition, ?_, ?_, ?_⟩
  · intro h
    have h1 : LatticeSubmoduleCondition = 0 := rename_injective _ (Equiv.injective equivPerm) (by rw [h, map_zero])
    have h2 : ToRToRIdentityCondition.map ι = 0 := by
      rw [← (finSuccEquiv ℂ 1).apply_symm_apply (ToRToRIdentityCondition.map ι)]
      show (finSuccEquiv ℂ 1) LatticeSubmoduleCondition = 0
      rw [h1, map_zero]
    exact hFinSuccEquiv (Polynomial.map_injective ι hInjectiveIdentity_42 (by rw [h2, Polynomial.map_zero]))
  · rw [aevalIdentity_109, aevalEqFinSuccEquiv, AlgEquiv.apply_symm_apply, Polynomial.eval₂_map, hι]
    exact logHeightLeFinrank
  · have h1 := degreeOf_rename_of_injective (Equiv.injective equivPerm) (p := LatticeSubmoduleCondition) 0
    rw [show equivPerm 0 = 1 from rfl] at h1
    rw [h1, ← natDegree_finSuccEquiv, AlgEquiv.apply_symm_apply,
      Polynomial.natDegree_map_eq_of_injective hInjectiveIdentity_42, hdegImpl]
    exact minpoly.natDegree_le v

end Arithmetic.EffectiveFormImpl.DegreeOfDegreeOfCTheory
