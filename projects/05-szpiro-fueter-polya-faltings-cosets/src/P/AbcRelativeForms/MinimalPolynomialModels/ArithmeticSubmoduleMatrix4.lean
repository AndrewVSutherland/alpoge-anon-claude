module
public import P.AbcRelativeForms.MinimalPolynomialModels.MinpolyIsRoot
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open MvPolynomial

theorem injectiveAlgebraMap_6 (s : ℕ) : Function.Injective (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s)) := by
  intro x y h
  have h' := congrArg Subtype.val h
  have e : ∀ z, ((algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s) z : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
      algebraMap (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s) (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) z) := fun z => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  rw [e, e] at h'
  exact IsFractionRing.injective (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) ((algebraMap (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s)).injective h')

theorem isTorsionFreeInProof_2 {R A : Type} [CommRing R] [Nontrivial R] [CommRing A] [IsDomain A]
    [Algebra R A] (h : Function.Injective (algebraMap R A)) : Module.IsTorsionFree R A :=
  ⟨fun r hr x y hxy => by
    have h0 : algebraMap R A r ≠ 0 := fun h0 => hr.ne_zero (h (h0.trans (map_zero _).symm))
    simp only [Algebra.smul_def] at hxy
    exact mul_left_cancel₀ h0 hxy⟩

end Arithmetic.WittVectorMethod.NumberFieldSide

open Arithmetic.WittVectorMethod.NumberFieldSide MvPolynomial in
theorem Arithmetic.WittVectorMethod.NumberFieldSide.arithmeticSubmoduleMatrix_10 : Arithmetic.WittVectorMethod.NumberFieldSide.DerivationMvPolynomialCondition_3 := by
  intro s t
  classical
  let f : mvPolynomialFractionRing_2 s →+* ℂ := eval₂Hom (Int.castRingHom ℂ) t
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  haveI : Algebra.IsIntegral (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s) := ⟨fun x => integralClosure.isIntegral x⟩
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := integralClosureIntermediateField s) (RingHom.ker f) ⊥
    (fun a ha => by
      change algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s) a ∈ (⊥ : Ideal (integralClosureIntermediateField s)) at ha
      rw [Ideal.mem_bot, ← map_zero (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s))] at ha
      rw [injectiveAlgebraMap_6 s ha]
      exact zero_mem _)
  have hQ' : Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s)) = RingHom.ker f := hQ
  haveI := hQp
  haveI : IsDomain (integralClosureIntermediateField s ⧸ Q) := Ideal.Quotient.isDomain Q
  letI : Algebra (mvPolynomialFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s))) (integralClosureIntermediateField s ⧸ Q) :=
    (Ideal.quotientMap Q (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s)) le_rfl).toAlgebra
  haveI : Algebra.IsIntegral (mvPolynomialFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s))) (integralClosureIntermediateField s ⧸ Q) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hqm, hqe⟩ := integralClosure.isIntegral x
    refine ⟨q.map (Ideal.Quotient.mk _), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_comp_mk, ← Polynomial.hom_eval₂,
      hqe, map_zero]⟩
  haveI : Module.IsTorsionFree (mvPolynomialFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s))) (integralClosureIntermediateField s ⧸ Q) :=
    isTorsionFreeInProof_2 Ideal.quotientMap_injective
  haveI : Algebra.IsAlgebraic (mvPolynomialFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s))) (integralClosureIntermediateField s ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have H : ∀ a ∈ Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s)), f a = 0 := fun a ha => by
    rw [hQ'] at ha
    exact (RingHom.mem_ker).1 ha
  letI : Algebra (mvPolynomialFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s))) ℂ :=
    (Ideal.Quotient.lift (Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s))) f H).toAlgebra
  haveI : Module.IsTorsionFree (mvPolynomialFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s))) ℂ :=
    isTorsionFreeInProof_2 (RingHom.lift_injective_of_ker_le_ideal _ H hQ'.ge)
  let φ : (integralClosureIntermediateField s ⧸ Q) →ₐ[mvPolynomialFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s))] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun i => ?_⟩
  have e : Ideal.Quotient.mk Q (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s) (X i)) =
      algebraMap (mvPolynomialFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s))) (integralClosureIntermediateField s ⧸ Q)
        (Ideal.Quotient.mk _ (X i)) := by
    rw [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk]
  change φ (Ideal.Quotient.mk Q (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s) (X i))) = t i
  rw [e, φ.commutes, RingHom.algebraMap_toAlgebra, Ideal.Quotient.lift_mk]
  simp [f]
