module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section

namespace Arithmetic.Deduction.RationalValues

open Polynomial IntermediateField

namespace BinaryPolynomialMonicCondition

namespace CoprimeCoeffConditionCondition

theorem aevalAevalEqEval {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (t w : A)
    (R : K[X][X]) : aevalAeval t w R = R.eval₂ (aeval t).toRingHom w := by
  change (aevalAeval t w).toRingHom R = eval₂RingHom (aeval t).toRingHom w R
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

end CoprimeCoeffConditionCondition

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem coeffNeBinaryPolynomial (f φ : BinaryPolynomialImpl) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    ∃ R : (ℚ⟮ι f⟯)[X][X], R ≠ 0 ∧ aevalAeval (ι (C X))⁻¹ (ι φ / ι (C X)) R = 0 := by
  classical
  set L : IntermediateField ℚ E := ℚ⟮ι f⟯
  set t : E := (ι (C X))⁻¹ with ht
  set w : E := ι φ / ι (C X) with hw
  set K1 : IntermediateField L E := IntermediateField.adjoin L {t}
  have htKImpl : t ∈ K1 := IntermediateField.mem_adjoin_simple_self L t
  have hxK : ι (C X) ∈ K1 := by
    have := K1.inv_mem htKImpl
    rwa [ht, inv_inv] at this
  have hfK : ι f ∈ K1 :=
    K1.algebraMap_mem ⟨ι f, IntermediateField.mem_adjoin_simple_self ℚ (ι f)⟩
  let ψ : ℚ[X] →+* K1 := Polynomial.eval₂RingHom (algebraMap ℚ K1) ⟨ι (C X), hxK⟩
  have hψ : (algebraMap K1 E).comp ψ = (algebraMap BinaryPolynomialImpl E).comp C := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · have h := RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* E)
        (((algebraMap K1 E).comp ψ).comp C) (((algebraMap BinaryPolynomialImpl E).comp C).comp C)) a
      exact h
    · simp [ψ, ι]
  have heval : ∀ g : BinaryPolynomialImpl, aeval (ι (X : BinaryPolynomialImpl)) (g.map ψ) = ι g := by
    intro g
    rw [aeval_def, eval₂_map, hψ, ι, ι, ← Polynomial.hom_eval₂, eval₂_C_X]
  have hY : IsIntegral K1 (ι (X : BinaryPolynomialImpl)) := by
    refine IsIntegral.of_aeval_monic (p := f.map ψ) (hm.map ψ) ?_ ?_
    · rw [hm.natDegree_map]
      omega
    · rw [heval]
      exact isIntegral_algebraMap (x := (⟨ι f, hfK⟩ : K1))
  have hφ : IsIntegral K1 (ι φ) := by
    rw [← heval]
    exact adjoin_le_integralClosure hY (Polynomial.aeval_mem_adjoin_singleton K1 (ι (X : BinaryPolynomialImpl)))
  have hIsIntegralEqBy_30 : IsIntegral K1 w := by
    rw [hw, div_eq_mul_inv]
    exact hφ.mul (isIntegral_algebraMap (x := (⟨t, htKImpl⟩ : K1)))
  set A : Subalgebra L E := Algebra.adjoin L {t} with hA
  have hwA : IsAlgebraic A w := hIsIntegralEqBy_30.isAlgebraic.restrictScalars A
  obtain ⟨p, hp0, hp⟩ := hwA
  let ev : L[X] →ₐ[L] A := (aeval t).codRestrict A fun q => by
    rw [hA, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  have logHeightLeFinrank : Function.Surjective ev := by
    rintro ⟨a, ha⟩
    rw [hA, Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, rfl⟩ := ha
    exact ⟨q, rfl⟩
  obtain ⟨R, rfl⟩ := Polynomial.map_surjective (ev : L[X] →+* A) logHeightLeFinrank p
  refine ⟨R, fun h => hp0 (by simp [h]), ?_⟩
  rw [CoprimeCoeffConditionCondition.aevalAevalEqEval]
  rw [aeval_def, eval₂_map] at hp
  exact hp

end BinaryPolynomialMonicCondition

end Arithmetic.Deduction.RationalValues
