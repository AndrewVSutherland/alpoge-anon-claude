import P.NumberFieldHouses.WeightedWittVectors.PrimeCharPCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms.WittVectorWeights (residualByPow)

namespace PrimeCharPCondition_15

theorem grpOverEqEval (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (IhCases r) (WittVector p K)) :
    grpOver p (arithmeticInProof_2 r m) K (map (residualByPow p K m) f) =
      (eval₂ (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) (aevalIdentity p (arithmeticInProof_2 r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (idealMvPowerSeries K (arithmeticInProof_2 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (idealMvPowerSeries K (arithmeticInProof_2 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (arithmeticInProof_2 r m) K).toRingHom.comp (map (residualByPow p K m)) =
      (iterateFrobenius (idealMvPowerSeries K (arithmeticInProof_2 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) (aevalIdentity p (arithmeticInProof_2 r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [residualByPow, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [grpOver, iterateFrobenius_def, WittVector.constantCoeff_apply, arithmeticInProof_2]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem finsuppEqMul_2 (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : elimInr (fun _ : ι => m + 1))
    (hvImpl : v.1.2 = 0) : asIdealEqP p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natDegreeBound, nsmul_eq_mul, Nat.cast_pow, hvImpl, zero_add]
  field_simp
  ring

end PrimeCharPCondition_15

open PrimeCharPCondition_15 in
theorem haveICharP : PrimeCharPCondition_15 := by
  intro p _ K _ _ r m k ρ j hk
  let v : elimInr (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : idealMvPowerSeries K (fun _ : Fin 5 => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegImpl := finsuppEqMul_2 p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupport_3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegImpl.ge
  · refine (depIffSupport (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegImpl]
    exact_mod_cast hk
  · rw [grpOverEqEval]
    simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
