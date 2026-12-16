import P.AbcPolynomialMethod.AbcNullCertificates.MvPolynomialMvPolynomialCondition

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

theorem grpOverEqAeval_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (LtImpl r) ℤ) :
    grpOver p (arithmeticInProof_2 r m) K (map (Int.castRingHom K) f) =
      ((aeval (aevalIdentity p (arithmeticInProof_2 r m) K) f).coeff 0) ^ p ^ m := by
  haveI : CharP (idealMvPowerSeries K (arithmeticInProof_2 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (idealMvPowerSeries K (arithmeticInProof_2 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (arithmeticInProof_2 r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (idealMvPowerSeries K (arithmeticInProof_2 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalIdentity p (arithmeticInProof_2 r m) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((grpOver p (arithmeticInProof_2 r m) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (idealMvPowerSeries K (arithmeticInProof_2 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalIdentity p (arithmeticInProof_2 r m) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, grpOver, arithmeticInProof_2, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this

def subInProof_38 (m : ℕ) (j : Fin 7) : elimInr (fun _ : Fin 7 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩

theorem finsuppEqOne_5 (p : ℕ) [Fact p.Prime] (m : ℕ) (j : Fin 7) :
    asIdealEqP p (1 : Fin 7 → ℝ) (Finsupp.single (subInProof_38 m j) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natDegreeBound, subInProof_38, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem haveICharP : PrimeCharPCondition_15 := by
  intro p _ r m k j hk
  haveI : CharP (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).injective p
  let v := subInProof_38 m j
  have hsupp : (X v ^ p ^ m : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin 7 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegImpl := finsuppEqOne_5 p m j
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
  · rw [grpOverEqAeval_3]
    simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl

end Arithmetic.A
