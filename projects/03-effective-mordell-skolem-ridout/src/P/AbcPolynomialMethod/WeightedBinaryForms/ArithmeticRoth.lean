module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

local instance (priority := 2000) localPriority_8 (R : Type*) [CommRing R] : Algebra ℤ R :=
  (Int.castRingHom R).toAlgebra

theorem aevalEqEval_3 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (s : Fin 2 → A)
    (g : MvPolynomial (Fin 2) ℤ) : φ (aeval s g) = aeval (fun i => φ (s i)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, aeval_X, aeval_X]

theorem powDvdAeval_2 {A : Type*} [CommRing A] (a u : Fin 2 → A) (q : A)
    (g : MvPolynomial (Fin 2) ℤ) :
    q ^ 2 ∣ aeval (a + q • u) g - aeval a g -
      q * (u 0 * aeval a (pderiv 0 g) + u 1 * aeval a (pderiv 1 g)) := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    convert dvd_add hf hg using 1
    simp only [map_add]
    ring
  · rename_i f i hf
    obtain ⟨r, hr⟩ := hf
    have he : u 0 * aeval a (pderiv 0 (X i : MvPolynomial (Fin 2) ℤ)) +
        u 1 * aeval a (pderiv 1 (X i : MvPolynomial (Fin 2) ℤ)) = u i := by
      fin_cases i <;> simp [pderiv_X, Pi.single_apply]
    refine ⟨r * (a i + q * u i) + (u 0 * aeval a (pderiv 0 f) + u 1 * aeval a (pderiv 1 f)) * u i, ?_⟩
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, Pi.add_apply, Pi.smul_apply]
    linear_combination (a i + q * u i) * hr - q * aeval a f * he

theorem aevalIdentity_799 {S : Type*} [CommRing S] (p : ℕ) (s : Fin 2 → S) (g : MvPolynomial (Fin 2) ℤ) :
    aeval s (expand p g) = aeval (fun i => s i ^ p) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [expand_C, aeval_C, aeval_C]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, expand_X, map_pow, aeval_X, aeval_X]

theorem aevalIdentity_800 {S : Type*} [CommRing S] (p : ℕ) [hp : Fact p.Prime] [CharP S p] (s : Fin 2 → S)
    (g : MvPolynomial (Fin 2) ℤ) : aeval s g ^ p = aeval (fun i => s i ^ p) g := by
  haveI : ExpChar S p := ExpChar.prime hp.out
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [aeval_C, aeval_C]
    change (Int.castRingHom S c) ^ p = Int.castRingHom S c
    rw [eq_intCast, ← frobenius_def, map_intCast]
  · rename_i f g hf hg
    rw [map_add, map_add, add_pow_char, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

theorem expandDivisibility (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ)
    (m : Fin 2 →₀ ℕ) : (p : ℤ) ∣ (expand p Φ - Φ ^ p).coeff m := by
  have h : map (Int.castRingHom (ZMod p)) (expand p Φ - Φ ^ p) = 0 := by
    rw [map_sub, map_pow, map_expand, MvPolynomial.expand_zmod, sub_self]
  have hm : (Int.castRingHom (ZMod p)) ((expand p Φ - Φ ^ p).coeff m) = 0 := by
    rw [← MvPolynomial.coeff_map, h]
    rfl
  exact (CharP.intCast_eq_zero_iff (ZMod p) p _).1 hm

theorem mvPolynomialEqExpand_2 (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    C (p : ℤ) * mvPolynomialInProof_232 p Φ = expand p Φ - Φ ^ p := by
  conv_rhs => rw [as_sum (expand p Φ - Φ ^ p)]
  rw [mvPolynomialInProof_232, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [C_mul_monomial, Int.mul_ediv_cancel' (expandDivisibility p Φ m)]

theorem castRingHomEqAeval_2 (p : ℕ) [Fact p.Prime] (g : MvPolynomial (Fin 2) ℤ) :
    lo p (map (Int.castRingHom (intermediateFieldAlgebraicClosure p)) g) = aeval (fun i => (X (comapIffValuation i 0) : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp [lo]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, map_X, aeval_X]
    simp [lo]

theorem wittVectorEqCoeff_46 (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 0 w = w.coeff 0 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial]

theorem wittVectorEqCoeff_24 (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : A) * w.coeff 1 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ] <;> ring

theorem aevalIdentityIdentity_108 (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (i : Fin 2) :
    (aevalIdentity p notAlgebraicIndependent K i).coeff 0 = X (comapIffValuation i 0) ∧ (aevalIdentity p notAlgebraicIndependent K i).coeff 1 = X (comapIffValuation i 1) := by
  constructor <;> simp [aevalIdentity, comapIffValuation, notAlgebraicIndependent]

theorem wittVectorEqAevalIdentity_2 (p : ℕ) [Fact p.Prime] {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (i : Fin 2) :
    WittVector.map (map φ : idealMvPowerSeries K notAlgebraicIndependent →+* idealMvPowerSeries L notAlgebraicIndependent) (aevalIdentity p notAlgebraicIndependent K i) = aevalIdentity p notAlgebraicIndependent L i := by
  ext j : 1
  rw [WittVector.map_coeff]
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs
  · exact map_X φ _
  · exact map_zero (map φ)

theorem coeffEqPderiv_2 (p : ℕ) [hp : Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    (wittVectorSubfield_4 p Φ).coeff 1 = lo p (pderiv 0 (castRingHomInProof p Φ)) ^ p * X (comapIffValuation 0 1) +
      lo p (pderiv 1 (castRingHomInProof p Φ)) ^ p * X (comapIffValuation 1 1) + lo p (castRingHomMvPolynomial p Φ) := by
  have huni : (fun i => WittVector.map (map (Int.castRingHom (intermediateFieldAlgebraicClosure p)) : idealMvPowerSeries ℤ notAlgebraicIndependent →+* idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent)
      (aevalIdentity p notAlgebraicIndependent ℤ i)) = aevalIdentity p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) := by
    funext i
    exact wittVectorEqAevalIdentity_2 p _ i
  rw [show wittVectorSubfield_4 p Φ = aeval (aevalIdentity p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p)) Φ from rfl, ← huni, ← aevalEqEval_3 (WittVector.map (map (Int.castRingHom (intermediateFieldAlgebraicClosure p)) : idealMvPowerSeries ℤ notAlgebraicIndependent →+* idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent))
    (aevalIdentity p notAlgebraicIndependent ℤ) Φ, WittVector.map_coeff]
  have hg0 : (aeval (aevalIdentity p notAlgebraicIndependent ℤ) Φ).coeff 0 = aeval (fun i => (X (comapIffValuation i 0) : idealMvPowerSeries ℤ notAlgebraicIndependent)) Φ := by
    rw [← wittVectorEqCoeff_46 p, aevalEqEval_3]
    simp only [wittVectorEqCoeff_46, (aevalIdentityIdentity_108 p _).1]
  have hg1 : (aeval (aevalIdentity p notAlgebraicIndependent ℤ) Φ).coeff 0 ^ p + (p : idealMvPowerSeries ℤ notAlgebraicIndependent) * (aeval (aevalIdentity p notAlgebraicIndependent ℤ) Φ).coeff 1 =
      aeval ((fun i => (X (comapIffValuation i 0) : idealMvPowerSeries ℤ notAlgebraicIndependent) ^ p) + (p : idealMvPowerSeries ℤ notAlgebraicIndependent) • fun i => X (comapIffValuation i 1)) Φ := by
    rw [← wittVectorEqCoeff_24 p, aevalEqEval_3]
    refine congrArg (fun F => aeval F Φ) ?_
    funext i
    simp only [wittVectorEqCoeff_24, (aevalIdentityIdentity_108 p _).1, (aevalIdentityIdentity_108 p _).2, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hg0] at hg1
  obtain ⟨r, hr⟩ := powDvdAeval_2 (fun i => (X (comapIffValuation i 0) : idealMvPowerSeries ℤ notAlgebraicIndependent) ^ p) (fun i => X (comapIffValuation i 1))
    (p : idealMvPowerSeries ℤ notAlgebraicIndependent) Φ
  have hexpImpl := aevalIdentity_799 p (fun i => (X (comapIffValuation i 0) : idealMvPowerSeries ℤ notAlgebraicIndependent)) Φ
  have hc := congrArg (aeval (fun i => (X (comapIffValuation i 0) : idealMvPowerSeries ℤ notAlgebraicIndependent))) (mvPolynomialEqExpand_2 p Φ)
  rw [map_mul, aeval_C, map_sub, map_pow] at hc
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hc
  have hq : (p : idealMvPowerSeries ℤ notAlgebraicIndependent) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have key : (aeval (aevalIdentity p notAlgebraicIndependent ℤ) Φ).coeff 1 = aeval (fun i => (X (comapIffValuation i 0) : idealMvPowerSeries ℤ notAlgebraicIndependent)) (mvPolynomialInProof_232 p Φ) +
      (X (comapIffValuation 0 1) * aeval (fun i => (X (comapIffValuation i 0) : idealMvPowerSeries ℤ notAlgebraicIndependent) ^ p) (pderiv 0 Φ) +
        X (comapIffValuation 1 1) * aeval (fun i => (X (comapIffValuation i 0) : idealMvPowerSeries ℤ notAlgebraicIndependent) ^ p) (pderiv 1 Φ)) + (p : idealMvPowerSeries ℤ notAlgebraicIndependent) * r := by
    refine mul_left_cancel₀ hq ?_
    linear_combination hg1 + hr - hexpImpl - hc
  rw [key]
  simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero, aevalEqEval_3,
    map_X, map_pow]
  rw [castRingHomMvPolynomial, castRingHomEqAeval_2, castRingHomInProof, pderiv_map, pderiv_map, castRingHomEqAeval_2, castRingHomEqAeval_2, aevalIdentity_800 p,
    aevalIdentity_800 p]
  ring

theorem arithmeticRoth_81 (isWeightedHomogeneous_37 : PrimeMvPolynomialCondition_7) : PrimeMvPolynomialCondition_27 := by
  intro p _ Φ
  exact coeffEqPderiv_2 p Φ

end Arithmetic.Roth.WittDerivationOperator
