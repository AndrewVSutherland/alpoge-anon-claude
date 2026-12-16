module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.CharPAuxiliary

variable (p : ℕ)

def mvPolynomialInProof_641 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) : MvPolynomial (jacInProof s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

def finsuppSingle_33 {s m : ℕ} (v : Fin s × Fin m) : jacInProof s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

theorem mvPolynomialEqMonomial_11 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (mvPolynomialInProof_641 p v : MvPolynomial (jacInProof s m) R) = monomial (finsuppSingle_33 p v) 1 := by
  simp only [mvPolynomialInProof_641, finsuppSingle_33, X, monomial_pow, one_pow, Finsupp.smul_single_one, monomial_mul_monomial,
    mul_one]

theorem finsuppEqPow_10 {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (smoothTransitionLog p) (finsuppSingle_33 p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [finsuppSingle_33, map_add, Finsupp.weight_apply, smoothTransitionLog, Fin.val_succ]
  ring

theorem bindEqSupport {R : Type} [CommRing R] {s m : ℕ} (q : mvPolynomialWittVector_2 R s m) :
    bind₁ (mvPolynomialInProof_641 p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • finsuppSingle_33 p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [bind₁_monomial, mvPolynomialEqMonomial_11, monomial_pow, one_pow, ← monomial_sum_one,
    C_mul_monomial, mul_one]

theorem bindMemV {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ}
    (V : Submodule K R) (q : mvPolynomialWittVector_2 R s m) (hq : ∀ b, q.coeff b ∈ V) (a : jacInProof s m →₀ ℕ) :
    (bind₁ (mvPolynomialInProof_641 p) q).coeff a ∈ V := by
  rw [bindEqSupport, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq b
  · exact V.zero_mem

theorem bindMvPolynomial_3 {R : Type} [CommRing R] {s m W : ℕ} (q : mvPolynomialWittVector_2 R s m) (hW : PolynomialCondition (analyticAtMatrix p) W q) :
    PolynomialCondition (smoothTransitionLog p) (2 * W) (bind₁ (mvPolynomialInProof_641 p) q) := by
  intro a ha
  rw [bindEqSupport] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [Finset.mem_singleton.mp (support_monomial_subset hab), map_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hW b hb))
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_nsmul, finsuppEqPow_10, smul_eq_mul, smul_eq_mul, analyticAtMatrix]
  calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
    _ ≤ 2 * (b v * ((v.2 + 1 : ℕ) * p ^ (v.2 + 1 : ℕ))) := by
      gcongr
      omega

end Arithmetic.WittVectorMethod.BlowupSubstitution

theorem Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_5 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.WittVectorMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition_14 p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨MvPolynomial.bind₁ (Arithmetic.WittVectorMethod.BlowupSubstitution.mvPolynomialInProof_641 p) q,
    Arithmetic.WittVectorMethod.BlowupSubstitution.bindMemV p V q hq,
    Arithmetic.WittVectorMethod.BlowupSubstitution.bindMvPolynomial_3 p q hW, ?_⟩
  intro A _ _ f x u' u x' t hx' _ ht hxu
  have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by
    intro i j hj
    simpa using hxu i j hj
  have hinv : ∀ i, x' i = t i := by
    intro i
    have h1 := hx' i
    have h2 := ht i
    rw [hcoeff i 0 (Nat.zero_le m)] at h1
    rw [pow_zero] at h2
    calc x' i = (t i * (u' i).coeff 0) * x' i := by rw [h2, one_mul]
      _ = t i * ((u' i).coeff 0 * x' i) := by ring
      _ = t i := by rw [h1, mul_one]
  rw [pow_zero, one_mul, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂Hom_bind₁]
  congr 1
  congr 1
  funext v
  simp only [Arithmetic.WittVectorMethod.BlowupSubstitution.mvPolynomialInProof_641, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, Arithmetic.WittVectorMethod.BlowupSubstitution.elimCoeff, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Fin.val_succ, hinv]
  rw [hcoeff v.1 (v.2 + 1) v.2.isLt]
