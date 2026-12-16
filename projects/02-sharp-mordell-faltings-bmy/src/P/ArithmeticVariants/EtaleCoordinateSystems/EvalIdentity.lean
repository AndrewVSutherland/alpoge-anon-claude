module
public import P.BombieriLangHeights.DivisorialModels.ValuationValuationSubring
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff
public import P.ArithmeticVariants.EtaleCoordinateSystems.DualLift

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

namespace ModelTranscendentalCondition

section Size
variable {σ : Type}

theorem boundedDegree_124 {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc : Bounded h (X i * c)) :
    Bounded h c :=
  MvPolynomialBoundedDegreeCondition.boundedDegree_24 (fun b => b + Finsupp.single i 1) (add_left_injective _)
    (fun b => by rw [mul_comm, coeff_mul_X]) (fun b => by rw [map_add]; exact Nat.le_add_right _ _) hc

theorem mvPolynomialBoundedDegree_5 {h : ℕ} (i : σ) :
    ∀ (a : ℕ) {c : MvPolynomial σ ℤ}, Bounded h (X i ^ a * c) → Bounded h c
  | 0, c, hc => by simpa using hc
  | a + 1, c, hc => mvPolynomialBoundedDegree_5 i a (boundedDegree_124 i (by rwa [pow_succ', mul_assoc] at hc))

theorem aLeH {h a : ℕ} {i : σ} {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : Bounded h c)
    (hd : X i ^ a ∣ c) : a ≤ h := by
  obtain ⟨d, rfl⟩ := hd
  have hd0Impl : d ≠ 0 := by rintro rfl; exact hc0 (mul_zero _)
  have := hc.1
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero i)) hd0Impl, totalDegree_X_pow] at this
  omega

theorem pEqPolynomial {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : Bounded h c) :
    ∃ a c', a ≤ h ∧ c = X i ^ a * c' ∧ Bounded h c' ∧ ¬ X i ∣ c' := by
  classical
  have hex : ∃ a, ¬ X i ^ (a + 1) ∣ c := ⟨h, fun hd => by have := aLeH hc0 hc hd; omega⟩
  set a := Nat.find hex with ha
  have hdvd : X i ^ a ∣ c := by
    rcases Nat.eq_zero_or_eq_succ_pred a with h0 | h1
    · rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨c', hc'⟩ := hdvd
  refine ⟨a, c', aLeH hc0 hc ⟨c', hc'⟩, hc', mvPolynomialBoundedDegree_5 i a (hc' ▸ hc), ?_⟩
  rintro ⟨e, rfl⟩
  exact Nat.find_spec hex ⟨e, by rw [pow_succ, mul_assoc]; exact hc'⟩

end Size

section Field
variable {K : Type} [Field K] {n : ℕ}

theorem aevalMemAdjoin {S : Subring K} {z : Fin n → K} (hz : ∀ j, z j ∈ S) (c : MvPolynomial (Fin n) ℤ) :
    aeval z c ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C m => simpa using S.intCast_mem m
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (hz j)

theorem evalIdentity_32 [CharZero K] {h : ℕ} {z : Fin n → K} (i : Fin n) {a : K}
    (hz : AlgebraicIndependent ℚ z) (ha : AlgOfSize h z a) :
    ∃ p : Polynomial (MvPolynomial (Fin n) ℤ), (p.map (aeval z).toRingHom).eval a = 0 ∧
      (∀ l, Bounded h (p.coeff l)) ∧ ∃ l, ¬ X i ∣ p.coeff l := by
  classical
  obtain ⟨H, hH0, boundedDegree_138, hAnalyticOnNhdEqIsOpenBall⟩ := ha
  set q := optionEquivLeft ℤ (Fin n) H with hq
  have hqb := (MvPolynomialBoundedDegreeCondition.optionEquivLeftInProof boundedDegree_138).2
  have hq0Impl : q ≠ 0 := by
    rw [hq]; exact fun h0 => hH0 ((optionEquivLeft ℤ (Fin n)).injective (h0.trans (map_zero _).symm))
  obtain ⟨l₀, hl₀⟩ : ∃ l, q.coeff l ≠ 0 := by
    by_contra hallImpl; push_neg at hallImpl; exact hq0Impl (Polynomial.ext fun l => by simp [hallImpl l])
  have hex : ∃ a, ¬ ∀ l, X i ^ (a + 1) ∣ q.coeff l :=
    ⟨h, fun hd => by have := aLeH hl₀ (hqb l₀) (hd l₀); omega⟩
  set e := Nat.find hex with he
  have hdvd : ∀ l, X i ^ e ∣ q.coeff l := by
    rcases Nat.eq_zero_or_eq_succ_pred e with h0 | h1
    · intro l; rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨p, hp⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hdvd
  have hcoeff : ∀ l, q.coeff l = X i ^ e * p.coeff l := fun l => by
    rw [hp, Polynomial.coeff_C_mul]
  refine ⟨p, ?_, fun l => mvPolynomialBoundedDegree_5 i e ((hcoeff l) ▸ hqb l), ?_⟩
  · have h1 := Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix.EtaleCoordinatesCharZeroCondition.optionEquivLeftEqAeval_6 z a H
    rw [hAnalyticOnNhdEqIsOpenBall, ← hq, hp, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at h1
    refine (mul_eq_zero.mp h1).resolve_left ?_
    simpa using pow_ne_zero e (hz.ne_zero i)
  · obtain ⟨l, hl⟩ := not_forall.mp (Nat.find_spec hex)
    refine ⟨l, fun ⟨d, hd⟩ => hl ⟨d, ?_⟩⟩
    rw [pow_succ, mul_assoc, ← hd]; exact hcoeff l

end Field

end ModelTranscendentalCondition

end Arithmetic.DivisorialModels
