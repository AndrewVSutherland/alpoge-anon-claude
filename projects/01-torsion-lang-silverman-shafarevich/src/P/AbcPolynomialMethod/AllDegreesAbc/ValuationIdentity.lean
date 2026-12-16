import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldMvPolynomialCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport mvPolynomialSupport_3 zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

namespace RenameMonomialCoeAevalEqEvalTheory

section Hom
variable {ι : Type} {s : ℕ}

theorem aevalIdentity_135 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem mvPolynomialInProof_478 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    mvPolynomialInProof_76 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (aevalIff_5 : ArithmeticCarrier ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold mvPolynomialInProof_76
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem aevalMvPolynomial_8 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : ArithmeticCarrier ι Unit s → A) (y : ι → A) (hx : ∀ i, x (Sum.inl i) = y i * x aevalIff_5 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (mvPolynomialInProof_76 (s := s) w E U) = x aevalIff_5 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x aevalIff_5 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [mvPolynomialInProof_478, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aevalIdentity_135, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem aevalIdentity_159 (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def valuationIdentity_4 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : ArithmeticCarrier ι Unit s → F :=
  fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l

theorem valuationIdentity_70 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    valuationIdentity_4 (s := s) n k q J τ z u c aevalIff_5 = 1 / (q : F) ^ logMvPolynomial n k q J := by
  simp [valuationIdentity_4, inlInr_19, inlInr_20, aevalIff_5]

theorem valuationIdentity_96 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    valuationIdentity_4 (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * valuationIdentity_4 (s := s) n k q J τ z u c aevalIff_5 ^ zilberPinkHeightsIdentity n k τ l := by
  rw [valuationIdentity_70, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem aevalValuationIdentity {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (valuationIdentity_4 (s := s) n k q J τ z u c) (mvPolynomialInProof_76 (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup_2 n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ supportSup_2 n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (zilberPinkHeightsIdentity n k τ) a) ha
  rw [aevalMvPolynomial_8 (zilberPinkHeightsIdentity n k τ) (supportSup_2 n k τ ρ i) (ρ i) _ (fun l => (z l : F)) (valuationIdentity_96 n k q J τ z u c) hE,
    aevalIdentity_159, hρ i]
  simp

theorem aevalValuationIdentity_2 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (valuationIdentity_4 (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (inrInProof j () 0) * X (inrInProof j () 1) : MvPolynomial (ArithmeticCarrier ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [valuationIdentity_4, inlInr_19, inlInr_20, inrInProof]
  field_simp
  ring

theorem aevalValuationIdentity_3 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (valuationIdentity_4 (s := s) n k q J τ z u c)
      (X (inrInProof j () 2) * X aevalIff_5 + X (inrInProof j () 3) * X (inrInProof j () 0) - 1 : MvPolynomial (ArithmeticCarrier ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, valuationIdentity_70]
  simp [valuationIdentity_4, inlInr_19, inlInr_20, inrInProof]
  field_simp
  ring

end Field

end RenameMonomialCoeAevalEqEvalTheory

open RenameMonomialCoeAevalEqEvalTheory in
theorem castNeZeroNeZero_3 : NumberFieldMvPolynomialCondition_50 := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have hq0Impl : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (valuationIdentity_4 n k q J τ z u c) (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact aevalValuationIdentity hρ i
    · cases f
      fin_cases a
      · exact aevalValuationIdentity_2 hq0Impl j
      · exact aevalValuationIdentity_3 hq0Impl j
  · simp only [arithmeticAllDegreesForm_6, inrAevalIff, hj, ↓reduceDIte]
    rfl

end Arithmetic.AllDegreesForm.WeightedHomogenization
