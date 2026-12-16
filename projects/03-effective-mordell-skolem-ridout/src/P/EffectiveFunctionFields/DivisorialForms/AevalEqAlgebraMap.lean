module
public import P.EffectiveFunctionFields.DivisorialForms.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem supportBound_3 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  have e : ∀ r : MvPolynomial σ ℤ, r.support ⊆ p.support ∪ q.support →
      ∑ a ∈ r.support, (r.coeff a).natAbs = ∑ a ∈ p.support ∪ q.support, (r.coeff a).natAbs := by
    intro r hr
    refine Finset.sum_subset hr fun a _ ha => ?_
    rw [notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [e _ support_add, e p Finset.subset_union_left, e q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)

private theorem supportBound_6 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportBound_3 _ _).trans (Nat.add_le_add_left ih _)

private theorem mvPolynomialEqMonomial_23 {η : Type} (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) :
    (mvPolynomialInProof_216 σ : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ η) ℤ) =
      monomial (∑ s, Finsupp.single (Sum.inl (σ s)) 1) 1 := by
  rw [monomial_sum_one]
  rfl

private theorem cardEqPow_2 : card (CharZeroDerivationRankGermData g 2) = 4 ^ g := by
  simp only [CharZeroDerivationRankGermData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem boundedDegreeCard_22 {η : Type} {b : ℕ} (n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ)
    (hn : ∀ σ, (n σ).natAbs ≤ b) :
    Bounded (4 ^ g + card (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) * b) (mvPolynomialInProof_234 (η := η) n) := by
  classical
  unfold mvPolynomialInProof_234
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, mvPolynomialInProof_216]
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X, Finset.sum_const, Finset.card_univ, cardEqPow_2, smul_eq_mul, mul_one]
    omega
  · refine (supportBound_6 _ _).trans ?_
    have h1 : ∀ σ, ∑ a ∈ (C (n σ) * mvPolynomialInProof_216 (η := η) σ).support,
        ((C (n σ) * mvPolynomialInProof_216 (η := η) σ).coeff a).natAbs ≤ b := by
      intro σ
      rw [mvPolynomialEqMonomial_23, C_mul_monomial, mul_one]
      exact (Finset.sum_le_sum_of_subset support_monomial_subset).trans (by simpa using hn σ)
    refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
theorem aevalEqAlgebraMap_29 (P : GenRootAlgebraMapWeightedData g M) {B : ℕ} (n₂ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) (h₂ : subalgebraOpens_6 M n₂ ≠ 0) (hB : ∀ σ, (n₂ σ).natAbs ≤ B)
    (σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) (hValuationGt : ArithmeticAbelianHeightsCondition_9 σ₀)
    (h₀ : (expInProof_16 M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.CardCarrier ℤ), r ≤ card (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) + 1 ∧
      (∀ k, Bounded (4 ^ g + card (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) * (B + 1)) (ch k)) ∧
      (∀ k, (ch k).IsWeightedHomogeneous P.expBound (4 ^ g)) ∧
      (∀ k, ∃ n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ, (∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
        aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n)) ∧
      (∀ k, aeval P.cardCarrier (ch k) ≠ 0) ∧
      (∀ σ, ArithmeticAbelianHeightsCondition_9 σ → (expInProof_16 M σ).1 ≠ 0 → ∃ k,
        aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ).1) ∧
      ∃ k₁ k₂, aeval P.cardCarrier (ch k₁) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ₀).1 ∧
        aeval P.cardCarrier (ch k₂) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂) := by
  classical
  let optionInProof_4 : Option {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M //
      ArithmeticAbelianHeightsCondition_9 σ ∧ (expInProof_16 M σ).1 ≠ 0} → (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have hByIdentity_340 : ∀ o σ, optionInProof_4 o σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [optionInProof_4, hs] at h
  have hnB : ∀ o σ, (optionInProof_4 o σ).natAbs ≤ B + 1 := by
    rintro (_ | σ') σ
    · exact (hB σ).trans (Nat.le_succ B)
    · dsimp only [optionInProof_4, Option.elim]
      split_ifs <;> simp
  have hte : ∀ σ', subalgebraOpens_6 M (optionInProof_4 (some σ')) = (expInProof_16 M σ'.1).1 := by
    intro σ'
    simp [optionInProof_4, subalgebraOpens_6]
  have hnz : ∀ o, subalgebraOpens_6 M (optionInProof_4 o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M //
    ArithmeticAbelianHeightsCondition_9 σ ∧ (expInProof_16 M σ).1 ≠ 0})
  refine ⟨_, fun k => mvPolynomialInProof_234 (optionInProof_4 (e.symm k)), ?_, fun k => boundedDegreeCard_22 _ (hnB _),
    fun k => P.mvPolynomialInProof_406 _,
    fun k => ⟨_, hByIdentity_340 _, P.aevalCardCarrier _⟩, fun k => ?_, fun σ hσ algebraMapInProof_146 => ⟨e (some ⟨σ, hσ, algebraMapInProof_146⟩), ?_⟩,
    e (some ⟨σ₀, hValuationGt, h₀⟩), e none, ?_, ?_⟩
  · rw [Fintype.card_option]
    exact Nat.add_le_add_right (Fintype.card_subtype_le _) 1
  · rw [P.aevalCardCarrier]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.aevalCardCarrier, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aevalCardCarrier, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aevalCardCarrier]
    rfl

end Arithmetic.AbelianHeights.SizedThetaPresentations
