module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.SubringGeneratesReducedActionData
open MvPolynomial

variable {E : Type} [Field E] (O : ValuationSubring E)

private lemma valuationBound_133 {γ : O.ValueGroup} {a b c d : E} (hac : O.valuation (a - c) ≤ γ)
    (hbdImpl : O.valuation (b - d) ≤ γ) (hb : O.valuation b ≤ 1) (hc : O.valuation c ≤ 1) :
    O.valuation (a * b - c * d) ≤ γ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine O.valuation.map_add_le ?_ ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hac hb
  · simpa using mul_le_mul' hc hbdImpl

private lemma addIdentity_828 (a₁₁ a₁₀ addIdentity_1287 addIdentity_1290 b₁₁ addIdentity_1289 addIdentity_1288 addIdentity_1291 : E) :
    a₁₁ * b₁₁ - a₁₀ * addIdentity_1289 - addIdentity_1287 * addIdentity_1288 + addIdentity_1290 * addIdentity_1291 = (a₁₁ - a₁₀ - addIdentity_1287 + addIdentity_1290) * b₁₁ +
      (a₁₀ - addIdentity_1290) * (b₁₁ - addIdentity_1289) + (addIdentity_1287 - addIdentity_1290) * (b₁₁ - addIdentity_1288) + addIdentity_1290 * (b₁₁ - addIdentity_1289 - addIdentity_1288 + addIdentity_1291) := by
  ring

private lemma valuationLeMul_5 {γ γ' : O.ValueGroup} {m a b c d b₁₁ : E}
    (hm : O.valuation m ≤ γ * γ') (hValuationLeOne_3 : O.valuation b₁₁ ≤ 1) (ha : O.valuation a ≤ γ) (hb : O.valuation b ≤ γ')
    (hc : O.valuation c ≤ γ') (hd : O.valuation d ≤ γ) :
    O.valuation (m * b₁₁ + a * b + c * d) ≤ γ * γ' := by
  refine O.valuation.map_add_le (O.valuation.map_add_le ?_ ?_) ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hm hValuationLeOne_3
  · exact mul_le_mul' ha hb
  · rw [mul_comm γ]; exact mul_le_mul' hc hd

def subringInProof_261 (γ γ' : O.ValueGroup) : Subring (E × E × E × E) where
  carrier := {a | a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
    O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
    O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
    O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ'}
  mul_mem' := by
    rintro ⟨a₁₁, a₁₀, addIdentity_1287, addIdentity_1290⟩ ⟨b₁₁, addIdentity_1289, addIdentity_1288, addIdentity_1291⟩ ⟨ha₁, ha₂, ha₃, hHahnSeriesIdentity_3, mulFinsum, hHahnSeriesIdentity_4, mulFinsum_2, mulFinsum_3, negSub_2⟩
      ⟨hb₁, hb₂, hMulIdentity_15, hNormLtOne, hValuationIdentityIdentity_12, hNormLtOne_2, hValuationIdentityIdentity_9, hNormLtOne_3, negSub⟩
    dsimp only at *
    simp only [← O.valuation_le_one_iff] at ha₁ ha₂ ha₃ hHahnSeriesIdentity_3 hb₁ hb₂ hMulIdentity_15 hNormLtOne
    simp only [Prod.mk_mul_mk, Set.mem_setOf_eq, ← O.valuation_le_one_iff, map_mul]
    refine ⟨mul_le_one' ha₁ hb₁, mul_le_one' ha₂ hb₂, mul_le_one' ha₃ hMulIdentity_15, mul_le_one' hHahnSeriesIdentity_3 hNormLtOne,
      valuationBound_133 O mulFinsum hValuationIdentityIdentity_12 hb₁ ha₃, valuationBound_133 O hHahnSeriesIdentity_4 hNormLtOne_2 hb₂ hHahnSeriesIdentity_3,
      valuationBound_133 O mulFinsum_2 hValuationIdentityIdentity_9 hb₁ ha₂, valuationBound_133 O mulFinsum_3 hNormLtOne_3 hMulIdentity_15 hHahnSeriesIdentity_3, ?_⟩
    rw [addIdentity_828]
    refine O.valuation.map_add_le (valuationLeMul_5 O negSub_2 hb₁ hHahnSeriesIdentity_4 hValuationIdentityIdentity_9 mulFinsum_3 hValuationIdentityIdentity_12) ?_
    rw [map_mul]
    simpa using mul_le_mul' hHahnSeriesIdentity_3 negSub
  one_mem' := by simp
  add_mem' := by
    rintro ⟨a₁₁, a₁₀, addIdentity_1287, addIdentity_1290⟩ ⟨b₁₁, addIdentity_1289, addIdentity_1288, addIdentity_1291⟩ ⟨ha₁, ha₂, ha₃, hHahnSeriesIdentity_3, mulFinsum, hHahnSeriesIdentity_4, mulFinsum_2, mulFinsum_3, negSub_2⟩
      ⟨hb₁, hb₂, hMulIdentity_15, hNormLtOne, hValuationIdentityIdentity_12, hNormLtOne_2, hValuationIdentityIdentity_9, hNormLtOne_3, negSub⟩
    dsimp only at *
    simp only [Prod.mk_add_mk, Set.mem_setOf_eq]
    refine ⟨add_mem ha₁ hb₁, add_mem ha₂ hb₂, add_mem ha₃ hMulIdentity_15, add_mem hHahnSeriesIdentity_3 hNormLtOne, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le mulFinsum hValuationIdentityIdentity_12
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le hHahnSeriesIdentity_4 hNormLtOne_2
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le mulFinsum_2 hValuationIdentityIdentity_9
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le mulFinsum_3 hNormLtOne_3
    · rw [show a₁₁ + b₁₁ - (a₁₀ + addIdentity_1289) - (addIdentity_1287 + addIdentity_1288) + (addIdentity_1290 + addIdentity_1291) =
        (a₁₁ - a₁₀ - addIdentity_1287 + addIdentity_1290) + (b₁₁ - addIdentity_1289 - addIdentity_1288 + addIdentity_1291) by ring]
      exact O.valuation.map_add_le negSub_2 negSub
  zero_mem' := by simp
  neg_mem' := by
    rintro ⟨a₁₁, a₁₀, addIdentity_1287, addIdentity_1290⟩ ⟨ha₁, ha₂, ha₃, hHahnSeriesIdentity_3, mulFinsum, hHahnSeriesIdentity_4, mulFinsum_2, mulFinsum_3, negSub_2⟩
    dsimp only at *
    simp only [Prod.neg_mk, Set.mem_setOf_eq]
    refine ⟨neg_mem ha₁, neg_mem ha₂, neg_mem ha₃, neg_mem hHahnSeriesIdentity_3, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rw [show -a₁₁ - -a₁₀ - -addIdentity_1287 + -addIdentity_1290 = -(a₁₁ - a₁₀ - addIdentity_1287 + addIdentity_1290) by ring, Valuation.map_neg]
      exact negSub_2

private lemma subringIffValuation_3 {γ γ' : O.ValueGroup} {a : E × E × E × E} :
    a ∈ subringInProof_261 O γ γ' ↔ a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
      O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
      O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
      O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ' :=
  Iff.rfl

variable {O}

theorem valuationIdentity_65 {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ subringInProof_261 O γ γ') (h : O.valuation a.2.2.2 = 1) :
    O.valuation a.1 = 1 ∧ O.valuation a.2.1 = 1 ∧ O.valuation a.2.2.1 = 1 := by
  obtain ⟨-, -, -, -, h₅, h₆, -, h₈, -⟩ := ha
  have h₃ : O.valuation a.2.2.1 = 1 :=
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₈.trans_lt hγ')
  exact ⟨h₃ ▸ Valuation.map_eq_of_sub_lt _ (h₃ ▸ h₅.trans_lt hγ),
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₆.trans_lt hγ), h₃⟩

private lemma valuationIdentity_246 {p q : E} (hp : O.valuation p = 1) (hq : O.valuation q = 1) :
    O.valuation (p⁻¹ - q⁻¹) = O.valuation (p - q) := by
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hp
  have hq0Impl : q ≠ 0 := fun h0 => by simp [h0] at hq
  rw [inv_sub_inv' hp0 hq0Impl, map_mul, map_mul, map_inv₀, map_inv₀, hp, hq, Valuation.map_sub_swap]
  simp

theorem subringMembership_42 {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ subringInProof_261 O γ γ') (h : O.valuation a.2.2.2 = 1) :
    a⁻¹ ∈ subringInProof_261 O γ γ' := by
  obtain ⟨h₁₁, h₁₀, h₀₁⟩ := valuationIdentity_65 hγ hγ' ha h
  obtain ⟨a₁₁, a₁₀, addIdentity_1287, addIdentity_1290⟩ := a
  obtain ⟨-, -, -, -, mulFinsum, hHahnSeriesIdentity_4, mulFinsum_2, mulFinsum_3, negSub_2⟩ := ha
  dsimp only at h h₁₁ h₁₀ h₀₁ mulFinsum hHahnSeriesIdentity_4 mulFinsum_2 mulFinsum_3 negSub_2
  have hu : ∀ {p : E}, O.valuation p = 1 → p * p⁻¹ = 1 := fun hp =>
    mul_inv_cancel₀ fun h0 => by simp [h0] at hp
  have hValuationIdentityIdentity_12 := (valuationIdentity_246 h₁₁ h₀₁).trans_le mulFinsum
  have hNormLtOne_2 := (valuationIdentity_246 h₁₀ h).trans_le hHahnSeriesIdentity_4
  have hValuationIdentityIdentity_9 := (valuationIdentity_246 h₁₁ h₁₀).trans_le mulFinsum_2
  have hNormLtOne_3 := (valuationIdentity_246 h₀₁ h).trans_le mulFinsum_3
  have hinv : ∀ {p : E}, O.valuation p = 1 → O.valuation p⁻¹ ≤ 1 := fun hp => by simp [map_inv₀, hp]
  simp only [Prod.inv_mk]
  refine ⟨(O.valuation_le_one_iff _).1 (hinv h₁₁), (O.valuation_le_one_iff _).1 (hinv h₁₀),
    (O.valuation_le_one_iff _).1 (hinv h₀₁), (O.valuation_le_one_iff _).1 (hinv h), hValuationIdentityIdentity_12, hNormLtOne_2, hValuationIdentityIdentity_9, hNormLtOne_3, ?_⟩
  have key : addIdentity_1290 * (a₁₁⁻¹ - a₁₀⁻¹ - addIdentity_1287⁻¹ + addIdentity_1290⁻¹) = -((a₁₁ - a₁₀ - addIdentity_1287 + addIdentity_1290) * a₁₁⁻¹ +
      (a₁₀ - addIdentity_1290) * (a₁₁⁻¹ - a₁₀⁻¹) + (addIdentity_1287 - addIdentity_1290) * (a₁₁⁻¹ - addIdentity_1287⁻¹)) := by
    linear_combination hu h₁₁ - hu h₁₀ - hu h₀₁ + hu h
  have hvalImpl := congrArg O.valuation key
  rw [map_mul, h, one_mul, Valuation.map_neg] at hvalImpl
  rw [hvalImpl]
  exact valuationLeMul_5 O negSub_2 (hinv h₁₁) hHahnSeriesIdentity_4 hValuationIdentityIdentity_9 mulFinsum_3 hValuationIdentityIdentity_12

theorem aevalMemSubring_4 {k σ : Type} [CommRing k] [Algebra k E] (P : MvPolynomial (σ ⊕ σ) k)
    (hP : ∀ α, algebraMap k E (P.coeff α) ∈ O) {γ γ' : O.ValueGroup} {x x₀ y y₀ : σ → E} (hx : ∀ i, x i ∈ O)
    (hx₀ : ∀ i, x₀ i ∈ O) (hy : ∀ i, y i ∈ O) (hy₀ : ∀ i, y₀ i ∈ O) (hxx : ∀ i, O.valuation (x i - x₀ i) ≤ γ)
    (hyyImpl : ∀ i, O.valuation (y i - y₀ i) ≤ γ') :
    (aeval (Sum.elim x y) P, aeval (Sum.elim x y₀) P, aeval (Sum.elim x₀ y) P, aeval (Sum.elim x₀ y₀) P) ∈
      subringInProof_261 O γ γ' := by
  let φ := (aeval (Sum.elim x y)).prod ((aeval (Sum.elim x y₀)).prod
    ((aeval (Sum.elim x₀ y)).prod (aeval (R := k) (Sum.elim x₀ y₀))))
  change φ P ∈ _
  rw [aeval_unique φ, aeval_def, eval₂_eq]
  refine Subring.sum_mem _ fun α _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · simp [subringIffValuation_3, Prod.algebraMap_apply, hP α]
  · rcases i with i | i
    · simp [subringIffValuation_3, φ, hx i, hx₀ i, hxx i]
    · simp [subringIffValuation_3, φ, hy i, hy₀ i, hyyImpl i]

end Corollaries.LogCotangent.SubringGeneratesReducedActionData
