import P.EffectiveVojtaInequality.FunctionFieldDerivations.VojtaBound
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open NumberField MvPolynomial Module Arithmetic.V
open AbcStatement (ht)
open Arithmetic.V.EffectiveForm (ValuationCondition jump ClosedConditionDimCondition Bounded Exceptional MvPolynomialSmallAevalIsLeftData NumberFieldCardCondition_2)

private theorem boundedDegree {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptionalInProof {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, boundedDegree h hb, hz⟩

private theorem sizeBound_2 {σ : Type} {S : MvPolynomialSmallAevalIsLeftData σ} {g g' : ℕ} (h : g ≤ g') (hS : S.CardNatAbsCondition g) : S.CardNatAbsCondition g' :=
  ⟨hS.1.trans h, fun j => boundedDegree h (hS.2.1 j), fun i => boundedDegree h (hS.2.2 i)⟩

private theorem mulLeMulOfNonnegRight {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (hvImpl : EffectiveForm.LogDiscrCondition g x v) : EffectiveForm.LogDiscrCondition g' x v := by
  obtain ⟨a, b, ha, hb, hs⟩ := hvImpl
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hs⟩
  have h0 : 0 ≤ ∑ l, Height.logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => by positivity
  have hg : ((g : ℝ) + 1) ≤ (g' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hg) h0

private def sqrtBound (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[2])^[i] g

private theorem monotoneSqrtBound {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) : Monotone (sqrtBound G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [sqrtBound, Function.iterate_succ_apply']
    exact hG.bLePow 2 _

private theorem sqrtBoundLeJump_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {g i : ℕ} (hi : i ≤ g + 1) :
    G^[99] (sqrtBound G g i) ≤ jump G g := by
  have hrec : G^[99] (sqrtBound G g (g + 1)) ≤ jump G g := by
    refine hG.powLeEffectiveForm ?_ (hG.bLePow 99 g) fun j _ => ?_
    · have := hG.addLeMax 97 g
      omega
    · simp only [sqrtBound, Function.iterate_succ_apply']
      exact hG.powLeSize (i := 2) (j := 99) (by norm_num) le_rfl
  exact (hG.powLeSize le_rfl (monotoneSqrtBound hG g hi)).trans hrec

private theorem sqrtBoundLeJump {G : ℕ → ℕ} (hG : ValuationCondition G) {g i : ℕ} (d : ℕ) (hi : i ≤ g + 1) :
    G^[99] (sqrtBound G g i + d) ≤ jump G (g + d) := by
  have hrec : G^[99] (sqrtBound G g (g + 1) + d) ≤ jump G (g + d) := by
    refine hG.powLeEffectiveForm (x := fun j => sqrtBound G g j + d) ?_ (hG.bLePow 99 (g + d)) fun j _ => ?_
    · have := hG.addLeMax 97 (g + d)
      omega
    · simp only [sqrtBound, Function.iterate_succ_apply']
      have h₁ : (G^[2]) ((G^[2])^[j] g) ≤ G^[2] ((G^[2])^[j] g + d) :=
        hG.powLeSize le_rfl (Nat.le_add_right _ _)
      have h₂ : d ≤ G^[2] ((G^[2])^[j] g + d) :=
        (Nat.le_add_left _ _).trans (hG.bLePow 2 _)
      exact hG.up (j := 99) (hG.add_memInProof h₁ h₂) (by norm_num)
  exact (hG.powLeSize le_rfl (Nat.add_le_add_right (monotoneSqrtBound hG g hi) d)).trans hrec

theorem arithmeticInProof_12 : AbcStatementRelativeInequalityAt_2 := by
  intro hframesInProof G G' hJImpl next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c htan isIntegralInProof_181 hContradiction hPowDistinct_3 hc
  have hG := hJImpl.1
  have hJ' : ∀ b, jump G b ≤ G' b := fun b => by simpa using hJImpl.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have hr0 : 0 ≤ r := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (g + d) : (0 : ℝ) ≤ _) (le_of_lt (not_le.mp hneg))
    linarith
  have hFinrankIdentity : ∀ y : F, 0 ≤ ht y := fun y => by unfold ht; positivity
  have heightLeFinrank : ∀ i ≤ g + 1, G^[99] (sqrtBound G g i) ≤ G' g := fun i hi => (sqrtBoundLeJump_2 hG hi).trans (hJ' g)
  have hFieldTermLeMul : ∀ i ≤ g + 1, G (sqrtBound G g i + d) ≤ G' (g + d) := fun i hi =>
    (hG.powLeSize (i := 1) (by norm_num) le_rfl).trans ((sqrtBoundLeJump hG d hi).trans (hJ' _))
  have hgd : g + d ≤ G' (g + d) :=
    (hG.valuationStrictBound_2 (g + d)).le.trans ((hG.xLeJump _).trans (hJ' _))
  have elimPos : ∀ j, ht (c j) ≤ r * ∑ l, ht (x l) := fun j => by
    have hN : ((g + d : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast hgd
    calc ht (c j) = 1 * ht (c j) := (one_mul _).symm
      _ ≤ ((g + d : ℕ) * r) * ht (c j) := mul_le_mul_of_nonneg_right hr (hFinrankIdentity _)
      _ ≤ (G' (g + d) * r) * ht (c j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hr0) (hFinrankIdentity _)
      _ = r * (G' (g + d) * ht (c j)) := by ring
      _ ≤ r * ∑ l, ht (x l) := mul_le_mul_of_nonneg_left (hc j) hr0
  suffices key : ∀ m i (S₁ : MvPolynomialSmallAevalIsLeftData σ) (c₁ : S₁.γ → F), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.CardNatAbsCondition (sqrtBound G g i) → S₁.RelativeInequalityAt c₁ (x ∘ .inl) → S₁.T.card ≤ S.T.card → (∀ j', ∃ j, c₁ j' = c j) →
      Exceptional (G' g) (x ∘ .inl) ∨ ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G' g) ∧ S'.RelativeInequalityAt c' (x ∘ .inl) ∧
        (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by have := Finset.card_le_univ S.U; have := hS.1; omega) hS isIntegralInProof_181 le_rfl fun j => ⟨j, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ hnextInProof_2 hT₁ hc₁
  have hgi : g ≤ sqrtBound G g i := monotoneSqrtBound hG g (Nat.zero_le i)
  have hi1 : i + 1 ≤ g + 1 := by omega
  have hnext : sqrtBound G g (i + 1) = G (G (sqrtBound G g i)) := by
    simp only [sqrtBound, Function.iterate_succ_apply']
    rfl
  have hSqrtBoundIdentity_2 : sqrtBound G g (i + 1) ≤ G' g :=
    (hG.bLePow 99 _).trans (heightLeFinrank _ hi1)
  have hLe_48 : G (sqrtBound G g i) ≤ G' g :=
    (hG.valuationStrictBound_2 (G (sqrtBound G g i))).le.trans (hnext ▸ hSqrtBoundIdentity_2)
  have hσ : Fintype.card σ ≤ G (sqrtBound G g i) := by
    have := Fintype.card_sum (α := σ) (β := ν)
    have := (hG.valuationStrictBound_2 (sqrtBound G g i)).le
    omega
  have hSqrtBoundIdentity_7 : sizeMvPolynomial (G (sqrtBound G g i + d)) F ≤ sizeMvPolynomial (G' (g + d)) F :=
    ((hframesInProof F).2.1 _ _ (hFieldTermLeMul i (by omega)))
  have hLogBound_75 : ((G (sqrtBound G g i + d) : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast hFieldTermLeMul i (by omega)
  have hstepImpl := step (sqrtBound G g i) σ ν ρ S₁ (hcard.trans hgi) (fun k => boundedDegree hgi (hρ k)) hS₁ F
    (sqrtBound G g i + d) r (by omega)
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hgi d) hr0))
    x v c₁ htan hnextInProof_2 (mulLeMulOfNonnegRight hgi hContradiction) (hSqrtBoundIdentity_7.trans hPowDistinct_3)
    (fun j => by
      obtain ⟨j₀, hMulLeAdd⟩ := hc₁ j
      rw [hMulLeAdd]
      exact (mul_le_mul_of_nonneg_right hLogBound_75 (hFinrankIdentity _)).trans (hc j₀))
  have finsuppSingle_53 : ∀ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), (∀ j', ∃ j, c' j' = c₁ j) →
      ∀ j, ht (c' j) ≤ r * ∑ l, ht (x l) := fun S' c' hc' j => by
    obtain ⟨j₁, hj₁⟩ := hc' j
    obtain ⟨j₀, hMulLeAdd⟩ := hc₁ j₁
    rw [hj₁, hMulLeAdd]
    exact elimPos j₀
  have hsize' : ∀ (S' : MvPolynomialSmallAevalIsLeftData σ), S'.CardNatAbsCondition (G (G (sqrtBound G g i))) → S'.CardNatAbsCondition (G' g) := fun S' h =>
    sizeBound_2 (hnext ▸ hSqrtBoundIdentity_2) h
  rcases hstepImpl with hE | hE | hR
  · exact Or.inl (exceptionalInProof hLe_48 hE)
  · obtain ⟨S', c', hS', hMulEqNNReal_2, hc', hT'⟩ := (next (G (sqrtBound G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (sizeBound_2 (hG.valuationStrictBound_2 _).le hS₁) hnextInProof_2).1 hE
    rcases hT' with hlt | ⟨hTeqImpl, hValuationEqMapMul⟩
    · exact Or.inr ⟨S', c', hsize' S' hS', hMulEqNNReal_2, finsuppSingle_53 S' c' hc', lt_of_lt_of_le hlt hT₁⟩
    · refine ih S'.U.card (hm ▸ hValuationEqMapMul) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') hMulEqNNReal_2 (hTeqImpl ▸ hT₁) ?_
      intro j'
      obtain ⟨j₁, hj₁⟩ := hc' j'
      obtain ⟨j₀, hMulLeAdd⟩ := hc₁ j₁
      exact ⟨j₀, hj₁.trans hMulLeAdd⟩
  · obtain ⟨S', c', hS', hMulEqNNReal_2, hc', hlt⟩ := (next (G (sqrtBound G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (sizeBound_2 (hG.valuationStrictBound_2 _).le hS₁) hnextInProof_2).2 (r * ∑ l, ht (x l)) hR
    refine Or.inr ⟨S', c', hsize' S' hS', hMulEqNNReal_2, fun j' => ?_, lt_of_lt_of_le hlt hT₁⟩
    rcases hc' j' with ⟨j₁, hj₁⟩ | h
    · obtain ⟨j₀, hMulLeAdd⟩ := hc₁ j₁
      rw [hj₁, hMulLeAdd]
      exact elimPos j₀
    · exact h

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
