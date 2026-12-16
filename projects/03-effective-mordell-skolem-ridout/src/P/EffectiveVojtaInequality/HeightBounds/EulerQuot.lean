module
public import P.EffectiveVojtaInequality.HeightBounds.LiftArithmeticCondition
public import P.EffectiveVojtaInequality.HeightBounds.LeadEuler

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.ExplicitInequalities.PderivCondition
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module Arithmetic.V.valuationInProof Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds System
open Fintype (card)

namespace NumberFieldOrderReductionCondition_2

open Arithmetic.V.EffectiveForm.HeightBounds.SystemLeadCondition_5

theorem powLeAdd_28 {G : ℕ → ℕ} (hG : ValuationCondition G) (n d : ℕ) : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
  (by nlinarith [Nat.zero_le n, Nat.zero_le d] : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans ((powBoundInProof_225 (n + d)).trans (hG.2 (n + d)))

theorem powLeAdd_16 {G G' : ℕ → ℕ} (hG : Lift G G') (n d : ℕ) : G (G (4 * (n + 1) ^ 2 + d)) ≤ G' (n + d) :=
  (hG.1.1 (hG.1.1 (powLeAdd_28 hG.1 n d))).trans (leTransIterateAddApplyLe hG _)

theorem addBound_723 {n g : ℕ} (hg : 4 * (n + 1) ^ 2 ≤ g) {T : ℝ} (hT : 0 ≤ T) :
    1 / ((g : ℝ) + 1) * (n * T) ≤ 1 / ((n : ℝ) + 1) * T := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (n : ℝ) * (n + 1) ≤ (g : ℝ) + 1 := by
    have : ((4 * (n + 1) ^ 2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hg
    push_cast at this
    nlinarith
  nlinarith

end NumberFieldOrderReductionCondition_2

open Arithmetic.V.EffectiveForm.HeightBounds.SystemLeadCondition_5 NumberFieldOrderReductionCondition_2 in
theorem eulerQuot_2 : LiftArithmeticCondition := by
  intro euler G G' hG quot maximalIdealEqLog evalDistinct_2 S lead n d hl hn hρ F _ _ hd x v hyp hnx
  classical
  have hCardIdentity_38 : card (S.LeadInlCarrier lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ injectiveLead).trans hn
  have hsize : card (S.LeadInlCarrier lead ⊕ S.ν) + card (LeadCarrier S) ≤ 4 * (n + 1) ^ 2 + d := by
    have h : card (LeadCarrier S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [LeadCarrier, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have sliceInProof_18 : ∀ i, Bounded (4 * (n + 1) ^ 2 + d) (leadMvPolynomial lead i) := fun i => by
    have h0 := boundedDegree_22 (hρ i) hn
    have h1 := (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (pNeTotalDegree lead) h0
      (boundedDegreeLead lead)
    exact boundedDegree h1 (by nlinarith)
  have hentry : ∀ k, Bounded (4 * (n + 1) ^ 2 + d) (mvPolynomialLead lead x k) ∧
      Bounded (4 * (n + 1) ^ 2 + d) (mvPolynomialLead_2 lead x k) := fun k => by
    have hc : Bounded 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.LeadInlCarrier lead ⊕ S.ν) ℤ) := boundedDegreeMvPolynomial_4 (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 + d := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [mvPolynomialLead, mvPolynomialLead_2, h, ↓reduceIte]
      exact ⟨boundedDegree hc (by omega), boundedDegree (boundedDegreeMvPolynomial_4 (c := 1) (by norm_num)) (by omega)⟩
    · simp only [mvPolynomialLead, mvPolynomialLead_2, h, ↓reduceIte]
      have hm := (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (boundedDegreeLead lead k.2.1)
      have ha := (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (boundedDegreeLead lead k.1) hm
      exact ⟨boundedDegree ha (by omega), boundedDegree (boundedDegreeLead lead k.2.1) (by omega)⟩
  have hdegImpl : finrank ℚ F ≤ 4 * (n + 1) ^ 2 + d := by omega
  obtain ⟨a, b, ha, hb, hplImpl⟩ := maximalIdealEqLog S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2 + d) (S.LeadInlCarrier lead) S.ν (LeadCarrier S) (leadMvPolynomial lead) (mvPolynomialLead lead x)
      (mvPolynomialLead_2 lead x) hsize sliceInProof_18 hentry F hdegImpl (x ∘ algebraMapIdentity_9 lead) (fun s m => v s.1 (algebraMapIdentity_9 lead m))
      (leadInProof_2 x) (leadInProof x v) (tangentGtLead hyp hnx) (aevalDistinct_9 hnx) (aevalEqLead hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2 + d) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2 + d).trans (mulLePow_3 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := evalDistinct_2 S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (powLeAdd_16 hG n d), fun α => (hs.2.2 α).trans (powLeAdd_16 hG n d)⟩,
      hx⟩
  · right
    have hf := hfr (fun w => inlInProof_29 lead (a w)) (fun w => inlInProof_29 lead (b w)) ha hb
    have heq : Arithmetic.V.infinitePlaceMult (matrixDet_3 (leadInProof_2 x) (leadInProof x v)) (fun I s => leadInProof_2 x (I s))
        (fun w => inlInProof_29 lead (a w)) (fun w => inlInProof_29 lead (b w)) =
        Arithmetic.V.infinitePlaceMult (S.matrixLead lead x v) (S.inlInProof_8 lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, logHeightInProof S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ algebraMapIdentity_9 lead) l) ≤ n * ∑ b, logHeightInProof S.β x b := by
      calc _ ≤ ∑ _l : S.LeadInlCarrier lead ⊕ S.ν, ∑ b, logHeightInProof S.β x b :=
            Finset.sum_le_sum fun l _ => logHeightLeSum euler hl hyp hnx _
        _ = card (S.LeadInlCarrier lead ⊕ S.ν) * ∑ b, logHeightInProof S.β x b := by simp
        _ ≤ n * ∑ b, logHeightInProof S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast hCardIdentity_38) hT
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 + d : ℕ) : ℝ) + 1))
    have hValuationIdentity := addBound_723 (g := 4 * (n + 1) ^ 2 + d) (Nat.le_add_right _ _) hT
    have hc : ((G (4 * (n + 1) ^ 2 + d) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G' (n + d) := by
      rw [hd]
      exact_mod_cast logBound_5 hG hn d
    simp only [Arithmetic.V.PderivCondition.rhs]
    push_cast at hf hmono hValuationIdentity ⊢
    linarith

end Arithmetic.Variants.ExplicitInequalities.PderivCondition
