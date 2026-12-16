import P.EffectiveVojtaInequality.FunctionFieldDerivations.VojtaBound
import P.EffectiveVojtaInequality.HeightBounds.LeadEuler

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.valuationInProof System
open Arithmetic.V.EffectiveForm.HeightBounds.SystemLeadCondition_5
open Fintype (card)

namespace LiftCondition_23

theorem numberFieldNonneg (hT : NumberFieldLogCondition) {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n)
    (F : Type) [Field F] [NumberField F] :
    (G N : ℝ) * finrank ℚ F + finrank ℚ F * sizeMvPolynomial (G (4 * (n + 1) ^ 2)) F ≤
      finrank ℚ F * sizeMvPolynomial (G' n) F := by
  obtain ⟨-, hmono, hgeImpl, -, hmul⟩ := hT F
  have hUnivGtGood_2 : N ≤ 4 * (n + 1) ^ 2 := hN.trans (by nlinarith)
  have h1 : (G N : ℝ) ≤ sizeMvPolynomial (G (4 * (n + 1) ^ 2)) F :=
    (hgeImpl _).trans (hmono _ _ (hG.1.1 hUnivGtGood_2))
  have h2 : ((2 : ℕ) : ℝ) * sizeMvPolynomial (G (4 * (n + 1) ^ 2)) F ≤ sizeMvPolynomial (2 * G (4 * (n + 1) ^ 2)) F :=
    hmul _ _
  have h3 : 2 * G (4 * (n + 1) ^ 2) ≤ G' n := by
    have h := (addLeMul_2 hG.1 (G (4 * (n + 1) ^ 2))).1
    have h' := cardLePow hG n
    omega
  have h4 := hmono _ _ h3
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  push_cast at h2
  have h5 := mul_le_mul_of_nonneg_left h1 hd
  have h6Impl := mul_le_mul_of_nonneg_left (h2.trans h4) hd
  nlinarith

end LiftCondition_23

open LiftCondition_23 in
theorem eulerQuot : LiftCondition_23 := by
  intro hT euler G G' hG quot maximalIdealEqLog evalDistinct_2 S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have hCardIdentity_38 : card (S.LeadInlCarrier lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ injectiveLead).trans hn
  have hsize : card (S.LeadInlCarrier lead ⊕ S.ν) + card (LeadCarrier S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (LeadCarrier S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [LeadCarrier, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have sliceInProof_18 : ∀ i, Bounded (4 * (n + 1) ^ 2) (leadMvPolynomial lead i) := fun i => by
    have h0 := boundedDegree_22 (hρ i) hn
    have h1 := (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (pNeTotalDegree lead) h0
      (boundedDegreeLead lead)
    exact boundedDegree h1 (by nlinarith)
  have hentry : ∀ k, Bounded (4 * (n + 1) ^ 2) (mvPolynomialLead lead x k) ∧
      Bounded (4 * (n + 1) ^ 2) (mvPolynomialLead_2 lead x k) := fun k => by
    have hc : Bounded 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.LeadInlCarrier lead ⊕ S.ν) ℤ) := boundedDegreeMvPolynomial_4 (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [mvPolynomialLead, mvPolynomialLead_2, h, ↓reduceIte]
      exact ⟨boundedDegree hc (by omega), boundedDegree (boundedDegreeMvPolynomial_4 (c := 1) (by norm_num)) (by omega)⟩
    · simp only [mvPolynomialLead, mvPolynomialLead_2, h, ↓reduceIte]
      have hm := (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (boundedDegreeLead lead k.2.1)
      have ha := (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (boundedDegreeLead lead k.1) hm
      exact ⟨boundedDegree ha (by omega), boundedDegree (boundedDegreeLead lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, hplImpl⟩ := maximalIdealEqLog S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.LeadInlCarrier lead) S.ν (LeadCarrier S) (leadMvPolynomial lead) (mvPolynomialLead lead x) (mvPolynomialLead_2 lead x)
      hsize sliceInProof_18 hentry F (x ∘ algebraMapIdentity_9 lead) (fun s m => v s.1 (algebraMapIdentity_9 lead m)) (leadInProof_2 x) (leadInProof x v)
      (tangentGtLead hyp hnx) (aevalDistinct_9 hnx) (aevalEqLead hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (mulLePow_3 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := evalDistinct_2 S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (cardLePow hG n), fun α => (hs.2.2 α).trans (cardLePow hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => inlInProof_29 lead (a w)) (fun w => inlInProof_29 lead (b w)) ha hb
    have heq : infinitePlaceMult (matrixDet_3 (leadInProof_2 x) (leadInProof x v)) (fun I s => leadInProof_2 x (I s))
        (fun w => inlInProof_29 lead (a w)) (fun w => inlInProof_29 lead (b w)) =
        infinitePlaceMult (S.matrixLead lead x v) (S.inlInProof_8 lead x) a b :=
      rfl
    rw [heq] at hf
    have hT0Impl : 0 ≤ ∑ b, logHeightInProof S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ algebraMapIdentity_9 lead) l) ≤ n * ∑ b, logHeightInProof S.β x b := by
      calc _ ≤ ∑ _l : S.LeadInlCarrier lead ⊕ S.ν, ∑ b, logHeightInProof S.β x b :=
            Finset.sum_le_sum fun l _ => logHeightLeSum euler hl hyp hnx _
        _ = card (S.LeadInlCarrier lead ⊕ S.ν) * ∑ b, logHeightInProof S.β x b := by simp
        _ ≤ n * ∑ b, logHeightInProof S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast hCardIdentity_38) hT0Impl
    have hValuationIdentity : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, logHeightInProof S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, logHeightInProof S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have hErrBound := numberFieldNonneg hT hG hn F
    simp only [System.rhs, Pi.zero_apply, zero_mul, add_zero]
    linarith
