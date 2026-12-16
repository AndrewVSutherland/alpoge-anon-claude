import P.EffectiveVojtaInequality.HeightBounds.ExplicitInequalities
import P.EffectiveVojtaInequality.HeightBounds.OfBlowupDataOfSeq
import P.EffectiveVojtaInequality.HeightBounds.RhsLead
import P.EffectiveVojtaInequality.HeightBounds.LeadCard

noncomputable section
namespace Arithmetic.TangentFormHeights.ValuationConditionCondition
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module V V.valuationInProof

def SystemRangeCondition : Prop :=
  ∀ (S T : System) (hEquiv : S.σ ≃ T.σ) (hEquiv_2 : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B),
    (∀ l, T.β (Equiv.sumCongr hEquiv hEquiv_2 l) = eB ⟨S.β l, Set.mem_range_self l⟩) →
    (∀ i, T.ρ (hEquiv_2 i) = rename (Equiv.sumCongr hEquiv hEquiv_2) (S.ρ i)) → ∀ (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ),
      0 ≤ ε → NumberFieldFinrankCondition_193 T (Equiv.sumCongr hEquiv hEquiv_2 '' Λ) 𝒟 a b ε (fun _ _ _ => True) →
        NumberFieldFinrankCondition_193 S Λ 𝒟 a b ε fun _ _ _ => True

def ArithmeticConditionCondition_128 : Prop := SystemRangeCondition → ArithmeticCondition_212

def SystemNumberFieldCondition_2 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (c : S.B → F), (∀ b, c b ≠ 0) →
    logHeightSubmatrix S Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) =
        logHeightSubmatrix S Λ x v ∧
      finitePlaceLog S.β Λ (fun l => c (S.β l) * x l) = finitePlaceLog S.β Λ x

def ArithmeticCondition_613 : Prop := SystemNumberFieldCondition_2 → SystemLeadCondition_9

open Classical in
def expBound (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (x : S.σ ⊕ S.ν → F)
    (b : S.B → S.σ ⊕ S.ν) (l : S.σ ⊕ S.ν) : ℝ :=
  if l ∈ Λ then abv (x l) else abv (x (b (S.β l)))

def SystemOrderReductionHypotheses_2 : Prop :=
  ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderReductionHypotheses x v →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) →
      abv (∑ i, f i) ≤ κ * m) → ∀ (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) →
    ∀ (s : S.σ) (b : S.σ ⊕ S.ν), S.β b = S.β (.inl s) → ∃ t, S.β (.inl t) = S.β (.inl s) ∧
      abv (x b) * abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v I) ≤
        κ * abv (x (I t)) * abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v (Function.update I t b))

def SystemOrderReductionHypotheses_3 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.OrderReductionHypotheses x v → (∀ l ∈ Λ, x l ≠ 0) → ∀ (lead : S.B → S.σ) (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
    ∀ b : S.B → S.σ ⊕ S.ν, (∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) →
    (∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s))))) → (∀ s, x (b (S.β (.inl s))) ≠ 0) →
      ∃ I : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s))) ∧
        ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) →
          abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v J) * ∏ t, expBound S Λ abv x b (I t) ≤
            κ ^ Fintype.card S.σ * abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v I) * ∏ t, expBound S Λ abv x b (J t)

def ArithmeticCondition_341 : Prop := SystemOrderReductionHypotheses_2 → SystemOrderReductionHypotheses_3

open Classical in
def NumberFieldInjectiveCondition_8 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.InlLeadCondition_2 lead → ∀ (F : Type) [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderReductionHypotheses x v → S.InlLeadCondition lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
      ∃ (fromBlocksIdentity : S.B → S.σ ⊕ S.ν) (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ t, S.β (fromBlocksIdentity (S.β (.inl t))) = S.β (.inl t)) ∧ (∀ t, abv (x (I t)) ≤ abv (x (fromBlocksIdentity (S.β (.inl t))))) ∧
        (∀ t, x (fromBlocksIdentity (S.β (.inl t))) ≠ 0) ∧
        (∀ s, abv (x (fromBlocksIdentity (S.β (.inl s)))) = ⨆ l : {l // S.β l = S.β (.inl s)}, abv (x l)) ∧
        ∀ c : S.σ → Fin 3, (∀ t : S.LeadInlCarrier lead, I t.1 ∈ Λ → c t.1 = 0) →
          (∀ t, S.inlInProof_8 lead x (fromBlocksIdentity, I, c) t ≠ 0) → S.matrixLead lead x v (fromBlocksIdentity, I, c) ≠ 0 ∧
            ∀ I' J' : S.σ → S.σ ⊕ S.ν, S.β ∘ I' = S.β ∘ Sum.inl → S.β ∘ J' = S.β ∘ Sum.inl →
              abv (matrixInProof_80 Λ x v I' J') ≤ κ ^ Fintype.card S.σ * ((∏ s, abv (x (fromBlocksIdentity (S.β (.inl s))))) *
                (∏ t : S.LeadInlCarrier lead, if I t.1 ∈ Λ then 1 else abv (S.inlInProof_8 lead x (fromBlocksIdentity, I, c) t)) *
                  abv (S.matrixLead lead x v (fromBlocksIdentity, I, c)))

def ArithmeticCondition_572 : Prop := SystemOrderReductionHypotheses_3 → NumberFieldInjectiveCondition_8

def SystemLeadCondition_20 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.InlLeadCondition_2 lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderReductionHypotheses x v → S.InlLeadCondition lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : InfinitePlace F, ∃ k : S.Frame, (S.matrixLead lead x v k ≠ 0 ∧ ∀ t, S.inlInProof_8 lead x k t ≠ 0) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (matrixInProof_80 Λ x v I J) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
          ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixLead lead x v k))

def ArithmeticCondition_507 : Prop := NumberFieldInjectiveCondition_8 → SystemLeadCondition_20

def SystemLeadCondition_19 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.InlLeadCondition_2 lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderReductionHypotheses x v → S.InlLeadCondition lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : FinitePlace F, ∃ k : S.Frame, (S.matrixLead lead x v k ≠ 0 ∧ ∀ t, S.inlInProof_8 lead x k t ≠ 0) ∧
      ((∃ t, w (S.inlInProof_8 lead x k t) ≠ 1) → ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l')) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (matrixInProof_80 Λ x v I J) ≤ (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixLead lead x v k)

def ArithmeticCondition_516 : Prop := NumberFieldInjectiveCondition_8 → SystemLeadCondition_19

def ArithmeticCondition_377 : Prop := SystemLeadCondition_20 → SystemLeadCondition_19 → SystemLeadCondition_8

end Arithmetic.TangentFormHeights.ValuationConditionCondition
