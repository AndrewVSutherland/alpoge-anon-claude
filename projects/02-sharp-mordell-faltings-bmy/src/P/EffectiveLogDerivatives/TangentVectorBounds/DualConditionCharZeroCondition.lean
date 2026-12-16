module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.Field.FieldCharZeroCharZeroContractionData
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field
open Fintype (card)

def disjSumEmbedding {σ : Type} (ν : Type) (S : MvPolynomialSmallAevalIsLeftData σ) : Finset (S.γ ⊕ (σ ⊕ ν)) :=
  S.U.disjSum (S.T.map Function.Embedding.inl)

def mvPolynomialInProof_365 {σ ν : Type} (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MvPolynomialSmallAevalIsLeftData σ) :
    S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ :=
  Sum.elim (fun j => rename Sum.inl (S.H j))
    (Sum.elim (fun i => rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (S.R i)) fun k => rename Sum.inr (ρ k))

def MvPolynomialAevalCondition_42 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MvPolynomialSmallAevalIsLeftData σ) (x : σ ⊕ ν → F) (c : S.γ → F), (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → S.RelativeInequalityAt c (x ∘ .inl) →
    AevalPderivCondition (disjSumEmbedding ν S) (mvPolynomialInProof_365 ρ S) (Sum.elim c x)

def CharZeroMvPolynomialCondition_76 : Prop := CharZeroMvPolynomialCondition_5 → MvPolynomialSpecialisesCondition → ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field F] [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MvPolynomialSmallAevalIsLeftData σ) (x : σ ⊕ ν → F)
  (c : S.γ → F), AevalPderivCondition (disjSumEmbedding ν S) (mvPolynomialInProof_365 ρ S) (Sum.elim c x) → AevalPderivCondition S.U S.H c →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : S.γ ⊕ (σ ⊕ ν) → K), gen w = ⊤ ∧
      Specialises w (Sum.elim c x) ∧ AlgebraicIndependent ℚ (S.vEqAlgebraicIndependent (w ∘ .inl) (w ∘ .inr ∘ .inl)) ∧
      AevalPderivCondition (disjSumEmbedding ν S) (mvPolynomialInProof_365 ρ S) w ∧ AevalPderivCondition S.U S.H (w ∘ .inl) ∧ ∀ i, aeval (w ∘ .inr) (ρ i) = 0

def CharZeroMvPolynomialCondition_63 : Prop := ∀ (G : ℕ → ℕ), SizeCalculus.CharZeroMvPolynomialCondition_2 G → ∀ (g : ℕ) (σ ν K : Type) [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MvPolynomialSmallAevalIsLeftData σ)
  (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → S.CardNatAbsCondition g →
  AevalPderivCondition (disjSumEmbedding ν S) (mvPolynomialInProof_365 ρ S) w → AevalPderivCondition S.U S.H (w ∘ .inl) →
    (∀ j, AlgOfSize (G (2 * g)) (fun u : S.U => w (.inl u)) (w (.inl j))) ∧
      ∀ l, AlgOfSize (G (2 * g)) (S.vEqAlgebraicIndependent (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)

def CharZeroAlgebraicIndependent_5 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ υ τ : Type) [Fintype γ]
  [Fintype υ] [Fintype τ] (c : γ → K) (u : υ → K) (t : τ → K), AlgebraicIndependent ℚ (Sum.elim u t) →
  (∀ k, u k ∈ gen c) → (∀ j, IsAlgebraic (gen u) (c j)) → (∀ x : K, IsAlgebraic (gen (Sum.elim u t)) x) →
    IsTranscendenceBasis (gen c) t

def DualConditionCharZeroCondition : Prop := DualCondition_2 → CharZeroAlgebraicIndependent_5 → ∀ (g g₀ : ℕ) (σ ν K : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
  (S : MvPolynomialSmallAevalIsLeftData σ) (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → card S.γ ≤ g → 5 * g ≤ g₀ → gen w = ⊤ →
  AlgebraicIndependent ℚ (S.vEqAlgebraicIndependent (w ∘ .inl) (w ∘ .inr ∘ .inl)) →
  (∀ j, AlgOfSize g₀ (fun u : S.U => w (.inl u)) (w (.inl j))) →
  (∀ l, AlgOfSize g₀ (S.vEqAlgebraicIndependent (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)) → (∀ i, aeval (w ∘ .inr) (ρ i) = 0) →
    ∃ (X : FieldCharZeroCharZeroContractionData) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      SizedImpl g₀ X (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) c' x' ∧
      (∀ f : MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ, aeval (Sum.elim c' x') f = 0 → aeval w f = 0) ∧
      ∀ i, aeval x' (ρ i) = 0

end Arithmetic.Variants.LogDerivativeLemmas.Field.FieldCharZeroCharZeroContractionData
