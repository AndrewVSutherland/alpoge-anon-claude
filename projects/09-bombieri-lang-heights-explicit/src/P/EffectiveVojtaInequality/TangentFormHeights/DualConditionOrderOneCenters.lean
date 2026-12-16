import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights.PrimeCharPCondition
open NumberField Height MvPolynomial Module IsWeightedHomogeneousLogHeightTheory

def supportInProof {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) : (Σ i, (ρ i).support) → F :=
  fun p => (ρ p.1).coeff p.2

def existsMvPolynomialAeval_3 {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) (i : ι) :
    MvPolynomial ((Σ i, (ρ i).support) ⊕ τ) ℤ :=
  ∑ α : (ρ i).support, X (.inl ⟨i, α⟩) * monomial (Finsupp.mapDomain Sum.inr α.1) 1

def MvPolynomialCardCondition_46 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F),
  Fintype.card ι ≤ n + 3 → Fintype.card τ ≤ n + 3 → (∀ i, ∃ δ ≤ n + 3, (ρ i).IsHomogeneous δ) →
    Fintype.card ((Σ i, (ρ i).support) ⊕ τ) ≤ factorialMvPolynomial_2 n ∧ ∀ i, MatrixDerivationCondition Sum.isLeft (factorialMvPolynomial_2 n) (existsMvPolynomialAeval_3 ρ i)

def MvPolynomialSupportCondition_7 : Prop := ∀ (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F) (z : τ → F)
  (w : (Σ i, (ρ i).support) ⊕ τ → F) (i : ι),
  aeval (Sum.elim (supportInProof ρ) z) (existsMvPolynomialAeval_3 ρ i) = eval z (ρ i) ∧
    ((∀ k, w (.inl k) = 0) → ∑ l, w l * aeval (Sum.elim (supportInProof ρ) z) (pderiv l (existsMvPolynomialAeval_3 ρ i)) =
      ∑ l, w (.inr l) * eval z (pderiv l (ρ i)))

def NumberFieldLogHeightCondition_20 : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [Field F] [NumberField F] (c : κ → F) (z : τ → F)
  (Λ : Set τ), logHeightInProof Sum.isLeft (Sum.elim c z) true = logHeight c ∧
    logHeightInProof Sum.isLeft (Sum.elim c z) false = logHeight z ∧
    finitePlaceLog Sum.isLeft (Sum.inr '' Λ) (Sum.elim c z) = finitePlaceLog (fun _ => ()) Λ z

def NumberFieldInrCondition : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (D : Finset (κ ⊕ τ)) (q : ℕ), (Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) →
    ∑ s : {s // s ∉ D}, logHeightInProof Sum.isLeft (Sum.elim c z) (Sum.isLeft s.1) ≤
      Fintype.card κ * logHeight c + (q + 1) * logHeight z

def ArithmeticCondition_577 : Prop := NumberFieldLogHeightCondition_20 → NumberFieldInrCondition

def CardMaxCandidateOrderCondition : Prop := (∀ e U j, U ≤ mvPolynomialInProof_105 e U j) ∧ (∀ e U j j', j ≤ j' → mvPolynomialInProof_105 e U j ≤ mvPolynomialInProof_105 e U j') ∧
  (∀ a b, a ≤ b → factorialMvPolynomial a ≤ factorialMvPolynomial b) ∧
  (∀ e (B : ℕ → ℕ → ℕ) n d j, j ≤ factorialMvPolynomial_2 n → B (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) j) d ≤ lift e B n d) ∧
  ∀ n, n + 3 ≤ factorialMvPolynomial_2 n

def MvPolynomialCardCondition_51 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (e : ℕ → ℕ)
  (U : ℕ), ∃ (j : ℕ) (S : MvPolynomialSmallAevalIsLeftData β x (mvPolynomialInProof_105 e U j)), S.D.card = j ∧
    ∀ S' : MvPolynomialSmallAevalIsLeftData β x (mvPolynomialInProof_105 e U (j + 1)), S'.D.card ≠ j + 1

def CharZeroMvPolynomialCondition_79 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (N E : ℕ) (S : MvPolynomialSmallAevalIsLeftData β x N) (v : τ → τ → F) (H : MvPolynomial τ ℤ), S.Dual v → H ≠ 0 → MatrixDerivationCondition β E H →
    (∀ l ∈ H.vars, l ∉ S.D) → aeval x H = 0 → ∃ s, s ∉ S.D ∧ ∃ S' : MvPolynomialSmallAevalIsLeftData β x (N + (E + 1) ^ (E + 1)), S'.D = insert s S.D

def ArithmeticCondition_383 : Prop := MvPolynomialDualCondition → CharZeroMvPolynomialCondition_27 → CharZeroMvPolynomialCondition_79

def CharZeroMvPolynomialCondition_70 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (e : ℕ → ℕ) (U j : ℕ) (S : MvPolynomialSmallAevalIsLeftData β x (mvPolynomialInProof_105 e U j)) (v : τ → τ → F) (ι : Type)
  (ρ : ι → MvPolynomial τ ℤ), S.Dual v → S.D.card = j → (∀ S' : MvPolynomialSmallAevalIsLeftData β x (mvPolynomialInProof_105 e U (j + 1)), S'.D.card ≠ j + 1) →
    (∀ i, MatrixDerivationCondition β U (ρ i)) → (∀ i, aeval x (ρ i) = 0) →
    (∀ s ∉ S.D, β s = false → ∀ i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) ∧
      ¬ ∃ H : MvPolynomial τ ℤ, H ≠ 0 ∧ MatrixDerivationCondition β (e (mvPolynomialInProof_105 e U j)) H ∧ (∀ l ∈ H.vars, l ∉ S.D) ∧ aeval x H = 0

def ArithmeticCondition_573 : Prop := MvPolynomialDualCondition → CharZeroMvPolynomialCondition_79 → CharZeroMvPolynomialCondition_70

def DualConditionOrderOneCenters_2 : Prop := DualCondition_2 → DualUnivCondition → NumberFieldDualCondition → NumberFieldIsLeftCondition → OrderOneCentersIsolated → MvPolynomialCardCondition_46 →
  MvPolynomialSupportCondition_7 → NumberFieldLogHeightCondition_20 → NumberFieldInrCondition → CardMaxCandidateOrderCondition → MvPolynomialCardCondition_51 → CharZeroMvPolynomialCondition_70 →
  ∀ rangeMemNonunits 𝒟 e B C, MvPolynomialCardCondition_21 rangeMemNonunits 𝒟 e B C → NumberFieldMvPolynomialCondition_101 rangeMemNonunits 𝒟 e B C

end Arithmetic.TangentFormHeights.PrimeCharPCondition
