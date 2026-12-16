module
public import P.ArithmeticVariants.ParameterDependence.RegularAlgebraMapCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Fintype (card)

def CharZeroCondition_9 : Prop :=
  (∀ (γ ι : Type) (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b b' : ℕ), b ≤ b' →
    MvPolynomialCardCondition_14 P b → MvPolynomialCardCondition_14 P b') ∧
  (∀ (γ ι : Type) (P Q : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S), P S c u ↔ Q S c u) → MvPolynomialCardCondition_14 P b → MvPolynomialCardCondition_14 Q b) ∧
  ∀ (γ ι J : Type) [Fintype J] (P : J → ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ j, MvPolynomialCardCondition_14 (P j) b) → MvPolynomialCardCondition_14 (fun S _ _ c u => ∀ j, P j S c u) ((card J + 1) * b)

def IsDomainPolynomialCondition : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (W f : Polynomial R), W.Monic →
  ((∀ (K : Type) [Field K] [Algebra R K] (ϑ : K), Polynomial.aeval ϑ W = 0 → Polynomial.aeval ϑ f = 0) ↔
    f ^ W.natDegree %ₘ W = 0)

def PolynomialMvPolynomialCondition_29 : Prop := ∀ (γ ι : Type) (s b : ℕ) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)), W.Monic → NatDegreeBoundedDegreeCondition b W → NatDegreeBoundedDegreeCondition b D →
  NatDegreeBoundedDegreeCondition b P → ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), (∀ i, Bounded ((b + 2) ^ 4) (Y i)) ∧
    ∀ (S : Type) [Field S] (c : γ → S) (u : ι → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        evalDerivation (algebraMap S S' ∘ c) t ϑ W = 0 → evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 →
          evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0)

def ArithmeticVariantsCondition_35 : Prop := IsDomainPolynomialCondition → PolynomialMvPolynomialCondition_29

def MvPolynomialCardCondition_31 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCondition a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.CardNatAbsCondition ρ g → ∀ (b : Fin (card σ)) (i : Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ), NatDegreeBoundedDegreeCondition (G g) D ∧
      NatDegreeBoundedDegreeCondition (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : CardCarrier_3 γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let isUnitComap := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.RegularImpl c' t ϑ → ∑ l, aeval (𝒮.coordImpl c' t ϑ) (pderiv l (ρ i)) *
            (𝒮.coordImpl c' t ϑ l * 𝒮.valuationIdentity_9 c' t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) 0) l) = 0) ↔
          (evalDerivation c' t ϑ 𝒮.W = 0 → evalDerivation isUnitComap t ϑ D ≠ 0 → evalDerivation isUnitComap t ϑ P = 0))

def MvPolynomialCardCondition_28 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCondition a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.CardNatAbsCondition ρ g →
  ∀ (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ), NatDegreeBoundedDegreeCondition (G g) D ∧
      NatDegreeBoundedDegreeCondition (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : CardCarrier_3 γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let isUnitComap := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.RegularImpl c' t ϑ → ∀ y, 𝒮.adjugateEqPerm c' t ϑ I ≠ 0 →
            let v := 𝒮.valuationIdentity_9 c' t ϑ (Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) y)
            (∀ j, v (I j) = 0) → v l ^ n +
              ∑ k, aeval (fun I' => 𝒮.adjugateEqPerm c' t ϑ I' / 𝒮.adjugateEqPerm c' t ϑ I) (cardMvPolynomial u b I l k) * v l ^ (k : ℕ) = 0) ↔
          (evalDerivation c' t ϑ 𝒮.W = 0 → evalDerivation isUnitComap t ϑ D ≠ 0 → evalDerivation isUnitComap t ϑ P = 0))

def MvPolynomialCardCondition_60 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCondition a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.CardNatAbsCondition ρ g →
    MvPolynomialCardCondition_14 (fun S _ _ c (u : CardCarrier_3 γ σ s r n → S) => RegularAlgebraMapCondition 𝒮 ρ c n (cardInProof_32 u) (cardMvPolynomial u)) (G^[3] g)

def ArithmeticVariantsCondition_52 : Prop := CharZeroCondition_9 → PolynomialMvPolynomialCondition_29 → MvPolynomialCardCondition_31 → MvPolynomialCardCondition_28 → MvPolynomialCardCondition_60

def MvPolynomialCardCondition_38 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCondition a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.CardNatAbsCondition ρ g →
    MvPolynomialCardCondition_14 (fun S _ _ c (u : CardCarrier_3 γ σ s r n → S) =>
      𝒮.RegularImpl c (algHomLiftEquiv u) (inrDecode u) ∧ 𝒮.ValuationIdentityElimCondition c (algHomLiftEquiv u) (inrDecode u) (cardInProof_32 u)) (G g)

def TotalDegreeCoeffCondition_5 : Prop := ∀ (γ σ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S] (s r n : ℕ),
  (∀ (u : CardCarrier_3 γ σ s r n → S) b I l k, (cardMvPolynomial u b I l k).totalDegree ≤ n ∧
    ∀ α, (cardMvPolynomial u b I l k).coeff α ∈ insert 0 (Set.range u)) ∧
  ∀ (z : Fin (card σ) → γ → S) (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n →
    MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (germInProof_16 : S), (∀ b I l k, (q b I l k).totalDegree ≤ n) →
    ∃ u : CardCarrier_3 γ σ s r n → S, cardInProof_32 u = z ∧ cardMvPolynomial u = q ∧ algHomLiftEquiv u = t₀ ∧ inrDecode u = germInProof_16

def ArithmeticVariantsCondition_38 : Prop := CharZeroCondition_9 → TotalDegreeCoeffCondition_5 → MvPolynomialCardCondition_38 → MvPolynomialCardCondition_60 →
  ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → CardMvPolynomialCondition_11 a G'

def MvPolynomialCardCondition_36 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCondition a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r g : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ),
  card σ + r ≤ a → 𝒮.CardNatAbsCondition ρ g → ∃ (J : Type) (_ : Fintype J) (D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)),
    (∀ j, NatDegreeBoundedDegreeCondition (G g) (D j) ∧ NatDegreeBoundedDegreeCondition (G g) (P j)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.RegularImpl c t ϑ → (∀ i, aeval (𝒮.coordImpl c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.coordImpl c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, evalDerivation c t ϑ 𝒮.W = 0 → evalDerivation (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          evalDerivation (Sum.elim c Empty.elim) t ϑ (P j) = 0)

def ArithmeticVariantsCondition_36 : Prop := PolynomialMvPolynomialCondition_29 → MvPolynomialCardCondition_36 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → CardMvPolynomialCondition_9 a G'

end Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
