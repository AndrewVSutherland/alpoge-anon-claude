module
public import P.ThetaIntegralModels.ThetaConstants.Siegel
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SubringCarrier

open MvPolynomial

variable {g M : ℕ} {ε : Type}

def idealMvPolynomial_25 {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ}) => F s τ.1)

def frameMatrix_2 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => expInProof M τ c) (Sum.elim (fun f τ => genFinsuppMembership M τ f) E)

def frameInProof_49 (g M : ℕ) (heightOneSpectrum_37 : ε → ℕ) : CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => arithmeticAbelianHeights_2 g) heightOneSpectrum_37)

abbrev idealMvPolynomial_3 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  idealMvPolynomial_25 (frameMatrix_2 M E)

abbrev MvPolynomialFrameCarrier (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ idealMvPolynomial_3 M E

def MatrixSiegelCondition (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (heightOneSpectrum_37 : ε → ℕ) : Prop :=
  ∃ _ : (idealMvPolynomial_3 M E).IsPrime,
    (∀ P ∈ idealMvPolynomial_3 M E, ∀ m,
      weightedHomogeneousComponent (frameInProof_49 g M heightOneSpectrum_37) m P ∈ idealMvPolynomial_3 M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ idealMvPolynomial_3 M E) ∧
    (∀ s, ContinuousOn (frameMatrix_2 M E s) {τ | SiegelImpl τ}) ∧
    (∀ Q ∉ idealMvPolynomial_3 M E, ∀ τ, SiegelImpl τ →
      τ ∈ closure {τ' | SiegelImpl τ' ∧ aeval (fun s => frameMatrix_2 M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ idealMvPolynomial_3 M E →
      IsIntegral (MvPolynomialFrameCarrier M E)
        (algebraMap (MvPolynomialFrameCarrier M E) (FractionRing (MvPolynomialFrameCarrier M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (MvPolynomialFrameCarrier M E) (FractionRing (MvPolynomialFrameCarrier M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | SiegelImpl τ} ∧ ∀ τ, SiegelImpl τ →
        aeval (fun s => frameMatrix_2 M E s τ) Q * v τ =
          aeval (fun s => frameMatrix_2 M E s τ) P

def IdealMvPolynomialCondition_73 (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (I : Ideal (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ η) ℤ))
    (W : Frame g M → MvPolynomial (CharZeroDerivationRankGermData g M ⊕ η) ℤ)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ I.IsPrime ∧
    (∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ I) ∧
    (∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) (arithmeticAbelianHeights_2 g)) ∧
    (∀ G, G ∈ I ↔ ∀ τ, SiegelImpl τ →
      aeval (Sum.elim (fun a => expInProof M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, SiegelImpl τ → ∀ f,
      aeval (Sum.elim (fun a => expInProof M τ a) fun y => value y τ) (W f) =
        c * genFinsuppMembership M τ f) ∧
    IsIntegrallyClosed
      (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ η) ℚ ⧸ Ideal.map (map (Int.castRingHom ℚ)) I)

def IdealMvPolynomialCondition_86 (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (J : Ideal (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ η) ℚ)) (adjoinRootIsLocalization : Frame g M → η)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ), J.IsPrime ∧
    (∀ G ∈ J, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ J) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) ∧
    (∀ f, wt (adjoinRootIsLocalization f) = arithmeticAbelianHeights_2 g) ∧
    (∀ G, G ∈ J ↔ ∀ τ, SiegelImpl τ →
      aeval (Sum.elim (fun a => expInProof M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, SiegelImpl τ → ∀ f, value (adjoinRootIsLocalization f) τ = genFinsuppMembership M τ f) ∧
    IsIntegrallyClosed (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ η) ℚ ⧸ J)

def MatrixCondition_51 : Prop :=
  IdealMvPolynomialCondition_33 → ∀ (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (heightOneSpectrum_37 : ε → ℕ), MatrixSiegelCondition g M E heightOneSpectrum_37 →
    IdealMvPolynomialCondition_86 g M

def ArithmeticAbelianHeightsCondition_243 : Prop :=
  ∀ g M : ℕ, IdealMvPolynomialCondition_86 g M → IdealMvPolynomialCondition_73 g M

theorem arithmeticAbelianHeights_171 (h₁ : MatrixCondition_51) (h₂ : ArithmeticAbelianHeightsCondition_243)
    (hN : IdealMvPolynomialCondition_33) (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (heightOneSpectrum_37 : ε → ℕ) (hA : MatrixSiegelCondition g M E heightOneSpectrum_37) :
    IdealMvPolynomialCondition_73 g M :=
  h₂ g M (h₁ hN g M ε E heightOneSpectrum_37 hA)

end Arithmetic.AbelianHeights.SubringCarrier
