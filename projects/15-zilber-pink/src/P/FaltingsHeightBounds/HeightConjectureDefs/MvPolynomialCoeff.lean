module
public import P.FaltingsHeightBounds.HeightConjectureDefs.IsFractionRingCoeffNeZero

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial IsDedekindDomain NumberField

variable {g M : ℕ}

def arithmeticAbelianHeights_5 (hM : 0 < M) : CharZeroDerivationRankGermData g M :=
  (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

def expInProof_10 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (c : CharZeroDerivationRankGermData g M) :
    intermediateFieldInProof_4 hM ρ :=
  ⟨ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM)), IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩

def algebraMapIntermediateField {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) {L' K' : Type} [Field L'] [Field K']
    [Algebra L' K'] [Algebra (intermediateFieldInProof_4 hM ρ) K'] (a : CharZeroDerivationRankGermData g M → L') : K' :=
  ∑ c, algebraMap L' K' (a c) * algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c)

def MvPolynomialAevalCondition_9 {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
    {n : ℕ} (w' : HeightOneSpectrum (𝓞 L')) (u : Fin n → K') (O : ValuationSubring K') : Prop :=
  ∀ P : MvPolynomial (Fin n) L', aeval u P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1

def idealMvPolynomial_7 (L : Type) [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (M : ℕ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) :
    Ideal (MvPolynomial (CharZeroDerivationRankGermData g M) L) :=
  RingHom.ker (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    fun c z => ε c * expInProof_2 M τ z (σ c))

def mvPolynomialEval_3 {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ s (fun c => ε c * expInProof_2 M τ z (σ c)) P

open Classical in
def mvPolynomialInProof_34 {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (k : F) (z : Fin g → ℂ) : ℂ :=
  if h : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 then
    mvPolynomialEval_3 s τ σ ε h.choose.1 z / mvPolynomialEval_3 s τ σ ε h.choose.2 z
  else 0

def mvPolynomialCoeff {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g)
    (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (z : Fin g → ℂ) : ℂ :=
  mvPolynomialInProof_34 s τ σ ε ρ ((m.coeff : intermediateFieldInProof_4 hM ρ) : F) z *
    (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvPolynomialInProof_34 s τ σ ε ρ ((m.coord j : intermediateFieldInProof_4 hM ρ) : F)) z
        (Pi.single k 1)).det

end Arithmetic.AbelianHeights
