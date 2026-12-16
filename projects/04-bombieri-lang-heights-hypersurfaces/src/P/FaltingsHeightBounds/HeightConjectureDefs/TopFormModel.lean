module
public import P.ThetaNullHeights.SiegelMatrices.MatrixSiegelCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Height Module IsDedekindDomain MvPolynomial

variable {g : ℕ}

structure TopFormModel (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) where
  ring : Subalgebra L K
  ring_fg : ring.FG
  isFractionRing : IsFractionRing ring K
  coord : Fin g → ring
  isTranscendenceBasis : IsTranscendenceBasis L fun j => (coord j : K)
  coeff : ring
  coeff_ne_zero : coeff ≠ 0

namespace TopFormModel

variable {L K : Type} [Field L] [Field K] [Algebra L K] (m : TopFormModel L K g)

def eNNReal (s : L →+* ℂ) : ENNReal :=
  ∫⁻ z : Fin g → ℂ,
    ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
    (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def Regular : Prop := ∀ s : L →+* ℂ, 0 < m.eNNReal s ∧ m.eNNReal s < ⊤

end TopFormModel

def placeOrder {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c : L) : ℤ :=
  -WithZero.log (w.valuation L c)

def IsAbovePlace {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∀ c : L, w'.valuation L' (algebraMap L L' c) < 1 ↔ w.valuation L c < 1

def normalizedLogAbs {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (c : L') : ℝ :=
  -((placeOrder w' c : ℝ) * placeOrder w (Ideal.absNorm w.asIdeal : L) /
      placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L))) *
    Real.log (Ideal.absNorm w.asIdeal)

def InLogLattice {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] (O : ValuationSubring K')
    (c : K')
    (ω : ⋀[K']^g Ω[K'⁄L']) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K') (u : Fin n → Fin g → K'ˣ), (∀ j, a j ∈ O) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K' g
      (fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i))

namespace TopFormModel

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)

def algebraMapCoeff (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K'] : ⋀[K']^g Ω[K'⁄L'] :=
  algebraMap K K' (m.coeff : K) • exteriorPower.ιMulti K' g
    (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K)))

def inLogLatticeAlgebraMap {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L' K']
    [Algebra K K'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
    (O : ValuationSubring K') :
    Set ℝ :=
  {t : ℝ | ∃ c : L', c ≠ 0 ∧ InLogLattice O (algebraMap L' K' c) (m.algebraMapCoeff L' K') ∧
    t = normalizedLogAbs w w' c}

def eReal_2 (w : HeightOneSpectrum (𝓞 L)) : EReal :=
  ⨅ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
    (K' : Type) (_ : Field K') (_ : Algebra L K') (_ : Algebra L' K') (_ : Algebra K K')
    (_ : IsScalarTower L L' K') (_ : IsScalarTower L K K') (w' : HeightOneSpectrum (𝓞 L'))
    (_ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')))
    (_ : IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤) (_ : IsAbovePlace w w'),
    ⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
      (_ : ∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
      sInf ((fun t : ℝ => (t : EReal)) '' m.inLogLatticeAlgebraMap w w' O)

def eReal_4 : EReal :=
  ((∑' w : HeightOneSpectrum (𝓞 L), (m.eReal_2 w).toENNReal : ENNReal) : EReal) -
    ((∑' w : HeightOneSpectrum (𝓞 L), (-m.eReal_2 w).toENNReal : ENNReal) : EReal)

def eReal : EReal :=
  -(m.eReal_4 + ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s))

end TopFormModel

def idealMvPolynomial_3 (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) :
    Ideal (MvPolynomial (CharZeroDerivationRankGermData g M) L) :=
  RingHom.ker (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    fun c z => expInProof_2 M τ z c)

def IdealMvPolynomialCondition_10 (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (M : ℕ) :
    Prop :=
  Ideal.map (MvPolynomial.map i) (idealMvPolynomial_3 L i τ M) = idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M

def RingHomKerCondition (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) : Prop :=
  RingHom.ker ρ = idealMvPolynomial_3 L i τ M

def intermediateFieldInProof_4 {L : Type} [Field L] {M : ℕ} (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) : IntermediateField L F :=
  IntermediateField.adjoin L
    (Set.range fun c => ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)))

def MatrixSiegelCondition_54 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      finrank ℚ L = d → ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) → IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          m.eReal ≤ (((g + ε) * Real.log |(discr L : ℝ)| + C : ℝ) : EReal)

def MatrixSiegelCondition_87 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      finrank ℚ L = d → ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) → IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          m.eReal ≤ ((2 * logHeight y + C : ℝ) : EReal)

theorem dvdDvd_5 (hθ : MatrixSiegelCondition_4) (hc : MatrixSiegelCondition_87) : MatrixSiegelCondition_54 := by
  intro g ε hε
  obtain ⟨M₁, hM₁, h₁⟩ := hθ g ε hε
  obtain ⟨M₂, hM₂, h₂⟩ := hc g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := h₁ M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) d
  obtain ⟨C₂, hC₂⟩ := h₂ M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) d
  refine ⟨C₁ + C₂, fun τ hτ L _ _ i y hd hy hζ hdefImpl F _ _ ρ hρ m hm => ?_⟩
  have a₁ := hC₁ τ hτ L i y hd hy
  have a₂ := hC₂ τ hτ L i y hd hy hζ hdefImpl F ρ hρ m hm
  refine a₂.trans (EReal.coe_le_coe_iff.mpr ?_)
  linarith

end Arithmetic.AbelianHeights
