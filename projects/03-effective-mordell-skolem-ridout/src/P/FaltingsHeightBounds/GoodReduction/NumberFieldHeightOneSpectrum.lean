module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4
open NumberField IsDedekindDomain Module
open scoped Nat

def SubalgebraValuationCondition_5 {g M : ℕ} {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (δ : ℕ) {L' : Type} [Field L']
    [NumberField L'] (K' : Type) [Field K'] [Algebra L' K'] [Algebra (intermediateFieldInProof_4 hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∃ (a : Fin (g + 1) → CharZeroDerivationRankGermData g M → L') (u₀ : Fin g → L') (r : ℕ)
    (O : Subalgebra (𝓞 L') K'),
    r ^ g ∣ δ ! ^ (6 * g) ∧ (∀ j c, w'.valuation L' (a j c) ≤ 1) ∧
    algebraMapIntermediateField hM ρ (a 0) ≠ (0 : K') ∧
    (∀ c, algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c) /
      algebraMapIntermediateField hM ρ (a 0) ∈ O) ∧
    CommGroupTopologicalSpaceOpenData w' O fun i => (algebraMapIntermediateField hM ρ (a i.succ) / algebraMapIntermediateField hM ρ (a 0) -
      algebraMap L' K' (u₀ i)) / r

def NumberFieldMvPolynomialCondition_5 : Prop := NumberFieldTopFormModelCondition_4 →
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : CharZeroDerivationRankGermData g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (m m₀ : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (a : L) (N₁ δ : ℕ),
    y ≠ 0 → NumberFieldIntermediateField_4 hM ρ y m₀ N₁ →
    m.natDegreeIdentity = algebraMap L (intermediateFieldInProof_4 hM ρ) a • m₀.natDegreeIdentity →
    (∀ x : intermediateFieldInProof_4 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
      [Algebra (intermediateFieldInProof_4 hM ρ) K'] (j : L →+* L'),
      IsCompositum j (algebraMap L (intermediateFieldInProof_4 hM ρ)) (algebraMap L' K')
        (algebraMap (intermediateFieldInProof_4 hM ρ) K') →
      ∀ w' : HeightOneSpectrum (𝓞 L'), SubalgebraValuationCondition_5 hM ρ δ K' w' →
      ∀ c ∈ smoothMultipliers L' (𝓞 L') (m.algebraMapCoeff L' K'), ∃ b,
        w'.valuation L' (c * j (a * (N₁ * δ ! ^ (6 * g) : ℕ))) ≤ w'.valuation L' (j (y b)) ^ 2

def NumberFieldMvPolynomialCondition_8 : Prop := NumberFieldHeightOneSpectrum_9 → NumberFieldHeightOneSpectrum_10 → NumberFieldHeightOneSpectrum_8 →
  NumberFieldSubalgebraCondition_2 → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (arithmeticAbelianHeights_5 hM)) ≠ 0 → LKCondition hM ρ δ →
    (∀ x : intermediateFieldInProof_4 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → intermediateFieldInProof_4 hM ρ, IsTranscendenceBasis L x) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)),
      Eventually L (intermediateFieldInProof_4 hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (intermediateFieldInProof_4 hM ρ) K').comp (algebraMap L (intermediateFieldInProof_4 hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@IsAbovePlace L L' _ _ _ _ j.toAlgebra w w') →
          SubalgebraValuationCondition_5 hM ρ δ K' w'

def NumberFieldMvPolynomialCondition_10 : Prop := NumberFieldHeightOneSpectrum_10 → NumberFieldSubalgebraCondition_2 → PadicValNatCondition_2 → PadicValNatCondition_10 → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (arithmeticAbelianHeights_5 hM)) ≠ 0 → LKCondition hM ρ δ →
    (∀ x : intermediateFieldInProof_4 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → intermediateFieldInProof_4 hM ρ, IsTranscendenceBasis L x) →
    ∀ w : HeightOneSpectrum (𝓞 L),
      Eventually L (intermediateFieldInProof_4 hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (intermediateFieldInProof_4 hM ρ) K').comp (algebraMap L (intermediateFieldInProof_4 hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlace L L' _ _ _ _ j.toAlgebra w w' →
          SubalgebraValuationCondition_5 hM ρ δ K' w'

def NumberFieldHeightOneSpectrum_93 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'],
    (L →+* L') → HeightOneSpectrum (𝓞 L') → Prop) (S : Finset (HeightOneSpectrum (𝓞 L))),
  Eventually L K (fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@IsAbovePlace L L' _ _ _ _ j.toAlgebra w w') →
      P L' K' j w') →
  (∀ w ∈ S, Eventually L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlace L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') →
  Eventually L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), P L' K' j w'

end Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4
