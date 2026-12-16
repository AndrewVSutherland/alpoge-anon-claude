module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.GaloisPrimeEstimates.ArithmeticDegree.GaloisPrimeEstimateInputs
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

def CardBelowCondition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g → ∀ (lab : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → DepTauCardDepData g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).BelowInProof (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof) (R D ε : ℝ), w.GenusTailGtCondition J R D ε → 1 ≤ R → R ≤ sc.G →
      D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset (valuationSubringInProof L)), (∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T) →
    ∀ (π : valuationSubringInProof L → 𝓞 L) (𝔫 : valuationSubringInProof L → Ideal (𝓞 L)), (∀ p ∈ Ps, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ sc.T ∧ NumberField.house ((π p : L)⁻¹) ≤ sc.T ∧ 𝔫 p ≠ ⊥ ∧
      𝔫 p ≤ Ideal.span {π p} ∧
      ∀ α, sc.T ^ c * ((Ideal.absNorm (𝔫 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → valuationSubringInProof L → ℝ) (valuationSubringInProof_6 : valuationSubringInProof L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ valuationSubringInProof_6 p) →
      (∀ p, 0 ≤ valuationSubringInProof_6 p) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (carrierInProof_19 : σ → Type) [∀ α, Fintype (carrierInProof_19 α)] [∀ α, Nonempty (carrierInProof_19 α)] [∀ α, DecidableEq (carrierInProof_19 α)],
      (∀ α, Real.log (Fintype.card (carrierInProof_19 α)) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, MixedSampleSpace → expIdentity w.D (q k.1)) (Rx : ∀ k : σ × Fin N, MixedSampleSpace → carrierInProof_19 k.1),
      IsUniformLocal (fun o k => (X k o, Rx k o)) →
    ∀ ν : w.CharZeroInjectiveCondition, ν.supp = Ps →
      (∀ p ∈ Ps, ν.n p = (w.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ fun k : σ × Fin N =>
        (s k.1 p).toNNReal • entropyFiltration w.W
          (fun o => (Ideal.Quotient.mk (𝔫 p) (w.submoduleInProof_5 lab (X k) o), elimInProof_10 (Ω k.1) (X k o), Rx k o)))) →
    ∃ y : w.W.M.F, w.IsRat y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.spanUniv_2 (fun k : σ × Fin N => J k.1) X) ≤
        4 * w.algebraMapInProof * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.suppLog ν y ≤ N * (D - ∑ p ∈ Ps, w.logCard p * ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
          400 * w.algebraMapInProof * ε * valuationSubringInProof_6 p * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def PrimesCardCondition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g →
    ∀ (p : valuationSubringInProof L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (S : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DepTauCardDepData g), (∀ α i, (S α).φ i = 1) →
      (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (S (none, τ)).f i = (S (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (S (none, τ)).f i = (S (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (S (none, τ')).f i = (S (some (.inr j), τ')).f i) →
    ∀ (N : ℕ) [NeZero N] (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
      (X : MixedSampleSpace → expIdentity w.D N) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14),
      (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp sc.T → (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp sc.T →
      IsUniformLocal (fun o => (X o, T₀ o, T₁ o)) →
    ∀ (AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (U : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)),
      (∀ γ, IsUniformLocal (U γ)) → (∀ a, IsDeterminedBy (U (.inl a)) T₀) → (∀ b, IsDeterminedBy (U (.inr b)) T₁) →
      (∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgebraicNumbersImpl γ ∧ (Fintype.card w.D : ℝ) * Real.log (AlgebraicNumbersImpl γ) ≤ sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
        w.ScCondition P sc.n (sc.τ / 4) E (fun γ => w.submoduleInProof_5 1 (U γ))) →
      (AlgebraicNumbersImpl (.inr j) : ℝ) * sc.T ^ c ≤ N → (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T →
    ∀ (u u' : 𝓞 L), p.1.ι (τ • u) = 0 → p.1.ι (τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : MixedSampleSpace → 𝓞 L), Loc V₀ → Loc V₀' →
      eventProbability (fun o => V₀ o ≠ w.submoduleInProof_5 1 X o + u * w.submoduleInProof_5 1 (U (.inr j)) o) ≤ sc.τ / 4 →
      eventProbability (fun o => V₀' o ≠ w.submoduleInProof_5 1 X o + u' * w.submoduleInProof_5 1 (U (.inr j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.SubmoduleZModCondition sc (fun i => (S i).of_applyInProof) (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (U γ)) x →
      w.SubmoduleZModCondition sc (fun i => (S i).of_applyInProof) (fun α => α.elim V₀' fun γ => w.submoduleInProof_5 1 (U γ)) x' →
      dist ((w.surjectiveIffValuation p).isUnitIffEval (g.β.toNNReal • x)) ((w.surjectiveIffValuation p).isUnitIffEval (g.β.toNNReal • x')) ≤ g.β / sc.T

def CardCondition_12 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (iA tA : κ → ℕ), (∀ α, iA α ≤ tA α ∧ tA α ≤ g.K) →
    ∀ (S : κ → DepTauCardDepData g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
      (∀ α i, iA α ≤ i → (S α).f i = 0) →
    ∀ (q : κ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α) →
    ∀ (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof)),
    ∀ (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)],
      (∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T) →
    ∀ (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α), IsUniformLocal (fun o α => (X α o, V α o)) →
    ∀ (Ps : Finset (valuationSubringInProof L)), (∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
      w.algebraMapInProof < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
      ∀ α, 16 * Real.exp ((tA α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)) →
    ∀ (s : κ → valuationSubringInProof L → ℝ), (∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T) →
    ∃ (carrierInProof : Type) (_ : Fintype carrierInProof) (_ : DecidableEq carrierInProof) (Z : MixedSampleSpace → carrierInProof) (subringMvPolynomial : w.W.M.F),
      IsUniformLocal (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ IsPolarToInvariants subringMvPolynomial ∧ IsFixedByStabilizer Z subringMvPolynomial ∧ radius subringMvPolynomial ≤ sc.T ^ 4 ∧
      w.IsHomogeneousSubalgebraCondition subringMvPolynomial (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹ ∧
      ∀ p ∈ Ps, (w.surjectiveIffValuation p).b ((w.spanUniv_8 J X ⊞₂ subringMvPolynomial) ⊞₂ entropyFiltration w.W (fun o α => V α o))
          ((w.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction w.W (fun α o => (p.1.ι (w.submoduleInProof_5 1 (X α) o), V α o))
            (fun α => (s α p).toNNReal))) ≤
        ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
          200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def LamCondition_6 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  AlgebraMapCondition_11 L → NeZeroMeasurableConditionCondition L → AlgebraMapLogCondition L → CardBelowCondition L → PrimesCardCondition L → CardCondition_12 L →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → TruncatedWeightedPrimeSumBound (frobeniusWeight L) (identityFrobeniusPrimes L) δ

end ZeroFreeHalfPlane.Field.QuantitativeImpl
