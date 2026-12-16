module
public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def NeZeroAlgebraicNumbersCondition (c : ℕ) (w : PairMemDomUpperData L) {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p) : Prop :=
  ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
      (N : ℕ) [NeZero N] (AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl),
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      divisorsImage.AddMonoidAlgebraCondition lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (divisorsImage.τ • u) = 0 → p.1.ι (divisorsImage.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : MixedSampleSpace → 𝓞 L), Loc V₀ → Loc V₀' →
      eventProbability (fun o => V₀ o ≠ w.submoduleInProof_5 1 divisorsImage.X o + u * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ sc.τ / 4 →
      eventProbability (fun o => V₀' o ≠ w.submoduleInProof_5 1 divisorsImage.X o + u' * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.SubmoduleZModCondition sc divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ)) x →
      w.SubmoduleZModCondition sc divisorsImage.a (fun α => α.elim V₀' fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ)) x' →
      dist (S.isUnitIffEval (divisorsImage.matrixInProof_19.toNNReal • x)) (S.isUnitIffEval (divisorsImage.matrixInProof_19.toNNReal • x')) ≤ g.β / sc.T

def CardSubmoduleCondition_5 (c : ℕ) (w : PairMemDomUpperData L) {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p) : Prop :=
  ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (submoduleInProof_7 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DepTauCardDepData g), (∀ α i, (submoduleInProof_7 α).φ i = 1) →
      (∀ α i, (submoduleInProof_7 α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (submoduleInProof_7 (none, τ)).f i = (submoduleInProof_7 (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (submoduleInProof_7 (none, τ)).f i = (submoduleInProof_7 (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (submoduleInProof_7 (none, τ')).f i = (submoduleInProof_7 (some (.inr j), τ')).f i) →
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
      w.SubmoduleZModCondition sc (fun i => (submoduleInProof_7 i).of_applyInProof) (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (U γ)) x →
      w.SubmoduleZModCondition sc (fun i => (submoduleInProof_7 i).of_applyInProof) (fun α => α.elim V₀' fun γ => w.submoduleInProof_5 1 (U γ)) x' →
      dist (S.isUnitIffEval (g.β.toNNReal • x)) (S.isUnitIffEval (g.β.toNNReal • x')) ≤ g.β / sc.T

end ArtinLSeries.ResidueInvariance
