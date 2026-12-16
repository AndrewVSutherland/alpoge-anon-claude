module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FoundationsLemmas
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FrameIdentity
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZMODLtPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.IdealInclusionLePow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataNeZero3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MulSemiringActionHFTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem dualInProof_3 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r₁ F → E.SubmoduleLenCondition m r₂ F' → E.LogCondition_4 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) Q →
      E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IntegralIdentityLogCondition E.w E.sc m (q z)) → E.LocalResolutionDataCondition X → j₁ < E.intermediateFieldAlgebraicClosure → j₂ < E.intermediateFieldAlgebraicClosure →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    |radius (E.S.polynomialIdentity (E.spanUniv (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X)) ^ 2 - radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ ∧
      radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      radius (E.S.polynomialIdentity (E.spanUniv (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      radius (E.S.repEqZero (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ radius (E.S.repEqZero (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      rangeIoi_6 m (E.idealInclusion (F (i + 1))) + ∑ z : ArtinLSeriesLocalResolutionData x y, rangeIoi_6 m (E.idealInclusion (F (t z.1).1)) ≤ E.Z ^ (2 * κ + 8) ∧
      rangeIoi_6 m (E.idealInclusion (F' (j + 1))) + ∑ z : ArtinLSeriesLocalResolutionData x y, rangeIoi_6 m (E.idealInclusion (F' (t z.1).2)) ≤ E.Z ^ (2 * κ + 8) ∧
      rangeIoi_6 m (E.idealInclusion (F (i + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ rangeIoi_6 m (E.idealInclusion (F i)) ≤ E.Z ^ (2 * κ + 8) ∧
      rangeIoi_6 m (E.idealInclusion (F' (j + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ rangeIoi_6 m (E.idealInclusion (F' j)) ≤ E.Z ^ (2 * κ + 8) := by
  intro κ k
  obtain ⟨cN, hN⟩ := RestrictRestrictContinuousOnInvTheory.polynomialIdentityLePow (L := L) κ
  obtain ⟨cS, hS⟩ := SwapApplyDefHswapTheory.localResolutionDataNeZero_7 hH κ k
  refine ⟨max cN cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ
    hS0 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm evalInProof_31 hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  have primesInProof_23 : E.SubringLamCondition cN := hE.mono (le_max_left _ _)
  have hESImpl : E.SubringLamCondition cS := hE.mono (le_max_right _ _)
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have zMod_269 : E.Z ^ 4 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ hZ1 (by omega)
  have hPowEqPowLePowRight_105 : E.Z ^ 8 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ hZ1 (by omega)
  have hIdealInclusionIdentity_4 : ∀ n ≤ r₁, ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, realInProof_34, IsGaloisNeZeroTheory_2.subringIdealInclusion E (hF.2.2 n hn), hAdm z⟩
  have hIdealInclusionIdentity_6 : ∀ n ≤ r₂, ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, realInProof_34, IsGaloisNeZeroTheory_2.subringIdealInclusion E (hF'.2.2 n hn), hAdm z⟩
  have hx := hle x
  have hy := hle y
  rw [htx] at hx
  rw [intermediateFieldAdjoin_54] at hy
  have hNF := hN E primesInProof_23 m (fun z => E.idealInclusion (F (t z).1)) q X hcard (fun z => hIdealInclusionIdentity_4 _ (hle z).1 z) evalInProof_31
  have hIdealInclusionIdentity_3 := hN E primesInProof_23 m (fun z => E.idealInclusion (F' (t z).2)) q X hcard (fun z => hIdealInclusionIdentity_6 _ (hle z).2 z) evalInProof_31
  have hIdealInclusionIdentity_15 := hN E primesInProof_23 m (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X hcard (fun z => by
    simp only [artinLSeriesLocalResolutionData_5]
    split_ifs
    · exact hIdealInclusionIdentity_6 _ (hle y).2 z
    · exact hIdealInclusionIdentity_6 _ (hle x).2 z
    · exact hIdealInclusionIdentity_6 _ (hle z).2 z) evalInProof_31
  have hTopEqBy_2 : ∀ n : ℕ, (n * E.Υ ≤ E.top ∨ n = E.top) → n ≤ E.top := by
    intro n hn
    rcases hn with hn | hn
    · exact le_trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne _))) hn
    · exact hn.le
  have hPowEqBy_604 : radius (E.S.repEqZero (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (RestrictRestrictContinuousOnInvTheory.powBoundInProof_843 E (X x) (RestrictRestrictContinuousOnInvTheory.expIdentityEvalAddMonoidHom E evalInProof_31 x) ?_) hPowEqPowLePowRight_105
    rw [evalDerivative_2]
    exact hTopEqBy_2 _ hS2.2.2
  have hPowEqBy_376 : radius (E.S.repEqZero (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (RestrictRestrictContinuousOnInvTheory.powBoundInProof_843 E (X y) (RestrictRestrictContinuousOnInvTheory.expIdentityEvalAddMonoidHom E evalInProof_31 y) ?_) hPowEqPowLePowRight_105
    rw [hqz y (Ne.symm hxy)]
    exact hTopEqBy_2 _ hS0.2.2
  have hM : ∀ n ≤ r₁, rangeIoi_6 m (E.idealInclusion (F n)) ≤ E.Z ^ 4 := fun n hn =>
    RestrictRestrictContinuousOnInvTheory.idealInclusionLePow_3 E (hF.2.2 n hn) realInProof_34
  have hM' : ∀ n ≤ r₂, rangeIoi_6 m (E.idealInclusion (F' n)) ≤ E.Z ^ 4 := fun n hn =>
    RestrictRestrictContinuousOnInvTheory.idealInclusionLePow_3 E (hF'.2.2 n hn) realInProof_34
  have hsum : ∀ (G : ι → ℝ) (a₀ : ℝ), a₀ ≤ E.Z ^ 4 → (∀ z, G z ≤ E.Z ^ 4) →
      a₀ + ∑ z : ArtinLSeriesLocalResolutionData x y, G z.1 ≤ E.Z ^ (2 * κ + 8) := by
    intro G a₀ ha hG
    have hc : (Fintype.card (ArtinLSeriesLocalResolutionData x y) : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hcard
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ hZ1
    have h2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
    have hp : 0 ≤ E.Z ^ κ * E.Z ^ 4 := by positivity
    have h4 : E.Z ^ 4 ≤ E.Z ^ κ * E.Z ^ 4 := le_mul_of_one_le_left (by positivity) h1
    calc a₀ + ∑ z : ArtinLSeriesLocalResolutionData x y, G z.1 ≤ E.Z ^ 4 + ∑ _z : ArtinLSeriesLocalResolutionData x y, E.Z ^ 4 :=
          add_le_add ha (Finset.sum_le_sum fun z _ => hG z.1)
      _ = E.Z ^ 4 + (Fintype.card (ArtinLSeriesLocalResolutionData x y) : ℝ) * E.Z ^ 4 := by
          simp [Finset.sum_const, Finset.card_univ]
      _ ≤ E.Z ^ 4 + E.Z ^ κ * E.Z ^ 4 := by
          gcongr
      _ ≤ 2 * (E.Z ^ κ * E.Z ^ 4) := by linarith
      _ ≤ E.Z * (E.Z ^ κ * E.Z ^ 4) := mul_le_mul_of_nonneg_right h2 hp
      _ = E.Z ^ (κ + 5) := by ring
      _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ hZ1 (by omega)
  refine ⟨hS E hESImpl m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ
      hS0 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm evalInProof_31 hj₁ hj₂ hFi subfieldInProof_128 hkerImpl, hNF, hIdealInclusionIdentity_3, hIdealInclusionIdentity_15, hPowEqBy_604, hPowEqBy_376,
    hsum _ _ (hM _ hx.1) (fun z => hM _ (hle z).1), hsum _ _ (hM' _ hx.2) (fun z => hM' _ (hle z).2),
    (hM _ hx.1).trans zMod_269, (hM _ hy.1).trans zMod_269, (hM' _ hx.2).trans zMod_269, (hM' _ hy.2).trans zMod_269⟩

end ArtinLSeries.LocalResolutionData.MulSemiringActionHFTheory

end
