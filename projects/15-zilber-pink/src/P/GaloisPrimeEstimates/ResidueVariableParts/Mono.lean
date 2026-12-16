module
public import P.GaloisReductionEstimates.FiltrationReduction.CurRes
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.ParameterInequalities.ExistsNeZeroAlgebraicNumbers
public import P.GaloisReductionEstimates.FiltrationReduction.ResLePow
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NeZeroLeDivisorsImage

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace HouseResTheory

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

theorem oneLeMul_4 (logBound : w.RpowNonnegCondition c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans logBound.2.1.2.2.1
  exact one_le_mul_of_one_le_of_one_le hβ hT

def mono (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) (h : c' ≤ c) (logInProof_149 : 1 ≤ g.β * sc.T) :
    NeZeroAlgebraicNumbersNoneData w sc g c' σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl :=
  { divisorsImage with
    hPowLeAlgebraicNumbers := fun γ => ⟨by
        have h0 : 0 ≤ (g.β * sc.T) ^ c' := pow_nonneg (zero_le_one.trans logInProof_149) _
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ logInProof_149 h
        have h2 := (divisorsImage.hPowLeAlgebraicNumbers γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (AlgebraicNumbersImpl γ)], (divisorsImage.hPowLeAlgebraicNumbers γ).2⟩
    hAlgebraicNumbersLeCard := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.tEqLeSelfPowLe]) h)
        (Nat.cast_nonneg _)).trans divisorsImage.hAlgebraicNumbersLeCard.1, divisorsImage.hAlgebraicNumbersLeCard.2⟩ }

def divisorsImage_2 (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) (h : c' ≤ c) (logInProof_149 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (MonotoneCharZeroCondition : NeZeroAlgebraicNumbersDivisorsData (mono divisorsImage h logInProof_149) F) : NeZeroAlgebraicNumbersDivisorsData divisorsImage F :=
  { MonotoneCharZeroCondition with }

end HouseResTheory

theorem divisorsImageBound_2 (hH : NeZeroMeasurableConditionCondition L) : ∃ c₂ : ℕ, 1000 ≤ c₂ ∧ ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g →
    ∀ (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14]
      [DecidableEq carrierInProof_14] (N : ℕ) [NeZero N] (AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ Unit carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) (F : Finset (𝓞 L)), F.card ≤ 2 →
    ∀ (p : valuationSubringInProof L) (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → divisorsImage.AddMonoidAlgebraCondition lo hi →
    ∀ (C : Type) [Fintype C] [DecidableEq C], hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) →
    ∀ (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ sc.T → Function.Injective (fun v => p.1.ι (divisorsImage.τ • ul v)) →
      (∀ v (m : ℤ), m < 0 → divisorsImage.τ • ul v ≠ (m : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62) →
    ∃ D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p,
      D.divisorsImage = divisorsImage ∧ D.F = F ∧ D.lo = lo ∧ D.hi = hi ∧ D.c₀ = c₀ ∧ D.ul = ul := by
  obtain ⟨c₁, hc₁⟩ := existsNeZeroAlgebraicNumbers hH
  obtain ⟨c₃, hc₃⟩ := PowAbsReprSumSelfTheory.neZeroLeDivisorsImage (L := L)
  refine ⟨max 1000 (max c₁ c₃), le_max_left _ _, ?_⟩
  intro c hc w sc g logBound σ₀ _ _ carrierInProof_13 carrierInProof_14 _ _ _ _ N _ AlgebraicNumbersImpl _ divisorsImage F hF p lo hi hLoBound_3 hlh hhi hIcoInclusion C _ _ infinitePlaceInProof_41 c₀ ul gMemMvPolynomial
    hcard evalEvalInProof_14 hinj hneg logMax_18
  have hLeTransIdentity_18 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have hLeTransIdentity_77 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hLeTransIdentity_78 : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have logInProof_149 : 1 ≤ g.β * sc.T := HouseResTheory.oneLeMul_4 logBound
  let MonotoneCharZeroCondition : NeZeroAlgebraicNumbersDivisorsData divisorsImage F := HouseResTheory.divisorsImage_2 divisorsImage hLeTransIdentity_77 logInProof_149
    (hc₁ w sc g (PairMemDomUpperData.RpowNonnegCondition.mono w hLeTransIdentity_77 logBound) σ₀ Unit carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl (HouseResTheory.mono divisorsImage hLeTransIdentity_77 logInProof_149) F hF).some
  haveI : Nonempty C := ⟨c₀⟩
  have hoff : ∀ v v', divisorsImage.τ • ul v ≠ ((MonotoneCharZeroCondition.cN v' : ℤ) : 𝓞 L) := fun v v' =>
    hneg v _ (by have := (MonotoneCharZeroCondition.hAddBound v').2; omega)
  have hInrGt_2 := fun v => hc₃ c hLeTransIdentity_78 w sc g logBound σ₀ Unit carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl divisorsImage (ul v) (logMax_18 v)
  have hordImpl : ∀ v q, (w.res p).ValuationLamCondition MonotoneCharZeroCondition.D.saturatedFiltration ((p.1.ι (divisorsImage.τ • ul v) : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) q ≤
      g.β ^ 2 * sc.T ^ 40 := fun v q =>
    resLePow_4 MonotoneCharZeroCondition hLeTransIdentity_18 logBound p evalEvalInProof_14 ul hinj hoff logMax_18 hInrGt_2 hLoBound_3 hlh hhi hIcoInclusion infinitePlaceInProof_41 v q
  exact ⟨⟨divisorsImage, logBound, hLeTransIdentity_18, F, MonotoneCharZeroCondition, lo, hi, hLoBound_3, hlh, hhi, hIcoInclusion, infinitePlaceInProof_41, c₀, ul, gMemMvPolynomial, hcard, evalEvalInProof_14, hinj, hoff,
    logMax_18, hordImpl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
