module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.ResidueVariableParts.DivisorsImageMatrix2
public import P.IntegralSubmoduleSystems.IntegralModelReduction.LogIdentity
public import P.GaloisReductionEstimates.LiftingModels.RangeLeCard
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SqrtBound
public import P.GaloisReductionEstimates.LiftingModels.UpdateBound
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.PosGt
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.EquivPiSplitAt
public import P.ResidueConePoints.PrimewiseSpans.CardBound
public import P.RationalPointApproximation.StepIntegrals.IntegralIdentityEqBoundedDegree
public import P.GaloisPrimeEstimates.ParameterInequalities.ExistsNeZeroAlgebraicNumbers
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
public import P.PrimeDigitModels.StableGLModPrimePower.SubgroupZModOnePointZModPairAddData
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.LocalDegreesAtPrimes.WordMatrices.IocGrpOver
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CastEqModDvdOfModEqZeroTheory

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

def mono (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) (h : c' ≤ c) (logInProof_149 : 1 ≤ g.β * sc.T) :
    NeZeroAlgebraicNumbersNoneData w sc g c' σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl :=
  { divisorsImage with
    hPowLeAlgebraicNumbers := fun γ => ⟨by
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ logInProof_149 h
        have h2 := (divisorsImage.hPowLeAlgebraicNumbers γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (AlgebraicNumbersImpl γ), pow_nonneg (zero_le_one.trans logInProof_149) c'], (divisorsImage.hPowLeAlgebraicNumbers γ).2⟩
    hAlgebraicNumbersLeCard := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.tEqLeSelfPowLe]) h)
        (Nat.cast_nonneg _)).trans divisorsImage.hAlgebraicNumbersLeCard.1, divisorsImage.hAlgebraicNumbersLeCard.2⟩ }

def divisorsImage_2 (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) (h : c' ≤ c) (logInProof_149 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (MonotoneCharZeroCondition : NeZeroAlgebraicNumbersDivisorsData (mono divisorsImage h logInProof_149) F) : NeZeroAlgebraicNumbersDivisorsData divisorsImage F :=
  { MonotoneCharZeroCondition with }

theorem valuationIdentity_3 (W : GaussianGeometry L) (g : mixedRenamingGroup) (y : W.M.F) : radius (g • y) = radius y := by
  have h := GaussianGeometry.matrixIdentity_34 (A := W) g y y
  rw [RadialMetricAction.matrixEqPow, RadialMetricAction.matrixEqPow, ← GaussianGeometry.arithmeticActionLeftMulMatrix] at h
  exact (pow_left_inj₀ (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _) two_ne_zero).1 h

theorem hiInProof_2 {g : TendstoFinsetSumCondition} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν} {τ : L ≃ₐ[ℚ] L}
    {lo hi hi' : ℝ} (h : InvNonnegCondition (g := g) a x y τ lo hi) (hh : hi ≤ hi') : InvNonnegCondition (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, hD⟩ := h
  exact ⟨A, B, h1, h2, h3, h4, fun i => ⟨(hD i).1, (hD i).2.1, (hD i).2.2.1, fun hNeInProof =>
    ⟨((hD i).2.2.2 hNeInProof).1, ((hD i).2.2.2 hNeInProof).2.trans hh⟩⟩⟩

end CastEqModDvdOfModEqZeroTheory

set_option maxHeartbeats 800000 in
theorem transitionMapImpl (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof), bindInProof ≤ (sc.T ^ 5)⁻¹ →
      K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a → (Fintype.card ν : ℝ) ≤ realInProof ^ 4 →
    ∀ X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), IsUniformLocal (fun o γ => X γ o) → radius (Λ.mvPolynomialEqAeval X) ^ 2 ≤ realInProof ^ 6 →
    ∀ (x y : ν) (lo hi lam : ℝ), x ≠ y → σ ≠ 1 → realInProof ^ 39 ≤ g.β → InvNonnegCondition (g := g) a x y σ lo hi → g.β ≤ lo →
      hi ≤ lam → 0 ≤ lam → K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl y) → (AlgebraicNumbersImpl y : ℝ) * K.Γ ≤ AlgebraicNumbersImpl x → (Fintype.card w.D : ℝ) * Real.log (AlgebraicNumbersImpl x) ≤ realInProof →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ α₀ : κ, pos α₀ = x → y ∉ Set.range pos →
    ∀ s : κ → ℝ≥0, (∀ α, (s α : ℝ) ≤ g.β * realInProof) →
      (w.surjectiveIffValuation p).b (Λ.mvPolynomialEqAeval X) (posInProof w p X pos s) ≤
        (w.surjectiveIffValuation p).b (Λ.mvPolynomialEqAeval X) (posInProof w p X (Function.update pos α₀ y) s) +
          16 * Real.log (g.β * realInProof ^ 61) * lam + g.β * realInProof ^ (-50 : ℤ) := by

  obtain ⟨cs, hcs⟩ := existsNeZeroAlgebraicNumbers hH
  refine ⟨max 1000 cs, le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ hBindLeSubmoduleZMod hK hν X hX hΦ x y lo hi lam hxy hσ hβ hPowEqBy_7
    hlo hhi hlam hCardBound_12 hQ hLogLePow_12 pos hpos α₀ hα₀ hy s hs
  classical
  have hLeTransIdentity_18 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have hLeTransIdentity_68 : cs ≤ c := le_trans (le_max_right _ _) hc
  have logBound := K.logBound
  have hRealBound_5 := K.hRealBound
  have hLeTransIdentity_53 : (1 : ℝ) ≤ realInProof := by linarith
  have hTT := K.T_eq
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hPowBound_72 : sc.T ^ c ≤ g.β := logBound.1.2.2.2.1
  have hAlgebraMapIdentity_9 : g.β⁻¹ ≤ sc.τ := logBound.1.1.2
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hXLeExp : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.1 hX).1
  have hXY : IsUniformLocal (pairVariables (X x) (X y)) := PiSplitAtProdAssocTheory.equivPiSplitAt X hX hxy
  have hd1Impl : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := (w.linearIndependentMemSubmodule 1).index_nonempty
    exact Fintype.card_pos
  have hP2 : 2 ≤ quantitativeInProof p := p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ quantitativeInProof p := by exact_mod_cast (by omega : 1 ≤ quantitativeInProof p)
  have hNatDegreeLeN : (quantitativeInProof p : ℝ) ^ Fintype.card w.D ≤ realInProof := K.primrecSuccNonneg
  have hPdimT : (quantitativeInProof p : ℝ) ≤ realInProof := (le_self_pow₀ hP1 (by omega)).trans hNatDegreeLeN
  have hdT : (Fintype.card w.D : ℝ) ≤ realInProof := by
    have h1 : (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2 : ℝ) ^ Fintype.card w.D ≤ (quantitativeInProof p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith
  have hRealIdentity_2 : (g.β * realInProof) ^ 3 ≤ (K.Γ : ℝ) := K.hRealBound_2
  obtain ⟨hyneImpl, mixedSpaceOfRealSpaceInProof, -, hHhh⟩ := hCardBound_12
  have hAlgebraicNumbersEqLeOfDvd : (K.Γ : ℝ) ^ 2 ≤ AlgebraicNumbersImpl y := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hyneImpl) mixedSpaceOfRealSpaceInProof
  have hByIdentity_335 : g.β ≤ K.Γ := by
    have h1 : g.β ≤ g.β * realInProof := le_mul_of_one_le_right (by linarith) hLeTransIdentity_53
    have h2 : g.β * realInProof ≤ (g.β * realInProof) ^ 3 := le_self_pow₀ (by nlinarith) (by norm_num)
    linarith
  have hOneBound_42 : (1 : ℝ) ≤ K.Γ := hAddBound_15.trans hByIdentity_335
  have hPowEqLeSelfPow_42 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ hOneBound_42 (by norm_num)
  have hLogBound_52 : Real.log g.β ≤ sc.T := by
    have hy1 : (1 : ℝ) ≤ AlgebraicNumbersImpl y := by linarith
    have h1 : Real.log g.β ≤ Real.log (AlgebraicNumbersImpl y) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (AlgebraicNumbersImpl y) ≤ (Fintype.card w.D : ℝ) * Real.log (AlgebraicNumbersImpl y) :=
      le_mul_of_one_le_left (Real.log_nonneg hy1) (by exact_mod_cast hd1Impl)
    have h3 : realInProof ≤ sc.T := by rw [hTT]; exact le_self_pow₀ hLeTransIdentity_53 (by norm_num)
    linarith
  have hQc : (AlgebraicNumbersImpl y : ℝ) * sc.T ^ c ≤ AlgebraicNumbersImpl x := by
    have : (AlgebraicNumbersImpl y : ℝ) * sc.T ^ c ≤ AlgebraicNumbersImpl y * K.Γ := mul_le_mul_of_nonneg_left (hPowBound_72.trans hByIdentity_335) (Nat.cast_nonneg _)
    linarith
  have hAlgebraicNumbersDivisibility : quantitativeInProof p ∣ AlgebraicNumbersImpl y := by
    obtain ⟨k, hk⟩ := K.hPowIdentity_2
    have hk0Impl : k ≠ 0 := by
      rintro rfl
      have h1 : (K.Γ : ℝ) = 1 := by rw [hk]; simp
      have h2 : (100 : ℝ) ≤ g.β * realInProof := by nlinarith
      have h3 := pow_le_pow_left₀ (by norm_num) h2 3
      norm_num at h3
      linarith
    exact ((dvd_pow_self _ hk0Impl).trans (hk ▸ dvd_pow_self _ two_ne_zero)).trans mixedSpaceOfRealSpaceInProof
  have hMatrixLePow_2 : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ coefficientNormInProof)
  obtain ⟨divisorsImage, numInProof_5⟩ := IsGaloisNeZeroTheory.existsDivisorsImageAlgebraicNumbers K hcF (by omega) hK (by linarith) hX hxy hQc σ le_rfl hMatrixLePow_2
    (IsGaloisNeZeroTheory.ofApplySumLeSum hPowEqBy_7) (IsGaloisNeZeroTheory.matrixInProof_193 hPowEqBy_7 coefficientNormInProof hlo le_rfl (Or.inr rfl)) (IsGaloisNeZeroTheory.quantitativeInProof_11 hPowEqBy_7)
  have hCorollariesBound := numInProof_5
  obtain ⟨hSumMemUse, hHunif_3, hPowerSeries, -, -, hSU, -, -⟩ := hCorollariesBound
  let MonotoneCharZeroCondition : NeZeroAlgebraicNumbersDivisorsData divisorsImage ∅ := CastEqModDvdOfModEqZeroTheory.divisorsImage_2 divisorsImage hLeTransIdentity_68 hBaseIdentity_4
    (hcs w sc g (PairMemDomUpperData.RpowNonnegCondition.mono w hLeTransIdentity_68 logBound) _ Unit _ _ _ _ (CastEqModDvdOfModEqZeroTheory.mono divisorsImage hLeTransIdentity_68 hBaseIdentity_4) ∅ (by simp)).some
  choose G hG1Impl hG2Impl hG3 using fun u : ℤ => NcardUnivNcardImageLeTheory.locIdentity_8 w X hX hxy u
  let sh : ℤ → MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl x) := fun u => w.submoduleSubfieldZMod 1 (X x) (fun o => (u : 𝓞 L) * w.submoduleInProof_5 1 (X y) o)
  let submoduleExpIdentity_32 : ℤ → ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ) := fun u => Function.update X x (sh u)
  have hGX : ∀ u γ, moveVar (G u) (X γ) = submoduleExpIdentity_32 u γ := by
    intro u γ
    by_cases h : γ = x
    · cases h; simp [submoduleExpIdentity_32, sh, hG1Impl u]
    · simp [submoduleExpIdentity_32, Function.update_of_ne h, (hG3 u γ h).1]
  have hxs : ∀ u, G u • Λ.mvPolynomialEqAeval X = Λ.mvPolynomialEqAeval (submoduleExpIdentity_32 u) := fun u => NcardUnivNcardImageLeTheory.existsSmulInvSmulCastNeZero Λ X (submoduleExpIdentity_32 u) hXLeExp (G u) (hGX u)
  let xs : ℕ → w.W.M.F := fun u => Λ.mvPolynomialEqAeval (submoduleExpIdentity_32 u)
  have hSingleIdentity_2 : radius (Λ.mvPolynomialEqAeval X) ≤ realInProof ^ 3 := by
    have h6Impl : radius (Λ.mvPolynomialEqAeval X) ^ 2 ≤ (realInProof ^ 3) ^ 2 := by rw [← pow_mul]; exact hΦ
    exact (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) (by positivity) two_ne_zero).1 h6Impl
  have hxn : ∀ u, radius (xs u) ≤ realInProof ^ 3 := fun u => by
    show radius (Λ.mvPolynomialEqAeval (submoduleExpIdentity_32 u)) ≤ _
    rw [← hxs u, CastEqModDvdOfModEqZeroTheory.valuationIdentity_3]; exact hSingleIdentity_2
  have hunif : ∀ u, IsUniformLocal (sh u) := fun u => by show IsUniformLocal (w.submoduleSubfieldZMod 1 (X x) _); rw [← hG1Impl u]; exact (hXLeExp x).locInProof _
  have hSupportedEqBy : ∀ u : ℕ, divisorsImage.τ • ((u : ℤ) : 𝓞 L) = ((u : ℤ) : 𝓞 L) := fun u =>
    map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) divisorsImage.τ) (u : ℤ)
  have hSLeUniv : ∀ u : ℕ, (u : ℝ) ≤ 8 * quantitativeInProof p * g.β * sc.T ^ 2 →
      dist (((MonotoneCharZeroCondition.k : ℝ≥0))⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((u : 𝓞 L) : L), 1)).shiftByNegFirstMoment) (divisorsImage.matrixInProof_19.toNNReal • xs u) ≤
        g.β / sc.T ^ 9 := by
    intro u hu
    have hoff : ∀ v, divisorsImage.τ • ((u : ℤ) : 𝓞 L) ≠ ((MonotoneCharZeroCondition.cN v : ℤ) : 𝓞 L) := by
      intro v; rw [hSupportedEqBy]; intro h
      have h1 := (MonotoneCharZeroCondition.hAddBound v).2
      have h' : (u : ℤ) = MonotoneCharZeroCondition.cN v := by exact_mod_cast h
      omega
    have hh : Real.log (1 + NumberField.house ((((u : ℤ) : 𝓞 L)) : L)) ≤ sc.T ^ 2 := by
      have e : ((((u : ℤ) : 𝓞 L)) : L) = ((u : ℤ) : L) := by simp
      rw [e, NumberField.house_intCast]
      simpa using InvRpowEqOrLtOfLeTheory.logBound_31 hRealBound_5 hTT hAddBound_15 hLogBound_52 hP1 hPdimT (Nat.cast_nonneg u) hu
    have hpr : eventProbability (fun o => w.submoduleInProof_5 1 (sh u) o ≠ divisorsImage.V none o + ((u : ℤ) : 𝓞 L) * divisorsImage.V (some (.inr divisorsImage.j)) o) ≤
        sc.τ / 4 := by
      have e : (fun o => w.submoduleInProof_5 1 (sh u) o ≠ divisorsImage.V none o + ((u : ℤ) : 𝓞 L) * divisorsImage.V (some (.inr divisorsImage.j)) o) =
          (fun o => w.submoduleInProof_5 1 (sh u) o ≠ w.submoduleInProof_5 1 (X x) o + ((u : ℤ) : 𝓞 L) * w.submoduleInProof_5 1 (X y) o) := by
        have hDivisorsImageIdentity_12 : divisorsImage.V none = w.submoduleInProof_5 1 (X x) := by rw [← hPowerSeries]; rfl
        have hDivisorsImageIdentity_9 : divisorsImage.V (some (.inr divisorsImage.j)) = w.submoduleInProof_5 1 (X y) := by rw [← hSU]; rfl
        rw [hDivisorsImageIdentity_12, hDivisorsImageIdentity_9]
      rw [e]
      refine (NcardUnivNcardImageLeTheory.addLeCard_4 w hXY (u : ℤ)).trans ?_
      have := (InvRpowEqOrLtOfLeTheory.cardBound_48 hRealBound_5 hTT hLeTransIdentity_18 hPowBound_72 hAlgebraMapIdentity_9 (by positivity) hdT hP1 hPdimT (Nat.cast_nonneg u) hu hRealIdentity_2
        (Nat.cast_nonneg _) hQ).1
      simpa using this
    have h := MonotoneCharZeroCondition.hLogLePow_3 ((u : ℤ) : 𝓞 L) hoff hh (w.submoduleInProof_5 1 (sh u)) ((hunif u).1.comp (lieLeNorm (w.linearIndependentMemSubmodule 1))) hpr (xs u)
      (IsGaloisNeZeroTheory.divisorsImageGtElim K hK hX numInProof_5 Λ (sh u) (hunif u))
    have e2 : (((divisorsImage.τ • ((u : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((u : 𝓞 L) : L) := by rw [hSupportedEqBy]; simp
    rw [e2] at h
    exact h
  have hN1 : 1 ≤ quantitativeInProof p ^ Fintype.card w.D := Nat.one_le_pow _ _ (by omega)
  have hrange : ∀ f : MixedSampleSpace → AlgebraicClosureZMod p.1.P, (∀ o, f o ∈ Set.range p.1.ι) →
      (Set.range f).ncard ≤ quantitativeInProof p ^ Fintype.card w.D := NcardUnivNcardImageLeTheory.rangeLeCard_3 w p
  have hLogBound_38 : Real.log ((quantitativeInProof p ^ Fintype.card w.D : ℕ) : ℝ) ≤ realInProof := by
    have h1 : Real.log ((quantitativeInProof p ^ Fintype.card w.D : ℕ) : ℝ) ≤ Real.log realInProof :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < quantitativeInProof p ^ Fintype.card w.D)) (by push_cast; exact hNatDegreeLeN)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < realInProof by linarith)
    linarith
  set z := normLeBoundedContinuousFunction w.W (fun α => submoduleInProof_48 p (X (pos α))) s with algebraMapInProof_189
  have hzPImpl : QuantitativeCondition w.toSubmoduleMaskElimMaskData z := MapZeroNeZeroTheory.posGt_4 w p X hX pos hpos s
  have hznImpl : radius z ≤ g.β * realInProof ^ 3 := by
    have h := CardCoeSetEqSumMapToListTheory.sqrtBound_20 (h := w.toSubmoduleMaskElimMaskData) (fun α => submoduleInProof_48 p (X (pos α)))
      (fun α => (hXLeExp _).1.comp (fun v => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) v))) hN1 (fun α => hrange _ fun o => ⟨_, rfl⟩) s
    have hsq : Real.sqrt (Real.log ((quantitativeInProof p ^ Fintype.card w.D : ℕ) : ℝ)) ≤ realInProof := by
      have h1 : Real.log ((quantitativeInProof p ^ Fintype.card w.D : ℕ) : ℝ) ≤ realInProof ^ 2 := hLogBound_38.trans (by nlinarith)
      calc Real.sqrt _ ≤ Real.sqrt (realInProof ^ 2) := Real.sqrt_le_sqrt h1
        _ = realInProof := Real.sqrt_sq (by linarith)
    have hsum : ∑ α, (s α : ℝ) * Real.sqrt (Real.log ((quantitativeInProof p ^ Fintype.card w.D : ℕ) : ℝ)) ≤
        ∑ _α : κ, g.β * realInProof * realInProof :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) hsq (Real.sqrt_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ realInProof := K.card
    calc radius z ≤ _ := h
      _ ≤ _ := hsum
      _ ≤ realInProof * (g.β * realInProof * realInProof) := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = g.β * realInProof ^ 3 := by ring
  obtain ⟨u₀, u₁, hHunif_4, hHunif_2, minimalPeriodInProof, hu₁, complexInProof_14⟩ :=
    LtIffAddOneLeMulModRightTheory.logIdentity_49 divisorsImage MonotoneCharZeroCondition logBound hLeTransIdentity_18 realInProof hTT hRealBound_5 hβ hLogBound_52 p hPdimT hHunif_3 z hzPImpl hznImpl xs hSLeUniv hxn
  have hHunif : ∀ (γ : mixedRenamingGroup) (u t : w.W.M.F),
      (w.surjectiveIffValuation p).b (γ • u) ((w.surjectiveIffValuation p).isUnitIffEval (γ • t)) = (w.surjectiveIffValuation p).b u ((w.surjectiveIffValuation p).isUnitIffEval t) := fun γ u t => by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix, w.toSubmoduleMaskElimMaskData.artinLSeriesEq p γ t, w.toSubmoduleMaskElimMaskData.sumCongrEq p γ u]
  have hvol : ∀ t : w.W.M.F, (w.surjectiveIffValuation p).integralIdentity ((w.surjectiveIffValuation p).isUnitIffEval t) = 0 := fun t => LeTopExfalsoTheory.integralIdentityEqZero_2 _ t
  have hRealBound_7 : ∀ (u t t' : w.W.M.F), radius u ≤ realInProof ^ 3 →
      (w.surjectiveIffValuation p).b u ((w.surjectiveIffValuation p).isUnitIffEval t) ≤ (w.surjectiveIffValuation p).b u ((w.surjectiveIffValuation p).isUnitIffEval t') + 2 * realInProof ^ 3 * dist t t' := by
    intro u t t' hu
    have h1 := (w.surjectiveIffValuation p).distH0 u (hvol t) (hvol t')
    have h2 := LeTopExfalsoTheory.distBound_26 (w.surjectiveIffValuation p) t t'
    have h3 : 0 ≤ dist ((w.surjectiveIffValuation p).isUnitIffEval t) ((w.surjectiveIffValuation p).isUnitIffEval t') := dist_nonneg
    have h5 : radius u * dist ((w.surjectiveIffValuation p).isUnitIffEval t) ((w.surjectiveIffValuation p).isUnitIffEval t') ≤ realInProof ^ 3 * dist t t' :=
      mul_le_mul hu h2 h3 (by positivity)
    have h6Impl := (abs_le.1 h1).2
    linarith
  let z₀ := normLeBoundedContinuousFunction w.W (fun α => submoduleInProof_48 p (moveVar (G u₀) (X (pos α)))) s
  let z₁ := normLeBoundedContinuousFunction w.W (fun α => submoduleInProof_48 p (moveVar (G u₁)⁻¹ (X (pos α)))) s
  let z₂ := normLeBoundedContinuousFunction w.W (Function.update (fun α => submoduleInProof_48 p (X (pos α))) α₀
    (fun o => submoduleInProof_48 p (X x) o - submoduleInProof_48 p (X y) o)) s
  have hz₀ : G u₀ • z = z₀ := NcardUnivNcardImageLeTheory.elimEqLoc w p (fun α => X (pos α)) (fun α => hXLeExp _) s (G u₀)
  have hz₁ : G u₁ • z₁ = z := by
    rw [NcardUnivNcardImageLeTheory.elimEqLoc w p _ (fun α => (hXLeExp _).locInProof _) s (G u₁)]
    simp only [ExportDependsOnTheory.zIdentity_4, z]
  set τ' : ℝ := (realInProof ^ 1000)⁻¹ with hτ'
  set matrixInProof_97 : ℝ := ∑ α, (s α : ℝ) * (2 * toFunToLex τ' (Real.log ((quantitativeInProof p ^ Fintype.card w.D : ℕ) : ℝ))) with matrixLog_17
  have hScIdentity_8 : 0 ≤ τ' := by positivity
  have hScEqPowLeOne : τ' ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hLeTransIdentity_53)
  have hInrGt_2 : ∀ u : ℤ, (u.natAbs : ℝ) ≤ 8 * quantitativeInProof p * g.β * sc.T ^ 2 →
      eventProbability (fun o => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod 1 (X x) (fun o => (u : 𝓞 L) * w.submoduleInProof_5 1 (X y) o)) o ≠
        w.submoduleInProof_5 1 (X x) o + (u : 𝓞 L) * w.submoduleInProof_5 1 (X y) o) ≤ τ' := fun u hu =>
    (NcardUnivNcardImageLeTheory.addLeCard_4 w hXY u).trans (InvRpowEqOrLtOfLeTheory.cardBound_48 hRealBound_5 hTT hLeTransIdentity_18 hPowBound_72 hAlgebraMapIdentity_9 (by positivity) hdT hP1 hPdimT
      (Nat.cast_nonneg _) hu hRealIdentity_2 (Nat.cast_nonneg _) hQ).2
  have hNeInProof : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have hMatrixIdentity_56 : ((u₀ : ℤ) : AlgebraicClosureZMod p.1.P) = 0 := by
    rw [Int.cast_natCast]; exact (CharP.cast_eq_zero_iff (AlgebraicClosureZMod p.1.P) (quantitativeInProof p) u₀).2 (Nat.dvd_of_mod_eq_zero hHunif_4)
  have hCardIdentity_55 : ((u₁ : ℤ) : AlgebraicClosureZMod p.1.P) = 1 := by
    rw [Int.cast_natCast, CharP.cast_eq_mod (AlgebraicClosureZMod p.1.P) (quantitativeInProof p) u₁, hHunif_2, Nat.cast_one]
  have hd₀ : dist z₀ z ≤ matrixInProof_97 := by
    refine CardCoeSetEqSumMapToListTheory.distLeCard_8 (h := w.toSubmoduleMaskElimMaskData) _ _ (fun α => ((hXLeExp _).locInProof _).1.comp (fun v => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) v)))
      (fun α => (hXLeExp _).1.comp (fun v => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) v))) (fun α => hrange _ fun o => ⟨_, rfl⟩)
      (fun α => hrange _ fun o => ⟨_, rfl⟩) hScIdentity_8 hScEqPowLeOne (fun α => ?_) s
    by_cases hα : α = α₀
    · subst hα
      rw [hα₀, hG1Impl]
      refine (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho heq => ho ?_).trans (hInrGt_2 u₀ (by simpa using minimalPeriodInProof))
      show p.1.ι (w.submoduleInProof_5 1 _ o) = p.1.ι (w.submoduleInProof_5 1 (X x) o)
      rw [heq, map_add, map_mul, map_intCast, hMatrixIdentity_56, zero_mul, add_zero]
    · rw [(hG3 _ _ (hNeInProof α hα)).1, ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 (fun o h => h rfl)]; exact hScIdentity_8
  have hLocIdentity_34 : Loc (fun o => submoduleInProof_48 p (X x) o - submoduleInProof_48 p (X y) o) :=
    hXY.1.comp (fun v => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) v.1) - p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) v.2))
  have hRD : ∀ o, submoduleInProof_48 p (X x) o - submoduleInProof_48 p (X y) o ∈ Set.range p.1.ι := fun o => ⟨_, map_sub p.1.ι _ _⟩
  have hZ' : ∀ α, Function.update (fun α => submoduleInProof_48 p (X (pos α))) α₀ (fun o => submoduleInProof_48 p (X x) o - submoduleInProof_48 p (X y) o) α =
      if α = α₀ then (fun o => submoduleInProof_48 p (X x) o - submoduleInProof_48 p (X y) o) else submoduleInProof_48 p (X (pos α)) := fun α => by
    by_cases h : α = α₀
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  have hd₁ : dist z₁ z₂ ≤ matrixInProof_97 := by
    refine CardCoeSetEqSumMapToListTheory.distLeCard_8 (h := w.toSubmoduleMaskElimMaskData) _ _ (fun α => ((hXLeExp _).locInProof _).1.comp (fun v => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) v)))
      (fun α => ?_) (fun α => hrange _ fun o => ⟨_, rfl⟩) (fun α => hrange _ fun o => ?_) hScIdentity_8 hScEqPowLeOne (fun α => ?_) s
    · rw [hZ']; split_ifs
      · exact hLocIdentity_34
      · exact (hXLeExp _).1.comp (fun v => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) v))
    · rw [hZ']; split_ifs
      · exact hRD o
      · exact ⟨_, rfl⟩
    · by_cases hα : α = α₀
      · subst hα
        rw [hZ', if_pos rfl, hα₀, hG2Impl, ← Int.cast_neg]
        have hw := hInrGt_2 (-(u₁ : ℤ)) (by simpa using hu₁)
        refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_) hw
        intro o ho heq
        apply ho
        show p.1.ι (w.submoduleInProof_5 1 _ o) = p.1.ι (w.submoduleInProof_5 1 (X x) o) - p.1.ι (w.submoduleInProof_5 1 (X y) o)
        rw [heq, map_add, map_mul, map_intCast, Int.cast_neg, hCardIdentity_55]
        ring
      · rw [hZ', if_neg hα, (hG3 _ _ (hNeInProof α hα)).2, ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 (fun o h => h rfl)]; exact hScIdentity_8
  have hend : (w.surjectiveIffValuation p).b (Λ.mvPolynomialEqAeval X) ((w.surjectiveIffValuation p).isUnitIffEval z₂) ≤
      (w.surjectiveIffValuation p).b (Λ.mvPolynomialEqAeval X) (posInProof w p X (Function.update pos α₀ y) s) :=
    EqSelfIffTrueSubRightInjTheory.updateBound_2 w p Λ X hX hxy hAlgebraicNumbersDivisibility pos hpos α₀ hα₀ hy s
  have integralBoundEqMin : (w.surjectiveIffValuation p).b (Λ.mvPolynomialEqAeval X) (posInProof w p X pos s) ≤
      (w.surjectiveIffValuation p).b (xs u₀) ((w.surjectiveIffValuation p).isUnitIffEval z) + 2 * realInProof ^ 3 * dist z₀ z := by
    have e : (w.surjectiveIffValuation p).b (Λ.mvPolynomialEqAeval X) (posInProof w p X pos s) = (w.surjectiveIffValuation p).b (xs u₀) ((w.surjectiveIffValuation p).isUnitIffEval z₀) := by
      rw [← hz₀, show xs u₀ = G u₀ • Λ.mvPolynomialEqAeval X from (hxs u₀).symm, hHunif]; rfl
    rw [e]; exact hRealBound_7 _ _ _ (hxn _)
  have step1Impl : (w.surjectiveIffValuation p).b (xs u₁) ((w.surjectiveIffValuation p).isUnitIffEval z) ≤
      (w.surjectiveIffValuation p).b (Λ.mvPolynomialEqAeval X) ((w.surjectiveIffValuation p).isUnitIffEval z₂) + 2 * realInProof ^ 3 * dist z₁ z₂ := by
    have e : (w.surjectiveIffValuation p).b (xs u₁) ((w.surjectiveIffValuation p).isUnitIffEval z) = (w.surjectiveIffValuation p).b (Λ.mvPolynomialEqAeval X) ((w.surjectiveIffValuation p).isUnitIffEval z₁) := by
      rw [← hz₁, show xs u₁ = G u₁ • Λ.mvPolynomialEqAeval X from (hxs u₁).symm, hHunif]
    rw [e]; exact hRealBound_7 _ _ _ hSingleIdentity_2
  have filterInProof_54 : 0 ≤ g.β := by linarith
  have hT0Impl : 0 < realInProof := by linarith
  have hPowBound_73 : max divisorsImage.D₁ 0 / g.β ≤ lam := by
    have hLeMaxLeftIdentity_9 := CastEqModDvdOfModEqZeroTheory.hiInProof_2 hPowEqBy_7 (le_max_left hi 0)
    have h := IsGaloisNeZeroTheory.divisorsImageMatrix numInProof_5 hLeMaxLeftIdentity_9 ⟨by linarith, le_max_right _ _⟩
    rw [hHunif_3] at h
    have hm : max divisorsImage.D₁ 0 ≤ g.β * max hi 0 := max_le h (mul_nonneg filterInProof_54 (le_max_right _ _))
    have hmax : max hi 0 ≤ lam := max_le hhi hlam
    rw [div_le_iff₀ (by linarith)]
    calc max divisorsImage.D₁ 0 ≤ g.β * max hi 0 := hm
      _ ≤ g.β * lam := mul_le_mul_of_nonneg_left hmax filterInProof_54
      _ = lam * g.β := mul_comm _ _
  have hLogEqSqrtNonneg : 0 ≤ toFunToLex τ' (Real.log ((quantitativeInProof p ^ Fintype.card w.D : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hk := InvRpowEqOrLtOfLeTheory.powLeS0 hRealBound_5 (Real.log_nonneg (by exact_mod_cast hN1)) hLogBound_38 hScIdentity_8 le_rfl
  have rEPred_3 : 4 * realInProof ^ 3 * matrixInProof_97 ≤ g.β * realInProof ^ (-50 : ℤ) / 2 := by
    have hPowEqPowPos_3 : 0 ≤ g.β * realInProof := mul_nonneg filterInProof_54 hT0Impl.le
    have hsum : matrixInProof_97 ≤ ∑ _α : κ, g.β * realInProof * (2 * (2 * (realInProof ^ 375)⁻¹)) :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) (by linarith) (by linarith) hPowEqPowPos_3
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ realInProof := K.card
    have hpos : 0 ≤ g.β * realInProof * (2 * (2 * (realInProof ^ 375)⁻¹)) := mul_nonneg hPowEqPowPos_3 (by positivity)
    have h1 : matrixInProof_97 ≤ realInProof * (g.β * realInProof * (2 * (2 * (realInProof ^ 375)⁻¹))) :=
      hsum.trans (mul_le_mul_of_nonneg_right hκ hpos)
    have key : 32 * realInProof ^ 55 ≤ realInProof ^ 375 := by
      have h32 : (32 : ℝ) ≤ realInProof ^ 320 := le_trans (by norm_num : (32 : ℝ) ≤ 100)
        ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 100) (by norm_num : 320 ≠ 0)).trans (pow_le_pow_left₀ (by norm_num) hRealBound_5 320))
      calc 32 * realInProof ^ 55 ≤ realInProof ^ 320 * realInProof ^ 55 := mul_le_mul_of_nonneg_right h32 (by positivity)
        _ = realInProof ^ 375 := by ring
    have e1 : 4 * realInProof ^ 3 * (realInProof * (g.β * realInProof * (2 * (2 * (realInProof ^ 375)⁻¹)))) =
        16 * g.β * realInProof ^ 5 / realInProof ^ 375 := by field_simp; ring
    have e2 : g.β * realInProof ^ (-50 : ℤ) / 2 = g.β / (2 * realInProof ^ 50) := by
      rw [zpow_neg]; norm_cast; field_simp
    have h2 : 16 * g.β * realInProof ^ 5 / realInProof ^ 375 ≤ g.β / (2 * realInProof ^ 50) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left key filterInProof_54
      calc 16 * g.β * realInProof ^ 5 * (2 * realInProof ^ 50) = g.β * (32 * realInProof ^ 55) := by ring
        _ ≤ g.β * realInProof ^ 375 := this
    calc 4 * realInProof ^ 3 * matrixInProof_97 ≤ 4 * realInProof ^ 3 * (realInProof * (g.β * realInProof * (2 * (2 * (realInProof ^ 375)⁻¹)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := e1
      _ ≤ _ := h2
      _ = _ := e2.symm
  have hL := InvRpowEqOrLtOfLeTheory.logNonneg_29 hRealBound_5 hTT hAddBound_15
  have hfin : 6 * Real.log (8 * g.β * sc.T ^ 2) * max divisorsImage.D₁ 0 / g.β ≤ 16 * Real.log (g.β * realInProof ^ 61) * lam := by
    rw [mul_div_assoc]
    calc 6 * Real.log (8 * g.β * sc.T ^ 2) * (max divisorsImage.D₁ 0 / g.β) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * lam :=
          mul_le_mul_of_nonneg_left hPowBound_73 (mul_nonneg (by norm_num) hL.1)
      _ ≤ 16 * Real.log (g.β * realInProof ^ 61) * lam := mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hL.2 hL.1 (by norm_num)) hlam
  have hMvPolynomialEqBy_6 : 2 * realInProof ^ 3 * dist z₀ z ≤ 2 * realInProof ^ 3 * matrixInProof_97 := mul_le_mul_of_nonneg_left hd₀ (by positivity)
  have hDistEqMulLeMulOfNonnegLeft : 2 * realInProof ^ 3 * dist z₁ z₂ ≤ 2 * realInProof ^ 3 * matrixInProof_97 := mul_le_mul_of_nonneg_left hd₁ (by positivity)
  linarith only [integralBoundEqMin, complexInProof_14, step1Impl, hend, hfin, rEPred_3, hMvPolynomialEqBy_6, hDistEqMulLeMulOfNonnegLeft]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
