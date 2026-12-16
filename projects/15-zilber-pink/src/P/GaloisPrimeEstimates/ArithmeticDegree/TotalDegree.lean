module
public import P.GaloisPrimeEstimates.ParameterInequalities.ExistsNeZeroAlgebraicNumbers
public import P.GaloisReductionEstimates.FiltrationReduction.ResLePow
public import P.IntegralSubmoduleSystems.IntegralModelReduction.DistLeOnePoint
public import P.GaloisResidueFamilies.AdmissibleParameters.OrdBound
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.DivisorsImageLePow
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog2
public import P.GaloisReductionEstimates.FiltrationReduction.MonotoneGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasurableSetNNRealTheory
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

def finitePlaceLeInfinitePlace {c c₁ : ℕ} (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) (hcc : c₁ ≤ c) (hY : 0 ≤ sc.Y)
    (logInProof_149 : 1 ≤ g.β * sc.T) (hT : 1 ≤ sc.T) : NeZeroAlgebraicNumbersNoneData w sc g c₁ σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl :=
  { divisorsImage with
    hPowLeAlgebraicNumbers := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 hcc) (pow_nonneg hY _))
      (divisorsImage.hPowLeAlgebraicNumbers γ).1, (divisorsImage.hPowLeAlgebraicNumbers γ).2⟩
    hAlgebraicNumbersLeCard := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hcc) (Nat.cast_nonneg _)) divisorsImage.hAlgebraicNumbersLeCard.1,
      divisorsImage.hAlgebraicNumbersLeCard.2⟩ }

def totalDegreeInProof {c c₁ : ℕ} {divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl} {hcc : c₁ ≤ c} {hY : 0 ≤ sc.Y}
    {logInProof_149 : 1 ≤ g.β * sc.T} {hT : 1 ≤ sc.T} {F : Finset (𝓞 L)} (MonotoneCharZeroCondition : NeZeroAlgebraicNumbersDivisorsData (finitePlaceLeInfinitePlace divisorsImage hcc hY logInProof_149 hT) F) :
    NeZeroAlgebraicNumbersDivisorsData divisorsImage F :=
  { MonotoneCharZeroCondition with }

end MeasurableSetNNRealTheory

theorem mvPolynomialDvdAeval (hH : NeZeroMeasurableConditionCondition L) : PrimesCardCondition_3 L := by
  classical
  obtain ⟨c₁, hc₁⟩ := existsNeZeroAlgebraicNumbers hH
  refine ⟨max c₁ 1000, ?_⟩
  intro w sc g hAddLeFoldl σ₀ σ₁ _ _ _ _ carrierInProof_13 carrierInProof_14 _ _ _ _ N _ AlgebraicNumbersImpl _ divisorsImage p hpT lo hi hLoBound_3 hlh hLogLeT_2 infinitePlaceInProof_41 hIcoInclusion u u' hu hu'
    logHeightInProof_13 algebraicNumbersHN_2 V₀ V₀' locInl algebraicNumbersHN hInrDistinct hxInProof x x' hx hx'
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hCStrictBound : sc.T ^ (max c₁ 1000) ≤ g.β := hAddLeFoldl.1.2.2.2.1
  have htsInProof_2 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) hCStrictBound
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hCStrictBound
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hY0Impl : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := TotalDegreeRegularCondition.sumEqOne sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.existsComputableEffectiveCase P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  obtain ⟨hMonoLeMaxLeft_3⟩ := hc₁ w sc g (PairMemDomUpperData.RpowNonnegCondition.mono w (le_max_left _ _) hAddLeFoldl) σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl
    (MeasurableSetNNRealTheory.finitePlaceLeInfinitePlace divisorsImage (le_max_left _ _) hY0Impl hBaseIdentity_4 coefficientNormInProof) {divisorsImage.τ • u, divisorsImage.τ • u'} Finset.card_le_two
  let MonotoneCharZeroCondition : NeZeroAlgebraicNumbersDivisorsData divisorsImage {divisorsImage.τ • u, divisorsImage.τ • u'} := MeasurableSetNNRealTheory.totalDegreeInProof hMonoLeMaxLeft_3
  clear hc₁ hH
  have hPowEqLeCeil_2 : sc.T ^ 60 ≤ (MonotoneCharZeroCondition.k : ℝ) := by rw [MonotoneCharZeroCondition.hk]; exact Nat.le_ceil _
  have hk2Impl : 2 ≤ MonotoneCharZeroCondition.k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have : (2 : ℝ) ≤ MonotoneCharZeroCondition.k := by linarith
    exact_mod_cast this
  have hSupportedEqBy : ∀ v, divisorsImage.τ • u ≠ ((MonotoneCharZeroCondition.cN v : ℤ) : 𝓞 L) := fun v h => MonotoneCharZeroCondition.hFNotMem v (h ▸ by simp)
  have hDivisorsImageDistinct_3 : ∀ v, divisorsImage.τ • u' ≠ ((MonotoneCharZeroCondition.cN v : ℤ) : 𝓞 L) := fun v h => MonotoneCharZeroCondition.hFNotMem v (h ▸ by simp)
  have hLogBound_37 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hd1Impl := MonotoneCharZeroCondition.hLogLePow_3 u hSupportedEqBy (logHeightInProof_13.trans hLogBound_37) V₀ locInl hInrDistinct x hx
  have hd2Impl := MonotoneCharZeroCondition.hLogLePow_3 u' hDivisorsImageDistinct_3 (algebraicNumbersHN_2.trans hLogBound_37) V₀' algebraicNumbersHN hxInProof x' hx'
  have onePointInfty_2 : ∀ a : 𝓞 L, (∀ v, a ≠ ((MonotoneCharZeroCondition.cN v : ℤ) : 𝓞 L)) → MonotoneCharZeroCondition.D.subalgebraMvPolynomial (algebraMap (𝓞 L) L a, 1) := by
    intro a ha
    refine ⟨by simp [Prod.ext_iff], fun v hvImpl => ha v ?_⟩
    have h00Impl : MonotoneCharZeroCondition.D.g v 0 0 = 1 := by rw [MonotoneCharZeroCondition.hg]; simp [toF, matrixInProof_31]
    have h01Impl : MonotoneCharZeroCondition.D.g v 0 1 = -algebraMap (𝓞 L) L ((MonotoneCharZeroCondition.cN v : ℤ) : 𝓞 L) := by rw [MonotoneCharZeroCondition.hg]; simp [toF, matrixInProof_31]
    simp only [BinaryForms.Data.natDegreeNeEval] at hvImpl
    rw [h00Impl, h01Impl] at hvImpl
    have h2 : algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L ((MonotoneCharZeroCondition.cN v : ℤ) : 𝓞 L) := by linear_combination hvImpl
    exact FaithfulSMul.algebraMap_injective (𝓞 L) L h2
  have hIdealGtElim : divisorsImage.τ • u - divisorsImage.τ • u' ∈ p.1.isPrimeIffEval := by
    rw [Pair.isPrimeIffEval, RingHom.mem_ker, map_sub, hu, hu', sub_zero]
  obtain ⟨fderivGt, hFderivGt⟩ : ∃ fderivGt : ℕ, fderivGt = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have hPowEqBy_4 : 1 ≤ g.β / sc.T ^ 10 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) htsInProof_2
  have hFderivGtEqLeCeil : g.β / sc.T ^ 10 ≤ fderivGt := hFderivGt ▸ Nat.le_ceil _
  have hFderivGtEqCeilLtAddOne : (fderivGt : ℝ) ≤ g.β / sc.T ^ 10 + 1 := hFderivGt ▸ (Nat.ceil_lt_add_one (by linarith only [hPowEqBy_4])).le
  have hNatDegreeStrictBound : 1 ≤ fderivGt := by
    have : (1 : ℝ) ≤ fderivGt := by linarith only [hFderivGtEqLeCeil, hPowEqBy_4]
    exact_mod_cast this
  have hfsImpl := PairCondition.distLeOnePoint (w.detEqFromCols p) (w.res p) MonotoneCharZeroCondition.D hk2Impl (R₀ := divisorsImage.R₀) (fun v => (MonotoneCharZeroCondition.hR v).le) hNatDegreeStrictBound hIdealGtElim
    (onePointInfty_2 _ hSupportedEqBy) (onePointInfty_2 _ hDivisorsImageDistinct_3)
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.prop.ne_zero⟩
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.prop⟩
  have hIsIntegralIdentity_18 : ∀ n : ℤ, divisorsImage.τ • (n : 𝓞 L) = n := fun n =>
    map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) divisorsImage.τ) n
  have hMapIntCastIdentity : ∀ n : ℤ, p.1.ι (n : 𝓞 L) = n := fun n => map_intCast _ _
  let ul : ZMod (p.1.P : ℕ) → 𝓞 L := fun v => (((v.val : ℕ) : ℤ) : 𝓞 L)
  have hul : Function.Injective fun v => p.1.ι (divisorsImage.τ • ul v) := by
    intro v v' h
    simp only [ul] at h
    rw [hIsIntegralIdentity_18, hIsIntegralIdentity_18, hMapIntCastIdentity, hMapIntCastIdentity] at h
    push_cast at h
    have h' : algebraMap (ZMod (p.1.P : ℕ)) (AlgebraicClosureZMod p.1.P) v = algebraMap (ZMod (p.1.P : ℕ)) (AlgebraicClosureZMod p.1.P) v' := by
      rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val v', map_natCast, map_natCast]
      exact h
    exact (algebraMap (ZMod (p.1.P : ℕ)) (AlgebraicClosureZMod p.1.P)).injective h'
  have hDivisorsImageDistinct : ∀ v v', divisorsImage.τ • ul v ≠ ((MonotoneCharZeroCondition.cN v' : ℤ) : 𝓞 L) := by
    intro v v' h
    rw [hIsIntegralIdentity_18] at h
    have h2 : (((v.val : ℕ) : ℤ) : L) = ((MonotoneCharZeroCondition.cN v' : ℤ) : L) := by
      have := congrArg (algebraMap (𝓞 L) L) h
      rwa [map_intCast, map_intCast] at this
    have h3 : ((v.val : ℕ) : ℤ) = MonotoneCharZeroCondition.cN v' := by exact_mod_cast h2
    have := (MonotoneCharZeroCondition.hAddBound v').2
    omega
  have numberFieldHouse_4 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
    intro v
    have h2 : (v.val : ℝ) ≤ sc.T := le_trans (by exact_mod_cast (ZMod.val_lt v).le) hpT
    have h3 : sc.T ≤ sc.T ^ 62 := le_self_pow₀ coefficientNormInProof (by norm_num)
    show NumberField.house ((((v.val : ℕ) : ℤ) : 𝓞 L) : L) ≤ _
    generalize v.val = m at h2 ⊢
    rw [show ((((m : ℕ) : ℤ) : 𝓞 L) : L) = (((m : ℕ) : ℤ) : L) from map_intCast (algebraMap (𝓞 L) L) _,
      NumberField.house_intCast]
    calc _ = (m : ℝ) := by simp
      _ ≤ sc.T ^ 62 := h2.trans h3
  have hInrGt_2 : ∀ v, eventProbability (fun o => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod 1 divisorsImage.X (fun o => ul v * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o)) o ≠
      w.submoduleInProof_5 1 divisorsImage.X o + ul v * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ :=
    fun v => MeasurableSetNNRealTheory.divisorsImageLePow divisorsImage (le_max_right _ _) hpT (ZMod.val_lt v).le
  have hC : (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) ≤ sc.T := by rw [ZMod.card]; exact hpT
  have hToNNRealEqBy : hi / lo ≤ (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) * (1 - 1 / sc.T) := by
    rw [ZMod.card]; exact infinitePlaceInProof_41
  have hOrdNonneg := resLePow_4 MonotoneCharZeroCondition (le_max_right _ _) hAddLeFoldl p hC ul hul hDivisorsImageDistinct numberFieldHouse_4 hInrGt_2 hLoBound_3 hlh hLogLeT_2 hIcoInclusion hToNNRealEqBy 0 fderivGt
  have hptImpl : (p.1.ι (divisorsImage.τ • ul 0) : OnePoint (AlgebraicClosureZMod p.1.P)) = (p.1.ι (divisorsImage.τ • u) : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    rw [hu]; simp [ul, hIsIntegralIdentity_18, hMapIntCastIdentity]
  rw [hptImpl] at hOrdNonneg
  have hPowBound_89 : (divisorsImage.R₀ : ℝ) ≤ 3 * g.β * sc.T ^ 6 := by
    have hMatrixNonneg_3 : 0 ≤ divisorsImage.matrixInProof_19 := le_trans (by linarith) divisorsImage.hMatrixBound_3
    have h0 : 0 ≤ 2 * divisorsImage.matrixInProof_19 * sc.T ^ 4 := by positivity
    have h1 : (divisorsImage.R₀ : ℝ) ≤ 2 * divisorsImage.matrixInProof_19 * sc.T ^ 4 + 5 := by
      unfold NeZeroAlgebraicNumbersNoneData.R₀
      push_cast
      have := Nat.ceil_lt_add_one h0
      linarith
    have h2 : 2 * divisorsImage.matrixInProof_19 * sc.T ^ 4 ≤ 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 := by
      gcongr
      exact divisorsImage.hMatrixLePow
    have h3 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have h4 : sc.T ^ 6 ≤ g.β * sc.T ^ 6 := le_mul_of_one_le_left (by positivity) hAddBound_15
    have h5 : 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 = 2 * (g.β * sc.T ^ 6) := by ring
    linarith
  have hnum := MeasurableSetNNRealTheory.ordBound hT htsInProof_2 hPowEqLeCeil_2 hFderivGtEqLeCeil hFderivGtEqCeilLtAddOne (Nat.cast_nonneg _) hPowBound_89
    ((w.res p).valueNonneg_38 _ _ _) hOrdNonneg
  have hDistGeDivisorsImage : dist ((w.surjectiveIffValuation p).isUnitIffEval ((MonotoneCharZeroCondition.k : ℝ≥0)⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((divisorsImage.τ • u : 𝓞 L) : L), 1)).shiftByNegFirstMoment))
      ((w.surjectiveIffValuation p).isUnitIffEval ((MonotoneCharZeroCondition.k : ℝ≥0)⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((divisorsImage.τ • u' : 𝓞 L) : L), 1)).shiftByNegFirstMoment)) ≤
      √(4 * (8 * fderivGt * divisorsImage.R₀ + 4 * (divisorsImage.R₀ + 1) *
        (w.res p).ValuationLamCondition MonotoneCharZeroCondition.D.saturatedFiltration (p.1.ι (divisorsImage.τ • u) : OnePoint (AlgebraicClosureZMod p.1.P)) fderivGt / (fderivGt * MonotoneCharZeroCondition.k) + 20 * (divisorsImage.R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hfsImpl)
  have e1 : dist ((w.surjectiveIffValuation p).isUnitIffEval (divisorsImage.matrixInProof_19.toNNReal • x))
      ((w.surjectiveIffValuation p).isUnitIffEval ((MonotoneCharZeroCondition.k : ℝ≥0)⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((divisorsImage.τ • u : 𝓞 L) : L), 1)).shiftByNegFirstMoment)) ≤ g.β / sc.T ^ 9 :=
    (ArithmeticProofFramework.GeometryPlace.distBound_26 (w.surjectiveIffValuation p) _ _).trans ((dist_comm _ _).le.trans hd1Impl)
  have e2 : dist ((w.surjectiveIffValuation p).isUnitIffEval ((MonotoneCharZeroCondition.k : ℝ≥0)⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((divisorsImage.τ • u' : 𝓞 L) : L), 1)).shiftByNegFirstMoment))
      ((w.surjectiveIffValuation p).isUnitIffEval (divisorsImage.matrixInProof_19.toNNReal • x')) ≤ g.β / sc.T ^ 9 :=
    (ArithmeticProofFramework.GeometryPlace.distBound_26 (w.surjectiveIffValuation p) _ _).trans hd2Impl
  calc dist ((w.surjectiveIffValuation p).isUnitIffEval (divisorsImage.matrixInProof_19.toNNReal • x)) ((w.surjectiveIffValuation p).isUnitIffEval (divisorsImage.matrixInProof_19.toNNReal • x'))
      ≤ dist ((w.surjectiveIffValuation p).isUnitIffEval (divisorsImage.matrixInProof_19.toNNReal • x))
          ((w.surjectiveIffValuation p).isUnitIffEval ((MonotoneCharZeroCondition.k : ℝ≥0)⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((divisorsImage.τ • u : 𝓞 L) : L), 1)).shiftByNegFirstMoment)) +
        dist ((w.surjectiveIffValuation p).isUnitIffEval ((MonotoneCharZeroCondition.k : ℝ≥0)⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((divisorsImage.τ • u : 𝓞 L) : L), 1)).shiftByNegFirstMoment))
          ((w.surjectiveIffValuation p).isUnitIffEval ((MonotoneCharZeroCondition.k : ℝ≥0)⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((divisorsImage.τ • u' : 𝓞 L) : L), 1)).shiftByNegFirstMoment)) +
        dist ((w.surjectiveIffValuation p).isUnitIffEval ((MonotoneCharZeroCondition.k : ℝ≥0)⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((divisorsImage.τ • u' : 𝓞 L) : L), 1)).shiftByNegFirstMoment))
          ((w.surjectiveIffValuation p).isUnitIffEval (divisorsImage.matrixInProof_19.toNNReal • x')) := dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
