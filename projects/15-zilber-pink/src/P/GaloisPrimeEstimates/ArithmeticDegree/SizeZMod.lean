module
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.ResidueCoordinates.PowBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AddLeLog
public import P.GaloisPrimeEstimates.ArithmeticDegree.TotalDegree
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
public import P.GaloisReductionEstimates.RationalBoxSums.SuppIntegralIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.CoordinateRenamings.LocUnfold
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
public import P.GaloisReductionEstimates.RationalPointHeights.FoldrLeSuppLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

namespace PUnitHundredTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixCondition_27 (h : SubmoduleMaskElimMaskData L) : SmulBoxSpanDisjointUnionRightData {x : h.W.M.F | IsPolarToInvariants x} where
  zero := by
    have h0 : IsPolarToInvariants (entropyFiltration h.W (fun _ : MixedSampleSpace => ())) := matrixCondition ⟨∅, fun _ _ _ => rfl⟩
    have := (h.toExt.isClosedMatrixCondition).2.2 0 _ h0
    rwa [RadialMetricAction.valueEqZero_3] at this
  smul c x hx := (h.toExt.isClosedMatrixCondition).2.2 c x hx
  box x hx y hy := (h.toExt.isClosedMatrixCondition).2.1 x y hx hy

def equivArrowProdEquivProdArrow {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {carrierInProof_19 : σ → Type}
  [∀ α, Fintype (carrierInProof_19 α)]

def sizeZMod (w : PairMemDomUpperData L) (lab : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (α : σ)
    (p : (∀ α, expIdentity w.D (q α)) × (∀ α, carrierInProof_19 α)) : (𝓞 L ⧸ 𝔫) × (w.D → ℕ) × carrierInProof_19 α :=
  (Ideal.Quotient.mk 𝔫 (lieLeNorm (w.linearIndependentMemSubmodule lab) (p.1 α)), elimInProof_10 (Ω α) (p.1 α), p.2 α)

theorem sizeZModGt (w : PairMemDomUpperData L) (lab : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ)
    {E : MixedSampleSpace → (∀ α, expIdentity w.D (q α)) × (∀ α, carrierInProof_19 α)} (hE : IsUniformLocal E) :
    MutuallyIndependent fun α ω => sizeZMod w lab 𝔫 Ω α (E ω) := by
  have h1 : IsUniformLocal fun ω α => ((E ω).1 α, (E ω).2 α) := ExportDependsOnTheory.submoduleIndep hE (equivArrowProdEquivProdArrow _ _)
  have h2 : MutuallyIndependent fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((iffCardSubmoduleIndep (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact locLocGt h2 fun α (p : expIdentity w.D (q α) × carrierInProof_19 α) =>
    (Ideal.Quotient.mk 𝔫 (lieLeNorm (w.linearIndependentMemSubmodule lab) p.1), elimInProof_10 (Ω α) p.1, p.2)

theorem zModGtSizeZMod (w : PairMemDomUpperData L) (lab : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0) :
    IsCenteredEquivariant (fun E : MixedSampleSpace → (∀ α, expIdentity w.D (q α)) × (∀ α, carrierInProof_19 α) =>
      normLeBoundedContinuousFunction w.W (fun α ω => sizeZMod w lab 𝔫 Ω α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => sizeZMod w lab 𝔫 Ω α (E ω) := fun α => hE.1.comp (sizeZMod w lab 𝔫 Ω α)
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [smul_comm g (s α), locIdentity g (hL α)]
    rfl
  · exact (matrixCondition_27 w.toSubmoduleMaskElimMaskData).spanInProof fun α _ =>
      (matrixCondition_27 w.toSubmoduleMaskElimMaskData).smul _ _ (matrixCondition (hE.1.comp (sizeZMod w lab 𝔫 Ω α)))

theorem sizeZModGt_2 (w : PairMemDomUpperData L) (lab : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0)
    {E : MixedSampleSpace → (∀ α, expIdentity w.D (q α)) × (∀ α, carrierInProof_19 α)} (hE : IsUniformLocal E) :
    QuantitativeCondition w.toSubmoduleMaskElimMaskData (normLeBoundedContinuousFunction w.W (fun α ω => sizeZMod w lab 𝔫 Ω α (E ω)) s) :=
  locUnfold _ (sizeZModGt w lab 𝔫 Ω hE) s

theorem spanIdentity_69 (w : PairMemDomUpperData L) {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : σ × ι → Type} {Z : ∀ k, MixedSampleSpace → Γ k} (hZImpl : MutuallyIndependent Z) (u : σ × ι → w.W.M.F)
    (hu : ∀ k, IsPolarToInvariants (u k) ∧ IsFixedByStabilizer (Z k) (u k)) :
    boxSum Finset.univ u = boxSum Finset.univ fun i => boxSum Finset.univ fun α => u (α, i) := by
  haveI : w.W.IsDense := w.toExt.isDense
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hZImpl (x := u) hu
  exact spanIdentity_35 hK u hmem

theorem algebraMapBound_12 {N k A β T algebraMapInProof ε valuationSubringInProof_6 z δ ζ ϱ : ℝ}
    (hnum : N * k * β / (2 * T) + N * ((algebraMapInProof + 1) * (ε * √k) + δ) * ϱ +
      (√N * (ζ + ((algebraMapInProof + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ ≤ N * k * (β / T + 400 * algebraMapInProof * ε * valuationSubringInProof_6 * √z)) :
    N * (A - k * (β / T) - k * (400 * algebraMapInProof * ε * valuationSubringInProof_6 * √z)) ≤
      N * (A - k * (β / (2 * T)) - ((algebraMapInProof + 1) * (ε * √k) + δ) * ϱ) -
        (√N * (ζ + ((algebraMapInProof + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ := by
  linear_combination hnum

end PUnitHundredTheory

theorem powBoundMax (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : NeZeroMeasurableConditionCondition L) :
    CardBelowCondition L := by
  obtain ⟨c₀, scaleInProof_5⟩ := powBoundInProof_128 L hH (mvPolynomialDvdAeval hH)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g hAddLeFoldl lab σ _ _ cardInProof_130 S hSfLeMul hi xInProof_13 q _ z hq hqz hzT J R D ε scInProof_7 hR1 isOfFinAddOrderInProof_5 hcompG hε0 hSubMemPow Ω hOneBound_33
    hAevalIdentity_12 Ps valuationSubringInProof_126 π 𝔫 hπ s valuationSubringInProof_6 hs hOneLeSM hSqrtEqSqrtNonneg_2 N cardInProof_125 hMulMemO carrierInProof_19 _ _ _ hPowEqBy_12 X Rx hU ν hνs hMem_29
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have hMaxEqLeMaxRight_4 : 12 ≤ max c₀ 12 := le_max_right _ _
  have hTBound_2 : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hT0Impl : 0 ≤ sc.T := by linarith
  have hScEqHT_2 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ coefficientNormInProof
  have hPowBound_72 : sc.T ^ max c₀ 12 ≤ g.β := hAddLeFoldl.1.2.2.2.1
  have hAddBound_15 : 1 ≤ g.β := le_trans hScEqHT_2 hPowBound_72
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans hScEqHT_2 cardInProof_125
  have hLogEqDivLeSelf : 1 ≤ N := by exact_mod_cast hN1
  have hLogBoundEqPow : w.RpowNonnegCondition c₀ sc g := PairMemDomUpperData.RpowNonnegCondition.mono w hc0 hAddLeFoldl
  have hOneLeC_2 : 1 ≤ w.algebraMapInProof := by linarith [w.algebraMapInProof_5.hundred]
  have hcLT : w.algebraMapInProof ≤ sc.T := le_trans (le_self_pow₀ hOneLeC_2 (by norm_num)) hAddLeFoldl.2.2.2
  have hMaxEqPowLePowRight : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ coefficientNormInProof hc0
  have hMaxEqPowLePowRight_2 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ hBaseIdentity_4 hc0
  have hq0Impl : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left hMaxEqPowLePowRight_2 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      exact le_trans h0 (Nat.cast_nonneg _)
  have hPowIdentity_207 : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left hMaxEqPowLePowRight (Nat.cast_nonneg _)) (hAevalIdentity_12 α)
  have hMulEqBy_46 : 1 ≤ (N : ℝ) * R * sc.T := by
    have h1 : 1 ≤ (N : ℝ) * R := one_le_mul_of_one_le_of_one_le hN1 hR1
    exact one_le_mul_of_one_le_of_one_le h1 coefficientNormInProof
  have hExpLeMul_5 : Real.exp 1 ≤ g.β * sc.G := by
    have hG : 100 ≤ sc.G := le_trans hTBound_2 sc.maxBound
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have hL1Impl : 1 ≤ Real.log (g.β * sc.G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hExpLeMul_5)]
    exact hExpLeMul_5
  have hLogEqOneLeMulOfOneLeOfOneLe : 1 ≤ (N : ℝ) * R * sc.T * Real.log (g.β * sc.G) := one_le_mul_of_one_le_of_one_le hMulEqBy_46 hL1Impl
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hD : 0 ≤ D := GenusTailGtCondition.valueNonneg_3 w scInProof_7
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (Ext.IsRat.aevalIff).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.spanUniv_2 (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold PairMemDomUpperData.spanUniv_2
        rw [Finset.univ_eq_empty, spanEqZero_8]
      rw [h0, dist_self]
      have h4 : 0 ≤ 4 * w.algebraMapInProof * (ε + 1 / sc.T) := by
        have : 0 ≤ 1 / sc.T := by positivity
        have : 0 ≤ ε + 1 / sc.T := by linarith
        positivity
      exact mul_nonneg h4 (Real.sqrt_nonneg _)
    · rw [suppLogEqZero w.toSubmoduleMaskElimMaskData ν]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have hk1Impl : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have hz0Impl : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have hq1Impl : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1Impl)) (hqz α)
  have hPowEqLeTrans_38 : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) cardInProof_125
  set sM : valuationSubringInProof L → ℝ := fun p => min (valuationSubringInProof_6 p) (g.β * sc.T) with valuationSubringMin
  have hLeMinIdentity_3 : ∀ p, 0 ≤ sM p := fun p => le_min (hSqrtEqSqrtNonneg_2 p) (by linarith)
  have hMulEqMinLeRight : ∀ p, sM p ≤ g.β * sc.T := fun p => min_le_right _ _
  have hByIdentity_102 : ∀ α p, s α p ≤ sM p := by
    intro α p
    refine le_min (hOneLeSM α p) ?_
    rcases hs α p with h0 | h0
    · rw [h0]; linarith
    · exact h0.2
  let castAddInProof : (MixedSampleSpace → ∀ α, expIdentity w.D (q α)) → w.W.M.F := fun E => w.spanUniv_2 J fun α ω => E ω α
  let tt : valuationSubringInProof L → (MixedSampleSpace → (∀ α, expIdentity w.D (q α)) × (∀ α, carrierInProof_19 α)) → w.W.M.F := fun p E =>
    normLeBoundedContinuousFunction w.W (fun α ω => PUnitHundredTheory.sizeZMod w lab (𝔫 p) Ω α (E ω)) fun α => (s α p).toNNReal
  let γ : valuationSubringInProof L → ℝ := fun p => ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α p) (p.1.P : ℕ) - g.β / (2 * sc.T))
  let ϱ : valuationSubringInProof L → ℝ := fun p => 10 * sM p * Real.sqrt (k * z)
  have hkeyImpl : ∀ p : valuationSubringInProof L, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (MixedSampleSpace → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, IsUniformLocal G → IsPolarToInvariants (r G)) ∧ (p ∈ Ps → ∀ (E : MixedSampleSpace → ∀ α, expIdentity w.D (q α))
        (E' : MixedSampleSpace → ∀ α, carrierInProof_19 α) (G : MixedSampleSpace → Θ), IsUniformLocal (pairVariables (pairVariables E E') G) →
        γ p ≤ (w.surjectiveIffValuation p).b (castAddInProof E) ((w.surjectiveIffValuation p).isUnitIffEval (tt p (pairVariables E E') ⊞₂ r G)) ∧
        radius (tt p (pairVariables E E') ⊞₂ r G) ≤ ϱ p ∧ radius (r G) ≤ ϱ p) := by
    intro p
    by_cases hp : p ∈ Ps
    · obtain ⟨hι, hValueNeZero, hh1Impl, hh2Impl, hRingHomIdentity_2, hIdealBound, hnorm⟩ := hπ p hp
      have hA1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) := by
        have hNeInProof : Ideal.absNorm (𝔫 p) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNeInProof
      have hrp : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
        Real.one_le_rpow hA1 (by positivity)
      have hIdealIdentity_5 : ∀ α, sc.T ^ c₀ * (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α :=
        fun α => le_trans (mul_le_mul_of_nonneg_right hMaxEqPowLePowRight (by positivity)) (hnorm α)
      have hPowEqLeTrans_59 : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α =>
        le_trans (le_mul_of_one_le_right (pow_nonneg hT0Impl _) hrp) (hIdealIdentity_5 α)
      obtain ⟨Θ, i1Impl, i2Impl, r, hr, hr0, hm⟩ := scaleInProof_5 w sc g hLogBoundEqPow lab σ cardInProof_130 S hSfLeMul hi xInProof_13 q z hq0Impl hqz hzT J Ω
        hOneBound_33 hPowEqLeTrans_59 hPowIdentity_207 p (valuationSubringInProof_126 p hp) (π p) hι hValueNeZero hh1Impl hh2Impl (𝔫 p) hRingHomIdentity_2 hIdealBound hIdealIdentity_5 (fun α => s α p) (sM p)
        (fun α => hs α p) (fun α => hByIdentity_102 α p) (hLeMinIdentity_3 p) (hMulEqMinLeRight p) carrierInProof_19 hPowEqBy_12
      exact ⟨Θ, i1Impl, i2Impl, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · exact ⟨PUnit, inferInstance, inferInstance, fun _ => 0, fun g' _ _ => valueEqZero_4 g',
        fun _ _ => (PUnitHundredTheory.matrixCondition_27 w.toSubmoduleMaskElimMaskData).zero, fun h => absurd h hp⟩
  choose Θ fractionRingMvPolynomial_13 iN r hr hr0 hm using hkeyImpl
  let _ : ∀ p, Fintype (Θ p) := fractionRingMvPolynomial_13
  have _ : ∀ p, Nonempty (Θ p) := iN
  let elimInProof_4 : Fin N → MixedSampleSpace → ∀ α, expIdentity w.D (q α) := fun i ω α => X (α, i) ω
  let submoduleInProof_680 : Fin N → MixedSampleSpace → ∀ α, carrierInProof_19 α := fun i ω α => Rx (α, i) ω
  let matrixInProof_52 : (∀ k : σ × Fin N, expIdentity w.D (q k.1) × carrierInProof_19 k.1) ≃
      (Fin N → (∀ α, expIdentity w.D (q α)) × (∀ α, carrierInProof_19 α)) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : IsUniformLocal fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω) := ExportDependsOnTheory.submoduleIndep hU matrixInProof_52
  have hUkImpl := (iffCardSubmoduleIndep (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have hBoundedDegreeIdentity : ∀ k, IsUniformLocal (X k) := fun k => ((indepIff (E := X k) (E' := Rx k)).1 (hUkImpl.1 k)).1
  have hnuImpl : ∀ p ∈ Ps, ν.n p = (w.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ fun i => tt p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) := by
    intro p hp
    rw [hMem_29 p hp]
    congr 1
    refine PUnitHundredTheory.spanIdentity_69 w hUkImpl.2 _ fun k => ⟨?_, ?_⟩
    · exact (PUnitHundredTheory.matrixCondition_27 w.toSubmoduleMaskElimMaskData).smul _ _ (matrixCondition ((hUkImpl.1 k).1.comp
        fun pr : expIdentity w.D (q k.1) × carrierInProof_19 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (lieLeNorm (w.linearIndependentMemSubmodule lab) pr.1), elimInProof_10 (Ω k.1) pr.1, pr.2)))
    · refine (submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 ((hUkImpl.1 k).1.comp
        fun pr : expIdentity w.D (q k.1) × carrierInProof_19 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (lieLeNorm (w.linearIndependentMemSubmodule lab) pr.1), elimInProof_10 (Ω k.1) pr.1, pr.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have hArtinLSeriesIdentity_3 : w.spanUniv_2 (fun k : σ × Fin N => J k.1) X = boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i) := by
    refine PUnitHundredTheory.spanIdentity_69 w hUkImpl.2 _ fun k => ⟨(J k.1).topInProof_2 (X k) (hBoundedDegreeIdentity k), ?_⟩
    exact ((J k.1).fix (X k) (hBoundedDegreeIdentity k)).mono fun ω ω' e => congrArg Prod.fst e
  have hBj : Eqv castAddInProof := by
    intro g' E hE
    show g' • boxSum Finset.univ _ = boxSum Finset.univ _
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have castAddInProof_8 : ∀ E, IsUniformLocal E → IsPolarToInvariants (castAddInProof E) := fun E hE =>
    (PUnitHundredTheory.matrixCondition_27 w.toSubmoduleMaskElimMaskData).spanInProof fun α _ =>
      (J α).topInProof_2 _ ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by
    have : (0 : ℝ) < N * sc.T ^ 5 := mul_pos (by linarith) (pow_pos (by linarith) _)
    positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (mul_pos (by linarith) (pow_pos (by linarith) _))]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ coefficientNormInProof
    nlinarith
  have hValueNonneg_2 : 0 ≤ 2 * √sc.T * k := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  obtain ⟨y, hy1, hy2, hy3Impl⟩ := ncardCard w (hxDistIdentity w.toSubmoduleMaskElimMaskData) Θ Ps castAddInProof hBj castAddInProof_8 (R := R) (D := D)
    (ε' := ε * √k) (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1
    (fun E hE => scInProof_7 (fun α ω => E ω α) hE) (fun E hE => cardBound_17 w sc lab J (fun α ω => E ω α) hE) tt
    (fun p => PUnitHundredTheory.zModGtSizeZMod w lab (𝔫 p) Ω _) (fun p E hE => PUnitHundredTheory.sizeZModGt_2 w lab (𝔫 p) Ω _ hE)
    r hr hr0 γ ϱ (fun p hp E E' G hG => (hm p hp E E' G hG).1) (fun p hp E E' G hG => (hm p hp E E' G hG).2)
    hLogEqDivLeSelf elimInProof_4 submoduleInProof_680 hUs ν hνs hnuImpl
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := addLeLog_3 (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) (algebraMapInProof := w.algebraMapInProof) hN1 hR1 hTBound_2 hOneLeC_2 hcLT hExpLeMul_5 hk1Impl hε0 rfl
  have hRangeEqOneLePow : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ hMulEqBy_46 hMaxEqLeMaxRight_4
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ hLogEqOneLeMulOfOneLeOfOneLe hMaxEqLeMaxRight_4
  have hper : ∀ p ∈ Ps, w.logCard p * ((N : ℝ) * ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
      400 * w.algebraMapInProof * ε * valuationSubringInProof_6 p * Real.sqrt z)) ≤ w.logCard p * (N * (γ p - ((w.algebraMapInProof + 1) * (ε * √k) +
        1 / (N * sc.T ^ 5)) * ϱ p) - (√N * (2 * √sc.T * k + ((w.algebraMapInProof + 1) * (ε * √k) + 1 / (N * sc.T ^ 5))) +
          32 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ p) := by
    intro p _
    have hwt : 0 ≤ w.logCard p :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hnum := algebraMapBound_2 (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (valuationSubringInProof_6 := valuationSubringInProof_6 p) (δ := 1 / (N * sc.T ^ 5)) (algebraMapInProof := w.algebraMapInProof) hTBound_2 hOneLeC_2 hcLT hk1Impl cardInProof_130
      hz0Impl hzT hε0 hSubMemPow hPowEqLeTrans_38 hMulMemO hValueNonneg_2 le_rfl (hSqrtEqSqrtNonneg_2 p) rfl
    have e1 : ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T - 400 * w.algebraMapInProof * ε * valuationSubringInProof_6 p * Real.sqrt z) =
        ∑ α, (S α).mvPolynomialInProof_4 (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / sc.T) -
          k * (400 * w.algebraMapInProof * ε * valuationSubringInProof_6 p * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ p = ∑ α, (S α).mvPolynomialInProof_4 (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e3Impl : ϱ p = 10 * min (valuationSubringInProof_6 p) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, e3Impl]
    exact mul_le_mul_of_nonneg_left (PUnitHundredTheory.algebraMapBound_12 hnum) hwt
  have hsum := Finset.sum_le_sum hper
  refine ⟨y, hy1.mono (m1.trans hRangeEqOneLePow) (by linarith), ?_, ?_⟩
  · rw [hArtinLSeriesIdentity_3]
    exact hy2.trans modelInProof
  · have e7Impl : (N : ℝ) * (D - ∑ p ∈ Ps, w.logCard p * ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α p) (p.1.P : ℕ) -
        g.β / sc.T - 400 * w.algebraMapInProof * ε * valuationSubringInProof_6 p * Real.sqrt z)) = N * D - ∑ p ∈ Ps, w.logCard p *
          ((N : ℝ) * ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
            400 * w.algebraMapInProof * ε * valuationSubringInProof_6 p * Real.sqrt z)) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [e7Impl]
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
