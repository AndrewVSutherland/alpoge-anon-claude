module

public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ScaleParameters.RangeFinDet
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.ResidueConePoints.ProjectiveLinePoints.HPHcomm
public import P.GaloisPrimeEstimates.ScaleParameters.NameSpanChartKindDataMono
public import P.GaloisPrimeEstimates.ScaleParameters.OneLeExp
public import P.GaloisPrimeEstimates.ScaleParameters.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

structure LabNeZeroOfApplyScData (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : σ → DepTauCardDepData g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)] (J : ∀ α, w.AtTopMeasureCondition sc (q α) (S α).of_applyInProof)
    (P : Nat.Primes) (s : σ → ℝ) (cS : ℕ) where
  sc' : UltrafilterTendstoAtTopRepData
  scInProof : UltrafilterTendstoAtTopRepData
  hScIdentity_2 : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  scInProof_2 : ParWidthFactorialBoundTestData cS sc' g
  hMulIdentity : scInProof.ω = sc.ω ∧ scInProof.n = sc.n ∧ scInProof.lo = sc.lo ∧ scInProof.Y = sc.Y ∧ scInProof.T = 2 * sc.T
  e'' : scInProof.e = (sc.T ^ 30)⁻¹
  τ'' : scInProof.τ ≤ sc.τ ∧ scInProof.τ ≤ sc'.τ ∧ scInProof.τ ≤ (sc.T ^ 40)⁻¹ ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹
  G'' : sc.G ≤ scInProof.G ∧ sc'.G ≤ scInProof.G
  h : ℕ
  D : σ → ℕ
  hLogBound_2 : σ → ℕ
  neZeroInProof_10 : NeZero h
  neZeroInProof_7 : ∀ α, NeZero (D α)
  neZeroInProof_3 : ∀ α, NeZero (hLogBound_2 α)
  neZeroInProof_4 : ∀ α, NeZero (D α * h ^ 2)
  hPowLeH : sc.T ^ 40 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 40
  hPowBound_20 : ∀ α, (hLogBound_2 α : ℝ) * sc.T ^ 40 ≤ q α
  hPowBound_32 : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 262)
  hPowBound_13 : ∀ α, (P : ℝ) * h * D α * sc.T ^ 41 ≤ q α
  hMulLeLog : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  hScLePow : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  hScBound : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ hLogBound_2 α
  hPowLeSc : ∀ α, 4 * (P : ℝ) * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * hLogBound_2 α
  hLogLeSc : ∑ α, (Real.log (hLogBound_2 α) + Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  hCardLeSc : ∀ α, 4 * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  lab_2 : ∀ α, @PairMemDomUpperData.AtTopMeasureCondition w scInProof (hLogBound_2 α) (neZeroInProof_3 α) (rangeFinDet g (S α) (hi α) (s α) P (s α) 0)
  MatrixSuccCondition : ∀ α, @PairMemDomUpperData.AtTopMeasureCondition w scInProof (D α * h ^ 2) (neZeroInProof_4 α)
    (rangeFinDet g (S α) (hi α) (s α) P (s α) 1)
  submoduleZMod_16 : ∀ (U' : ∀ α, MixedSampleSpace → ZMod (hLogBound_2 α)) (Y' : ∀ α, MixedSampleSpace → ZMod (D α * h ^ 2)),
    (∀ α, @IsUniformLocal _ (@ZMod.fintype _ (neZeroInProof_3 α)) (U' α)) →
    (∀ α, @IsUniformLocal _ (@ZMod.fintype _ (neZeroInProof_4 α)) (Y' α)) →
    w.SubmoduleZModCondition sc' (fun k : σ ⊕ σ => k.elim
        (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc'.T) 0)
        (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => lieLeNorm (U' α)) (fun α => lieLeNorm (Y' α)))
      (boxSum Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (lab_2 α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (MatrixSuccCondition α).Y (Y' α)))
  labOfApply : ∀ α, w.AtTopMeasureCondition scInProof (q α) (S α).of_applyInProof
  sumIdentity_23 : ∀ α, (labOfApply α).Y = (J α).Y

attribute [instance] LabNeZeroOfApplyScData.neZeroInProof_10 LabNeZeroOfApplyScData.neZeroInProof_7 LabNeZeroOfApplyScData.neZeroInProof_3 LabNeZeroOfApplyScData.neZeroInProof_4

abbrev LabNeZeroOfApplyScData.RedData {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ : Type} [Fintype σ] [DecidableEq σ]
    {S : σ → DepTauCardDepData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc (q α) (S α).of_applyInProof}
    {P : Nat.Primes} {s : σ → ℝ} {cS : ℕ} (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) : Type :=
  (∀ α : σ, ZMod (ST.hLogBound_2 α)) × (∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h) × (∀ α : σ, ZMod (ST.D α))


open InvAntiLeMulOfOneLeRightTheory

private theorem existsMonoHsupp_2 (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.NeZeroSubmoduleZModDigitsData sc.ω q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G) (he : e ≤ sc.e) (hτ : sc.τ ≤ τ)
    (hε : ε ≤ sc.e) (hs : MeasurableCondition sc.n a) (hl : ∀ m μ, a m μ ≤ 1)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (submoduleZMod_124 : 10 * sc.Y ^ sc.n ≤ sc.τ * q)
    (differentiableOnEqExp : Real.log q ≤ sc.T) : ∃ J : w.AtTopMeasureCondition sc q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', hs, hl, hsupp, submoduleZMod_124, differentiableOnEqExp⟩, h⟩

private def nBound_26 (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := sc.hLogLeT.trans (cardLePow_6 sc.tEqLeSelfPowLe)
  tEqLeSelfPowLe := (sc.tEqLeSelfPowLe).trans (cardLePow_6 sc.tEqLeSelfPowLe)
  maxBound := by
    have := (mulLePow_24 sc.tEqLeSelfPowLe hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  valuePos := inv_pos.2 (pow_pos (by linarith [sc.tEqLeSelfPowLe]) _)
  addLeLog := powBoundInProof_169 sc.tEqLeSelfPowLe cS
  valuePos_2 := inv_pos.2 (pow_pos (by linarith [sc.tEqLeSelfPowLe]) _)
  hPowBound_2 := powBoundInProof_182 sc.tEqLeSelfPowLe cS
  hPowBound := hΛ

private def minMax_9 (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := sc.hLogLeT.trans (by linarith [sc.tEqLeSelfPowLe])
  tEqLeSelfPowLe := by linarith [sc.tEqLeSelfPowLe]
  maxBound := by
    have := (mulLePow_24 sc.tEqLeSelfPowLe hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  valuePos := inv_pos.2 (pow_pos (by linarith [sc.tEqLeSelfPowLe]) _)
  addLeLog := (powBoundInProof_188 sc.tEqLeSelfPowLe cS).1
  valuePos_2 := lt_min sc.valuePos_2 (inv_pos.2 (pow_pos (by linarith [sc.tEqLeSelfPowLe]) _))
  hPowBound_2 := (min_le_right _ _).trans (powBoundInProof_188 sc.tEqLeSelfPowLe cS).2
  hPowBound := hΛ




theorem mulIdentity_158 (hH : NeZeroMeasurableConditionCondition) (cS : ℕ) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → DepTauCardDepData g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).BelowInProof (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (S α).of_applyInProof) (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (LabNeZeroOfApplyScData w sc g S hi q J P s cS) := by
  obtain ⟨ch, hch⟩ := hH (3 * cS + 30)
  refine ⟨20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000, ?_⟩
  intro w sc g hAddLeFoldl σ _ _ hcard S hSfLeMul hi hSb q _ hq logInProof_150 J P hP s hs
  obtain ⟨⟨he, hArithmeticActionMemSubmodule⟩, hW⟩ := hAddLeFoldl
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ h1).trans hW.2.2.1
  have realInProof_47 : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ := powBoundInProof_155 hT hβ hW.2.2.2.2.1
  have finrankInProof_24 : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    maxBound_5 hT hβ hW.2.2.2.2.1 sc.hPowBound sc.valuePos he (by linarith [sc.maxBound])
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | h
    · exact h.ge
    · exact (div_pos g.hValuePos (by linarith)).le.trans h.1
  have hSDistinct : ∀ α, s α ≤ g.β * sc.T ^ 3 := fun α => by
    rcases hs α with h | h
    · rw [h]; positivity
    · exact h.2.trans (mul_le_mul_of_nonneg_left (cardLePow_6 hT) g.hValuePos.le)
  have etaleInProof_14 : SubringOrderExponentTestData ch sc g sc.T := coefficientNormOneLePow hW (by omega)
  obtain ⟨h, hh1Impl, hh2Impl⟩ : ∃ h : ℕ, sc.T ^ 40 ≤ h ∧ (h : ℝ) ≤ 2 * sc.T ^ 40 :=
    ⟨⌈sc.T ^ 40⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ sc.T ^ 40 by positivity)
      have := one_le_pow₀ (n := 40) h1
      linarith⟩
  obtain ⟨DDImpl, realInProof_82, hDD⟩ : ∃ DDImpl realInProof_82 : σ → ℕ, ∀ α, 1 ≤ DDImpl α ∧ 1 ≤ realInProof_82 α ∧
      (realInProof_82 α : ℝ) * sc.T ^ 40 ≤ q α ∧ (q α : ℝ) ≤ 2 * DDImpl α * sc.T ^ (12 * cS + 262) ∧
      (P : ℝ) * h * DDImpl α * sc.T ^ 41 ≤ q α ∧ sc.n * g.K * g.η ≤ Real.log (q α) ∧
      sc.Y ^ sc.n * (g.β * sc.T ^ 3) ^ cS ≤ ((DDImpl α * h ^ 2 : ℕ) : ℝ) ∧
      ((DDImpl α * h ^ 2 : ℕ) : ℝ) * (sc.T ^ 3) ^ cS ≤ realInProof_82 α ∧
      4 * (P : ℝ) * ((DDImpl α * h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * realInProof_82 α ∧
      4 * sc.Y ^ sc.n ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((DDImpl α * h ^ 2 : ℕ) : ℝ) ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ (realInProof_82 α : ℝ) ∧ (realInProof_82 α : ℝ) ≤ Real.exp sc.T ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ ((DDImpl α * h ^ 2 : ℕ) : ℝ) ∧
      ((DDImpl α * h ^ 2 : ℕ) : ℝ) ≤ Real.exp sc.T ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * realInProof_82 α ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * ((DDImpl α * h ^ 2 : ℕ) : ℝ) ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * q α ∧
      Real.log (realInProof_82 α) ≤ sc.T ∧ Real.log ((DDImpl α * h ^ 2 : ℕ) : ℝ) ≤ sc.T := by
    have hSqrtBound_2 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (coefficientNormOneLePowLe hW (by omega)))
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have heightLeFinrank := fun α => oneLeExp_2 (ch := ch) (cS := cS) hT hW.2.2.1 hSqrtBound_2 (hq α) (logInProof_150 α) hP1 hP hArithmeticActionMemSubmodule hh1Impl hh2Impl
    choose DDImpl realInProof_82 hDD using heightLeFinrank
    refine ⟨DDImpl, realInProof_82, fun α => ?_⟩
    obtain ⟨a1, a2, a3, a4Impl, ackBound_2, sumMemSubmodule_2⟩ := hDD α
    exact ⟨a1, a2, a3, a4Impl, ackBound_2, mulLeLog_2 hW (by omega) (hq α), sumMemSubmodule_2⟩
  have logInProof_155 : ∑ α, (Real.log (realInProof_82 α) + Real.log ((DDImpl α * h ^ 2 : ℕ) : ℝ)) ≤ sc.T ^ 3 :=
    sumLePow_4 hT hcard _ _ (fun α => (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun α => (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have neZeroInProof_10 : NeZero h := ⟨by have : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by linarith)) hh1Impl; exact_mod_cast (show (h:ℝ) ≠ 0 by linarith)⟩
  have neZeroInProof_7 : ∀ α, NeZero (DDImpl α) := fun α => ⟨by have := (hDD α).1; omega⟩
  have neZeroInProof_3 : ∀ α, NeZero (realInProof_82 α) := fun α => ⟨by have := (hDD α).2.1; omega⟩
  have neZeroInProof_4 : ∀ α, NeZero (DDImpl α * h ^ 2) := fun α => ⟨Nat.mul_ne_zero (neZeroInProof_7 α).out (pow_ne_zero _ neZeroInProof_10.out)⟩
  have hst : ∀ α (k : ℕ), MeasurableCondition sc.n (rangeFinDet g (S α) (hi α) (s α) P (s α) k) ∧
      g.LamCondition (rangeFinDet g (S α) (hi α) (s α) P (s α) k) ∧
      ∀ m μ, rangeFinDet g (S α) (hi α) (s α) P (s α) k m μ ≤ 1 :=
    fun α k => measurableConditionLeOne sc.n g P (S α) (hi α) (hSfLeMul α) (hs0 α) le_rfl k
  have hsupp : ∀ α (k : ℕ) m μ, rangeFinDet g (S α) (hi α) (s α) P (s α) k m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    have hbT : 1 < g.β * sc.T := by nlinarith
    have hlo : g.β * sc.T < sc.lo := by
      have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
      exact h2.trans_le ((pow_le_pow_right₀ hbT.le (by omega)).trans hW.2.2.2.1)
    exact fun α k => oneStrictBound_5 (hst α k).2.1 hβ hW.2.1 hlo
  have hLab_2 : ∀ α, w.NeZeroSubmoduleZModDigitsData sc.ω (realInProof_82 α) sc.n (rangeFinDet g (S α) (hi α) (s α) P (s α) 0) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g etaleInProof_14 _ (realInProof_82 α) (hst α 0).1 (hst α 0).2.1 (hst α 0).2.2 (hDD α).2.2.2.2.2.2.2.2.2.2.1
      (hDD α).2.2.2.2.2.2.2.2.2.2.2.1).some
  have hLab : ∀ α, w.NeZeroSubmoduleZModDigitsData sc.ω (DDImpl α * h ^ 2) sc.n (rangeFinDet g (S α) (hi α) (s α) P (s α) 1) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g etaleInProof_14 _ (DDImpl α * h ^ 2) (hst α 1).1 (hst α 1).2.1 (hst α 1).2.2
      (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.1 (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.1).some
  set semiconjByMatrix := nBound_26 sc g cS ch hβ realInProof_47 with hValueIdentity
  set subgroupSubmoduleSubgroup := minMax_9 sc g cS ch hβ finrankInProof_24 with hPowEqMulLeOne
  have hG2Impl : sc.T ^ ch ≤ subgroupSubmoduleSubgroup.G ∧ g.β * sc.T ^ ch ≤ subgroupSubmoduleSubgroup.G := by
    have hbT : sc.T ≤ g.β * sc.T := by nlinarith
    have hb1 : 1 ≤ g.β * sc.T := h1.trans hbT
    have hA : g.β * sc.T ^ ch ≤ (g.β * sc.T) ^ (ch + 1) := by
      rw [pow_succ, mul_comm _ (g.β * sc.T)]
      exact mul_le_mul (le_mul_of_one_le_right (by linarith) h1) (pow_le_pow_left₀ (by linarith) hbT ch)
        (by positivity) (by positivity)
    have hB : (g.β * sc.T) ^ (ch + 1) ≤ (g.β * sc.T) ^ (2 * ch + 3 * cS + 40) := pow_le_pow_right₀ hb1 (by omega)
    refine ⟨le_max_of_le_right ?_, le_max_of_le_right (hA.trans hB)⟩
    exact (pow_le_pow_left₀ (by linarith) hbT ch).trans ((pow_le_pow_right₀ hb1 (by omega)).trans hB)
  have he2Impl : (sc.T ^ (3 * cS + 30))⁻¹ ≤ subgroupSubmoduleSubgroup.e :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hτ2 : subgroupSubmoduleSubgroup.τ ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have hInrEqEval : ∀ α, ∃ lab_2 : w.AtTopMeasureCondition subgroupSubmoduleSubgroup (realInProof_82 α) (rangeFinDet g (S α) (hi α) (s α) P (s α) 0), lab_2.Y = (hLab_2 α).Y :=
    fun α => existsMonoHsupp_2 w subgroupSubmoduleSubgroup (hLab_2 α) hG2Impl.1 hG2Impl.2 he2Impl hτ2 he2Impl (hst α 0).1 (hst α 0).2.2 (hsupp α 0)
      (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have hJcImpl : ∀ α, ∃ MatrixSuccCondition : w.AtTopMeasureCondition subgroupSubmoduleSubgroup (DDImpl α * h ^ 2) (rangeFinDet g (S α) (hi α) (s α) P (s α) 1),
      MatrixSuccCondition.Y = (hLab α).Y :=
    fun α => existsMonoHsupp_2 w subgroupSubmoduleSubgroup (hLab α) hG2Impl.1 hG2Impl.2 he2Impl hτ2 he2Impl (hst α 1).1 (hst α 1).2.2 (hsupp α 1)
      (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have hMatrixConditionGt : ∀ α, ∃ J' : w.AtTopMeasureCondition subgroupSubmoduleSubgroup (q α) (S α).of_applyInProof, J'.Y = (J α).Y := fun α =>
    (J α).tendstoDistinct w rfl rfl rfl rfl (by show sc.T ≤ 2 * sc.T; linarith)
      (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))) (le_max_left _ _) (min_le_left _ _)
      (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  choose lab_2 lab_13 using hInrEqEval
  choose MatrixSuccCondition scInProof_9 using hJcImpl
  choose labOfApply scInProof_11 using hMatrixConditionGt
  refine ⟨{
    sc' := semiconjByMatrix
    scInProof := subgroupSubmoduleSubgroup
    hScIdentity_2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    scInProof_2 := ?_
    hMulIdentity := ⟨rfl, rfl, rfl, rfl, rfl⟩
    e'' := rfl
    τ'' := ?_
    G'' := ⟨le_max_left _ _, le_max_right _ _⟩
    h := h
    D := DDImpl
    hLogBound_2 := realInProof_82
    neZeroInProof_10 := neZeroInProof_10
    neZeroInProof_7 := neZeroInProof_7
    neZeroInProof_3 := neZeroInProof_3
    neZeroInProof_4 := neZeroInProof_4
    hPowLeH := hh1Impl
    h_le := hh2Impl
    hPowBound_20 := fun α => (hDD α).2.2.1
    hPowBound_32 := fun α => (hDD α).2.2.2.1
    hPowBound_13 := fun α => (hDD α).2.2.2.2.1
    hMulLeLog := fun α => (hDD α).2.2.2.2.2.1
    hScLePow := fun α => (hDD α).2.2.2.2.2.2.1
    hScBound := fun α => (hDD α).2.2.2.2.2.2.2.1
    hPowLeSc := fun α => (hDD α).2.2.2.2.2.2.2.2.1
    hLogLeSc := logInProof_155
    hCardLeSc := fun α => (hDD α).2.2.2.2.2.2.2.2.2.1
    lab_2 := lab_2
    MatrixSuccCondition := MatrixSuccCondition
    submoduleZMod_16 := ?_
    labOfApply := labOfApply
    sumIdentity_23 := scInProof_11 }⟩
  · refine ⟨⟨?_, ?_⟩, coefficientNormLeSelfPow hW (by omega)⟩
    · show (sc.T ^ (3 * cS + 3))⁻¹ ≤ ((sc.T ^ 3) ^ cS)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
    · exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hW.2.2.1)
  · refine ⟨min_le_left _ _, (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))⟩
  · intro U' Y' hU' hY'
    let qq : σ ⊕ σ → ℕ := Sum.elim realInProof_82 (fun α => DDImpl α * h ^ 2)
    let aaImpl : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := Sum.elim (fun α => rangeFinDet g (S α) (hi α) (s α) P (s α) 0)
      (fun α => rangeFinDet g (S α) (hi α) (s α) P (s α) 1)
    have hq' : ∀ k, NeZero (qq k) := fun k => Sum.rec (motive := fun k => NeZero (qq k)) neZeroInProof_3 neZeroInProof_4 k
    let idealInProof_4 : ∀ k, w.NeZeroSubmoduleZModDigitsData semiconjByMatrix.ω (qq k) semiconjByMatrix.n (aaImpl k) (sc.T ^ ch) (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹
        (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ := fun k =>
      Sum.rec (motive := fun k => w.NeZeroSubmoduleZModDigitsData semiconjByMatrix.ω (qq k) semiconjByMatrix.n (aaImpl k) (sc.T ^ ch) (g.β * sc.T ^ ch)
        (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹) hLab_2 hLab k
    let matrixInProof_45 : ∀ k, MixedSampleSpace → ZMod (qq k) := fun k => Sum.rec (motive := fun k => MixedSampleSpace → ZMod (qq k)) U' Y' k
    have hAddGt : ∀ k, IsUniformLocal (matrixInProof_45 k) := fun k => Sum.rec (motive := fun k => IsUniformLocal (matrixInProof_45 k)) hU' hY' k
    let cc : σ ⊕ σ → ℝ≥0 := Sum.elim (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
      (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
    have isCoprimeAlgebraMap_2 : 0 < g.β * sc.T ^ 3 := by positivity
    have hcc : ∀ k, cc k ≤ 1 := by
      intro k
      have : ∀ α, (s α / (g.β * sc.T ^ 3)).toNNReal ≤ 1 := fun α => by
        rw [Real.toNNReal_le_one]; exact (div_le_one isCoprimeAlgebraMap_2).2 (hSDistinct α)
      cases k <;> exact this _
    have hN : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ + 1 := by rw [Fintype.card_sum]; omega
    have hadmImpl := logBound_101 (ch := ch) (cS := cS) (N := 2 * Fintype.card σ + 1) hT hβ hW.2.2.2.2.1 (by omega)
      (by push_cast; linarith)
    have key := w.spanGt_4 semiconjByMatrix idealInProof_4 (fun k => Sum.rec (motive := fun k => MeasurableCondition sc.n (aaImpl k))
      (fun α => (hst α 0).1) (fun α => (hst α 1).1) k) matrixInProof_45 hAddGt cc hcc hN (by omega) (one_le_pow₀ (by linarith))
      (by positivity) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity)
      (δ := (sc.T ^ (3 * cS + 3))⁻¹ / 2) (by positivity) hadmImpl.1 le_rfl hadmImpl.2.1 hadmImpl.2.2.1 hadmImpl.2.2.2.1 hadmImpl.2.2.2.2
    have e1 : (fun k : σ ⊕ σ => k.elim (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * semiconjByMatrix.T) 0)
        (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * semiconjByMatrix.T) 1)) = (fun k m μ => cc k * aaImpl k m μ) := by
      funext k m μ
      cases k with
      | inl α => exact (matrixIdentity_220 g _ _ _ (hs0 α) isCoprimeAlgebraMap_2 0 m μ).symm
      | inr α => exact (matrixIdentity_220 g _ _ _ (hs0 α) isCoprimeAlgebraMap_2 1 m μ).symm
    have e2 : (fun k : σ ⊕ σ => k.elim (fun α => lieLeNorm (U' α)) (fun α => lieLeNorm (Y' α))) = (fun k => lieLeNorm (matrixInProof_45 k)) := by
      funext k; cases k <;> rfl
    have e3Impl : (fun k : σ ⊕ σ => k.elim (fun α => (s α / (g.β * semiconjByMatrix.T)).toNNReal • (lab_2 α).Y (U' α))
        (fun α => (s α / (g.β * semiconjByMatrix.T)).toNNReal • (MatrixSuccCondition α).Y (Y' α))) = (fun k => cc k • (idealInProof_4 k).Y (matrixInProof_45 k)) := by
      funext k
      cases k with
      | inl α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (lab_2 α).Y (U' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (hLab_2 α).Y (U' α)
        rw [lab_13]
      | inr α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (MatrixSuccCondition α).Y (Y' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (hLab α).Y (Y' α)
        rw [scInProof_9]
    rw [e1, e2, e3Impl]
    exact key

end ZeroFreeHalfPlane
