module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ScaleParameters.RangeFinDet
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ModulusChanges.PropDecidableHcomm
public import P.GaloisPrimeEstimates.ScaleParameters.AlgebraMapBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.MinMax

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure LabNeZeroOfApplyScData (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (lab : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → DepTauCardDepData g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof) (p : valuationSubringInProof L) (s : σ → ℝ) (cS : ℕ) where
  sc' : UltrafilterTendstoAtTopRepData
  scInProof : UltrafilterTendstoAtTopRepData
  hScIdentity_2 : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  scInProof_2 : w.RpowNonnegCondition cS sc' g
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
  hPowLeH : sc.T ^ 41 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 41
  hPowBound_20 : ∀ α, (hLogBound_2 α : ℝ) * sc.T ^ 41 ≤ q α
  hPowBound_32 : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 265)
  hPowBound_13 : ∀ α, sc.T ^ 3 * (h : ℝ) * D α * sc.T ^ 41 ≤ q α
  hMulLeLog : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  hScLePow : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  hScBound : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ hLogBound_2 α
  hPowLeSc : ∀ α, 4 * sc.T ^ 3 * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * hLogBound_2 α
  hLogLeSc : ∑ α, ((Fintype.card w.D : ℝ) * Real.log (hLogBound_2 α) +
    (Fintype.card w.D : ℝ) * Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  hCardLeSc : ∀ α, 4 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  lab_2 : ∀ α, @PairMemDomUpperData.AtTopMeasureCondition L _ _ _ w scInProof lab (hLogBound_2 α) (neZeroInProof_3 α)
    (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
  MatrixSuccCondition : ∀ α, @PairMemDomUpperData.AtTopMeasureCondition L _ _ _ w scInProof lab (D α * h ^ 2) (neZeroInProof_4 α)
    (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
  submoduleZMod_16 : ∀ (U' : ∀ α, MixedSampleSpace → expIdentity w.D (hLogBound_2 α)) (Y' : ∀ α, MixedSampleSpace → expIdentity w.D (D α * h ^ 2)),
    (∀ α, @IsUniformLocal _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (neZeroInProof_3 α)) (U' α)) →
    (∀ α, @IsUniformLocal _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (neZeroInProof_4 α)) (Y' α)) →
    w.SubmoduleZModCondition sc' (mulSemiringActionInProof lab fun k : σ ⊕ σ => k.elim
        (fun α => rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 0)
        (fun α => rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => w.submoduleInProof_5 1 (U' α)) (fun α => w.submoduleInProof_5 1 (Y' α)))
      (boxSum Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (lab_2 α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (MatrixSuccCondition α).Y (Y' α)))
  labOfApply : ∀ α, w.AtTopMeasureCondition scInProof lab (q α) (S α).of_applyInProof
  sumIdentity_23 : ∀ α, (labOfApply α).Y = (J α).Y

attribute [instance] LabNeZeroOfApplyScData.neZeroInProof_10 LabNeZeroOfApplyScData.neZeroInProof_7 LabNeZeroOfApplyScData.neZeroInProof_3 LabNeZeroOfApplyScData.neZeroInProof_4

abbrev LabNeZeroOfApplyScData.RedData {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {lab : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ]
    [DecidableEq σ] {S : σ → DepTauCardDepData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof} {p : valuationSubringInProof L} {s : σ → ℝ} {cS : ℕ}
    (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) : Type :=
  (∀ α : σ, expIdentity w.D (ST.hLogBound_2 α)) × (∀ _ : σ, expIdentity w.D (ST.h ^ 2)) × (∀ _ : σ, expIdentity w.D ST.h) ×
    (∀ α : σ, expIdentity w.D (ST.D α))

open InvAntiLeMulOfOneLeRightTheory LeMulOfOneLeLeftMinTheory

theorem mulIdentity_158 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : NeZeroMeasurableConditionCondition L) (cS : ℕ) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g → ∀ (lab : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → DepTauCardDepData g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).BelowInProof (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof) (p : valuationSubringInProof L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) := by
  obtain ⟨ch, hch⟩ := hH (3 * cS + 30)
  refine ⟨20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4, ?_⟩
  intro w sc g hAddLeFoldl lab σ _ _ hcard S hSfLeMul hi hSb q _ hq logInProof_150 J p _hP s hs
  obtain ⟨⟨⟨he, hArithmeticActionMemSubmodule⟩, hW⟩, withTopInProof_6⟩ := id hAddLeFoldl
  have hPowIdentity_14 : w.SubalgebraIdealCondition sc.ω ⌊sc.lo⌋₊ (sc.T ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4))⁻¹ := withTopInProof_6.2.1
  have hAlgebraMapEqLogBound : w.algebraMapInProof ^ 10 ≤ sc.T := withTopInProof_6.2.2
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ h1).trans hW.2.2.1
  have hW2Impl : SubringOrderExponentTestData (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) sc g sc.T := ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePow hW (by omega)
  have hW3 : SubringOrderExponentTestData (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) sc g sc.T := ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePow hW (by omega)
  have realInProof_47 : ((g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    powBoundInProof_155 (ch := ch + 2) hT hβ hW2Impl.2.2.2.2.1
  have heImpl : sc.e ≤ (sc.T ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have finrankInProof_24 : (max sc.G ((g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    maxBound_5 (ch := ch + 2) hT hβ hW2Impl.2.2.2.2.1 sc.hPowBound sc.valuePos heImpl (by linarith [sc.maxBound])
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | h
    · exact h.ge
    · exact (div_pos g.hValuePos (by linarith)).le.trans h.1
  have hSDistinct : ∀ α, s α ≤ g.β * sc.T ^ 3 := fun α => by
    rcases hs α with h | h
    · rw [h]; positivity
    · exact h.2.trans (mul_le_mul_of_nonneg_left (cardLePow_6 hT) g.hValuePos.le)
  have etaleInProof_14 : w.AlgebraMapCondition_4 ch sc g sc.T := PairMemDomUpperData.AlgebraMapCondition_4.oneLePowOneLeMulOfOneLeOfOneLe w withTopInProof_6 h1 (by omega)
  have hd1Impl : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.oneLeCard
  have hd0Impl : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := by linarith
  have hcLT : w.algebraMapInProof ≤ sc.T := by
    rcases le_total w.algebraMapInProof 1 with h | h
    · linarith
    · exact (le_self_pow₀ h (by norm_num : (10 : ℕ) ≠ 0)).trans hAlgebraMapEqLogBound
  have hdT : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans hcLT
  have hSqrtBound_2 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (coefficientNormOneLePowLe hW (by omega)))
  have hCardEqOneLeMulOfOneLeOfOneLe_2 : 1 ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := one_le_mul_of_one_le_of_one_le hd1Impl hSqrtBound_2
  have hMulLeT_2 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ h1
  have hq2Impl : ∀ α, (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) ≤ q α := fun α => by
    have hdB : (Fintype.card w.D : ℝ) ≤ g.β * sc.T := hdT.trans (le_mul_of_one_le_left (by linarith) hβ)
    calc (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3)
        = sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) * (Fintype.card w.D : ℝ) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) * (g.β * sc.T) :=
        mul_le_mul_of_nonneg_left hdB (by positivity)
      _ = sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4) := by ring
      _ ≤ q α := hq α
  have hq1Impl : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have logInProof_152 : ∀ α, Real.log (q α) ≤ sc.T := fun α =>
    (le_mul_of_one_le_left (Real.log_nonneg (hq1Impl α)) hd1Impl).trans (logInProof_150 α)
  obtain ⟨h, hh1Impl, hh2Impl⟩ : ∃ h : ℕ, sc.T ^ 41 ≤ h ∧ (h : ℝ) ≤ 2 * sc.T ^ 41 :=
    ⟨⌈sc.T ^ 41⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ sc.T ^ 41 by positivity)
      have := one_le_pow₀ (n := 41) h1
      linarith⟩
  have heightLeFinrank := fun α => oneLeExp_3 (ch := ch + 2) (cS := cS) (P := sc.T ^ 3) hT hW3.2.2.1 hCardEqOneLeMulOfOneLeOfOneLe_2 (hq2Impl α)
    (logInProof_152 α) le_rfl hArithmeticActionMemSubmodule hh1Impl hh2Impl
  choose DDImpl realInProof_82 hDD using heightLeFinrank
  have hCardEqBy_8 : ∀ α {x : ℝ}, 0 < x → x ≤ q α → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T := fun α x hx hxq =>
    (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxq) hd0Impl).trans (logInProof_150 α)
  have hU0Impl : ∀ α, (0 : ℝ) < realInProof_82 α := fun α => by have := (hDD α).2.1; exact_mod_cast this
  have hY0Impl : ∀ α, (0 : ℝ) < ((DDImpl α * h ^ 2 : ℕ) : ℝ) := fun α => by
    have h1Impl : (1 : ℝ) ≤ DDImpl α := by exact_mod_cast (hDD α).1
    have h2' : (1 : ℝ) ≤ (h : ℝ) ^ 2 := one_le_pow₀ (le_trans (one_le_pow₀ h1) hh1Impl)
    push_cast; nlinarith
  have logInProof_155 : ∑ α, ((Fintype.card w.D : ℝ) * Real.log (realInProof_82 α) + (Fintype.card w.D : ℝ) * Real.log ((DDImpl α * h ^ 2 : ℕ) : ℝ)) ≤ sc.T ^ 3 :=
    sumLePow_4 hT hcard _ _ (fun α => hCardEqBy_8 α (hU0Impl α) (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun α => hCardEqBy_8 α (hY0Impl α) (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have neZeroInProof_10 : NeZero h := ⟨by
    have : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by linarith)) hh1Impl
    exact_mod_cast (show (h : ℝ) ≠ 0 by linarith)⟩
  have neZeroInProof_7 : ∀ α, NeZero (DDImpl α) := fun α => ⟨by have := (hDD α).1; omega⟩
  have neZeroInProof_3 : ∀ α, NeZero (realInProof_82 α) := fun α => ⟨by have := (hDD α).2.1; omega⟩
  have neZeroInProof_4 : ∀ α, NeZero (DDImpl α * h ^ 2) := fun α => ⟨Nat.mul_ne_zero (neZeroInProof_7 α).out (pow_ne_zero _ neZeroInProof_10.out)⟩
  have hst : ∀ α (k : ℕ), MeasurableCondition sc.n (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ∧
      g.LamCondition (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ∧
      ∀ m μ, rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k m μ ≤ 1 :=
    fun α k => measurableConditionLeOne sc.n g p.1.P (S α) (hi α) (hSfLeMul α) (hs0 α) le_rfl k
  have hsupp : ∀ α (k : ℕ) m μ, rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k m μ ≠ 0 →
      1 < μ ∧ μ < sc.lo := by
    have hbT : 1 < g.β * sc.T := by nlinarith
    have hlo : g.β * sc.T < sc.lo := by
      have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
      exact h2.trans_le ((pow_le_pow_right₀ hbT.le (by omega)).trans hW.2.2.2.1)
    exact fun α k => oneStrictBound_5 (hst α k).2.1 hβ hW.2.1 hlo
  have hqA : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ (realInProof_82 α : ℝ) := fun α =>
    (powBoundInProof_302 hd1Impl (by positivity) hMulLeT_2).trans (hDD α).2.2.2.2.2.2.2.2.2.1
  have hqCImpl : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ ((DDImpl α * h ^ 2 : ℕ) : ℝ) := fun α =>
    (powBoundInProof_302 hd1Impl (by positivity) hMulLeT_2).trans (hDD α).2.2.2.2.2.2.2.2.2.2.2.1
  have hLab_2 : ∀ α, w.NeZeroSubmoduleZModDigitsData sc.ω lab (realInProof_82 α) sc.n (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w lab sc g etaleInProof_14 _ (realInProof_82 α) (hst α 0).1 (hst α 0).2.1 (hst α 0).2.2 (hqA α)
      (hDD α).2.2.2.2.2.2.2.2.2.2.1).some
  have hLab : ∀ α, w.NeZeroSubmoduleZModDigitsData sc.ω lab (DDImpl α * h ^ 2) sc.n (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w lab sc g etaleInProof_14 _ (DDImpl α * h ^ 2) (hst α 1).1 (hst α 1).2.1 (hst α 1).2.2 (hqCImpl α)
      (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.1).some
  set semiconjByMatrix := nBound_11 sc g cS (ch + 2) hβ realInProof_47 with hValueIdentity
  set subgroupSubmoduleSubgroup := minMax_6 sc g cS (ch + 2) hβ finrankInProof_24 with hPowEqMulLeOne
  have hG2Impl : sc.T ^ ch ≤ subgroupSubmoduleSubgroup.G ∧ g.β * sc.T ^ ch ≤ subgroupSubmoduleSubgroup.G := by
    have hbT : sc.T ≤ g.β * sc.T := by nlinarith
    have hb1 : 1 ≤ g.β * sc.T := h1.trans hbT
    have hA : g.β * sc.T ^ ch ≤ (g.β * sc.T) ^ (ch + 1) := by
      rw [pow_succ, mul_comm _ (g.β * sc.T)]
      exact mul_le_mul (le_mul_of_one_le_right (by linarith) h1) (pow_le_pow_left₀ (by linarith) hbT ch)
        (by positivity) (by positivity)
    have hB : (g.β * sc.T) ^ (ch + 1) ≤ (g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40) := pow_le_pow_right₀ hb1 (by omega)
    refine ⟨le_max_of_le_right ?_, le_max_of_le_right (hA.trans hB)⟩
    exact (pow_le_pow_left₀ (by linarith) hbT ch).trans ((pow_le_pow_right₀ hb1 (by omega)).trans hB)
  have he2Impl : (sc.T ^ (3 * cS + 30))⁻¹ ≤ subgroupSubmoduleSubgroup.e :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hτ2 : subgroupSubmoduleSubgroup.τ ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have hinImpl : w.subalgebraInProof subgroupSubmoduleSubgroup.ω := hPowIdentity_14.2.1
  have hT2Impl : sc.T ≤ subgroupSubmoduleSubgroup.T := by show sc.T ≤ 2 * sc.T; linarith
  have hInrEqEval : ∀ α, ∃ lab_2 : w.AtTopMeasureCondition subgroupSubmoduleSubgroup lab (realInProof_82 α) (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0), lab_2.Y = (hLab_2 α).Y :=
    fun α => existsMonoHsupp w subgroupSubmoduleSubgroup (hLab_2 α) hG2Impl.1 hG2Impl.2 he2Impl hτ2 he2Impl hinImpl (hst α 0).1 (hst α 0).2.2 (hsupp α 0)
      (by rw [mul_assoc]; exact (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((hCardEqBy_8 α (hU0Impl α) (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans hT2Impl)
  have hJcImpl : ∀ α, ∃ MatrixSuccCondition : w.AtTopMeasureCondition subgroupSubmoduleSubgroup lab (DDImpl α * h ^ 2) (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1), MatrixSuccCondition.Y = (hLab α).Y :=
    fun α => existsMonoHsupp w subgroupSubmoduleSubgroup (hLab α) hG2Impl.1 hG2Impl.2 he2Impl hτ2 he2Impl hinImpl (hst α 1).1 (hst α 1).2.2 (hsupp α 1)
      (by rw [mul_assoc]; exact (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((hCardEqBy_8 α (hY0Impl α) (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans hT2Impl)
  have hMatrixConditionGt : ∀ α, ∃ J' : w.AtTopMeasureCondition subgroupSubmoduleSubgroup lab (q α) (S α).of_applyInProof, J'.Y = (J α).Y := fun α =>
    (J α).tendstoDistinct w rfl rfl rfl rfl hT2Impl
      (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))) (le_max_left _ _) (min_le_left _ _)
      (by rw [mul_assoc]; exact (hDD α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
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
    hMulLeLog := fun α => mulLeLog_2 hW (by omega) (hq α)
    hScLePow := fun α => by
      have := (hDD α).2.2.2.2.2.1
      rw [mul_assoc] at this
      show sc.Y ^ sc.n * (g.β * sc.T ^ 3) ^ cS ≤ _
      exact (le_mul_of_one_le_left (mul_nonneg (by linarith) (pow_nonneg (mul_nonneg (by linarith)
        (by positivity)) _)) hd1Impl).trans this
    hScBound := fun α => (hDD α).2.2.2.2.2.2.1
    hPowLeSc := fun α => (hDD α).2.2.2.2.2.2.2.1
    hLogLeSc := logInProof_155
    hCardLeSc := fun α => by rw [mul_assoc]; exact (hDD α).2.2.2.2.2.2.2.2.1
    lab_2 := lab_2
    MatrixSuccCondition := MatrixSuccCondition
    submoduleZMod_16 := ?_
    labOfApply := labOfApply
    sumIdentity_23 := scInProof_11 }⟩
  · refine ⟨⟨⟨?_, ?_⟩, coefficientNormLeSelfPow hW (by omega)⟩, coefficientNormLeSelfPow hW (by omega), ?_, hAlgebraMapEqLogBound.trans (cardLePow_6 hT)⟩
    · show (sc.T ^ (3 * cS + 3))⁻¹ ≤ ((sc.T ^ 3) ^ cS)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
    · exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hW.2.2.1)
    · show w.SubalgebraIdealCondition sc.ω ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ cS)⁻¹
      refine PairMemDomUpperData.SubalgebraIdealCondition.mono w ?_ hPowIdentity_14
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  · refine ⟨min_le_left _ _, (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))⟩
  · intro U' Y' hU' hY'
    let qq : σ ⊕ σ → ℕ := Sum.elim realInProof_82 (fun α => DDImpl α * h ^ 2)
    let aaImpl : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := Sum.elim (fun α => rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
      (fun α => rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
    have hq' : ∀ k, NeZero (qq k) := fun k => Sum.rec (motive := fun k => NeZero (qq k)) neZeroInProof_3 neZeroInProof_4 k
    let idealInProof_4 : ∀ k, w.NeZeroSubmoduleZModDigitsData semiconjByMatrix.ω lab (qq k) semiconjByMatrix.n (aaImpl k) (sc.T ^ ch) (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹
        (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ := fun k =>
      Sum.rec (motive := fun k => w.NeZeroSubmoduleZModDigitsData semiconjByMatrix.ω lab (qq k) semiconjByMatrix.n (aaImpl k) (sc.T ^ ch) (g.β * sc.T ^ ch)
        (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹) hLab_2 hLab k
    let matrixInProof_45 : ∀ k, MixedSampleSpace → expIdentity w.D (qq k) := fun k => Sum.rec (motive := fun k => MixedSampleSpace → expIdentity w.D (qq k)) U' Y' k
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
    have hadmImpl := algebraMapBound_5 (ch := ch) (cS := cS) (N := 2 * Fintype.card σ + 1) hT hβ hW2Impl.2.2.2.2.1 (by omega)
      (by push_cast; linarith) hd0Impl hdT hAlgebraMapNonneg hcLT
    have key := PairMemDomUpperData.submoduleGt_29 w semiconjByMatrix (β := lab) idealInProof_4
      (fun k => Sum.rec (motive := fun k => MeasurableCondition sc.n (aaImpl k)) (fun α => (hst α 0).1) (fun α => (hst α 1).1) k)
      matrixInProof_45 hAddGt cc hcc hN (by omega) (one_le_pow₀ (by linarith)) (by positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity)
      (δ := (sc.T ^ (3 * cS + 3))⁻¹ / 2) (by positivity) hinImpl hadmImpl.1 le_rfl hadmImpl.2.1 hadmImpl.2.2.1 hadmImpl.2.2.2.1 hadmImpl.2.2.2.2
    have e1 : (fun k : σ ⊕ σ => k.elim (fun α => rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * semiconjByMatrix.T) 0)
        (fun α => rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * semiconjByMatrix.T) 1)) =
        (fun k m μ => cc k * aaImpl k m μ) := by
      funext k m μ
      cases k with
      | inl α => exact (matrixIdentity_220 g _ _ _ (hs0 α) isCoprimeAlgebraMap_2 0 m μ).symm
      | inr α => exact (matrixIdentity_220 g _ _ _ (hs0 α) isCoprimeAlgebraMap_2 1 m μ).symm
    have e2 : (fun k : σ ⊕ σ => k.elim (fun α => w.submoduleInProof_5 1 (U' α)) (fun α => w.submoduleInProof_5 1 (Y' α))) =
        (fun k => w.submoduleInProof_5 1 (matrixInProof_45 k)) := by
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

end ZeroFreeHalfPlane.Field.QuantitativeImpl
