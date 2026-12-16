module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ArithmeticDegree.Quantitative2
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisPrimeEstimates.TruncatedTowers.InlMemCone
public import P.GaloisReductionEstimates.UniformModularVariables.Top
public import P.GaloisReductionEstimates.UniformModularVariables.DecideEqFalseBif
public import P.BoxTileEstimates.TiledBoxFamilies.ExistsScExp
public import P.BoxTileEstimates.PrimePowerDigitExpansions.TowerConstants
public import P.BoxTileEstimates.TiledBoxFamilies.ZModBound2
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMul
public import P.GaloisReductionEstimates.EquivariantFamilies.XIdentity
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective

public import P.EntropyEstimates.ScaleWindowEstimates.SqrtLePow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.HTTHe'0Theory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.MatrixDimDimData.SqrtInvNegMulLogDefTheory

set_option maxHeartbeats 800000 in
theorem existsNeZeroPrime_3 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → MeasurableCondition m a → (∀ j μ, a j μ ≤ 1) → g.LamCondition a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i) →
    ∀ (s Q : ℕ) [NeZero s] [NeZero Q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ Q → q₀ ^ m * s ≤ Q →
      Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.AtTopMeasureCondition sc Q a) (B : MixedSampleSpace → ZMod Q) (X : MixedSampleSpace → ZMod (q₀ ^ m * s)), IsUniformLocal (pairVariables B X) →
      conePairing (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨hScInProof_44, argInProof_13⟩ := TruncSumEqSingleOfMemTheory.existsNeZeroPrime_2 hS
  obtain ⟨spanBoundSubmodule, hI⟩ := ScNotNonemptyIffEqEmptyTheory.existsScExp hS (hScInProof_44 + 3) (2 * c₁ + 10) (by omega) (by omega)
  refine ⟨spanBoundSubmodule + 4 * (4 * c₁ + 16) + 4, ?_⟩
  intro w sc g hR hG q₀ _ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hAlgebraMapEqLL hIcoInclusion a m hm hst hle1 hon hsupp s Q _ _ hQc hSMemQ hLogLePow_12 J B X hBX
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, hArithmeticActionMemSubmodule⟩, hK, expInProof_150, hPowBound_72, hLoBound_3, hLatticeEqBy_2, hScInProof_29, consValFinOne, hOneIdentity_12⟩ := hR
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hRI : ParWidthFactorialBoundTestData spanBoundSubmodule sc g := ParWidthFactorialBoundTestData.mono (by omega) ⟨⟨he, hArithmeticActionMemSubmodule⟩, hK, expInProof_150, hPowBound_72, hLoBound_3, hLatticeEqBy_2, hScInProof_29, consValFinOne, hOneIdentity_12⟩
  have hIMembership : (g.β * sc.T) ^ spanBoundSubmodule ≤ sc.G := le_trans (pow_le_pow_right₀ hBaseIdentity_4 (by omega)) hG
  obtain ⟨sc', hω, hn, hlo, hY, hT', heImpl, hee, hG', hτ', hR', hCardEqHY, hMulBound_41, sinInProof_4⟩ := hI w sc g hRI hIMembership
  have hTwoLeIdentity : 2 ≤ q₀ := hq₀.two_le
  have hPowEqOneLePow_2 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  obtain ⟨k, hk1Impl, hk2Impl⟩ := powPos_2 hTwoLeIdentity (A := Real.exp (3 * sc.T / 2))
    (Real.one_le_exp (by linarith))
  have hExpEqAddOneLeExp : sc.T ≤ Real.exp (sc.T / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := sc.T / 2) (by linarith)
    nlinarith
  have hExpEqBy_86 : ((q₀ ^ k : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Nat.cast_pow]
    calc (q₀ : ℝ) ^ k ≤ q₀ * Real.exp (3 * sc.T / 2) := hk2Impl
      _ ≤ Real.exp (sc.T / 2) * Real.exp (3 * sc.T / 2) :=
          mul_le_mul_of_nonneg_right (hMulLeMulOfNonnegLeftIdentity_3.trans hExpEqAddOneLeExp) (Real.exp_pos _).le
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; ring_nf
  have hExpEqCastPow : Real.exp (3 * sc.T / 2) ≤ ((q₀ ^ k : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact hk1Impl
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hExpEqCeilLtAddOne_2 : (Q : ℝ) ≤ Real.exp (sc.T / 2) := by
    rw [← Real.log_le_iff_le_exp hQPos]; exact hLogLePow_12
  have hScEqHT_2 : (1 : ℝ) ≤ sc.T ^ (spanBoundSubmodule + 4 * (4 * c₁ + 16) + 4) := one_le_pow₀ coefficientNormInProof
  have hPowEqLeTrans_91 : (q₀ : ℝ) ^ m ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) hScEqHT_2) hQc
  have hmkImpl : m ≤ k := by
    by_contra hcon
    have h1 : (q₀ : ℝ) ^ k ≤ (q₀ : ℝ) ^ m := pow_le_pow_right₀ hPowEqOneLePow_2 (by omega)
    have h2 : Real.exp (sc.T / 2) < Real.exp (3 * sc.T / 2) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ coefficientNormInProof (by omega)
  have hPowEqLeTrans_3 : 2 * sc.T ≤ sc'.T := by
    rw [hT']
    have h1 : sc.T ^ 2 ≤ sc.T ^ (2 * c₁ + 10) := pow_le_pow_right₀ coefficientNormInProof (by omega)
    nlinarith
  obtain ⟨J', hJ'⟩ := PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w J hω hn hlo hY hTT' hee hG'.ge hτ'.le
    (by rw [hY, hn, hτ']; exact J.hat)
  obtain ⟨hBuImpl, hXLeExp, hBX⟩ := indepIff.1 hBX
  haveI : NeZero (q₀ ^ k) := inferInstance
  obtain ⟨B₂, hB₂, hZModLoc_4⟩ := isRatLeSqrt (ZMod (q₀ ^ k)) (Z := pairVariables B X) (Loc.evalEqZero hBuImpl.1 hXLeExp.1)
  have hCoeffMemExpBound_2 : IsUniformLocal (mvPolynomialPolynomial_2 B (lieLeNorm X)) ∧ Indep (mvPolynomialPolynomial_2 B (lieLeNorm X)) X := by
    have h := Indep.mvPolynomialDvdAeval hBuImpl hBX fun x : ZMod (q₀ ^ m * s) => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h
  have hL : IsUniformLocal (fun o => B₂ o + (((mvPolynomialPolynomial_2 B (lieLeNorm X) o).val : ℕ) : ZMod (q₀ ^ k))) ∧
      Indep (fun o => B₂ o + (((mvPolynomialPolynomial_2 B (lieLeNorm X) o).val : ℕ) : ZMod (q₀ ^ k))) (pairVariables B X) := by
    have h := Indep.mvPolynomialDvdAeval hB₂ hZModLoc_4 fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight ((((z.1 + ((z.2.val : ℤ) : ZMod Q)).val : ℕ) : ZMod (q₀ ^ k)))
    exact h
  have hValuationNePowNeZero : 0 < q₀ ^ m := pow_pos hq₀.pos m
  have hU : ∀ o, ((((X o).val / q₀ ^ m : ℕ) : ZMod s)).val = (X o).val / q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (X o)))
  have hValuationIdentity_3 : ∀ o, ((((X o).val % q₀ ^ m : ℕ) : ZMod (q₀ ^ m))).val = (X o).val % q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.mod_lt _ hValuationNePowNeZero)
  have hUX : IsDeterminedBy (fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) X := fun ω ω' h => by simp only [h]
  have hIndepIffIdentity_6 : IsUniformLocal (pairVariables B X) := indepIff.2 ⟨hBuImpl, hXLeExp, hBX⟩
  have hu : IsUniformLocal (pairVariables (pairVariables B X) B₂) := indepIff.2 ⟨hIndepIffIdentity_6, hB₂, hZModLoc_4.symm⟩
  have hMulLeQ_2 : 2 * q₀ ^ m ≤ Q := by
    have h1 : (2 : ℝ) ≤ sc.T ^ (spanBoundSubmodule + 4 * (4 * c₁ + 16) + 4) :=
      le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by omega))
    have h3 : (2 : ℝ) * q₀ ^ m ≤ Q :=
      calc (2 : ℝ) * q₀ ^ m ≤ sc.T ^ (spanBoundSubmodule + 4 * (4 * c₁ + 16) + 4) * q₀ ^ m :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (q₀ : ℝ) ^ m * sc.T ^ (spanBoundSubmodule + 4 * (4 * c₁ + 16) + 4) := mul_comm _ _
        _ ≤ Q := hQc
    exact_mod_cast h3
  obtain ⟨M, extInProof_17, hlocMon, hW⟩ := DecideEqFalseModEqSubModTheory.zModLeMatrix_7 w hSMemQ hMulLeQ_2 hu _ hU _ hValuationIdentity_3
  obtain ⟨J₂⟩ := sinInProof_4 a (q₀ ^ k) J.of_applyInProof hon hle1 hExpEqCastPow hExpEqBy_86
  have hLoIdentity : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc'.T) := by
    refine hIcoInclusion.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) hTT'
    linarith
  have hScEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le hAddBound_15 (by linarith)
  have hScEqBy_13 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ (hScInProof_44 * (sc'.n + 1)) ≤ (q₀ : ℝ) ^ k := by
    rw [hY, hn]
    have h1 : (g.β * sc'.T) ^ (hScInProof_44 * (sc.n + 1)) ≤ (g.β * sc'.T) ^ ((hScInProof_44 + 3) * (sc.n + 1)) :=
      pow_le_pow_right₀ hScEqOneLeMulOfOneLeOfOneLe (Nat.mul_le_mul_right _ (by omega))
    rcases lt_or_ge (sc.Y ^ sc.n) 0 with hY0Impl | hY0Impl
    · have : sc.Y ^ sc.n * (g.β * sc'.T) ^ (hScInProof_44 * (sc.n + 1)) < 0 :=
        mul_neg_of_neg_of_pos hY0Impl (by positivity)
      linarith [pow_pos (show (0 : ℝ) < q₀ by positivity) k]
    calc sc.Y ^ sc.n * (g.β * sc'.T) ^ (hScInProof_44 * (sc.n + 1))
        ≤ sc.Y ^ sc.n * (g.β * sc'.T) ^ ((hScInProof_44 + 3) * (sc.n + 1)) := mul_le_mul_of_nonneg_left h1 hY0Impl
      _ ≤ Real.exp (3 * sc.T / 2) := hCardEqHY
      _ ≤ (q₀ : ℝ) ^ k := hk1Impl
  have hExpEqBy_9 : (q₀ : ℝ) ^ k ≤ Real.exp sc'.T := by
    have := hExpEqBy_86; rw [Nat.cast_pow] at this
    exact this.trans (Real.exp_le_exp.2 hPowEqLeTrans_3)
  obtain ⟨η, IsSymmMatrixCondition_2, hLe_71, hScMono_3⟩ := argInProof_13 w sc' g (ParWidthFactorialBoundTestData.mono (by omega) hR') q₀ hq₀ (hMulLeMulOfNonnegLeftIdentity_3.trans hTT') l L hAlgebraMapEqLL hLoIdentity
    a m (by rw [hn]; exact hm) hst hle1 hon hsupp k hmkImpl hScEqBy_13 hExpEqBy_9
    (fun η h1 h2 h3 => sinInProof_4 η (q₀ ^ k) (hn ▸ h1) h2 h3 hExpEqCastPow hExpEqBy_86)
  have hBotDistinct : (0 : ℝ) < q₀ := by positivity
  have hPowIdentity_978 : 4 * g.β * (Q : ℝ) ≤ (q₀ : ℝ) ^ k :=
    calc 4 * g.β * (Q : ℝ) ≤ 4 * g.β * Real.exp (sc.T / 2) :=
          mul_le_mul_of_nonneg_left hExpEqCeilLtAddOne_2 (by linarith)
      _ ≤ Real.exp (3 * sc.T / 2) := hMulBound_41
      _ ≤ (q₀ : ℝ) ^ k := hk1Impl
  have filterInProof_54 : 0 < g.β := by linarith
  have hFixingSubgroupEqMemFixingSubgroup : 4 * (Q : ℝ) ≤ sc.τ * (q₀ : ℝ) ^ k := by
    calc 4 * (Q : ℝ) = g.β⁻¹ * (4 * g.β * Q) := by field_simp
      _ ≤ g.β⁻¹ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_left hPowIdentity_978 (inv_nonneg.2 filterInProof_54.le)
      _ ≤ sc.τ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule (by positivity)
  have hScEqBy_16 : 4 * (q₀ : ℝ) ^ m ≤ sc'.τ * (q₀ : ℝ) ^ k := by
    rw [hτ']; linarith [mul_le_mul_of_nonneg_left hPowEqLeTrans_91 (show (0 : ℝ) ≤ 4 by norm_num)]
  have hN := DigitsAddMulModSelfRightTheory.matrixLeSqrt_3 w hmkImpl J₂ IsSymmMatrixCondition_2 hLe_71 hScEqBy_16 hScMono_3 extInProof_17
  have hLeq := funext hlocMon
  rw [← hLeq] at hN
  have hWyImpl := hW (J₂.Y _) (J₂.fix _ hL.1)
  have sqrtLog_7 := PairMemDomUpperData.AtTopMeasureCondition.filterLeB w J₂ hL.1
  set p : ℝ := ((q₀ ^ m : ℕ) : ℝ) / (Q : ℝ) with hp
  have listHeightLog : 0 ≤ Real.sqrt (Real.binEntropy p) := Real.sqrt_nonneg _
  have he'0 : 0 ≤ sc'.e := sc'.valuePos.le
  have hValueNeZero_25 : 0 ≤ sc'.T := by linarith
  have hScNonneg : 0 ≤ 1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
      2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by positivity
  have pairInProof_27 : conePairing (J₂.Y fun o => B₂ o + (((mvPolynomialPolynomial_2 B (lieLeNorm X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (entropyFiltration w.A.toGaussianGeometry (pairVariables (pairVariables B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂)) ≤
      1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
        2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by
    have h1 : 2 * radius (J₂.Y fun o => B₂ o + (((mvPolynomialPolynomial_2 B (lieLeNorm X) o).val : ℕ) : ZMod (q₀ ^ k))) *
        Real.sqrt (Real.binEntropy p) ≤ 2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) :=
      mul_le_mul_of_nonneg_right (by linarith) listHeightLog
    linarith only [hWyImpl, hN, h1]
  have hScInProof_20 : IsDeterminedBy (mvPolynomialPolynomial_2 B (lieLeNorm X)) (pairVariables B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [mvPolynomialPolynomial_2, lieLeNorm, h1, h2]
  have hZModIdentity_63 : IsDeterminedBy (pairVariables B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) (pairVariables B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [pairVariables, h1, h2]
  have hZModIdentity_71 : IsDeterminedBy (pairVariables (mvPolynomialPolynomial_2 B (lieLeNorm X)) (pairVariables B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) (pairVariables B X) :=
    fun ω ω' h => by
      have h1 := hScInProof_20 ω ω' h
      have h2 := hZModIdentity_63 ω ω' h
      simp only [pairVariables] at h1 h2 ⊢
      rw [h1, h2]
  have hIndepIdentity_145 : Indep (mvPolynomialPolynomial_2 B (lieLeNorm X)) B₂ := Indep.mono hZModLoc_4.symm hScInProof_20 (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hcard : (Fintype.card (ZMod (q₀ ^ k)) : ℝ) ≤ Real.exp sc'.T := by
    rw [ZMod.card]; exact hExpEqBy_86.trans (Real.exp_le_exp.2 hPowEqLeTrans_3)
  have hScEqBy_3 : (Q : ℝ) / ((q₀ ^ k : ℕ) : ℝ) ≤ sc'.τ / 4 := by
    rw [hτ', div_le_div_iff₀ (by rw [Nat.cast_pow]; positivity) (by norm_num), Nat.cast_pow]
    linarith only [hFixingSubgroupEqMemFixingSubgroup]
  have hO := ValAddOfLtCoeIcoTheory_2.zModBound_27 hB₂ (V := fun o => (mvPolynomialPolynomial_2 B (lieLeNorm X) o).val) (Q := Q) (fun o => ZMod.val_lt _)
  have hpr : eventProbability (fun o => lieLeNorm (fun o => B₂ o + (((mvPolynomialPolynomial_2 B (lieLeNorm X) o).val : ℕ) : ZMod (q₀ ^ k))) o ≠
      (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) (B₂ o) + ((1 : ℕ) : ℤ) * lieLeNorm (mvPolynomialPolynomial_2 B (lieLeNorm X)) o) ≤ sc'.τ / 4 := by
    refine le_trans (le_of_eq ?_) (hO.trans hScEqBy_3)
    congr 1
    funext o
    simp only [lieLeNorm, Nat.cast_one, one_mul]
  have hd := MatrixDimDimData.distLeMul_10 w J₂ J' le_rfl (fun P _ => Nat.coprime_one_left P) hB₂.1 hcard hCoeffMemExpBound_2.1 hIndepIdentity_145
    (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) hL.1 hpr
  have hUV : Indep (pairVariables B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂ :=
    Indep.mono hZModLoc_4.symm hZModIdentity_63 (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have indepInProof_54 := Indep.mono hZModLoc_4.symm hZModIdentity_71 (ExportDependsOnTheory.submoduleInjectiveSubmodule B₂)
  have hIndepGtZMod : Indep (fun o => B₂ o + (((mvPolynomialPolynomial_2 B (lieLeNorm X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (pairVariables B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Indep.mono hL.2 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) hZModIdentity_63
  have hlow0 := (matrixIdentity_19 (W := w.A.toGaussianGeometry) hIndepGtZMod (J₂.fix _ hL.1)).2
  have hLocIdentity_56 : Loc (pairVariables B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Loc.evalEqZero hBuImpl.1 (hXLeExp.1.rootSharpMordellConjecture hUX)
  have hHUImpl : H (pairVariables B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) ≤ 2 * sc.T := by
    have h1 := addBound_24 hBuImpl.1 (hXLeExp.1.rootSharpMordellConjecture hUX)
    have h2 := logIdentityCardBoundLe hXLeExp.1 hUX
    have h3 : H B = Real.log Q := by rw [hBuImpl.H, ZMod.card]
    have h4 : H X ≤ Real.log Q := by
      rw [hXLeExp.H, ZMod.card]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) (by exact_mod_cast hSMemQ)
    linarith only [h1, h2, h3, h4, hLogLePow_12, coefficientNormInProof]
  have hHV : H B₂ ≤ 2 * sc.T := by
    rw [hB₂.H, ZMod.card, Real.log_le_iff_le_exp (by rw [Nat.cast_pow]; positivity)]
    exact hExpEqBy_86
  have hΛ : (1 : ℝ) ≤ sc.T ^ (c₁ + 2) := one_le_pow₀ coefficientNormInProof
  have hbrImpl := MatrixDimDimData.RationalPointInProof.matrixLeSqrt w.A hLocIdentity_56 hB₂.1 hCoeffMemExpBound_2.1.1 hUV indepInProof_54 (J₂.mean _ hL.1) (J'.mean _ hCoeffMemExpBound_2.1)
    (J'.fix _ hCoeffMemExpBound_2.1) hΛ hScNonneg hHUImpl hHV hd pairInProof_27 (by rw [hlow0]; linarith only [hScNonneg])
  have hfin : conePairing (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B) ≤
      conePairing (J'.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry (pairVariables B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) := by
    rw [hJ']
    have hBUImpl : Indep B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s) := Indep.mono hBX (ExportDependsOnTheory.submoduleInjectiveSubmodule _) hUX
    rw [(entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) hBUImpl).1]
    have h1 := matrixBound (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B)
      (entropyFiltration w.A.toGaussianGeometry fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))
    have h2 := (matrixIdentity_19 (W := w.A.toGaussianGeometry) (Indep.mono hCoeffMemExpBound_2.2 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) hUX) (J.fix _ hCoeffMemExpBound_2.1)).2
    linarith only [h1, h2]
  have hp0 : 0 ≤ p := by positivity
  have hpleImpl : p ≤ (sc.T ^ (4 * (4 * c₁ + 16)))⁻¹ := by
    have isPreconnectedInProof_12 : sc.T ^ (4 * (4 * c₁ + 16)) ≤ sc.T ^ (spanBoundSubmodule + 4 * (4 * c₁ + 16) + 4) :=
      pow_le_pow_right₀ coefficientNormInProof (by omega)
    have hm : (q₀ : ℝ) ^ m * sc.T ^ (4 * (4 * c₁ + 16)) ≤ Q :=
      le_trans (mul_le_mul_of_nonneg_left isPreconnectedInProof_12 (by positivity)) hQc
    rw [hp, Nat.cast_pow, div_le_iff₀ hQPos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hm
  have hnum := sqrtLePow_12 (cF := hScInProof_44) hTBound_2 hT' heImpl hp0 hpleImpl
  linarith only [hfin, hbrImpl, hnum]

end ArtinLSeries.MatrixDimDimData.HTTHe'0Theory
