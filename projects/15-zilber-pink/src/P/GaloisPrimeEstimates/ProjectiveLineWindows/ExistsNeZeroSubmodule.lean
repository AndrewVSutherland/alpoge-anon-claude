module
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.TowerConstants
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.DistLeSum
public import P.ResidueBoxProfiles.SqrtDistanceBounds.NeZeroPrimes
public import P.GaloisPrimeEstimates.ProfileRealization.InlConditionLeDist
public import P.GaloisPrimeEstimates.ProfileRealization.OneDivLeOneDivOfLeSqrtLog
public import P.RationalPointApproximation.RationalPointSteps.ResLeSum
public import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.LocEqExpIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.DistLeSum2
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

attribute [-instance] ArithmeticProofFramework.Ultralimits.instFactPrimeValNat_p

set_option maxHeartbeats 800000


private theorem addBound_280 {S p a b q₁ qYImpl d : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (hValuePos_41 : 0 < qYImpl)
    (ha : a ≤ p / q₁) (hb : b ≤ p / qYImpl) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (hPowBound_79 : 4 * p * S ^ 20 ≤ qYImpl)
    (hqqImpl : qYImpl * S ^ 40 ≤ q₁) (hd0Impl : 0 ≤ d) (hd : d ≤ S) : a + b + 12 * d * qYImpl / q₁ ≤ rankLeMinpoly S := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hu0 : 0 < S ^ 20 := by positivity
  have hCastPosIdentity_4 : 0 < q₁ := lt_of_lt_of_le (by positivity) hqqImpl
  have hUnfoldIdentity : rankLeMinpoly S = 1 / S ^ 20 := by unfold rankLeMinpoly; rw [inv_pow, one_div]
  have hPowEqPowLePowRight_117 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ hS1 (by norm_num)
  have h1 : p / q₁ ≤ 1 / (100 * S ^ 20) := by
    rw [div_le_div_iff₀ hCastPosIdentity_4 (by positivity)]
    have : 100 * p * S ^ 20 ≤ 100 * p * S ^ 60 := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_117 (by positivity)
    linarith
  have h2 : p / qYImpl ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ hValuePos_41 (by positivity)]
    linarith
  have memComplSingletonIff_6 : 48 ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num : (19 : ℕ) ≠ 0))
  have h3 : 12 * d * qYImpl / q₁ ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ hCastPosIdentity_4 (by positivity)]
    have hSubmoduleZModIdentity_2 : S ^ 40 = S * S ^ 19 * S ^ 20 := by ring
    have k1Impl : 48 * d * S ^ 20 ≤ S * S ^ 19 * S ^ 20 := by
      have : 48 * d ≤ S * S ^ 19 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hu0.le
    have k2Impl : qYImpl * (48 * d * S ^ 20) ≤ qYImpl * S ^ 40 := by
      rw [hSubmoduleZModIdentity_2]; exact mul_le_mul_of_nonneg_left k1Impl hValuePos_41.le
    nlinarith
  have h4 : 1 / (100 * S ^ 20) + 1 / (4 * S ^ 20) + 1 / (4 * S ^ 20) ≤ 1 / S ^ 20 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) hu0]
    nlinarith
  rw [hUnfoldIdentity]
  linarith

private theorem toNNRealLePow_6 {Ls l R algebraMapInProof : ℝ} {c₀ : ℕ} (hL : 2 ≤ Ls) (hl : 2 ≤ l)
    (hLogLeL_2 : Real.log l ≤ Ls) (hR0Impl : 0 ≤ R) (hR : R ≤ 41 * Ls) (hc0 : 0 ≤ algebraMapInProof) (hc : algebraMapInProof ≤ Ls) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * Ls ^ c₀) +
      4 * algebraMapInProof * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * Ls ^ (c₀ + 41) := by
  have h := ZeroFreeHalfPlane.ToNNRealInvRingEquivCongrTheory.topBound_4 (c₀ := c₀) hL hl hLogLeL_2 hR0Impl hR
  set A : ℝ := ∑ _v : Fin 3, l * (l * Ls ^ c₀) with hA
  set X : ℝ := (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))
    with hX
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hA0Impl : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hClosedBallMembership : 0 ≤ X := by
    refine mul_nonneg (sq_nonneg _) (Real.log_nonneg ?_)
    push_cast
    nlinarith
  have hL1Impl : 1 ≤ Ls := by linarith
  have e1 : 4 * algebraMapInProof * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4 * algebraMapInProof * X := by rw [hX]; ring
  have e2 : 4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4000 * X := by rw [hX]; ring
  rw [e2] at h
  rw [e1]
  have hk : (0 : ℝ) ≤ (l⁻¹.toNNReal : ℝ) := NNReal.coe_nonneg _
  have hb : A + 4 * algebraMapInProof * X ≤ Ls * (A + 4000 * X) := by nlinarith
  calc (l⁻¹.toNNReal : ℝ) * (A + 4 * algebraMapInProof * X) ≤ (l⁻¹.toNNReal : ℝ) * (Ls * (A + 4000 * X)) :=
        mul_le_mul_of_nonneg_left hb hk
    _ = Ls * ((l⁻¹.toNNReal : ℝ) * (A + 4000 * X)) := by ring
    _ ≤ Ls * (l * Ls ^ (c₀ + 40)) := mul_le_mul_of_nonneg_left h (by linarith)
    _ = l * Ls ^ (c₀ + 41) := by ring

private theorem matrixCast_14 (L : Type) [Field L] [NumberField L] :
    (∀ v : Fin 3, ((ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)).map (Int.cast : ℤ → 𝓞 L)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 =>
        (ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)).map (Int.cast : ℤ → 𝓞 L) 0 0 *
            (ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v')).map (Int.cast : ℤ → 𝓞 L) 0 1 -
          (ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)).map (Int.cast : ℤ → 𝓞 L) 0 1 *
            (ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v')).map (Int.cast : ℤ → 𝓞 L) 0 0 ≠ 0) ∧
      (∀ (v : Fin 3) (i j : Fin 2),
        NumberField.house ((((ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)).map (Int.cast : ℤ → 𝓞 L) i j : 𝓞 L)) : L) ≤
          ((6 : ℕ) : ℝ)) ∧
      (∀ v : Fin 3, (ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)).map (Int.cast : ℤ → 𝓞 L) 0 0 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : 𝓞 L) +
        (ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)).map (Int.cast : ℤ → 𝓞 L) 0 1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : 𝓞 L) ≠ 0) := by
  obtain ⟨hdetImpl, hap, hH, -, hoff, -⟩ := ZeroFreeHalfPlane.PrimesRightInvTheory.matrixLeLog
  refine ⟨fun v => ?_, fun v v' hvv => ?_, fun v i j => ?_, fun v => ?_⟩
  · rw [show (ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)).map (Int.cast : ℤ → 𝓞 L) =
      (Int.castRingHom (𝓞 L)).mapMatrix (ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)) from rfl, ← RingHom.map_det, hdetImpl v, map_one]
  · have h := hap hvv
    simp only [Matrix.map_apply]
    exact_mod_cast h
  · simp only [Matrix.map_apply]
    rw [show (((ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v) i j : ℤ) : 𝓞 L) : L) = ((ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v) i j : ℤ) : L) by
      push_cast; rfl, NumberField.house_intCast]
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196, toNNRealSubmodule] <;> norm_num
  · have h := hoff v
    simp only [Matrix.map_apply]
    exact_mod_cast h

theorem PairMemDomUpperData.existsNeZeroSubmodule (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G Ls l η : ℝ) (q₁ qYImpl : ℕ)
    [NeZero q₁] [NeZero qYImpl] (U : ℝ → ℝ≥0) (X : MixedSampleSpace → expIdentity w.D q₁) (Y : MixedSampleSpace → expIdentity w.D qYImpl)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ Ls → 2 ≤ Ls → Real.log S ≤ Ls → (∀ P ∈ ω.S, Real.log P ≤ Ls) →
    Ls ^ c ≤ S → 100 * Ls ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ qYImpl) →
    (qYImpl : ℝ) * S ^ 40 ≤ q₁ → IsUniformLocal (pairVariables X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : MixedSampleSpace → ZMod (P : ℕ), IsUniformLocal (pairVariables e₁ e₂) →
        hZImpl (P : ℕ) (fun i => ((toNNRealSubmodule i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.derivationInProof.indicatorIdentity P U fun o => e₁ o + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ o) 6 =
          l.toNNReal • (w.derivationInProof.indicatorIdentity P (f P) (fun o => e₁ o + 6 * e₂ o) ⊞₂
            w.derivationInProof.indicatorIdentity P (g P) (fun o => e₁ o + 2 * e₂ o))) →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U) β (fun _ => q₁) (l * Ls ^ c₀) (200 / S) →
    w.FamilyCondition ω S 1 (fun P => Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P)))
      (Sum.elim (fun _ => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o))
        (fun _ => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 2 * w.submoduleInProof_5 β Y o)))
      (l * Ls ^ c) (650 / S) := by
  refine ⟨c₀ + 41, ?_⟩
  intro w ω β S G Ls l η q₁ qYImpl _ _ U X Y f g hreg hAlgebraMapLeT hL2 hLogBound_40 hLogLeS hLc hBallMembership toBlocksInProof_2 hPowLeG_3 toNNRealInProof_30 hPInProof_4 hValueNonneg_21 hLe_61 hl2Impl errInProof_14
    hq₁ hPowBound_79 toNNRealInProof_31 hXY measurableSetInProof_34 extInProof hfg unitInProof_2
  obtain ⟨hSBound_3, hSLeSubmoduleCompletion, hLogLeS_2, hPowEqPowLePowRight⟩ := id hreg.1
  have hω : w.subalgebraInProof ω := hreg.2.1
  have hcSImpl : w.algebraMapInProof ≤ S := PairMemDomUpperData.UltrafilterFilterAtTopUniformOnData.algebraMapLeS w hreg
  have hdSImpl : (Fintype.card w.D : ℝ) ≤ S := PairMemDomUpperData.UltrafilterFilterAtTopUniformOnData.finrankLeNcard w hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hL1Impl : 1 ≤ Ls := by linarith
  have hSqrtEqMulSelfSqrt_2 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have hLipschitzOnWithIdentity : Ls ≤ S := by linarith
  have mvPolynomialInProof_11 : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have hPowEqLeSelfPow_19 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have hLogBound_44 : S ≤ l := hPowEqLeSelfPow_19.trans toBlocksInProof_2
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.expLeAdd
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have hLogLeL_2 : Real.log l ≤ Ls := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(errInProof_14 P₀ hP₀).2]
    exact (Real.log_le_log hAlgebraMapNeZero h1).trans (hLogLeS P₀ hP₀)
  have hLogIdentity_30 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (hLogLeS P hP).trans hLipschitzOnWithIdentity
  have hn3 : ∀ v : Fin 3, toNNRealSubmodule v ≤ 6 := by
    intro v; fin_cases v <;> simp [toNNRealSubmodule]
  have submoduleZMod_7 : ∀ P : Nat.Primes, ∃ E₆ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → IsUniformLocal (pairVariables E₆ E') ∧
      Indep E' (pairVariables (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o)) E₆) ∧
      eventProbability (fun o => E₆ o ≠ w.fractionRingAlgebraMap P 1 (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o) o)) +
        eventProbability (fun o => E' o ≠ w.fractionRingAlgebraMap P 1 (w.submoduleInProof_5 β Y o)) + 12 * Fintype.card w.D * (qYImpl : ℝ) / q₁ ≤ rankLeMinpoly S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have hSp : P ∈ w.submoduleAddSubmonoid := hω hP
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have hPosOfMulPosRightIdentity : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have relIndexInProof_2 : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have memComplSingletonIff : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have hPowEqBy_65 : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have hPowEqBy_42 : (P : ℕ) ^ 1 ≤ qYImpl := by
        have h1 := hPowBound_79 P hP
        have h2 : (P : ℝ) ≤ qYImpl := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨j, hj⟩ := w.existsIsUnit hSp β 1
      obtain ⟨univImage_39, A', hu, hi, h6Impl, h'⟩ := ZeroFreeHalfPlane.Field.zModBound_10 (w.linearIndependentMemSubmodule β) hXY (w.primesZMod P hSp 1)
        ⟨j, by rw [← w.spanIdentity_12 hSp]; exact hj⟩ hPowEqBy_65 hPowEqBy_42
      have hValuePos_41 : (0 : ℝ) < qYImpl := by
        have : (0 : ℕ) < qYImpl := Nat.pos_of_ne_zero (NeZero.ne qYImpl)
        exact_mod_cast this
      refine ⟨univImage_39, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at h6Impl h'
      simp only [← w.spanIdentity_12 hSp] at h6Impl h'
      exact addBound_280 hSBound_3 hPosOfMulPosRightIdentity hValuePos_41 h6Impl h' (hq₁ P hP) (hPowBound_79 P hP) toNNRealInProof_31 (by positivity) hdSImpl
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using submoduleZMod_7
  have hMonoIdentity_11 : MeasurableConditionCardCondition ω S 1 fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U :=
    ZeroFreeHalfPlane.PrimesRightInvTheory.primesGt (γ := fun _ => U) hS1 hS1 hLogIdentity_30 fun _ _ => ⟨measurableSetInProof_34, fun μ => by exact_mod_cast extInProof μ⟩
  have hlab : ∀ v : Fin 3, ∃ (y : w.W.M.F) (stepSub : Nat.Primes → ℝ),
      w.IsRat y (20 * √Ls * √(1 + Real.log (√Ls * S)) + 2) (l * Ls ^ c₀) ∧ (∀ P, 0 ≤ stepSub P) ∧
      ∑ P ∈ ω.S, ω.w P * stepSub P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ 1),
        w.SubmoduleCondition_2 P 1 (rankLeMinpoly S) E (fun _ => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => (((toNNRealSubmodule v : ℕ) : ℤ) : 𝓞 L) * w.submoduleInProof_5 β Y o)) →
        dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P 1 (fun (_ : Unit) => digitsInProof U) E) ≤ stepSub P := by
    intro v
    have hV := unitInProof_2 (fun _ => w.submoduleSubfieldZMod β X fun o => (((toNNRealSubmodule v : ℕ) : ℤ) : 𝓞 L) * w.submoduleInProof_5 β Y o)
      (ZeroFreeHalfPlane.PrimesRightInvTheory.singleSumEqSingleGt (PrimesRightInvTheory.zModInfty hXY _))
    have ht : w.lamInProof ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U)
        (fun _ => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => (((toNNRealSubmodule v : ℕ) : ℤ) : 𝓞 L) * w.submoduleInProof_5 β Y o)) :=
      PrimesRightInvTheory.lamInProof_22 hMonoIdentity_11 (fun _ => PrimesRightInvTheory.locGtMul hXY.1 _) fun P hP =>
        ⟨_, PrimesRightInvTheory.submoduleConditionGtZMod hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (toNNRealSubmodule v) (hn3 v)⟩
    have sqrtLog_7 : ∀ P ∈ ω.S, ∀ E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ 1), (IsUniformLocal fun o α => E α o) →
        radius (w.derivationInProof.lNeCard P 1 ((fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U) P) E) ≤ √Ls := by
      intro P hP E squarefreeInProof_10
      have h := w.derivationInProof.sqrtBound_2 P (errInProof_14 P hP).1 (fun _ => measurableCondition measurableSetInProof_34 ⟨1, extInProof⟩) (ϱ := 1)
        (fun _ μ _ => by simp [digitsInProof, extInProof μ]) squarefreeInProof_10
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (hLogLeS P hP)
    have hν : 1 ≤ √Ls := Real.one_le_sqrt.mpr hL1Impl
    have hPowBound_82 : √Ls ≤ S ^ 2 := by
      have h1 : √Ls ≤ Ls := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.inlConditionLeDist hreg ht he hν hPowBound_82 sqrtLog_7
  choose y stepSub hyR rEqZero hfe hfd using hlab
  obtain ⟨hMapInjectiveDistinct, hR'⟩ := ZeroFreeHalfPlane.ToNNRealInvRingEquivCongrTheory.sqrtLePow (S := S) hL2 hS1 hLogBound_40
  set R' : ℝ := 20 * √Ls * √(1 + Real.log (√Ls * S)) + 2 with resCoeff
  have uniformPoints_2 : ∀ v, w.IsRat (l.toNNReal • y v) (l * R') (l * (l * Ls ^ c₀)) := by
    intro v
    have h := IsRat.isRatInProof (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ hAlgebraMapNeZero.le] at h
  obtain ⟨hdetImpl, hap, hH, hoff⟩ := matrixCast_14 L
  obtain ⟨-, -, -, hp, -, hFinrankIdentity⟩ := ZeroFreeHalfPlane.PrimesRightInvTheory.matrixLeLog
  have hZeroLocusDistinct : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans hSLeSubmoduleCompletion
  have hScEqLeTrans : 100 ≤ G := by linarith
  have rangeConst : w.algebraMapInProof ≤ G := hcSImpl.trans hZeroLocusDistinct
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans hSLeSubmoduleCompletion)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have hLogLePow_17 : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have hltInProof : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) hAlgebraMapNeZero.le
    push_cast
    nlinarith
  have hLogEqBy_20 : Ls ^ c₀ ≤ l := (pow_le_pow_right₀ hL1Impl (by omega : c₀ ≤ c₀ + 41)).trans (hLc.trans hLogBound_44)
  have hB : ∑ _v : Fin 3, l * (l * Ls ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * Ls ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogEqBy_20 hAlgebraMapNeZero.le) hAlgebraMapNeZero.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have hG1Impl : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ hG1Impl (by norm_num)).trans hPowEqPowLePowRight
  obtain ⟨w₀, hw₀, hM⟩ := resLeSum w ω hScEqLeTrans hω rangeConst hδ hδ1
    (fun v => (ZeroFreeHalfPlane.PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)).map (Int.cast : ℤ → 𝓞 L)) hdetImpl hap hH hp hoff (by norm_num) hLogLePow_17 hFinrankIdentity
    uniformPoints_2 hρ hB hΛ
  have hyw : w.IsRat (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * Ls ^ (c₀ + 41)) := by
    have h := IsRat.isRatInProof hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (toNNRealLePow_6 hL2 hl2Impl hLogLeL_2 hMapInjectiveDistinct hR'
      (by linarith [w.cardPos, w.cardLeAlgebraMap]) hAlgebraMapLeT)⟩
  have nonnegativeInProof_9 := ZeroFreeHalfPlane.ToNNRealInvRingEquivCongrTheory.toNNRealLePow_4 (l := l) hSBound_3 hLipschitzOnWithIdentity (by linarith) hR'
  have hToNNReal_7 : ∀ τ, rankLeMinpoly S ≤ τ → ∀ P ∈ ω.S,
      w.SubmoduleCondition_2 P 1 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
        (Sum.elim (fun (_ : Unit) => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o))
          (fun (_ : Unit) => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 2 * w.submoduleInProof_5 β Y o))) := by
    intro τ hτ P hP
    have h := (PrimesRightInvTheory.submoduleConditionGtMul hXY (errInProof_14 P hP).1 (hω hP) (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat, Int.cast_ofNat] at h
    exact h
  have hst : MeasurableConditionCardCondition ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using hLogIdentity_30 P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact measurableCondition (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact measurableCondition (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, digitsInProof] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : w.lamInProof ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P)))
      (Sum.elim (fun (_ : Unit) => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o))
        (fun (_ : Unit) => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 2 * w.submoduleInProof_5 β Y o))) :=
    PrimesRightInvTheory.lamInProof_22 hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · simpa using PrimesRightInvTheory.locGtMul (β := β) hXY.1 6
      · simpa using PrimesRightInvTheory.locGtMul (β := β) hXY.1 2) fun P hP => ⟨_, hToNNReal_7 _ le_rfl P hP⟩
  have hLe_55 : rankLeMinpoly S ≤ 4 * rankLeMinpoly S := by
    have : 0 ≤ rankLeMinpoly S := by unfold rankLeMinpoly; positivity
    linarith
  have hgeImpl : ∑ P ∈ ω.S, ω.w P * ∑ v, stepSub v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * stepSub v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have finsuppSingle_53 : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := toBlocksInProof_2
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ hAlgebraMapNeZero]
    have h8Impl : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have h9Impl : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have aevalInProof_80 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P => dist (w.polynomialIdentity P (l⁻¹.toNNReal • w₀))
      (w.derivationInProof.lNeCard P 1 (Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))) ≤
        ∑ v, stepSub v P + S⁻¹ ^ 2 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hM le_rfl fun P hP hQ => ?_
    have h := ToNNRealInvRingEquivCongrTheory.distLeSum_2 w (hω hP) (errInProof_14 P hP).1 hl2Impl measurableSetInProof_34 extInProof (hfg P hP).1 (hfg P hP).2.1
      (hfg P hP).2.2.1 (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => stepSub v P)
      (fun v => hfd v P hP _ (PrimesRightInvTheory.submoduleConditionGtZMod hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (toNNRealSubmodule v) (hn3 v)))
      (hQ (hω hP))
    linarith
  have hfin := w.oneDivLeOneDivOfLeSqrtLog hreg ht hyw nonnegativeInProof_9
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
    (fun P hP => hToNNReal_7 _ hLe_55 P hP) (g := fun P => ∑ v, stepSub v P)
    (fun P => Finset.sum_nonneg fun v _ => rEqZero v P) he hgeImpl aevalInProof_80
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end ZeroFreeHalfPlane.Field.QuantitativeImpl
