module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.GaloisPrimeEstimates.ScaleParameters.PowLeAdd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

theorem PairMemDomUpperData.matrixEqCone {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b)
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    conePairing (w.derivationInProof.coneImpl P n a E) (w.derivationInProof.coneImpl P n b E) = Cone.cardEqT P n a b :=
  w.derivationInProof.matrixEqCone P h7 ha hb hE

theorem PairMemDomUpperData.AtTopMeasureCondition.existsSubmoduleZMod_2 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)
    {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q a)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n (sc.τ / 10) E (w.submoduleInProof_5 β X) := by
  have hPs : P ∈ w.submoduleAddSubmonoid := J.subalgebraInProof_10 hP
  obtain ⟨E, hE⟩ := zModLePow w hPs (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hpowImpl : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _
  have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hb := J.hat
  have hDistBound_10 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
    nlinarith [mul_le_mul_of_nonneg_right hd (hP0.trans hpowImpl)]
  push_cast
  rw [div_le_iff₀ hq]
  nlinarith

theorem PairMemDomUpperData.DigitsCondition.zModCondition {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {P : Nat.Primes}
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ} {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V V' : MixedSampleSpace → 𝓞 L}
    (h : w.DigitsCondition P n τ E V) (h' : eventProbability (fun o => V o ≠ V' o) ≤ τ') : w.DigitsCondition P n (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {o | E o ≠ w.fractionRingAlgebraMap P n (V' o)} ⊆ {o | E o ≠ w.fractionRingAlgebraMap P n (V o)} ∪ {o | V o ≠ V' o} := by
    intro o hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1, hc.2])
  have h2 : eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (V' o)) ≤
      eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (V o)) + eventProbability (fun o => V o ≠ V' o) := by
    unfold eventProbability
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem UltrafilterTendstoAtTopRepData.cardBound_106 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData)
    (hc : w.algebraMapInProof ≤ sc.T) :
    (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.algebraMapInProof * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.valuePos
  have hG : 100 ≤ sc.G := sc.tEqLeSelfPowLe.trans sc.maxBound
  have hG0Impl : 0 < sc.G := by linarith
  have hValueNonneg_23 := sc.ω.hValuePos_5
  have he1 := sc.oneDivLeOneDivOfLeLe
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have rangeConst : w.algebraMapInProof ≤ sc.G := hc.trans sc.maxBound
  have hDLeCard : (Fintype.card w.D : ℝ) ≤ sc.G := w.cardLeAlgebraMap.trans rangeConst
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith [w.cardLeAlgebraMap]
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have hOneLeMul_4 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    nlinarith
  have hPowIdentity_231 : (1920 : ℝ) ≤ (sc.G / sc.e) ^ 15 :=
    calc (1920 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ sc.G / sc.e := hr
      _ ≤ (sc.G / sc.e) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
  have hG2Impl : sc.G ^ 2 ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ hG0Impl.le hOneLeMul_4 2
  have heq : (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by
    rw [div_pow, div_pow, div_pow]
    field_simp
  have hkeyImpl : 1920 * sc.G ^ 5 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 1920 * sc.G ^ 5 = 1920 * sc.G ^ 2 * sc.G ^ 3 := by ring
      _ ≤ (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := heq
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.hPowBound
  rw [div_le_iff₀ (by positivity)]
  have memComplSingletonIff_4 : sc.G + sc.G + w.algebraMapInProof * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) =
      (2 * sc.G * sc.e + 18 * w.algebraMapInProof * sc.G ^ 2) / sc.e := by
    field_simp
    ring
  have hinImpl : 2 * sc.G * sc.e + 18 * w.algebraMapInProof * sc.G ^ 2 ≤ 2 * sc.G + 18 * sc.G ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right rangeConst (sq_nonneg sc.G)]
  have hN : (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.algebraMapInProof * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) ≤
      20 * sc.G ^ 4 / sc.e := by
    rw [memComplSingletonIff_4, mul_div_assoc', div_le_div_iff_of_pos_right he]
    have hpos : 0 ≤ 2 * sc.G * sc.e + 18 * w.algebraMapInProof * sc.G ^ 2 := by positivity
    calc (Fintype.card w.D : ℝ) * (2 * sc.G * sc.e + 18 * w.algebraMapInProof * sc.G ^ 2)
        ≤ sc.G * (2 * sc.G + 18 * sc.G ^ 3) := mul_le_mul hDLeCard hinImpl hpos hG0Impl.le
      _ ≤ 20 * sc.G ^ 4 := by nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 2 ≤ 4 by norm_num)]
  have h2 : 20 * sc.G ^ 4 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have hPowEqLeTrans_36 : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [hPowEqLeTrans_36, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem PairMemDomUpperData.distLeAdd_5 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData)
    {x x' : w.W.M.F} (hx : w.IsHomogeneousSubalgebraCondition x sc.G sc.G sc.e) (hx' : w.IsHomogeneousSubalgebraCondition x' sc.G sc.G sc.e) (hω : w.subalgebraInProof sc.ω)
    (hc : w.algebraMapInProof ≤ sc.T) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.EvalGtNcardCondition ε fun P => dist (w.polynomialIdentity P x) (w.polynomialIdentity P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.valuePos
  have he1 := sc.oneDivLeOneDivOfLeLe
  have hG : 100 ≤ sc.G := sc.tEqLeSelfPowLe.trans sc.maxBound
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.distLeSqrt hx hx' he hS hS hK0 sc.ω hω h
    (by linarith [UltrafilterTendstoAtTopRepData.cardBound_106 w sc hc])
  have h8Impl : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h8Impl] at key
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
