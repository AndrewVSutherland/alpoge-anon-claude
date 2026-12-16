module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd3
public import P.LogMeasureWeights.WeightFamilyBounds.SpanRangeLePow
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SqrtBound
public import P.GaloisPrimeEstimates.TruncatedTowers.CoefficientNormPowLePowRight
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.HZSqrtPosTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_804 (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m Q : ℕ} {a : MeasurableBddAboveCarrier L}
    (ha : lamInProof w sc c B m a) (hQ : IntegralIdentityLogCondition w sc m Q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / sc.T := by
  obtain ⟨-, -, g, ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, hPowBound_72, hLoBound_3, -⟩ := hW
  have hT := sc.tEqLeSelfPowLe
  have hτ := sc.valuePos_2
  have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := isPreconnectedInProof_12.trans hPowBound_72
  have hExpPosIdentity : 0 < g.β := by linarith
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ hBaseIdentity_4 (by omega)).trans hLoBound_3
  have hMulEqBy_15 : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left hArithmeticActionMemSubmodule hExpPosIdentity.le
    rwa [mul_inv_cancel₀ hExpPosIdentity.ne'] at this
  obtain ⟨-, hPY⟩ := sc.existsComputableEffectiveCase P hP
  have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have hSubringGtMvPolynomial : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0.le hPY m
  have hY0Impl : 0 < sc.Y ^ m := (pow_pos hP0 m).trans_le hSubringGtMvPolynomial
  have hPowBound_79 : sc.Y ^ m * sc.lo ≤ Q := hQ.1
  have hLoNonneg_2 : 0 < sc.lo := by linarith
  have hAevalGtElim : (0 : ℝ) < Q := lt_of_lt_of_le (mul_pos hY0Impl hLoNonneg_2) hPowBound_79
  rw [div_le_div_iff₀ hAevalGtElim (by linarith), Nat.cast_pow]
  calc ((P : ℕ) : ℝ) ^ m * sc.T ≤ sc.Y ^ m * sc.T := mul_le_mul_of_nonneg_right hSubringGtMvPolynomial (by linarith)
    _ ≤ sc.Y ^ m * (sc.T * (g.β * sc.τ)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hMulEqBy_15) hY0Impl.le
    _ = sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    _ ≤ sc.τ * (sc.Y ^ m * sc.lo) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo hY0Impl.le) hτ.le
    _ ≤ sc.τ * Q := mul_le_mul_of_nonneg_left hPowBound_79 hτ.le

theorem derivationLeSqrt (w : PairMemDomUpperData L) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    (ha1Impl : ∀ j μ, a j μ ≤ 1) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    radius (w.derivationInProof.coneImpl P n a E) ≤ Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    rw [← Real.sqrt_sq (valueNonneg (w.derivationInProof.coneImpl P n a E)), ← matrixEqPow, w.matrixEqCone P h7 ha ha hE]
    refine Real.sqrt_le_sqrt ?_
    have h := logBound_237 (p := (P : ℕ)) (n := n) (B := 1) zero_le_one (a := a)
      (fun j μ => by exact_mod_cast ha1Impl j μ)
    simpa using h
  · have h0 : w.derivationInProof.coneImpl P n a E = 0 := by
      unfold ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl
      rw [dif_neg h7]
    rw [h0]
    show dist (0 : (w.A.res P).M.F) 0 ≤ _
    rw [dist_self]
    exact Real.sqrt_nonneg _

theorem spanLeCard (w : PairMemDomUpperData L) (P : Nat.Primes) {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (a : ν → ℕ → ℝ → ℝ≥0) (ha : ∀ i, MeasurableCondition n (a i)) (ha1Impl : ∀ i j μ, a i j μ ≤ 1)
    (E : ν → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun o i => E i o) :
    radius (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n (a i) (E i)) ≤
      Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  refine (FrobeniusPrimeWitnesses.CardCoeSetEqSumMapToListTheory.spanLeSum _ _).trans ?_
  calc ∑ i ∈ Finset.univ, radius (w.derivationInProof.coneImpl P n (a i) (E i))
      ≤ ∑ _i ∈ (Finset.univ : Finset ν), Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => derivationLeSqrt w P (ha i) (ha1Impl i) (evalAddMonoidHomZMod hE i)
    _ = Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by simp

theorem distLeSqrt_7 (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) {Γ : Type} [Fintype Γ] {Z Z' : MixedSampleSpace → Γ} (hZImpl : Loc Z)
    (hZ' : Loc Z') {δ : ℝ} (hδ : eventProbability (fun o => Z o ≠ Z' o) ≤ δ) (hMulBound_50 : δ ≤ sc.T * sc.τ)
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ 2) :
    dist (entropyFiltration w.W Z) (entropyFiltration w.W Z') ≤ 4 * sc.e / Real.sqrt sc.T := by
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have he1 : sc.e ≤ 1 / sc.T := sc.addLeLog
  have hτ := sc.hPowBound_2
  have hT0Impl : 0 < sc.T := by linarith
  have hsTImpl : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 hT0Impl
  have hsq : Real.sqrt sc.T ^ 2 = sc.T := Real.sq_sqrt hT0Impl.le
  have hValueNonneg : 0 ≤ δ := (AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _).trans hδ
  have hE1Bound : sc.e ≤ 1 := he1.trans (by rw [div_le_one hT0Impl]; linarith)
  have hee : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have h2 : sc.e ^ 2 ≤ 1 := pow_le_one₀ he.le hE1Bound
    nlinarith [mul_nonneg (sq_nonneg sc.e) (sub_nonneg.2 h2)]
  have hδ1 : δ ≤ sc.e ^ 4 / sc.T ^ 3 := by
    calc δ ≤ sc.T * sc.τ := hMulBound_50
      _ ≤ sc.T * (sc.e / sc.T) ^ 4 := mul_le_mul_of_nonneg_left hτ hT0Impl.le
      _ = sc.e ^ 4 / sc.T ^ 3 := by field_simp
  have hu2 : (sc.e / Real.sqrt sc.T) ^ 2 = sc.e ^ 2 / sc.T := by rw [div_pow, hsq]
  have hPowIdentity_10 : (sc.e / Real.sqrt sc.T) ^ 4 = sc.e ^ 4 / sc.T ^ 2 := by
    rw [show (sc.e / Real.sqrt sc.T) ^ 4 = ((sc.e / Real.sqrt sc.T) ^ 2) ^ 2 by ring, hu2, div_pow]
    ring
  have hPowEqPowLePowRight_50 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hx : δ ≤ (sc.e / Real.sqrt sc.T) ^ 4 := by
    rw [hPowIdentity_10]
    exact hδ1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hPowEqPowLePowRight_50)
  have hxTImpl : δ * sc.T ^ 2 ≤ (sc.e / Real.sqrt sc.T) ^ 2 := by
    rw [hu2]
    calc δ * sc.T ^ 2 ≤ sc.e ^ 4 / sc.T ^ 3 * sc.T ^ 2 := mul_le_mul_of_nonneg_right hδ1 (by positivity)
      _ = sc.e ^ 4 / sc.T := by field_simp
      _ ≤ sc.e ^ 2 / sc.T := div_le_div_of_nonneg_right hee hT0Impl.le
  have h12 : δ ≤ 1 / 2 := by
    have : sc.e ^ 4 / sc.T ^ 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le hE1Bound
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3]
    linarith
  have hf := distLeMul_3 w.W hZImpl hZ' hδ h12 hΓ
  have hfaImpl := NegMulLogDefBinEntropyEqNegMulLogTheory.mulBoundInProof_51 hValueNonneg (by positivity) h12 hx hxTImpl
  calc dist (entropyFiltration w.W Z) (entropyFiltration w.W Z') ≤ 2 * binEntropyBound δ (sc.T ^ 2) := hf
    _ ≤ 2 * (2 * (sc.e / Real.sqrt sc.T)) := by linarith
    _ = 4 * sc.e / Real.sqrt sc.T := by ring

theorem addGtSubmodule_2 (w : PairMemDomUpperData L) {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε δ : ℝ} {q₁ q₂ : ℕ}
    {E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : ν → MixedSampleSpace → expIdentity w.D q₁} {V' : ν → MixedSampleSpace → expIdentity w.D q₂}
    (h : w.ScCondition P n ε E fun k => w.submoduleInProof_5 1 (V' k))
    (hδ : eventProbability (fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ≤ δ) :
    w.ScCondition P n (ε + δ) E fun k => w.submoduleInProof_5 1 (V k) := by
  refine ⟨h.1, fun α τ' => ?_⟩
  refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun o => E (α, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (V' α) o))
    (C := fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ?_).trans (add_le_add (h.2 α τ') hδ)
  intro o hB hC
  push_neg at hB hC
  have hvImpl : w.submoduleInProof_5 1 (V α) o = w.submoduleInProof_5 1 (V' α) o := by
    show ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (V α o) = ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (V' α o)
    simp only [ZeroFreeHalfPlane.Field.lieLeNorm, hC α]
  show ¬(E (α, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (V α) o))
  rw [hvImpl, hB]
  exact fun h' => h' rfl

theorem orderLeAbcStatement {T k d c : ℝ} (hT : 100 ≤ T) (hk1Impl : 1 ≤ k) (hPowLeT_2 : k ^ 4 ≤ T) (hd1Impl : 1 ≤ d) (hdc : d ≤ c)
    (hAlgebraMapLeT : c ^ 10 ≤ T) : 8 * k * d ≤ T := by
  have hT0Impl : 0 < T := by linarith
  have hc1 : 1 ≤ c := hd1Impl.trans hdc
  have hc4Impl : c ^ 4 ≤ T := (pow_le_pow_right₀ hc1 (by norm_num)).trans hAlgebraMapLeT
  have distInProof_14 : d ^ 4 ≤ T := (pow_le_pow_left₀ (by linarith) hdc 4).trans hc4Impl
  have hT2Impl : (4096 : ℝ) ≤ T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
  have h4 : (8 * k * d) ^ 4 ≤ T ^ 4 := by
    calc (8 * k * d) ^ 4 = 4096 * (k ^ 4 * d ^ 4) := by ring
      _ ≤ 4096 * (T * T) := by gcongr
      _ = 4096 * T ^ 2 := by ring
      _ ≤ T ^ 2 * T ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) hT0Impl.le (by norm_num)).1 h4

theorem distBound_202 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (a b y y' : X)
    (h : a ⊞₂ y' = b ⊞₂ y') : dist (a ⊞₂ y) (b ⊞₂ y) ≤ 2 * dist y y' := by
  have h1 : dist (a ⊞₂ y) (a ⊞₂ y') ≤ dist y y' := by simpa using distBound a y a y'
  have h2 : dist (b ⊞₂ y') (b ⊞₂ y) ≤ dist y y' := by
    have := distBound b y' b y
    rw [dist_self, zero_add, dist_comm y' y] at this
    exact this
  calc dist (a ⊞₂ y) (b ⊞₂ y) ≤ dist (a ⊞₂ y) (a ⊞₂ y') + dist (a ⊞₂ y') (b ⊞₂ y) := dist_triangle _ _ _
    _ = dist (a ⊞₂ y) (a ⊞₂ y') + dist (b ⊞₂ y') (b ⊞₂ y) := by rw [h]
    _ ≤ 2 * dist y y' := by linarith

theorem matrixDist_3 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (a y y' : X) (h : conePairing a y' = 0) :
    |conePairing a y| ≤ radius a * dist y y' := by
  have := matrixLeDist_2 a y y'
  rwa [h, sub_zero] at this

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.HZSqrtPosTheory
