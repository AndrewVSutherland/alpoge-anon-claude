module
public import P.GaloisPrimeEstimates.ProfileRealization.HundredCoeNonneg
public import P.GaloisPrimeEstimates.ProfileRealization.Restrict
public import P.GaloisPrimeEstimates.TowerConstants.LamNeZeroCondition
public import P.GaloisPrimeEstimates.TentProfiles.PairIdentityMax
public import P.GaloisPrimeEstimates.TentProfiles.MaxEqLeftMaxLeMax

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

private theorem measurableMinLam (k : ℕ) (lam : ℝ) : Measurable (ZeroFreeHalfPlane.minLam k lam) :=
  (((measurable_const.min ((measurable_id.mul_const _).div_const _)).const_mul 2).sub_const 1).sub
    ((measurable_id.const_mul 2).div_const _)

private theorem minLamLeOne {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) :
    ZeroFreeHalfPlane.minLam k lam μ ≤ 1 := by
  unfold ZeroFreeHalfPlane.minLam
  rcases le_total 0 μ with hμ | hμ
  · have h1 : min 1 (μ * k / lam) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) hlam.le
    linarith
  · have h1 : min 1 (μ * k / lam) ≤ μ * k / lam := min_le_right _ _
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : μ * k ≤ μ * 1 := mul_le_mul_of_nonpos_left hk' hμ
    have h2 : μ * k / lam ≤ μ / lam := by
      rw [div_le_div_iff_of_pos_right hlam]
      linarith
    have h4 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

private theorem pairIdentityBound_4 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (D N m : ℕ) (μ : ℝ) :
    (ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k lam) (1 / (2 * D)) N m μ : ℝ) ≤ N / 4 := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  show ((MaxLeMaxAntitoneTheory.pairIdentity_3 (ZeroFreeHalfPlane.minLam k lam μ) (1 / (2 * D)) N m).toNNReal : ℝ) ≤ N / 4
  rw [Real.coe_toNNReal _ (MaxLeMaxAntitoneTheory.pairIdentityNonneg _ _ _ _)]
  exact MaxLeMaxAntitoneTheory.pairIdentityBound (minLamLeOne hk hlam μ) he N m

private theorem measurableConditionPairIdentity_3 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) {D n : ℕ}
    (hD : 1 ≤ D) (hDn : D ≤ n) (N : ℕ) : MeasurableCondition n (ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k lam) (1 / (2 * D)) N) := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  refine ⟨fun m => (MaxLeMaxAntitoneTheory.measurableGtPairIdentity (measurableMinLam k lam) _ N m).real_toNNReal,
    ⟨(N / 4 : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Real.toNNReal_le_toNNReal (MaxLeMaxAntitoneTheory.pairIdentityBound (minLamLeOne hk hlam μ) he N m)
  · exact Real.toNNReal_le_toNNReal (MaxLeMaxAntitoneTheory.antitonePairIdentity he N (Nat.le_succ m))
  · funext μ
    show (MaxLeMaxAntitoneTheory.pairIdentity_3 (ZeroFreeHalfPlane.minLam k lam μ) (1 / (2 * D)) N m).toNNReal = 0
    rw [MaxLeMaxAntitoneTheory.pairIdentityEqZero (minLamLeOne hk hlam μ) hD N (hDn.trans hm), Real.toNNReal_zero]

private theorem measurableCondition_32 (n : ℕ) : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem measurableCondition_23 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) :
    MeasurableCondition n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, hCone_17, hHouseEqBy⟩ := ha
  obtain ⟨hbmImpl, ⟨B, hB⟩, hCone_18, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (hbmImpl m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (hCone_17 m μ) (hCone_18 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, hHouseEqBy m hm, hbz m hm, add_zero]

private theorem measurableCondition_33 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) :
    MeasurableCondition n (t • a) := by
  obtain ⟨ham, ⟨A, hA⟩, hCone_17, hHouseEqBy⟩ := ha
  refine ⟨fun m => (ham m).const_smul t, ⟨t * A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hA m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · exact mul_le_mul_of_nonneg_left (hCone_17 m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · rw [Pi.smul_apply, hHouseEqBy m hm, _root_.smul_zero]

private theorem measurableConditionMembership_2 {n : ℕ} (s : Finset ℕ) {a : ℕ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ B ∈ s, MeasurableCondition n (a B)) : MeasurableCondition n (∑ B ∈ s, a B) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact measurableCondition_32 n
  | insert B s hB ih =>
    rw [Finset.sum_insert hB]
    exact measurableCondition_23 (ha B (Finset.mem_insert_self B s))
      (ih fun B' hB' => ha B' (Finset.mem_insert_of_mem hB'))

private theorem primesGt_3 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {r : ℕ → ℝ → ℝ≥0} (hr : MeasurableCondition n r)
    (hrS : ∀ m μ, (r m μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    MeasurableConditionCardCondition ω S n (fun (_ : Nat.Primes) (_ : Unit) => r) :=
  ⟨fun _ _ => ⟨fun _ => hr, fun _ => hrS⟩, by simpa using hS, hn⟩

private theorem logLeS_3 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L}
    {ω : TotalDegreeRegularCondition} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S) (hq : w.MatrixPosCardBitsData ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  have realInProof_31 : 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (hq ()).2 P hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (by linarith) n
  have h4 : (1 : ℝ) ≤ 4 * S ^ 20 := by
    have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hpos.le
  have h1 : (P : ℝ) ^ n ≤ q := by linarith
  have hLogIdentity_15 : (Fintype.card w.D : ℝ) * Real.log (q : ℝ) ≤ S := (hq ()).1
  have hq1Impl : (1 : ℝ) ≤ q := (one_le_pow₀ hP1).trans h1
  have hLogNonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1Impl
  have hNeInProof : Nonempty w.D := Module.Basis.index_nonempty w.ω
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast Fintype.card_pos_iff.mpr hNeInProof
  have hlq : Real.log (q : ℝ) ≤ S := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := (Real.log_pow _ _).symm
    _ ≤ Real.log q := Real.log_le_log hpos h1
    _ ≤ S := hlq

theorem cardLeSqrt (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : LamNeZeroCondition L) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G Ls z : ℝ)
    (Y n k q : ℕ) [NeZero q] (s : Finset ℕ) (lam : ℕ → ℝ) (D N : ℕ → ℕ) (wt : ℕ → ℝ≥0),
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ Ls → w.SubalgebraIdealCondition ω Y (S ^ c)⁻¹ → 2 ≤ Ls → Real.log S ≤ Ls → Real.log G ≤ Ls →
    Real.log Y ≤ Ls → (n : ℝ) ≤ Real.sqrt S → S ^ c ≤ k → w.MatrixPosCardBitsData ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S → (s.card : ℝ) ≤ S →
    (∀ B ∈ s, 2 ≤ D B ∧ 2 * D B + 5 ≤ n ∧ (N B : ℝ) ≤ Real.sqrt S ∧ ((k : ℝ) * S) ^ c ≤ lam B / k ∧
      lam B ^ c ≤ Y ∧ lam B ^ 3 ≤ G ∧ (wt B : ℝ) ≤ S ∧ wt B * (10 * N B / S) ≤ 1 / 2 ∧
      N B * lam B * z * Ls ^ c ≤ G) →
    ∑ B ∈ s, (wt B : ℝ) * N B ≤ S →
    ∑ B ∈ s, wt B * (N B * lam B * z * Ls ^ c) ≤ G →
    w.SrcCompatAevalIffTgtData ω S n
      (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (∑ B ∈ s, wt B * (N B * lam B * z * Ls ^ c) + S ^ 30)
      (∑ B ∈ s, (wt B * (10 * N B / S) + 1 / S) + 1 / S) := by
  obtain ⟨c, hc⟩ := hR
  refine ⟨c, ?_⟩
  intro w ω β S G Ls z Y n k q _ s lam D N wt hreg hAlgebraMapLeT consValFinOne hL hBallMembership monicInProof_37 hLogBound_48 hn hk hq hz hZcLeLog_2 hCoeffMemS hs hB hSumBoundLePow
    hExteriorPowerMembership
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hk1Impl : 1 ≤ k := by
    have : (1 : ℝ) ≤ S ^ c := one_le_pow₀ hS1
    exact_mod_cast this.trans hk
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk1Impl
  have hlam : ∀ B ∈ s, 0 < lam B := fun B hBs =>
    (div_pos_iff_of_pos_right hk0Impl).mp (lt_of_lt_of_le (pow_pos (mul_pos hk0Impl hS0) c) (hB B hBs).2.2.2.1)
  have hnl := logLeS_3 hS1 hq
  have hsq : (10 : ℝ) ≤ Real.sqrt S := by
    nlinarith [Real.sqrt_nonneg S, Real.mul_self_sqrt hS0.le]
  have hMulIdentity_50 : ∀ B ∈ s, 10 * (N B : ℝ) ≤ S := fun B hBs => by
    have h := mul_le_mul hsq (hB B hBs).2.2.1 (Nat.cast_nonneg _) (Real.sqrt_nonneg S)
    rw [Real.mul_self_sqrt hS0.le] at h
    exact h
  have hinv : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hst : ∀ B ∈ s, MeasurableCondition n (ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (lam B)) (1 / (2 * D B)) (N B)) :=
    fun B hBs => measurableConditionPairIdentity_3 hk1Impl (hlam B hBs) (by have := (hB B hBs).1; omega)
      (by have := (hB B hBs).2.1; omega) (N B)
  have hPairIdentityIdentity_2 : ∀ B ∈ s, ∀ m μ,
      (ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (lam B)) (1 / (2 * D B)) (N B) m μ : ℝ) ≤ N B := fun B hBs m μ => by
    have h := pairIdentityBound_4 hk1Impl (hlam B hBs) (D B) (N B) m μ
    have : (0 : ℝ) ≤ N B := Nat.cast_nonneg _
    linarith
  have hNBound_6 : ∀ B ∈ s, (wt B : ℝ) * N B ≤ S := fun B hBs =>
    (Finset.single_le_sum (f := fun B => (wt B : ℝ) * N B)
      (fun i _ => mul_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _)) hBs).trans hSumBoundLePow
  have hPrimesGt_4 : ∀ B ∈ s, MeasurableConditionCardCondition ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (lam B)) (1 / (2 * D B)) (N B)) := by
    intro B hBs
    refine primesGt_3 (measurableCondition_33 (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left (hPairIdentityIdentity_2 B hBs m μ) (NNReal.coe_nonneg _)).trans (hNBound_6 B hBs)
  have htermImpl : ∀ B ∈ s, w.SrcCompatAevalIffTgtData ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (wt B * (N B * lam B * z * Ls ^ c)) (wt B * (10 * N B / S) + 1 / S) := by
    intro B hBs
    obtain ⟨hD, hDn, hN, existsDenCast, hLLeY, hPowLeG_3, hwS, hwe, hMulBound_25⟩ := hB B hBs
    have h1 := hc w ω β S G Ls z (lam B) Y n (D B) (N B) k q hreg hAlgebraMapLeT consValFinOne hL hBallMembership monicInProof_37 hLogBound_48 hD hDn hn hN hk
      existsDenCast hLLeY hPowLeG_3 hq hz hZcLeLog_2 hCoeffMemS
    have ha : MeasurableConditionCardCondition ω S n
        (fun (_ : Nat.Primes) (_ : Unit) => ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (lam B)) (1 / (2 * D B)) (N B)) :=
      primesGt_3 (hst B hBs) (fun m μ => by linarith [hPairIdentityIdentity_2 B hBs m μ, hMulIdentity_50 B hBs]) hS1 hnl
    have hca : MeasurableConditionCardCondition ω S n (wt B • fun (_ : Nat.Primes) (_ : Unit) =>
        ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (lam B)) (1 / (2 * D B)) (N B)) :=
      hPrimesGt_4 B hBs
    have he : 10 * (N B : ℝ) / S ≤ 1 := by
      rw [div_le_one hS0]
      exact hMulIdentity_50 B hBs
    exact ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SrcCompatAevalIffTgtData.smul hreg ha hwS hca hq hMulBound_25 he (by linarith) h1
  have heq : (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (lam B)) (1 / (2 * D B)) (N B)) =
      fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (lam B)) (1 / (2 * D B)) (N B) := by
    funext P α
    simp only [Finset.sum_apply]
  have hPrimesGt_5 : MeasurableConditionCardCondition ω S n (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (lam B)) (1 / (2 * D B)) (N B)) := by
    rw [heq]
    refine primesGt_3
      (measurableConditionMembership_2 s fun B hBs => measurableCondition_33 (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Finset.sum_apply, Finset.sum_apply, NNReal.coe_sum]
    refine le_trans (Finset.sum_le_sum fun B hBs => ?_) hSumBoundLePow
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (hPairIdentityIdentity_2 B hBs m μ) (NNReal.coe_nonneg _)
  have hbasisApply : ∀ B ∈ s, (wt B : ℝ) * (N B * lam B * z * Ls ^ c) ≤ G := fun B hBs => by
    have hz0Impl : 0 ≤ z := by linarith
    have hL0Impl : 0 ≤ Ls ^ c := pow_nonneg (by linarith) c
    exact (Finset.single_le_sum (f := fun B => (wt B : ℝ) * (N B * lam B * z * Ls ^ c))
      (fun i hi => mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (hlam i hi).le) hz0Impl) hL0Impl)) hBs).trans hExteriorPowerMembership
  have hsum := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SrcCompatAevalIffTgtData.mprInProof hreg s hs (β := β)
    (a := fun B => fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (lam B)) (1 / (2 * D B)) (N B))
    (B := fun B => (wt B : ℝ) * (N B * lam B * z * Ls ^ c)) (e := fun B => wt B * (10 * N B / S) + 1 / S)
    hPrimesGt_4 hPrimesGt_5 hq hbasisApply hExteriorPowerMembership (fun B hBs => by linarith [(hB B hBs).2.2.2.2.2.2.2.1]) htermImpl
  rw [← heq]
  exact hsum

end ZeroFreeHalfPlane.Field.QuantitativeImpl
