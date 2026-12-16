module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.ToEmbeddingMeanTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FullImpl

variable {h η : ℝ}

namespace CeilEqIffLtLogIffExpLtTheory

theorem valueEqZero_7 (hη : 0 < η) {k : ℤ} (h1 : 1.33 ≤ Real.exp (k * η)) (h2 : Real.exp ((k + 1) * η) ≤ 1.47) :
    0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) := by
  constructor
  · by_contra hk
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have : k * η ≤ 0 := by nlinarith
    have := Real.exp_le_one_iff.2 this
    norm_num at h1
    linarith
  · have hlt : (k + 1) * η < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith
    have hle : Real.log 2 / η ≤ (⌈Real.log 2 / η⌉₊ : ℝ) := Nat.le_ceil _
    have hk : (k : ℝ) + 1 < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have : (k : ℝ) < ((⌈Real.log 2 / η⌉₊ : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this

variable (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (kl hMap : ℕ)

theorem baseIffLog {i : ℕ} {μ : ℝ} :
    μ ∈ (Base.expMulPos h η hh hη existsCongr kl hMap).tendstoGtElimDistinct i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 + kl = i := by
  have e1 : h * Real.exp (-(kl * η)) * Real.exp (i * η) = h * Real.exp (((i : ℝ) - kl) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : h * Real.exp (-(kl * η)) * Real.exp ((i + 1) * η) = h * Real.exp (((i : ℝ) - kl + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Base.expMulPos, Set.mem_Ioc, e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    have hμ : 0 < μ := lt_trans (by positivity) h1
    refine ⟨hμ, ?_⟩
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 : ((i : ℝ) - kl) * η < Real.log (μ / h) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
      linarith
    have l2Impl : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
      linarith
    have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · rw [lt_div_iff₀ hη]
        linarith
      · rw [div_le_iff₀ hη]
        linarith
    omega
  · rintro ⟨hμ, hc⟩
    have hc' : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by omega
    rw [Int.ceil_eq_iff] at hc'
    push_cast at hc'
    obtain ⟨c1, c2⟩ := hc'
    rw [lt_div_iff₀ hη] at c1
    rw [div_le_iff₀ hη] at c2
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 := (Real.lt_log_iff_exp_lt hq).1 (by linarith : ((i : ℝ) - kl) * η < Real.log (μ / h))
    have l2Impl := (Real.log_le_iff_le_exp hq).1 (by linarith : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η)
    rw [lt_div_iff₀ hh] at l1
    rw [div_le_iff₀ hh] at l2Impl
    constructor <;> linarith

theorem baseEqZero (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ}
    (h0 : ∀ i ∈ S, μ ∉ (Base.expMulPos h η hh hη existsCongr kl hMap).tendstoGtElimDistinct i) :
    ∑ i ∈ S, F i * ((Base.expMulPos h η hh hη existsCongr kl hMap).tendstoGtElimDistinct i).indicator 1 μ = 0 := by
  classical
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Set.indicator_apply, if_neg (h0 i hi), mul_zero]

theorem baseIdentity_6 (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    (hn : ⌈Real.log (μ / h) / η⌉ - 1 + kl = n) :
    ∑ i ∈ S, F i * ((Base.expMulPos h η hh hη existsCongr kl hMap).tendstoGtElimDistinct i).indicator 1 μ = if n ∈ S then F n else 0 := by
  classical
  by_cases hnS : n ∈ S
  · rw [if_pos hnS, Finset.sum_eq_single n]
    · rw [Set.indicator_apply, if_pos ((baseIffLog hh hη existsCongr kl hMap).2 ⟨hμ, hn⟩), Pi.one_apply, mul_one]
    · intro i _ hinImpl
      rw [Set.indicator_apply, if_neg, mul_zero]
      intro hm
      have := ((baseIffLog hh hη existsCongr kl hMap).1 hm).2
      exact hinImpl (by omega)
    · intro h
      exact absurd hnS h
  · rw [if_neg hnS]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_apply, if_neg, mul_zero]
    intro hm
    have := ((baseIffLog hh hη existsCongr kl hMap).1 hm).2
    have hinImpl : i = n := by omega
    exact hnS (hinImpl ▸ hi)

end CeilEqIffLtLogIffExpLtTheory

theorem matrixLog_3 (hη : 0 < η) {m : ℕ} {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (MatrixInProof.matrixInProof_42 g).SubringLamCondition m 0 ⌈Real.log 2 / η⌉₊ := by
  have hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) :=
    fun k hk => CeilEqIffLtLogIffExpLtTheory.valueEqZero_7 hη (hg k hk).1 (hg k hk).2
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [MatrixInProof.matrixInProof_42]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [MatrixInProof.matrixInProof_42]
    split_ifs <;> simp
  · simp only [MatrixInProof.matrixInProof_42]
    rw [if_neg]
    have := hgm k
    omega
  · have hj : j < g k := by
      by_contra hc
      exact hNeInProof (by simp [MatrixInProof.matrixInProof_42, hc])
    exact hs k (by omega)

theorem matrixEqBase (hη : 0 < η) (kl : ℕ) {g : ℤ → ℕ}
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    MatrixInProof.matrixInProof_42 g = Base.matrixInProof_118 kl ⌈Real.log 2 / η⌉₊ (fun i : ℕ => g ((i : ℤ) - kl)) := by
  have hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) :=
    fun k hk => CeilEqIffLtLogIffExpLtTheory.valueEqZero_7 hη (hg k hk).1 (hg k hk).2
  funext j k
  simp only [MatrixInProof.matrixInProof_42, Base.matrixInProof_118]
  by_cases hj : j < g k
  · obtain ⟨h0, h1⟩ := hs k (by omega)
    have e : (((k + kl).toNat : ℕ) : ℤ) - kl = k := by omega
    rw [if_pos hj, if_pos ⟨by omega, by omega, by rw [e]; exact hj⟩]
  · rw [if_neg hj, if_neg]
    rintro ⟨h0, -, h2⟩
    have e : (((k + kl).toNat : ℕ) : ℤ) - kl = k := by omega
    rw [e] at h2
    exact hj h2

theorem baseEqOfApply (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (kl : ℕ) {g : ℤ → ℕ}
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (r l : ℕ) :
    rangeIndicator_3 (Base.expMulPos h η hh hη existsCongr kl ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - kl)) r l =
      (matrixInProof_103 r g l).of_applyInProof h η := by
  have hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) :=
    fun k hk => CeilEqIffLtLogIffExpLtTheory.valueEqZero_7 hη (hg k hk).1 (hg k hk).2
  have key : ∀ (P : Prop) [Decidable P] (c x : ℝ≥0), (if P then c • x else 0) = (if P then c else 0) * x := by
    intro P _ c x
    split_ifs <;> simp
  have hK : (Base.expMulPos h η hh hη existsCongr kl ⌈Real.log 2 / η⌉₊).K = kl + ⌈Real.log 2 / η⌉₊ := rfl
  funext j μ
  simp only [rangeIndicator_3, MatrixInProof.of_applyInProof, matrixInProof_103, key]
  rw [hK]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [CeilEqIffLtLogIffExpLtTheory.baseEqZero hh hη existsCongr kl _ _ _ fun i _ hm => by
        have := ((CeilEqIffLtLogIffExpLtTheory.baseIffLog hh hη existsCongr kl _).1 hm).2
        omega]
      rw [if_neg]
      intro hj
      have := (hs (⌈Real.log (μ / h) / η⌉ - 1) (by omega)).1
      omega
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [CeilEqIffLtLogIffExpLtTheory.baseIdentity_6 hh hη existsCongr kl _ _ _ hμ n hn]
      have e : ((n : ℕ) : ℤ) - kl = ⌈Real.log (μ / h) / η⌉ - 1 := by omega
      simp only [Finset.mem_range, e]
      by_cases h1 : n < kl + ⌈Real.log 2 / η⌉₊
      · rw [if_pos h1]
      · rw [if_neg h1, if_neg]
        intro hj
        have := (hs (⌈Real.log (μ / h) / η⌉ - 1) (by omega)).2
        omega
  · rw [if_neg hμ]
    exact CeilEqIffLtLogIffExpLtTheory.baseEqZero hh hη existsCongr kl _ _ _ fun i _ hm =>
      hμ ((CeilEqIffLtLogIffExpLtTheory.baseIffLog hh hη existsCongr kl _).1 hm).1

theorem iLtBase (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (kl : ℕ) {g : ℤ → ℕ}
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (i : ℕ)
    (hi : g ((i : ℤ) - kl) ≠ 0) :
    i < (Base.expMulPos h η hh hη existsCongr kl ⌈Real.log 2 / η⌉₊).K ∧
      (Base.expMulPos h η hh hη existsCongr kl ⌈Real.log 2 / η⌉₊).tendstoGtElimDistinct i ⊆ Set.Icc (3 * (2 / 5 * h)) (4 * (2 / 5 * h)) := by
  obtain ⟨h0, h1⟩ := CeilEqIffLtLogIffExpLtTheory.valueEqZero_7 hη (hg _ hi).1 (hg _ hi).2
  refine ⟨by show i < kl + ⌈Real.log 2 / η⌉₊; omega, ?_⟩
  intro μ hm
  obtain ⟨e1, e2⟩ := hg _ hi
  push_cast at e1 e2
  have q1Impl : h * Real.exp (-(kl * η)) * Real.exp (i * η) = h * Real.exp (((i : ℝ) - kl) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have q2Impl : h * Real.exp (-(kl * η)) * Real.exp ((i + 1) * η) = h * Real.exp (((i : ℝ) - kl + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Base.expMulPos, Set.mem_Ioc, q1Impl, q2Impl] at hm
  obtain ⟨m1, prodEqMul⟩ := hm
  have b1Impl := mul_le_mul_of_nonneg_left e1 hh.le
  have b2Impl := mul_le_mul_of_nonneg_left e2 hh.le
  constructor <;> nlinarith

end ArtinLSeries.RampProfiles.ToEmbeddingMeanTheory
