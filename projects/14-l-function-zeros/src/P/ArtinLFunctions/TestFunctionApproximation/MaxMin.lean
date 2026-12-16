module

public import P.ArtinLFunctions.TestFunctionApproximation.RangeTarget

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory.LeFloorFloorEqIffTheory

open MeasureTheory

namespace CeilLeFloorAddOneEdistDistTheory

theorem eVariationOnLeENNReal_7 {f M₁ M₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hf : ∀ u, f u = M₁ u - M₂ u)
    (h₁ : Monotone M₁) (h₂ : Monotone M₂) (hValueNonneg_60 : ∀ u, 0 ≤ M₁ u) (hLe_153 : ∀ u, M₁ u ≤ B₁)
    (hValueNonneg_76 : ∀ u, 0 ≤ M₂ u) (hLe_136 : ∀ u, M₂ u ≤ B₂) :
    eVariationOn f Set.univ ≤ ENNReal.ofReal (B₁ + B₂) := by
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
  have hMvPolynomialEqK : ∀ i, 0 ≤ (M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)) := by
    intro i
    have a1 := h₁ (hu (Nat.le_succ i))
    have a2 := h₂ (hu (Nat.le_succ i))
    linarith
  have htermImpl : ∀ i, edist (f (u (i + 1))) (f (u i)) ≤
      ENNReal.ofReal ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i))) := by
    intro i
    have a1 := h₁ (hu (Nat.le_succ i))
    have a2 := h₂ (hu (Nat.le_succ i))
    rw [edist_dist, Real.dist_eq, hf, hf]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    constructor <;> linarith
  have e1 := Finset.sum_range_sub (fun i => M₁ (u i)) n
  have e2 := Finset.sum_range_sub (fun i => M₂ (u i)) n
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n,
          ENNReal.ofReal ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i))) :=
        Finset.sum_le_sum fun i _ => htermImpl i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
          ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => hMvPolynomialEqK i).symm
    _ ≤ ENNReal.ofReal (B₁ + B₂) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_add_distrib, e1, e2]
        linarith [hValueNonneg_60 (u 0), hLe_153 (u n), hValueNonneg_76 (u 0), hLe_136 (u n)]

noncomputable def polynomialIdentity_2 (T u : ℝ) : ℝ := if T ≤ u then 1 else 0

noncomputable def maxMin_6 (η T u : ℝ) : ℝ :=
  if u < T then 0 else if u < T + η then 1 - Real.exp (-((u - T) / 2)) else 1 - Real.exp (-(η / 2))

theorem monotonePolynomialIdentity (T : ℝ) : Monotone (polynomialIdentity_2 T) := by
  intro x y hxy
  unfold polynomialIdentity_2
  split_ifs <;> first | (exfalso; linarith) | norm_num

theorem polynomialIdentityNonneg (T u : ℝ) : 0 ≤ polynomialIdentity_2 T u := by
  unfold polynomialIdentity_2
  split_ifs <;> norm_num

theorem polynomialIdentityLeOne_2 (T u : ℝ) : polynomialIdentity_2 T u ≤ 1 := by
  unfold polynomialIdentity_2
  split_ifs <;> norm_num

theorem monotoneMaxMin {η : ℝ} (hη : 0 ≤ η) (T : ℝ) : Monotone (maxMin_6 η T) := by
  intro x y hxy
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold maxMin_6
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((y - T) / 2) ≤ 0 by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((x - T) / 2) by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -((y - T) / 2) ≤ -((x - T) / 2) by linarith); linarith)

theorem maxMinNonneg_2 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : 0 ≤ maxMin_6 η T u := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold maxMin_6
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((u - T) / 2) ≤ 0 by linarith); linarith)

theorem lamBound_29 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : maxMin_6 η T u ≤ 1 - Real.exp (-(η / 2)) := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold maxMin_6
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((u - T) / 2) by linarith); linarith)

theorem expEqPolynomialIdentity {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) :
    Real.exp (-((u - T) / 2)) * (if T ≤ u ∧ u < T + η then 1 else 0) =
      polynomialIdentity_2 T u - maxMin_6 η T u - Real.exp (-(η / 2)) * polynomialIdentity_2 (T + η) u := by
  unfold polynomialIdentity_2 maxMin_6
  by_cases h1 : u < T
  · rw [if_neg (fun h => absurd h.1 (not_le.mpr h1)), if_neg (not_le.mpr h1), if_pos h1,
      if_neg (show ¬ T + η ≤ u by intro h; linarith)]
    ring
  · by_cases h2 : u < T + η
    · rw [if_pos ⟨not_lt.mp h1, h2⟩, if_pos (not_lt.mp h1), if_neg h1, if_pos h2,
        if_neg (not_le.mpr h2)]
      ring
    · rw [if_neg (fun h => h2 h.2), if_pos (not_lt.mp h1), if_neg h1, if_neg h2,
        if_pos (not_lt.mp h2)]
      ring

theorem icoEqSub_3 {g : ℕ → ℝ} {m n : ℕ} (h : m ≤ n) :
    ∑ s ∈ Finset.Ico m n, (g s - g (s + 1)) = g m - g n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    ring

theorem polyEqRange_2 {η : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} {N : ℕ} (hN : ∀ k, N ≤ k → ψ k = 0)
    (s : ℕ) (u : ℝ) :
    polyInProof η ψ s u = ∑ k ∈ Finset.range N, ψ k *
      (if ((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η then 1 else 0) := by
  unfold polyInProof
  by_cases hs : (s : ℝ) * η ≤ u
  · rw [if_pos hs]
    have hx : 0 ≤ (u - s * η) / η := div_nonneg (by linarith) hη.le
    have hiff : ∀ k : ℕ, (((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η) ↔
        k = ⌊(u - s * η) / η⌋₊ := by
      intro k
      rw [eq_comm, Nat.floor_eq_iff hx, le_div_iff₀ hη, div_lt_iff₀ hη]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact hN _ (not_lt.mp hk)
  · rw [if_neg hs]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    · ring
    rintro ⟨h1, -⟩
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact hs (le_trans (by nlinarith) h1)

theorem icoIdentity_11 {η β a Δ : ℝ} (hη : 0 < η) (hLe_63 : η ≤ β) (hMulBound_40 : 4 * β ≤ Δ)
    (ha : 0 ≤ a) :
    rangeFilter_9 η β a Δ = Finset.Ico ⌈a / η⌉₊ (⌊(a + Δ - β - η) / η⌋₊ + 1) := by
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  ext s
  simp only [rangeFilter_9, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hη).mpr h1),
      Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hη).mpr (by linarith)))⟩
  · rintro ⟨h1, h2⟩
    have h1Impl : a ≤ (s : ℝ) * η := (div_le_iff₀ hη).mp (Nat.ceil_le.mp h1)
    have h2' : (s : ℝ) ≤ (a + Δ - β - η) / η := (Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp h2)
    rw [le_div_iff₀ hη] at h2'
    have h3 : (s : ℝ) ≤ (a + Δ) / η := by
      rw [le_div_iff₀ hη]
      linarith
    exact ⟨Nat.lt_succ_of_le (Nat.cast_le.mp (h3.trans (Nat.le_ceil _))), h1Impl, by linarith⟩

end CeilLeFloorAddOneEdistDistTheory

open CeilLeFloorAddOneEdistDistTheory in
theorem eVariationOnLeENNReal_4 {η β a Δ : ℝ} (hη : 0 < η) (hLe_63 : η ≤ β) (hMulBound_40 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (finsuppSingle_54 : ∀ k, 0 ≤ ψ k)
    (naturalInProof_69 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    eVariationOn (expRangeFilter η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * rangeInProof_16 η β ψ) := by
  set N := ⌊β / η⌋₊ + 1 with hXIdentity_2
  have hN : ∀ k, N ≤ k → ψ k = 0 := by
    intro k hk
    apply naturalInProof_69
    have h1 : β / η < (N : ℝ) := by
      rw [hXIdentity_2, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have h2 : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    rw [div_lt_iff₀ hη] at h1
    nlinarith
  set s0 := ⌈a / η⌉₊ with hs0
  set s2 := ⌊(a + Δ - β - η) / η⌋₊ + 1 with hs2Impl
  set S := rangeFilter_9 η β a Δ with hSdef
  have hS : S = Finset.Ico s0 s2 := icoIdentity_11 hη hLe_63 hMulBound_40 ha
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  have hSmallIdentity_3 : s0 ≤ s2 := by
    refine (Nat.ceil_le_floor_add_one _).trans (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  have hCardEqBy_89 : (S.card : ℝ) * η ≤ Δ := by
    rw [hS, Nat.card_Ico, Nat.cast_sub hSmallIdentity_3]
    have e1 : (⌊(a + Δ - β - η) / η⌋₊ : ℝ) * η ≤ a + Δ - β - η := by
      have := Nat.floor_le hx
      rwa [le_div_iff₀ hη] at this
    have e2 : a ≤ (s0 : ℝ) * η := by
      have := Nat.le_ceil (a / η)
      rwa [div_le_iff₀ hη] at this
    rw [hs2Impl, Nat.cast_add, Nat.cast_one]
    nlinarith
  set q := Real.exp (-(η / 2)) with rangePolynomial_2
  have hq1Impl : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq2Impl : 1 - q ≤ η / 2 := by linarith [Real.add_one_le_exp (-(η / 2))]
  have hqS : (1 - q) * S.card ≤ 1 := by
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = ψ k * Real.exp (-((k : ℝ) * η / 2)) := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ k, 0 ≤ c k := fun k => by rw [hc]; exact mul_nonneg (finsuppSingle_54 k) (Real.exp_pos _).le
  have hConstantCoeffEqRescale : ∀ k, c k ≤ ψ k := fun k => by
    rw [hc]
    have : Real.exp (-((k : ℝ) * η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith)
    nlinarith [finsuppSingle_54 k]
  obtain ⟨M₁, hM₁⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (polynomialIdentity_2 (((s0 : ℝ) + k) * η) u + (1 - q) * ∑ s ∈ S, polynomialIdentity_2 (((s : ℝ) + k) * η + η) u) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (polynomialIdentity_2 (((s2 : ℝ) + k) * η) u + ∑ s ∈ S, maxMin_6 η (((s : ℝ) + k) * η) u) :=
    ⟨_, fun _ => rfl⟩
  have hidImpl : ∀ u, expRangeFilter η β a Δ ψ u = M₁ u - M₂ u := by
    intro u
    have h1 : expRangeFilter η β a Δ ψ u = ∑ k ∈ Finset.range N, c k * ∑ s ∈ S,
        (polynomialIdentity_2 (((s : ℝ) + k) * η) u - maxMin_6 η (((s : ℝ) + k) * η) u -
          q * polynomialIdentity_2 (((s : ℝ) + k) * η + η) u) := by
      rw [expRangeFilter, Finset.mul_sum]
      simp_rw [polyEqRange_2 hη hN, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [rangePolynomial_2, ← expEqPolynomialIdentity hη.le, hc]
      have e : Real.exp (-(u / 2)) * Real.exp ((s : ℝ) * η / 2) =
          Real.exp (-((k : ℝ) * η / 2)) * Real.exp (-((u - ((s : ℝ) + k) * η) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      linear_combination (ψ k * (if ((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η
        then (1 : ℝ) else 0)) * e
    rw [h1, hM₁, hM₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub]
    congr 1
    have ht := icoEqSub_3 (g := fun s : ℕ => polynomialIdentity_2 (((s : ℝ) + k) * η) u) hSmallIdentity_3
    simp only [Nat.cast_add, Nat.cast_one] at ht
    have hSeqEqRange : ∑ s ∈ S, (polynomialIdentity_2 (((s : ℝ) + k) * η) u - polynomialIdentity_2 (((s : ℝ) + k) * η + η) u) =
        polynomialIdentity_2 (((s0 : ℝ) + k) * η) u - polynomialIdentity_2 (((s2 : ℝ) + k) * η) u := by
      rw [← ht, hS]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show ((s : ℝ) + k) * η + η = ((s : ℝ) + 1 + k) * η by ring]
    have e : ∀ s : ℕ, polynomialIdentity_2 (((s : ℝ) + k) * η) u - maxMin_6 η (((s : ℝ) + k) * η) u -
        q * polynomialIdentity_2 (((s : ℝ) + k) * η + η) u =
        (polynomialIdentity_2 (((s : ℝ) + k) * η) u - polynomialIdentity_2 (((s : ℝ) + k) * η + η) u) +
          (1 - q) * polynomialIdentity_2 (((s : ℝ) + k) * η + η) u - maxMin_6 η (((s : ℝ) + k) * η) u :=
      fun s => by ring
    rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hSeqEqRange, ← Finset.mul_sum]
    ring
  have hPolynomialIdentityIdentity_20 : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, polynomialIdentity_2 (((s : ℝ) + k) * η + η) u ≤ S.card := fun u k =>
    (Finset.sum_le_sum fun s _ => polynomialIdentityLeOne_2 _ u).trans (by simp)
  have hMaxMinIdentity : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, maxMin_6 η (((s : ℝ) + k) * η) u ≤ (1 - q) * S.card :=
    fun u k => (Finset.sum_le_sum fun s _ => lamBound_29 hη.le _ u).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hB : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) +
      ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤ 4 * rangeInProof_16 η β ψ := by
    have hle : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤
        ∑ k ∈ Finset.range N, ψ k * 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul (hConstantCoeffEqRescale k) (by linarith) (by nlinarith [hq1Impl,
        (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]) (finsuppSingle_54 k)
    rw [← Finset.sum_mul (Finset.range N) ψ 2] at hle
    rw [rangeInProof_16, ← hXIdentity_2]
    linarith
  refine (eVariationOnLeENNReal_7 hidImpl ?_ ?_ ?_ ?_ ?_ ?_).trans (ENNReal.ofReal_le_ofReal hB)
  · intro x y hxy
    rw [hM₁, hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (monotonePolynomialIdentity _ hxy) (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ => monotonePolynomialIdentity _ hxy) (by linarith))) (hc0 k)
  · intro x y hxy
    rw [hM₂, hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (monotonePolynomialIdentity _ hxy) (Finset.sum_le_sum fun s _ => monotoneMaxMin hη.le _ hxy)) (hc0 k)
  · intro u
    rw [hM₁]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (polynomialIdentityNonneg _ _)
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun s _ => polynomialIdentityNonneg _ _)))
  · intro u
    rw [hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (add_le_add (polynomialIdentityLeOne_2 _ _)
      (mul_le_mul_of_nonneg_left (hPolynomialIdentityIdentity_20 u k) (by linarith))) (hc0 k)
  · intro u
    rw [hM₂]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (polynomialIdentityNonneg _ _)
      (Finset.sum_nonneg fun s _ => maxMinNonneg_2 hη.le _ _))
  · intro u
    rw [hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (polynomialIdentityLeOne_2 _ _) (hMaxMinIdentity u k)) (hc0 k)

end ArtinLSeries.IntervalIntegralEVariationOnTheory.LeFloorFloorEqIffTheory
