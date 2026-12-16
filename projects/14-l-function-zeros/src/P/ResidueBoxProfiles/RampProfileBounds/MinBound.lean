module

public import P.ResidueBoxFamilies.ProductApproximation.FinProdFinEquivMin
public import P.ResidueBoxFamilies.ProductApproximation.CardCardPosIff
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix
public import P.ResidueBoxProfiles.RampProfileBounds.RangeIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PostCarrier

open ZeroFreeHalfPlane ArtinLSeries.FilterExpCondition ArtinLSeries.CutOutInWeightImpl.PermCondition ArtinLSeries.AbsMaxSubMaxLeAbsOneLtExpIffTheory

open Classical

theorem rangeFilterLeR_2 (η β : ℝ) (r h₀ : ℕ) (t : Fin (topEqMatrix_2 β r h₀)) (k : ℤ) : rangeFilter_10 η β r h₀ t k ≤ r :=
  rangeFilterLeR_3 η β r h₀ _ k

theorem expCondition_14 {η β : ℝ} {r h₀ : ℕ} {x : Fin (artinLSeriesCutOutInWeight β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (hk : rangeFilter_13 η β r h₀ x k ≠ 0) : ExpCondition_10 1 η β k := by
  by_contra hI
  apply hk
  unfold rangeFilter_13
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ν _
  simp [idealInProof_3, hI]

private lemma logLeMul_24 {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    Real.log (7 / 5 * (1 + β)) - Real.log (7 / 5 * (1 - β)) ≤ 3 * β := by
  rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + β by linarith)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
  have h3 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem rangeFilter_30 {η β : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    AddMonoidAlgebraCondition η (rangeFilter_10 η β r h₀) := by
  intro t k hNeInProof
  obtain ⟨hk, -, he, -⟩ := expPos_4 one_pos hη (by linarith) (expCondition_14 (x := finProdFinEquivInProof_3 β r h₀ t) hNeInProof)
  exact ⟨hk.le, he.trans (by norm_num)⟩

theorem logNonneg_58 {η β β₀ : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ₀ : 3 * β ≤ β₀) (hβ' : β ≤ 1 / 500)
    (t : Fin (topEqMatrix_2 β r h₀)) (k : ℤ) (hk : rangeFilter_10 η β r h₀ t k ≠ 0) :
    0 ≤ k - logInProof_87 η β ∧ (k - logInProof_87 η β + 1) * η ≤ β₀ := by
  have hI := expCondition_14 (x := finProdFinEquivInProof_3 β r h₀ t) hk
  simp only [ExpCondition_10, artinLSeriesCutOutInWeight_3, measureUnitAddTorus, one_mul, mul_one] at hI
  obtain ⟨h1, h2⟩ := hI
  have hP : (0 : ℝ) < 7 / 5 * (1 - β) := by nlinarith
  have hLogEqMulNonneg : Real.log (7 / 5 * (1 - β)) ≤ k * η := (Real.log_le_iff_le_exp hP).2 h1
  have hk1Impl : ((k : ℝ) + 1) * η ≤ Real.log (7 / 5 * (1 + β)) :=
    (Real.le_log_iff_exp_le (by nlinarith)).2 h2
  have hk0Impl : Real.log (7 / 5 * (1 - β)) ≤ logInProof_87 η β * η := by
    have := Int.le_ceil (Real.log (7 / 5 * (1 - β)) / η)
    rw [div_le_iff₀ hη] at this
    exact this
  have hle : logInProof_87 η β ≤ k := by
    unfold logInProof_87
    exact Int.ceil_le.2 ((div_le_iff₀ hη).2 hLogEqMulNonneg)
  have differentiableOnEqExp := logLeMul_24 hβ hβ'
  refine ⟨by omega, ?_⟩
  nlinarith

theorem logNonneg_61 {η β : ℝ} (hη : 0 < η) (hβ' : β ≤ 1 / 500) : 0 ≤ logInProof_87 η β := by
  unfold logInProof_87
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hη.le)

theorem logLogNonneg_4 {η β : ℝ} (hη : 0 < η) (existsCongr : η ≤ 1 / 100) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    |(logInProof_87 η β : ℝ) * η| ≤ 1 := by
  have h0 := logNonneg_61 hη hβ'
  have h0Impl : (0 : ℝ) ≤ logInProof_87 η β := by exact_mod_cast h0
  have hc := Int.ceil_lt_add_one (Real.log (7 / 5 * (1 - β)) / η)
  have hc' : (logInProof_87 η β : ℝ) * η < Real.log (7 / 5 * (1 - β)) + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 5 * (1 - β) by nlinarith)
  rw [abs_le]
  constructor <;> nlinarith

private lemma addLeUniv_2 (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < n) :
    ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y).card : ℝ) := by
  have hfl : ⌊y⌋₊ < n := by
    have : (⌊y⌋₊ : ℝ) < n := (Nat.floor_le hy0).trans_lt hy
    exact_mod_cast this
  have hle : ⌊y⌋₊ + 1 ≤ n := hfl
  have key := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (⌊y⌋₊ + 1))))
    (t := Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y) (Fin.castLE hle)
    (fun i _ => by
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have hi : (i : ℕ) ≤ ⌊y⌋₊ := Nat.lt_succ_iff.1 i.isLt
      simp only [Fin.val_castLE]
      exact (Nat.cast_le.2 hi).trans (Nat.floor_le hy0))
    (Fin.castLE_injective hle).injOn
  simp only [Finset.card_univ, Fintype.card_fin] at key
  exact_mod_cast key

private lemma depthBound_4 {η β : ℝ} {r h₀ : ℕ} (hN : PowBoundAddBoundLamSqLeData 1 η β r 0) (x : Fin (artinLSeriesCutOutInWeight β r + 1) × Fin (2 ^ h₀))
    (hl : ((x.1 : ℕ) : ℝ) ≤ β * artinLSeriesCutOutInWeight β r / 20) (hvImpl : ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β * r / 20 ≤ (rangeFilter_13 η β r h₀ x k : ℝ) := by
  have hβ := hN.hValuePos
  have hβ' := hN.hLe_12
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hy0 : 0 ≤ β * r / 20 := by positivity
  have hylt : β * r / 20 < r := by nlinarith
  have hfl : ⌊β * r / 20⌋₊ < r := by
    have : (⌊β * r / 20⌋₊ : ℝ) < r := (Nat.floor_le hy0).trans_lt hylt
    exact_mod_cast this
  have hcard : ⌊β * r / 20⌋₊ + 1 ≤ rangeFilter_13 η β r h₀ x k := by
    unfold rangeFilter_13
    rw [← Finset.card_range (⌊β * r / 20⌋₊ + 1)]
    apply Finset.card_le_card
    intro ν hν
    rw [Finset.mem_range] at hν
    have hMulEqCastLe : (ν : ℝ) ≤ β * r / 20 := (Nat.cast_le.2 (Nat.lt_succ_iff.1 hν)).trans (Nat.floor_le hy0)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hgeImpl := idealBound_28 (k := k) (l := (x.1 : ℕ)) (ν := ν) hN hMulEqCastLe hl
      (by unfold artinLSeriesCutOutInWeight_3; linarith) (by unfold measureUnitAddTorus artinLSeriesCutOutInWeight_3; linarith)
    rw [← NNReal.coe_le_coe]
    push_cast
    have h2 : (0 : ℝ) ≤ 2 ^ h₀ := by positivity
    nlinarith
  have h1 : β * r / 20 < (⌊β * r / 20⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊β * r / 20⌋₊ + 1 : ℕ) : ℝ) ≤ (rangeFilter_13 η β r h₀ x k : ℝ) := by exact_mod_cast hcard
  push_cast at h2
  linarith

private lemma powLeRangeFilter_3 {η β : ℝ} {r h₀ : ℕ} (hN : PowBoundAddBoundLamSqLeData 1 η β r 0) (hh : 2 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β ^ 3 * r / 112000 ≤ (∑ t, (rangeFilter_10 η β r h₀ t k : ℝ)) / topEqMatrix_2 β r h₀ := by
  have hβ := hN.hValuePos
  have hβ' := hN.hLe_12
  have hsum : ∑ t, (rangeFilter_10 η β r h₀ t k : ℝ) = ∑ x, (rangeFilter_13 η β r h₀ x k : ℝ) :=
    Equiv.sum_comp (finProdFinEquivInProof_3 β r h₀) (fun x => (rangeFilter_13 η β r h₀ x k : ℝ))
  rw [hsum]
  set n := artinLSeriesCutOutInWeight β r with hn
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
  set A := Finset.univ.filter fun l : Fin (n + 1) => ((l : ℕ) : ℝ) ≤ β * n / 20 with hA
  set B := Finset.univ.filter fun v : Fin (2 ^ h₀) => ((v : ℕ) : ℝ) ≤ β * 2 ^ h₀ / 70 - 1 with hB
  have hCNotMemAdjoin := addLeUniv_2 (n + 1) (y := β * n / 20) (by positivity) (by push_cast; nlinarith)
  have hCBound_2 := addLeUniv_2 (2 ^ h₀) (y := β * 2 ^ h₀ / 70 - 1) (by linarith) (by push_cast; nlinarith)
  rw [← hA] at hCNotMemAdjoin
  rw [← hB] at hCBound_2
  push_cast at hCNotMemAdjoin hCBound_2
  have hfA := Nat.lt_floor_add_one (β * n / 20)
  have hMulEqCastNonneg_3 : (0 : ℝ) ≤ ⌊β * n / 20⌋₊ := Nat.cast_nonneg _
  have hfB := Nat.lt_floor_add_one (β * 2 ^ h₀ / 70 - 1)
  have hA' : β * (n + 1) / 40 ≤ (A.card : ℝ) := by nlinarith
  have hB' : β * 2 ^ h₀ / 140 ≤ (B.card : ℝ) := by nlinarith
  have hD : ∀ x ∈ A ×ˢ B, β * r / 20 ≤ (rangeFilter_13 η β r h₀ x k : ℝ) := fun x hx => by
    rw [Finset.mem_product] at hx
    have h1 := (Finset.mem_filter.1 hx.1).2
    have h2 := (Finset.mem_filter.1 hx.2).2
    exact depthBound_4 hN x h1 (by linarith) hk hk'
  have hS : ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x, (rangeFilter_13 η β r h₀ x k : ℝ) := by
    calc ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x ∈ A ×ˢ B, (rangeFilter_13 η β r h₀ x k : ℝ) := by
          have := Finset.card_nsmul_le_sum (A ×ˢ B) (fun x => (rangeFilter_13 η β r h₀ x k : ℝ)) (β * r / 20) hD
          simpa [nsmul_eq_mul] using this
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.card_product] at hS
  push_cast at hS
  have hN' : (topEqMatrix_2 β r h₀ : ℝ) = (n + 1) * 2 ^ h₀ := by simp only [topEqMatrix_2]; push_cast; ring
  rw [hN', le_div_iff₀ (by positivity)]
  have hr0 : (0 : ℝ) ≤ β * r / 20 := by positivity
  calc β ^ 3 * r / 112000 * ((n + 1) * 2 ^ h₀)
        = (β * (n + 1) / 40) * (β * 2 ^ h₀ / 140) * (β * r / 20) := by ring
    _ ≤ (A.card : ℝ) * (B.card : ℝ) * (β * r / 20) := by gcongr
    _ ≤ _ := hS

theorem powLeIco_2 : ∃ c : ℝ, 0 < c ∧ ∀ {η β₀ : ℝ} {r h₀ : ℕ}, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η →
    η ≤ β₀ ^ 2 / 10 ^ 6 → 10 ^ 6 / β₀ ≤ r → 10 ^ 6 / β₀ ≤ 2 ^ h₀ →
    c * β₀ ^ 4 * r ≤ η * ∑ k ∈ Finset.Ico (logInProof_87 η (minInProof_7 β₀)) (logInProof_87 η (minInProof_7 β₀) + ⌈β₀ / η⌉),
      (∑ t, (rangeFilter_10 η (minInProof_7 β₀) r h₀ t k : ℝ)) / topEqMatrix_2 (minInProof_7 β₀) r h₀ := by
  refine ⟨1 / 10 ^ 10, by norm_num, ?_⟩
  intro η β₀ r h₀ h0 h1 hη existsCongr hr hh
  have hb1 : β₀ / 5 ≤ minInProof_7 β₀ := le_min (by linarith) (by linarith)
  have hb2 : 3 * minInProof_7 β₀ ≤ β₀ := by
    have := min_le_left (β₀ / 3) (1 / 500)
    unfold minInProof_7
    linarith
  have coeffInProof_53 : minInProof_7 β₀ ≤ 1 / 500 := min_le_right _ _
  set β := minInProof_7 β₀ with hAddIdentity_9
  have hβ : 0 < β := by linarith
  have hsq : β₀ ^ 2 ≤ β₀ / 100 := by nlinarith
  have hLe_63 : η ≤ β / 100 := by linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ 10 ^ 6 / β₀ := (one_le_div h0).2 (by linarith)
    exact_mod_cast this.trans hr
  have hN : PowBoundAddBoundLamSqLeData 1 η β r 0 := ⟨one_pos, hβ, by linarith, hη, hLe_63, hr1, le_rfl⟩
  have hh2Impl : 2 ≤ β * 2 ^ h₀ / 70 := by
    have h6Impl : 10 ^ 6 ≤ β₀ * (2 : ℝ) ^ h₀ := by
      rw [div_le_iff₀ h0] at hh
      linarith
    have := mul_le_mul_of_nonneg_right hb1 (show (0 : ℝ) ≤ 2 ^ h₀ by positivity)
    nlinarith
  set x := β / 20 with hx
  have hx0 : 0 < x := by positivity
  have hLamIdentity_2 : x ≤ 1 / 10000 := by linarith
  set submoduleInProof_19 := Real.log (7 / 5 * (1 - x)) with lamInProof_78
  set FrameCondition := Real.log (7 / 5 * (1 + x)) with hLbImpl
  set hLNonneg := Real.log (7 / 5 * (1 - β)) with hL0Impl
  set k1Impl : ℤ := ⌈submoduleInProof_19 / η⌉ with hk1Impl
  set m : ℕ := ⌊β / 40 / η⌋₊ with hm
  set mvPolynomialInProof := logInProof_87 η β with hk0Impl
  have hCardIdentity_16 : submoduleInProof_19 + 3 * β / 40 ≤ FrameCondition := by
    rw [lamInProof_78, hLbImpl, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + x by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have e3Impl : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hSubmoduleEqBy_66 : submoduleInProof_19 ≤ hLNonneg + 2 * β := by
    rw [lamInProof_78, hL0Impl, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have e3Impl : (1 - β)⁻¹ ≤ 1 + 2 * β := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hSubmoduleEqBy_42 : submoduleInProof_19 ≤ k1Impl * η := by
    have := Int.le_ceil (submoduleInProof_19 / η)
    rwa [div_le_iff₀ hη] at this
  have hSubmoduleEqBy_38 : (k1Impl : ℝ) * η < submoduleInProof_19 + η := by
    have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (submoduleInProof_19 / η)) hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have hMvPolynomialEqBy_31 : hLNonneg ≤ mvPolynomialInProof * η := by
    have := Int.le_ceil (hLNonneg / η)
    rwa [div_le_iff₀ hη] at this
  have hHiBound : (m : ℝ) * η ≤ β / 40 := (le_div_iff₀ hη).1 (Nat.floor_le (by positivity))
  have hMulEqBy_174 : β / 40 - η ≤ (m : ℝ) * η := by
    have := Nat.sub_one_lt_floor (β / 40 / η)
    have := mul_lt_mul_of_pos_right this hη
    rw [sub_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    linarith
  have hMvPolynomialEqBy_26 : mvPolynomialInProof ≤ k1Impl := by
    rw [hk0Impl, hk1Impl]
    unfold logInProof_87
    exact Int.ceil_mono ((div_le_div_iff_of_pos_right hη).2
      (Real.log_le_log (by linarith) (by linarith)))
  have hend : k1Impl + m ≤ mvPolynomialInProof + ⌈β₀ / η⌉ := by
    have hreImpl : ((k1Impl + m - mvPolynomialInProof : ℤ) : ℝ) ≤ β₀ / η := by
      rw [le_div_iff₀ hη]
      push_cast
      rw [sub_mul, add_mul]
      linarith
    have := hreImpl.trans (Int.le_ceil (β₀ / η))
    have : k1Impl + m - mvPolynomialInProof ≤ ⌈β₀ / η⌉ := by exact_mod_cast this
    omega
  have hsub : Finset.Ico k1Impl (k1Impl + m) ⊆ Finset.Ico mvPolynomialInProof (mvPolynomialInProof + ⌈β₀ / η⌉) := Finset.Ico_subset_Ico hMvPolynomialEqBy_26 hend
  have hT : ∀ k ∈ Finset.Ico k1Impl (k1Impl + m),
      β ^ 3 * r / 112000 ≤ (∑ t, (rangeFilter_10 η β r h₀ t k : ℝ)) / topEqMatrix_2 β r h₀ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hMulNonneg : (k1Impl : ℝ) ≤ k := by exact_mod_cast hk.1
    have hMulEqBy_25 : (k : ℝ) + 1 ≤ k1Impl + m := by
      have : k + 1 ≤ k1Impl + m := hk.2
      exact_mod_cast this
    refine powLeRangeFilter_3 hN hh2Impl ?_ ?_
    · refine (Real.log_le_iff_le_exp (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right hMulNonneg hη.le
      linarith
    · refine (Real.le_log_iff_exp_le (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right hMulEqBy_25 hη.le
      rw [add_mul] at this
      linarith
  have hS1 := Finset.card_nsmul_le_sum _ _ _ hT
  rw [Int.card_Ico, show k1Impl + (m : ℤ) - k1Impl = m by ring, Int.toNat_natCast, nsmul_eq_mul] at hS1
  have hS2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => (∑ t, (rangeFilter_10 η β r h₀ t k : ℝ)) / topEqMatrix_2 β r h₀) (fun _ _ _ => by positivity)
  have hS := hS1.trans hS2
  have hB : 0 ≤ β ^ 3 * r / 112000 := by positivity
  have h4 : (β₀ / 5) ^ 4 ≤ β ^ 4 := pow_le_pow_left₀ (by positivity) hb1 4
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hMulEqHsize := mul_le_mul_of_nonneg_right h4 hr0
  calc 1 / 10 ^ 10 * β₀ ^ 4 * r ≤ (3 * β / 200) * (β ^ 3 * r / 112000) := by nlinarith
    _ ≤ ((m : ℝ) * η) * (β ^ 3 * r / 112000) := mul_le_mul_of_nonneg_right (by linarith) hB
    _ = η * ((m : ℝ) * (β ^ 3 * r / 112000)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hη.le

theorem minBound_6 {β₀ : ℝ} (h0 : 0 < β₀) (h1 : β₀ ≤ 1 / 100) :
    β₀ / 5 ≤ minInProof_7 β₀ ∧ 3 * minInProof_7 β₀ ≤ β₀ ∧ minInProof_7 β₀ ≤ 1 / 500 := by
  unfold minInProof_7
  refine ⟨le_min (by linarith) (by linarith), ?_, min_le_right _ _⟩
  have := min_le_left (β₀ / 3) (1 / 500)
  linarith

end ArtinLSeries.CutOutInWeightImpl.PostCarrier
