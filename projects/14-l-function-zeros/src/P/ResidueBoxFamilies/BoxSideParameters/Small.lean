module
public import P.ResidueBoxFamilies.BoxSideParameters.SideN2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

namespace HnPosHmPosTheory

theorem powIdentity_810 {x : ℝ} (hx : 0 ≤ x) (u : ℝ) (k : ℕ) : (x ^ u) ^ k = x ^ (u * k) := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

theorem mono {x : ℝ} (hx : 1 ≤ x) {p q : ℝ} (h : p ≤ q) : x ^ p ≤ x ^ q :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem mulLeMax {x A B p q : ℝ} (hx : 1 ≤ x) (hA0Impl : 0 ≤ A) (hB0 : 0 ≤ B) (hA : A ≤ x ^ p)
    (hB : B ≤ x ^ q) : A * B ≤ x ^ (p + q) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0]
  exact mul_le_mul hA hB hB0 (le_trans hA0Impl hA)

theorem coeffMemW {x c p : ℝ} (hx : 1 ≤ x) (hc : c ≤ x) : c * x ^ p ≤ x ^ (p + 1) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0, Real.rpow_one]
  have := Real.rpow_nonneg hx0.le p
  nlinarith

theorem mulBoundInProof_340 {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ y by linarith)
  linarith

theorem oneBound_239 {y : ℝ} (hy : 0 < y) : 1 ≤ ⌈y⌉₊ :=
  Nat.succ_le_of_lt (Nat.ceil_pos.mpr hy)

theorem powBoundInProof_1448 {x p : ℝ} (hx : 2 ≤ x) (hp : 0 ≤ p) : ((⌈x ^ p⌉₊ : ℕ) : ℝ) ≤ x ^ (p + 1) :=
  le_trans (mulBoundInProof_340 (Real.one_le_rpow (by linarith) hp)) (coeffMemW (by linarith) hx)

end HnPosHmPosTheory

open HnPosHmPosTheory

theorem logBound_97 : ∀ K ϑ : ℝ, 0 < ϑ → ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    K * Real.log x ^ 6 ≤ x ^ ϑ ∧ K ≤ Real.log x ∧ K * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
  intro K ϑ hValuePos_4
  have h6Impl := isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) hValuePos_4
  have h3 := isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (show (0 : ℝ) < 0.05 by norm_num)
  simp only [Real.rpow_natCast] at h6Impl h3
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have e6 := h6Impl.bound hc
  have e3Impl := h3.bound hc
  have eL := Real.tendsto_log_atTop.eventually_ge_atTop K
  have e1 := Filter.eventually_ge_atTop (1 : ℝ)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (((e6.and e3Impl).and eL).and e1)
  refine ⟨x₁, fun x hx => ?_⟩
  obtain ⟨⟨⟨phiInProof, b3Impl⟩, bL⟩, b1Impl⟩ := hx₁ x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg b1Impl
  have hK : |K| / (|K| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 6),
    abs_of_nonneg (Real.rpow_nonneg hx0.le ϑ)] at phiInProof
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 3),
    abs_of_nonneg (Real.rpow_nonneg hx0.le (0.05 : ℝ))] at b3Impl
  have key : ∀ (v w : ℝ), 0 ≤ v → 0 ≤ w → v ≤ 1 / (|K| + 1) * w → K * v ≤ w := by
    intro v w hvImpl hw hvw
    calc K * v ≤ |K| * v := mul_le_mul_of_nonneg_right (le_abs_self K) hvImpl
      _ ≤ |K| * (1 / (|K| + 1) * w) := mul_le_mul_of_nonneg_left hvw (abs_nonneg K)
      _ = |K| / (|K| + 1) * w := by ring
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right hK hw
      _ = w := one_mul w
  refine ⟨key _ _ (pow_nonneg hl 6) (Real.rpow_nonneg hx0.le ϑ) phiInProof, bL, ?_⟩
  have h5 := key _ _ (pow_nonneg hl 3) (Real.rpow_nonneg hx0.le _) b3Impl
  calc K * x ^ (0.95 : ℝ) * Real.log x ^ 3 = x ^ (0.95 : ℝ) * (K * Real.log x ^ 3) := by ring
    _ ≤ x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ) := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num

theorem powBoundInProof_200 {x T s k : ℝ} {padicIntDistinct : ℕ} (hT : x ^ padicIntDistinct ≤ T) (hx : 1 ≤ x) (hs : 0 < s) (hk : k ≤ padicIntDistinct * s) :
    x ^ k ≤ T ^ s := by
  have hx0 : 0 ≤ x := by linarith
  calc x ^ k ≤ x ^ ((padicIntDistinct : ℝ) * s) := Real.rpow_le_rpow_of_exponent_le hx hk
    _ = (x ^ padicIntDistinct) ^ s := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
    _ ≤ T ^ s := Real.rpow_le_rpow (pow_nonneg hx0 _) hT hs.le

namespace HnPosHmPosTheory

theorem eeInProof {C A₁ u k : ℝ} (hcomapImpl : 1 ≤ C) (hA : 20 ≤ A₁) (hUBound_2 : 6 ≤ u) (hDetNeZero : C + 2 * A₁ + 30 ≤ k) :
    1 ≤ u ∧ u ≤ u * k ∧ u * k ≤ u * k * k ∧ u * k * k ≤ u * k * k * (30 * k) ∧
    u * k * k * (30 * k) ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u * 25 + 1 + (A₁ * 2 + 1) ≤ u * k ∧ u * k * k * C ≤ u * k * k * (30 * k) ∧
    u * k * k * (25 * C) + 1 ≤ u * k * k * (30 * k) ∧
    u * k * k * C + (u * k * k * (25 * C) + 1) ≤ u * k * k * (30 * k) * C ∧
    u * k * k * (30 * k) * C * 2 + 1 ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u + 1 + (u * 25 + 1) + (A₁ * 2 + 1) + (u * k * k * (25 * C) + 1) + 1 ≤ u * k * k * (30 * k) ∧
    0 ≤ u * k * k ∧ 0 ≤ u * k * k * (25 * C) ∧ 0 ≤ u * k * k * (30 * k) * C * 2 := by
  have hNInProof_5 : 71 ≤ k := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hk0Impl : 0 ≤ k := by linarith
  have hk2Impl : 71 * k ≤ k * k := mul_le_mul_of_nonneg_right hNInProof_5 hk0Impl
  have hk3 : 71 * k ^ 2 ≤ k * k ^ 2 := mul_le_mul_of_nonneg_right hNInProof_5 (sq_nonneg k)
  have hAddEqHk : 0 ≤ k ^ 3 := pow_nonneg hk0Impl 3
  have h1 : u * (C + 2 * A₁ + 30) ≤ u * k := mul_le_mul_of_nonneg_left hDetNeZero hu0
  have h2 : 6 * A₁ ≤ u * A₁ := mul_le_mul_of_nonneg_right hUBound_2 (by linarith)
  have h3 : 0 ≤ u * C := mul_nonneg hu0 (by linarith)
  have hNIdentity_2 : 0 ≤ u * k := mul_nonneg hu0 hk0Impl
  have h4 : u * k * 1 ≤ u * k * k := mul_le_mul_of_nonneg_left (by linarith) hNIdentity_2
  have hP : 0 ≤ u * k * k := mul_nonneg hNIdentity_2 hk0Impl
  have h5 : u * k * k * 1 ≤ u * k * k * (30 * k) := mul_le_mul_of_nonneg_left (by linarith) hP
  have h12 : 0 ≤ u * k ^ 3 := mul_nonneg hu0 hAddEqHk
  have h6Impl : 1 * (u * k ^ 3) ≤ C * (u * k ^ 3) := mul_le_mul_of_nonneg_right hcomapImpl h12
  have h7 : u * k * k * C ≤ u * k * k * k := mul_le_mul_of_nonneg_left (by linarith) hP
  have h8Impl : u * 71 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_left (by linarith) hu0
  have h9Impl : 6 * k ^ 3 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_right hUBound_2 hAddEqHk
  have h10Impl : 1 * 1 ≤ u * k * k * C := by
    have := mul_le_mul (show 1 ≤ u * k * k by linarith) hcomapImpl zero_le_one hP
    linarith
  have h11Impl : u * k * k * C * 27 ≤ u * k * k * C * (30 * k) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hC0Impl : 0 ≤ u * k * k * C := by linarith
  have hMulEqMulNonneg_72 : 0 ≤ u * k * k * (25 * C) := mul_nonneg hP (by linarith)
  have hE : 0 ≤ u * k * k * (30 * k) * C := mul_nonneg (mul_nonneg hP (by linarith)) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, hP, hMulEqMulNonneg_72, by linarith⟩

theorem small {C cp ϑ A₁ a x η : ℝ} {n m L side r : ℕ} (H : SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side)
    (hREqMul : r = ⌊cp * m / 2⌋₊) (hXBound_8 : 1000 ≤ x) (realInProof_80 : 2 * ((ofNatCond C : ℝ) + 7) + 2 ≤ Real.log x)
    (hpowImpl : (2 * ((ofNatCond C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x) :
    (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧ 2 * r ≤ n ∧ ((ofNatCond C : ℝ) + 7) * n ≤ side / 2 ∧
      ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hc4Impl : (0 : ℝ) ≤ ofNatCond C := Nat.cast_nonneg _
  have hl1Impl : 1 ≤ Real.log x := by linarith
  have hl2Impl : 1 * 1 ≤ Real.log x * Real.log x := mul_le_mul hl1Impl hl1Impl zero_le_one (by linarith)
  have realInProof_36 : Real.log x * 1 ≤ Real.log x * Real.log x ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hLogIdentity_219 : 1 ≤ Real.log x ^ 3 := by linarith
  have hq0Impl : 0 ≤ x ^ (0.95 : ℝ) := Real.rpow_nonneg hx0.le _
  have hq1Impl : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ : 0 ≤ x ^ (0.95 : ℝ) * Real.log x ^ 3 := mul_nonneg hq0Impl (by linarith)
  have hMulEqValuation : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
    have h' : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤
        (2 * ((ofNatCond C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hQ
    linarith
  have hq2Impl : 2 * x ^ (0.95 : ℝ) ≤ x := by
    have h' := mul_le_mul_of_nonneg_left hLogIdentity_219 (show 0 ≤ 2 * x ^ (0.95 : ℝ) by linarith)
    linarith
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) H.hNBound
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos H.hCpPos hn_pos) H.m_ge
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast H.natAbsLeSubgroup
  have hTendstoRpowNegAtTop : cp ≤ 1 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h hn_pos
    linarith [H.m_ge]
  have hr : (r : ℝ) ≤ cp * m / 2 := by
    rw [hREqMul]
    exact Nat.floor_le (div_nonneg (mul_nonneg H.hCpPos.le (Nat.cast_nonneg m)) (by norm_num))
  have hr' : cp * m / 2 < (r : ℝ) + 1 := by rw [hREqMul]; exact Nat.lt_floor_add_one _
  have hMulLeM_2 : cp * m ≤ 1 * m := mul_le_mul_of_nonneg_right hTendstoRpowNegAtTop (Nat.cast_nonneg m)
  have hAddNeZero : (2 * r : ℝ) ≤ n := by linarith
  refine ⟨?_, by linarith [H.addBound_6], by exact_mod_cast hAddNeZero, ?_, ?_⟩
  · have h' := mul_le_mul_of_nonneg_right
      (show 2 * (n : ℝ) ≤ 2 * x ^ (0.95 : ℝ) by linarith [H.addBound_6]) (show 0 ≤ Real.log x ^ 3 by linarith)
    linarith [H.distBoundBound]
  · have h' := mul_le_mul_of_nonneg_left
      (show 2 * ((ofNatCond C : ℝ) + 7) ≤ Real.log x ^ 3 by linarith) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith [H.hLogLeSide]
  · rw [div_le_div_iff₀ (by positivity) H.hCpPos]
    linarith [mul_le_mul_of_nonneg_right hm1 H.hCpPos.le, hr']

set_option maxHeartbeats 800000 in
theorem sqrtBound {C A₁ a x : ℝ} {L r N₀ κ N' N'' : ℕ} {carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ} (hcomapImpl : 1 ≤ C) (hA : 20 ≤ A₁)
    (hXBound_8 : 1000 ≤ x) (hL : (L : ℝ) ≤ x ^ a) (hrx : (r : ℝ) + 1 ≤ x) (hN₀ : N₀ = algebraMapNeZero a x)
    (hκ : κ = zilberPinkHeightsIdentity A₁ x) (hN' : N' = matrixEqN C A₁ a x) (hNLeM : N'' = n2Impl C A₁ a x) (cardInProof_131 : carrierInProof_14 = artinLSeries_33 a x)
    (hArtinLSeriesIdentity_6 : hOneNeZero = artinLSeries_22 C A₁ a x) (hAevalDistinctIdentity_3 : hOrder_17 = aevalDistinct_6 C A₁ a x) (hAevalDistinctIdentity_4 : nEq_2 = aevalDistinct_8 C A₁ a x) :
    x ≤ carrierInProof_14 ∧ carrierInProof_14 ≤ hOneNeZero ∧ hOneNeZero ≤ hOrder_17 ∧ hOrder_17 ≤ nEq_2 ∧ nEq_2 ≤ x ^ depInProof_5 C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ hOneNeZero ∧
      hOrder_17 ^ C ≤ nEq_2 ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ nEq_2 ∧ (N'' : ℝ) ≤ x ^ depInProof_5 C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ nEq_2 := by
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨u, hUEqTwo⟩ : ∃ u, hasDerivAtGtAeval a = u := ⟨_, rfl⟩
  obtain ⟨k, hNInProof_22⟩ : ∃ k : ℝ, (kkImpl C A₁ : ℝ) = k := ⟨_, rfl⟩
  have hUBound_2 : 6 ≤ u := by rw [← hUEqTwo]; unfold hasDerivAtGtAeval; linarith [le_max_right a 4]
  have hau : a ≤ u := by rw [← hUEqTwo]; unfold hasDerivAtGtAeval; linarith [le_max_left a 4]
  have hDetNeZero : C + 2 * A₁ + 30 ≤ k := by
    rw [← hNInProof_22]; unfold kkImpl; push_cast; linarith [Nat.le_ceil C, Nat.le_ceil A₁]
  obtain ⟨E1Impl, E2, E3, SubPairwiseCondition, FullCondition, E6, E7, E8, NumberFieldIndepConditionCondition_4, hAdjugate, mulLeMul, hP0, hMulEqMulNonneg_72, hE0⟩ := eeInProof hcomapImpl hA hUBound_2 hDetNeZero
  have hAsIdealIffValuation : depInProof_5 C A₁ a = 200 * C * u * k ^ 3 + 2 * A₁ + 20 := by unfold depInProof_5; rw [hUEqTwo, hNInProof_22]
  have e1 : carrierInProof_14 = x ^ u := by rw [cardInProof_131, ← hUEqTwo]; rfl
  have e2 : hOneNeZero = x ^ (u * k) := by
    rw [hArtinLSeriesIdentity_6]; unfold artinLSeries_22 artinLSeries_33; rw [powIdentity_810 hx0.le, hUEqTwo, hNInProof_22]
  have e3Impl : hOrder_17 = x ^ (u * k * k) := by
    rw [hAevalDistinctIdentity_3]; unfold aevalDistinct_6 artinLSeries_22 artinLSeries_33; rw [powIdentity_810 hx0.le, powIdentity_810 hx0.le, hUEqTwo, hNInProof_22]
  have e4 : nEq_2 = x ^ (u * k * k * (30 * k)) := by
    rw [hAevalDistinctIdentity_4]; unfold aevalDistinct_8 aevalDistinct_6 artinLSeries_22 artinLSeries_33
    rw [powIdentity_810 hx0.le, powIdentity_810 hx0.le, powIdentity_810 hx0.le]
    simp only [Nat.cast_mul, Nat.cast_ofNat, hUEqTwo, hNInProof_22]
  have hPowIdentity_737 : N₀ = ⌈x ^ (u * 25)⌉₊ := by
    rw [hN₀]; unfold algebraMapNeZero artinLSeries_33; rw [powIdentity_810 hx0.le]; simp only [Nat.cast_ofNat, hUEqTwo]
  have hCardEquiv : κ = ⌈x ^ (A₁ * 2)⌉₊ := by
    rw [hκ]; unfold zilberPinkHeightsIdentity; rw [Real.rpow_neg hx0.le, inv_inv, powIdentity_810 hx0.le]
    simp only [Nat.cast_ofNat]
  have hPowIdentity_501 : N' = ⌈x ^ (u * k * k * (25 * C))⌉₊ := by
    rw [hN']; unfold matrixEqN aevalDistinct_6 artinLSeries_22 artinLSeries_33
    rw [powIdentity_810 hx0.le, powIdentity_810 hx0.le, ← Real.rpow_mul hx0.le, hUEqTwo, hNInProof_22]
  have hNEqPow : N'' = ⌈(10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)) ^ 2⌉₊ := by
    rw [hNLeM]; unfold n2Impl
    rw [← hN', ← hAevalDistinctIdentity_3, ← hAevalDistinctIdentity_4, e3Impl, e4, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
  have hPowEqPowBound_33 : (N₀ : ℝ) ≤ x ^ (u * 25 + 1) := by rw [hPowIdentity_737]; exact powBoundInProof_1448 hx2 (by linarith)
  have hAlgebraMapIdentity_47 : (κ : ℝ) ≤ x ^ (A₁ * 2 + 1) := by rw [hCardEquiv]; exact powBoundInProof_1448 hx2 (by linarith)
  have hPowEqPowBound_41 : (N' : ℝ) ≤ x ^ (u * k * k * (25 * C) + 1) := by rw [hPowIdentity_501]; exact powBoundInProof_1448 hx2 hMulEqMulNonneg_72
  have hA0Impl := Real.rpow_pos_of_pos hx0 (u * k * k * C)
  have hB0 := Real.rpow_pos_of_pos hx0 (u * k * k * (30 * k) * C)
  have hPowEqMulNonneg_23 : 0 ≤ x ^ (u * k * k * C) * N' := mul_nonneg hA0Impl.le (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ u := mono hx1 E1Impl
  · rw [e1, e2]; exact mono hx1 E2
  · rw [e2, e3Impl]; exact mono hx1 E3
  · rw [e3Impl, e4]; exact mono hx1 SubPairwiseCondition
  · rw [e4, hAsIdealIffValuation]; exact mono hx1 FullCondition
  · push_cast; rw [e2]
    exact le_trans (mulLeMax hx1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hPowEqPowBound_33 hAlgebraMapIdentity_47) (mono hx1 E6)
  · rw [e3Impl, e4, ← Real.rpow_mul hx0.le]; exact mono hx1 E7
  · rw [hCardEquiv]; exact oneBound_239 (Real.rpow_pos_of_pos hx0 _)
  · rw [hPowIdentity_501]; exact oneBound_239 (Real.rpow_pos_of_pos hx0 _)
  · rw [hNEqPow]; exact oneBound_239 (pow_pos (by linarith) 2)
  · rw [e4]; exact le_trans hPowEqPowBound_41 (mono hx1 E8)
  · have hAN : x ^ (u * k * k * C) * N' ≤ x ^ (u * k * k * (30 * k) * C) :=
      le_trans (mulLeMax hx1 hA0Impl.le (Nat.cast_nonneg _) le_rfl hPowEqPowBound_41) (mono hx1 NumberFieldIndepConditionCondition_4)
    have hB : 10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C) ≤
        11 * x ^ (u * k * k * (30 * k) * C) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) hB 2
    have hPowIdentity_174 : (11 * x ^ (u * k * k * (30 * k) * C)) ^ 2 =
        121 * x ^ (u * k * k * (30 * k) * C * 2) := by
      rw [mul_pow, powIdentity_810 hx0.le]; norm_num
    have hE1 : 1 ≤ x ^ (u * k * k * (30 * k) * C * 2) := Real.one_le_rpow hx1 hE0
    have hc := Nat.ceil_lt_add_one
      (sq_nonneg (10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)))
    have hValueEqZero_38 := coeffMemW (c := 122) (p := u * k * k * (30 * k) * C * 2) hx1 (by linarith)
    rw [hNEqPow, hAsIdealIffValuation]
    exact le_trans (by linarith) (le_trans hValueEqZero_38 (mono hx1 hAdjugate))
  · push_cast
    rw [e4]
    have hValueNonneg_33 : (L : ℝ) ≤ x ^ u := le_trans hL (mono hx1 hau)
    have hr1 : (r : ℝ) + 1 ≤ x ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hrx
    have s1 := mulLeMax hx1 (Nat.cast_nonneg _) (by positivity) hValueNonneg_33 hr1
    have s2 := mulLeMax hx1 (by positivity) (Nat.cast_nonneg _) s1 hPowEqPowBound_33
    have s3Impl := mulLeMax hx1 (by positivity) (Nat.cast_nonneg _) s2 hAlgebraMapIdentity_47
    have s4Impl := mulLeMax hx1 (by positivity) (Nat.cast_nonneg _) s3Impl hPowEqPowBound_41
    have cardGt := mulLeMax hx1 (by positivity) (by positivity) s4Impl hr1
    exact le_trans cardGt (mono hx1 mulLeMul)

end HnPosHmPosTheory

theorem sideBound : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side →
    ∀ (subringMvPolynomial_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ),
    SearchProcedureCarrier C cp A₁ a x η n m side subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 →
      x ≤ carrierInProof_14 ∧ carrierInProof_14 ≤ hOneNeZero ∧ hOneNeZero ≤ hOrder_17 ∧ hOrder_17 ≤ nEq_2 ∧ nEq_2 ≤ x ^ depInProof_5 C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ hOneNeZero ∧
      hOrder_17 ^ C ≤ nEq_2 ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ nEq_2 ∧ (N'' : ℝ) ≤ x ^ depInProof_5 C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ nEq_2 ∧ (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧
      2 * r ≤ n ∧ ((ofNatCond C : ℝ) + 7) * n ≤ side / 2 ∧ ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp ∧ C ≤ x ∧
      4 * C / cp ≤ x := by
  intro C cp ϑ A₁ a
  obtain ⟨periodPairWeierstrassP_2, hxL⟩ := logBound_97 (2 * ((ofNatCond C : ℝ) + 7) + 2) 1 one_pos
  refine ⟨max (max 1000 C) (max (4 * C / cp) periodPairWeierstrassP_2), ?_⟩
  intro x hx η n m L side H subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 W
  have hXBound_8 : 1000 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have maxInProof_7 : C ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hMulEqLeTrans_11 : 4 * C / cp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  obtain ⟨-, realInProof_80, hpowImpl⟩ := hxL x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
  obtain ⟨hIdealIdentitySmall, addBoundCard, hGammaNePowNeZero, hIdealIdentitySmall_2, idealIdentity⟩ := HnPosHmPosTheory.small H W.r_eq hXBound_8 realInProof_80 hpowImpl
  have hrx : (r : ℝ) + 1 ≤ x := by
    have h2 : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast hGammaNePowNeZero
    push_cast at h2
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨g1, subgroupEquiv_8, subgroupEquiv_10, hSubgroupEquiv_9, hSubgroupEquiv_11, hSubgroupEquiv_7, hSubgroupEquiv, hSubgroupEquiv_4, hSubgroupEquiv_10, hSubgroupEquiv_5, hSubgroupEquiv_6, hSubgroupEquiv_8, hMvPowerSeriesMembership⟩ :=
    HnPosHmPosTheory.sqrtBound H.hOneLeC H.hLe_31 hXBound_8 H.hLe_5 hrx W.hProdIdentity W.hPowIdentity W.hEqInProof_25 W.hNIdentity W.hArtinLSeriesIdentity W.hArtinLSeriesIdentity_2
      W.hAevalDistinctIdentity W.hAevalDistinctIdentity_2
  exact ⟨g1, subgroupEquiv_8, subgroupEquiv_10, hSubgroupEquiv_9, hSubgroupEquiv_11, hSubgroupEquiv_7, hSubgroupEquiv, hSubgroupEquiv_4, hSubgroupEquiv_10, hSubgroupEquiv_5, hSubgroupEquiv_6, hSubgroupEquiv_8, hMvPowerSeriesMembership, hIdealIdentitySmall, addBoundCard, hGammaNePowNeZero, hIdealIdentitySmall_2,
    idealIdentity, maxInProof_7, hMulEqLeTrans_11⟩

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2
