import P.NumberFieldHouses.SlopeTwoReduction.PowIdentity

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
open ArithmeticFlatCondition_3 in
theorem logHLdef : ArithmeticFlatCondition_3 := by
  intro _ argumentInProof_2 F _ _ ι κ Φ Ψ _ n k c H q i hk hΦ hq hi1 hi2Impl hi0Impl
  classical
  set L : ℝ := Real.log q with hLdef
  have hq1Impl : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hq1Impl
  have hLogIdentity_3 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hLogIdentity_5 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi0Impl
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : 40 ≤ c.θ := H.small.2.1
  have hiL : L ≤ i * L := by nlinarith
  have hIsNonarchimedeanBound : c.θ ≤ 2 * (i * L) := by nlinarith
  obtain ⟨hfl, hE, hw⟩ := c.size
  obtain ⟨hSupportedEqSubalgebra, -, hM, hU, -⟩ := H.small
  obtain ⟨hahnSeriesSingle_10, ⟨U', hU'⟩, ⟨M', hM'⟩, hy'⟩ := H.flat
  have hU0Impl : H.U ≠ 0 := H.ne.2.1
  have hlam : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have hPowEqOneLePow_66 : k ≤ k ^ 3 := by nlinarith [Nat.one_le_pow 2 k (by omega)]
  have hPowEqPowLePowRight_84 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hNormLeMul : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := hlam f; omega
  have hK2 : 3 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hPowIdentity_155 : 3 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hPowIdentity_622 : 3 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith
  have subgroupInProof_124 : (27 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have extInProof_14 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have hPowIdentity_929 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have hMulEqJ : (c.E : ℝ) ≤ k := by exact_mod_cast hE
  have hLamIdentity_44 : ∀ f, (c.lam f : ℝ) ≤ (k : ℝ) ^ 2 := fun f => by exact_mod_cast hlam f
  have hHahnSeriesIdentity_5 : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hΦ
  set toFunFinsupp : ℕ := ⌈varLocalHeight H.U / L⌉₊ with useInProof_5
  have hMulEqBy_178 : varLocalHeight H.U ≤ toFunFinsupp * L := by
    have := Nat.le_ceil (varLocalHeight H.U / L)
    rwa [div_le_iff₀ hL] at this
  have hAddEqBy_175 : (toFunFinsupp : ℝ) * L ≤ varLocalHeight H.U + L := by
    have h := Nat.ceil_lt_add_one (div_nonneg (ArithmeticFlatCondition_3.valueNonneg_7 H.U) hL.le)
    have := mul_lt_mul_of_pos_right h hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at this
    linarith
  set e0 : ℕ := 60 * k ^ 4 * i with useInProof_7
  have he0 : (e0 : ℝ) * L = 60 * (k : ℝ) ^ 4 * (i * L) := by rw [useInProof_7]; push_cast; ring
  have hValuePos_26 : (0 : ℝ) ≤ c.θ := by linarith
  have hF1Impl : (k : ℝ) ^ 4 * c.θ ≤ 2 * ((k : ℝ) ^ 4 * (i * L)) := by
    have := mul_le_mul_of_nonneg_left hIsNonarchimedeanBound (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4); linarith
  have hMap_2 : 3 * ((k : ℝ) ^ 3 * c.θ) ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right hPowIdentity_622 hValuePos_26; linarith
  have hmapSpan : 3 * ((k : ℝ) ^ 2 * c.θ) ≤ (k : ℝ) ^ 3 * c.θ := by
    have := mul_le_mul_of_nonneg_right hPowIdentity_155 hValuePos_26; linarith
  have frameCondition_2 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right extInProof_14 hValuePos_26; linarith
  obtain ⟨m', hAddBound_15, hBBound_7⟩ := argumentInProof_2 F Φ H.y (H.Δ * H.U) ((q : ℤ) ^ e0) (12 * k ^ 3 * c.θ)
    (mul_ne_zero H.ne.1 hU0Impl) H.mean
  set β : 𝓞 F := (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) + m' * (H.Δ * H.U) with hAddIdentity_9
  have hS : varLocalHeight (H.Δ * H.U) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * finrankExp F) ≤
      30 * (k : ℝ) ^ 4 * c.θ := by
    have h1 := ArithmeticFlatCondition_3.mulLeAdd_3 H.Δ H.U
    have h2 : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ k * (12 * k ^ 3 * c.θ) :=
      mul_le_mul_of_nonneg_right hHahnSeriesIdentity_5 (by positivity)
    have h3 : (k : ℝ) * (12 * k ^ 3 * c.θ) = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
    linarith
  have hSe : 30 * (k : ℝ) ^ 4 * c.θ ≤ e0 * L := by rw [he0]; linarith
  have hLogIdentity_175 : ∀ f, varLocalHeight (β * H.y f) ≤ e0 * L := fun f => by have := hBBound_7 f; linarith
  have hByIdentity_840 : toFunFinsupp ≤ e0 := by
    have h : (toFunFinsupp : ℝ) * L ≤ e0 * L := by linarith
    exact_mod_cast le_of_mul_le_mul_right h hL
  obtain ⟨A0Impl, B, hUnivIdentity_2, hA0Impl, hB⟩ := H.solve β
  have hdivImpl : ∀ f ψ, ∃ a : 𝓞 F, ψ ∈ c.use f → B f * aeval c.z (c.μ f ψ) = H.Δ * H.U * a := by
    intro f ψ
    by_cases h : ψ ∈ c.use f
    · obtain ⟨a, ha⟩ := (hB f).2.2 ψ h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using hdivImpl
  set eT : ℕ := e0 + (10 * k ^ 3 - c.E + 1) * i with useInProof_8
  have hUnfoldIdentity_9 : c.E ≤ 10 * k ^ 3 := by omega
  have hG : ∀ f, ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) = 10 * (k : ℝ) ^ 3 - c.E - c.lam f := fun f => by
    rw [Nat.sub_sub, Nat.cast_sub (hNormLeMul f)]; push_cast; ring
  have hEBound : (eT : ℝ) * L = e0 * L + (10 * (k : ℝ) ^ 3 - c.E + 1) * (i * L) := by
    rw [useInProof_8]; push_cast [Nat.cast_sub hUnfoldIdentity_9]; ring
  have hLamEqLeSelfPow : ∀ f, c.lam f * i ≤ eT := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := hNormLeMul f; omega
    exact (Nat.mul_le_mul_right i h1).trans (Nat.le_add_left _ _)
  have hLamIdentity_39 : ∀ f, e0 ≤ eT - c.lam f * i := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := hNormLeMul f; omega
    have := Nat.mul_le_mul_right i h1
    omega
  clear_value β eT e0 toFunFinsupp L
  obtain ⟨Y, hY⟩ : ∃ Y : Ext ι Φ Ψ → 𝓞 F, Y = Sum.elim c.z (Sum.elim ![H.U, H.M, m' * H.Δ, A0Impl]
      (Sum.elim (fun p : Φ × Bool => if p.2 then B p.1 else β * H.y p.1)
        (fun t : Φ × Ψ × Bool => if t.2.1 ∈ c.use t.1 then
          (if t.2.2 then H.Δ * a t.1 t.2.1 else H.y t.1 * aeval c.z (c.μ t.1 t.2.1)) else 0))) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Ext ι Φ Ψ → ℕ, e = Sum.elim (fun l => c.w l * i) (Sum.elim ![toFunFinsupp, i, e0 - toFunFinsupp, eT - toFunFinsupp]
      (Sum.elim (fun p : Φ × Bool => if p.2 then eT - c.lam p.1 * i else e0 + (10 * k ^ 3 - c.E - c.lam p.1) * i)
        (fun t : Φ × Ψ × Bool => if t.2.2 then eT - c.lam t.1 * i + min (c.mu t.1 t.2.1) (k ^ 2) * i - toFunFinsupp
          else (10 * k ^ 3 - c.E - c.lam t.1 + min (c.mu t.1 t.2.1) (k ^ 2)) * i))) := ⟨_, rfl⟩
  have evalIff_4 : ∀ l, Y (.inl l) = c.z l := fun l => by rw [hY]; rfl
  have elimInr_9 : Y (.inr (.inl 0)) = H.U := by rw [hY]; rfl
  have valuationInProof_88 : Y (.inr (.inl 1)) = H.M := by rw [hY]; rfl
  have zModMatrix : Y (.inr (.inl 2)) = m' * H.Δ := by rw [hY]; rfl
  have hInrIdentity_46 : Y (.inr (.inl 3)) = A0Impl := by rw [hY]; rfl
  have valuationLePow_5 : ∀ f, Y (.inr (.inr (.inl (f, false)))) = β * H.y f := fun f => by rw [hY]; rfl
  have powBoundInProof_77 : ∀ f, Y (.inr (.inr (.inl (f, true)))) = B f := fun f => by rw [hY]; rfl
  have elimInr_38 : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, false)))) =
      if ψ ∈ c.use f then H.y f * aeval c.z (c.μ f ψ) else 0 := fun f ψ => by rw [hY]; rfl
  have vA : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, true)))) = if ψ ∈ c.use f then H.Δ * a f ψ else 0 :=
    fun f ψ => by rw [hY]; rfl
  have ez : ∀ l, e (.inl l) = c.w l * i := fun l => by rw [he]; rfl
  have hInrIdentity_18 : e (.inr (.inl 0)) = toFunFinsupp := by rw [he]; rfl
  have mulBoundInProof_3 : e (.inr (.inl 1)) = i := by rw [he]; rfl
  have em : e (.inr (.inl 2)) = e0 - toFunFinsupp := by rw [he]; rfl
  have hInrEqSub : e (.inr (.inl 3)) = eT - toFunFinsupp := by rw [he]; rfl
  have eyImpl : ∀ f, e (.inr (.inr (.inl (f, false)))) = e0 + (10 * k ^ 3 - c.E - c.lam f) * i := fun f => by
    rw [he]; rfl
  have eB : ∀ f, e (.inr (.inr (.inl (f, true)))) = eT - c.lam f * i := fun f => by rw [he]; rfl
  have mvPolynomialInProof_12 : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) =
      (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i := fun f ψ => by rw [he]; rfl
  have eA : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, true)))) =
      eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - toFunFinsupp := fun f ψ => by rw [he]; rfl
  refine ⟨Y, e, fun l => ⟨evalIff_4 l, ez l⟩, elimInr_9, valuationInProof_88, mulBoundInProof_3, fun f ψ => ⟨mvPolynomialInProof_12 f ψ, fun h => by rw [elimInr_38, if_pos h]⟩, ?_, ?_⟩
  ·
    have hIsIntegralIdentity_4 : c.θ ≤ i * L + L := by linarith only [hi2Impl]
    have hLeAddRightIdentity_6 : toFunFinsupp ≤ eT := by rw [useInProof_8]; exact hByIdentity_840.trans (Nat.le_add_right _ _)
    have hL1Impl : (1 : ℝ) / 2 ≤ L := by linarith only [hL2, hLogIdentity_3]
    have hPowEqMulLeMulOfNonnegRight_23 : 27 * L ≤ (k : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_right subgroupInProof_124 hL.le
    have hPowEqBy_331 : 3 * ((k : ℝ) ^ 2 * L) ≤ (k : ℝ) ^ 3 * L := by
      have := mul_le_mul_of_nonneg_right hPowIdentity_155 hL.le; linarith
    have hPowEqBy_339 : 3 * ((k : ℝ) * L) ≤ (k : ℝ) ^ 2 * L := by
      have := mul_le_mul_of_nonneg_right hK2 hL.le; linarith
    have hKL : (k : ℝ) ≤ 2 * ((k : ℝ) * L) := by
      have := mul_le_mul_of_nonneg_left hL1Impl (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    have hMulEqMulNonneg_65 : 0 ≤ (i : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have hMulEqMulNonneg_54 : 0 ≤ (e0 : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have hValueEqZero_39 : (0 : ℝ) ≤ toFunFinsupp * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have hmapPow : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have hPowEqMulLeMulOfNonnegLeft_3 : (k : ℝ) ^ 3 * (i * L) ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have hPowEqMulLeMulOfNonnegLeft_5 : (k : ℝ) ^ 2 * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have hUnfoldIdentity_3 : varLocalHeight (0 : 𝓞 F) = 0 := by unfold varLocalHeight; simp [house]
    have hflat0 : RedBaseCondition n (0 : 𝓞 F) := by simpa using hahnSeriesSingle_10 0
    have hLogIdentity_25 : varLocalHeight H.U ≤ e0 * L := by linarith only [hU, hMap_2, frameCondition_2, hValuePos_26, hSe]
    have hIsIntegralEqTowerTop : 0 ≤ (1 + (k : ℝ) ^ 2) * c.θ := mul_nonneg (by positivity) hValuePos_26
    have hScEqBy_4 : (eT : ℝ) * L ≤ 71 * (k : ℝ) ^ 4 * c.θ := by
      have h1 : (c.E : ℝ) * (i * L) ≥ 0 := mul_nonneg (Nat.cast_nonneg _) hMulEqMulNonneg_65
      rw [hEBound, he0]; linarith only [h1, hmapPow, hPowEqMulLeMulOfNonnegLeft_3, hi1, hMap_2, frameCondition_2, hValuePos_26]
    intro l
    rcases l with l | j | ⟨f, _ | _⟩ | ⟨f, ψ, _ | _⟩
    · rw [evalIff_4, ez]
      obtain ⟨-, hwk, hzf, hzlImpl⟩ := hw l
      have hwr : (c.w l : ℝ) ≤ k := by exact_mod_cast hwk
      have h1 : (c.w l : ℝ) * (i * L) ≤ k * c.θ := mul_le_mul hwr hi1 hMulEqMulNonneg_65 (by positivity)
      have h2 : (k : ℝ) * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right hPowIdentity_929 hValuePos_26
      have h3 : (c.w l : ℝ) * c.θ ≤ c.w l * (i * L) + c.w l * L := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hIsIntegralIdentity_4 (by positivity)
      have h4 : (c.w l : ℝ) * L ≤ k * L := mul_le_mul_of_nonneg_right hwr hL.le
      refine ⟨hzf, ?_, ?_⟩ <;> rw [Nat.cast_mul]
      · linarith only [h1, h2, frameCondition_2, hValuePos_26]
      · linarith only [hzlImpl, h3, h4, hPowEqBy_339, hPowEqBy_331, hPowEqMulLeMulOfNonnegRight_23, hL]
    · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      · rw [elimInr_9, hInrIdentity_18]
        refine ⟨by rw [hU']; exact hahnSeriesSingle_10 U', by linarith only [hAddEqBy_175, hU, hiL, hi1, hMap_2, frameCondition_2, hValuePos_26],
          by linarith only [hMulEqBy_178, hPowEqMulLeMulOfNonnegRight_23, hL]⟩
      · rw [valuationInProof_88, mulBoundInProof_3]
        refine ⟨by rw [hM']; exact hahnSeriesSingle_10 M', by linarith only [hi1, frameCondition_2, hValuePos_26], by linarith only [hM, hIsIntegralIdentity_4, hPowEqMulLeMulOfNonnegRight_23, hL]⟩
      · rw [zModMatrix, em]
        have hN : varLocalHeight ((((q : ℤ) ^ e0 : ℤ) : 𝓞 F)) ≤ e0 * L := by
          have hc : (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) = (((q : ℤ) ^ e0 : ℤ) : F) := by simp
          have h1 : house (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) ≤ (q : ℝ) ^ e0 := by
            rw [hc, house_intCast]; push_cast; exact (abs_of_nonneg (by positivity)).le
          have h2 : (1 : ℝ) ≤ (q : ℝ) ^ e0 := one_le_pow₀ (by linarith)
          have := logBound_76 h2 h1
          rw [Real.log_pow, ← hLdef] at this
          exact this
        have effectiveForm_25 : varLocalHeight β ≤ e0 * L := by linarith
        have hMeasurableSetIdentity : varLocalHeight (m' * H.Δ * H.U) ≤ Real.log 2 + e0 * L := by
          have : m' * H.Δ * H.U = β - (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) := by rw [hAddIdentity_9]; ring
          rw [this]
          exact logBound_89 hMulEqMulNonneg_54 effectiveForm_25 hN
        have hm := finrankBound_18 (x := m' * H.Δ) (Y := Real.log 2 + e0 * L      - varLocalHeight H.U) H.place.1 hU0Impl (by linarith only [hLogIdentity_25, hLogIdentity_3]) (by rw [sub_add_cancel]; exact hMeasurableSetIdentity)
        have hcmImpl : ((e0 - toFunFinsupp : ℕ) : ℝ) = e0 - toFunFinsupp := Nat.cast_sub hByIdentity_840
        refine ⟨by rw [mul_comm]; exact hahnSeriesSingle_10 m', ?_, ?_⟩ <;> rw [hcmImpl]
        · linarith only [he0, hmapPow, hValueEqZero_39, frameCondition_2, hValuePos_26]
        · linarith only [hm, hAddEqBy_175, hLogIdentity_5, hL2, hPowEqMulLeMulOfNonnegRight_23, hL]
      · rw [hInrIdentity_46, hInrEqSub]
        obtain ⟨hUse_11, hLtOfLtOfLeDistinct⟩ := hA0Impl
        have hsum : A0Impl * H.U = ∑ f, (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) := by
          rw [Finset.sum_sub_distrib]
          have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
          rw [h2, hUnivIdentity_2]; ring
        have hb0Impl : 0 ≤ e0 * L + (1 + (k : ℝ) ^ 2) * c.θ := add_nonneg hMulEqMulNonneg_54 (mul_nonneg (by positivity) hValuePos_26)
        have htermImpl : ∀ f ∈ (Finset.univ : Finset Φ),
            varLocalHeight (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) ≤
              Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ) := by
          intro f _
          have hl := (c.lead f).2.2
          have hlt : (c.lam f : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right (hLamIdentity_44 f) hValuePos_26
          refine logBound_89 hb0Impl ?_ ?_
          · have t1 := ArithmeticFlatCondition_3.mulLeAdd_3 H.M (β * H.y f * aeval c.z (c.Λ f))
            have t2 := ArithmeticFlatCondition_3.mulLeAdd_3 (β * H.y f) (aeval c.z (c.Λ f))
            have t3Impl := hLogIdentity_175 f
            linarith only [t1, t2, t3Impl, hl, hlt, hM]
          · have t1 := ArithmeticFlatCondition_3.mulLeAdd_3 (B f) (aeval c.z (c.Λ f))
            have t2 := (hB f).2.1
            linarith only [t1, t2, hl, hlt, hLogIdentity_25]
        have hUnivIdentity_32 := sumLeLog Finset.univ _ (add_nonneg (Real.log_nonneg (by norm_num)) hb0Impl) htermImpl
        rw [← hsum, Finset.card_univ] at hUnivIdentity_32
        have hLogCard : Real.log (Fintype.card Φ + 1) ≤ k := by
          have t := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Fintype.card Φ + 1)
          linarith only [t, hHahnSeriesIdentity_5]
        have hLogEqLogNonneg_21 : 0 ≤ Real.log (Fintype.card Φ + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Φ)])
        have hA := finrankBound_18 (x := A0Impl) (Y := Real.log (Fintype.card Φ + 1) + (Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ)) - varLocalHeight H.U)
          H.place.1 hU0Impl (by linarith only [hLogEqLogNonneg_21, hLogIdentity_3, hLogIdentity_25, hIsIntegralEqTowerTop]) (by linarith only [hUnivIdentity_32])
        have hP1 : (1 + (k : ℝ) ^ 2) * c.θ ≤ (1 + (k : ℝ) ^ 2) * (i * L) + (1 + (k : ℝ) ^ 2) * L := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left hIsIntegralIdentity_4 (by positivity)
        have hP2 : 0 ≤ (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * (i * L) := mul_nonneg (by linarith) hMulEqMulNonneg_65
        have hcTImpl : ((eT - toFunFinsupp : ℕ) : ℝ) = eT - toFunFinsupp := Nat.cast_sub hLeAddRightIdentity_6
        refine ⟨by rw [hLtOfLtOfLeDistinct]; exact hahnSeriesSingle_10 _, ?_, ?_⟩ <;> rw [hcTImpl]
        · linarith only [hScEqBy_4, hValueEqZero_39, frameCondition_2, hValuePos_26]
        · linarith only [hA, hEBound, hAddEqBy_175, hP1, hP2, hLogCard, hKL, hLogIdentity_5, hL2, hPowEqBy_339, hPowEqBy_331, hPowEqMulLeMulOfNonnegRight_23, hL, hLogIdentity_3]
    ·
      rw [valuationLePow_5, eyImpl]
      obtain ⟨y'', hBaseChangeEqAdd⟩ := hy' f
      have hGf := hG f
      have hLe_48 : 0 ≤ ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hMulEqMulNonneg_65
      have hIdealIdentityNotMem : ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) ≤ 10 * ((k : ℝ) ^ 3 * c.θ) := by
        have hEi : 0 ≤ (c.E : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hMulEqMulNonneg_65
        have hli : 0 ≤ (c.lam f : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hMulEqMulNonneg_65
        rw [hGf]; linarith only [hPowEqMulLeMulOfNonnegLeft_3, hEi, hli]
      refine ⟨by rw [hBaseChangeEqAdd, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact hahnSeriesSingle_10 _, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_mul]; linarith only [hIdealIdentityNotMem, hmapPow, he0, hMap_2, frameCondition_2, hValuePos_26]
      · have hAevalEqMultiset := hLogIdentity_175 f; rw [Nat.cast_add, Nat.cast_mul]; linarith only [hAevalEqMultiset, hLe_48, hPowEqMulLeMulOfNonnegRight_23, hL]
    ·
      rw [powBoundInProof_77, eB]
      obtain ⟨b', hb'⟩ := (hB f).1
      have hbasisInl := (hB f).2.1
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast hLamIdentity_39 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have h6Impl : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      refine ⟨by rw [hb']; exact hahnSeriesSingle_10 _, ?_, ?_⟩
      · linarith only [h5, hScEqBy_4, frameCondition_2, hValuePos_26]
      · linarith only [hbasisInl, h6Impl, hU, hSe, hMap_2, frameCondition_2, hValuePos_26, hPowEqMulLeMulOfNonnegRight_23, hL]
    ·
      rw [elimInr_38, mvPolynomialInProof_12]
      have hminImpl : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hcast : (((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i : ℕ) : ℝ) * L =
          (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) := by
        push_cast [Nat.cast_sub (hNormLeMul f), Nat.sub_sub]; ring
      have hC0Impl : 0 ≤ 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) := by
        have t1 := hLamIdentity_44 f; have t2 : (0 : ℝ) ≤ (min (c.mu f ψ) (k ^ 2) : ℕ) := Nat.cast_nonneg _
        linarith only [t1, t2, hMulEqJ, hK2, hPowIdentity_155]
      have hcomapImpl : 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) ≤ 10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 := by
        have t1 : (0 : ℝ) ≤ c.lam f := Nat.cast_nonneg _
        have t2 : (0 : ℝ) ≤ c.E := Nat.cast_nonneg _
        push_cast at hminImpl ⊢; linarith only [t1, t2, hminImpl]
      have hupImpl : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) ≤
          (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * c.θ :=
        mul_le_mul hcomapImpl hi1 hMulEqMulNonneg_65 (by positivity)
      have hMulNonnegIdentity_26 := mul_nonneg hC0Impl hMulEqMulNonneg_65
      split_ifs with h
      · have hμ := c.term f ψ h
        have hmuImpl : c.mu f ψ ≤ k ^ 2 := hμ.1.2.2.2
        have htermImpl := H.term f ψ h
        obtain ⟨y'', hBaseChangeEqAdd⟩ := hy' f
        have hmu' : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) = c.mu f ψ := by rw [min_eq_left hmuImpl]
        rw [hmu'] at hcast hC0Impl hcomapImpl hupImpl hMulNonnegIdentity_26
        have hP : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ ≤
            (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * (i * L) + (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * L := by
          have t1 := mul_le_mul_of_nonneg_left hIsIntegralIdentity_4 hC0Impl
          have t2 := mul_le_mul_of_nonneg_right hcomapImpl hL.le
          linarith only [t1, t2]
        refine ⟨by rw [hBaseChangeEqAdd, mul_assoc]; exact hahnSeriesSingle_10 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [hupImpl, hMap_2, hmapSpan, frameCondition_2, hValuePos_26]
        · linarith only [htermImpl, hP, hPowEqBy_331, hPowEqMulLeMulOfNonnegRight_23, hL]
      · refine ⟨hflat0, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [hupImpl, hMap_2, hmapSpan, frameCondition_2, hValuePos_26]
        · rw [hUnfoldIdentity_3]; linarith only [hMulNonnegIdentity_26, hPowEqMulLeMulOfNonnegRight_23, hL]
    ·
      rw [vA, eA]
      have hminImpl : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hle : toFunFinsupp ≤ eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i :=
        (hByIdentity_840.trans (hLamIdentity_39 f)).trans (Nat.le_add_right _ _)
      have hcast : ((eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - toFunFinsupp : ℕ) : ℝ) * L =
          ((eT - c.lam f * i : ℕ) : ℝ) * L + (min (c.mu f ψ) (k ^ 2) : ℕ) * (i * L) - toFunFinsupp * L := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast hLamIdentity_39 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h3 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := by
        push_cast at hminImpl ⊢; exact mul_le_mul hminImpl hi1 hMulEqMulNonneg_65 (by positivity)
      have h4 : 0 ≤ ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hMulEqMulNonneg_65
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have h6Impl : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      split_ifs with h
      · have hμ := c.term f ψ h
        have hmuImpl : (c.mu f ψ : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hμ.1.2.2.2
        have hMulLeB_3 : H.Δ * a f ψ * H.U = B f * aeval c.z (c.μ f ψ) := by rw [ha f ψ h]; ring
        have hl : varLocalHeight (H.Δ * a f ψ * H.U) ≤ (c.θ + c.mu f ψ * c.θ) + varLocalHeight H.U := by
          rw [hMulLeB_3]
          have t1 := ArithmeticFlatCondition_3.mulLeAdd_3 (B f) (aeval c.z (c.μ f ψ))
          have t2 := (hB f).2.1
          have t3Impl := hμ.2
          linarith only [t1, t2, t3Impl]
        have hmt : (c.mu f ψ : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right hmuImpl hValuePos_26
        have hA := finrankBound_18 H.place.1 hU0Impl (add_nonneg hValuePos_26 (mul_nonneg (Nat.cast_nonneg _) hValuePos_26)) hl
        refine ⟨hahnSeriesSingle_10 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, hValueEqZero_39, hScEqBy_4, hMap_2, hmapSpan, frameCondition_2, hValuePos_26]
        · linarith only [hA, h6Impl, h4, hAddEqBy_175, hU, hSe, hmt, hMap_2, hmapSpan, frameCondition_2, hValuePos_26, hLogIdentity_5, hL2, hPowEqMulLeMulOfNonnegRight_23, hL]
      · refine ⟨hflat0, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, hValueEqZero_39, hScEqBy_4, hMap_2, hmapSpan, frameCondition_2, hValuePos_26]
        · rw [hUnfoldIdentity_3]; linarith only [h6Impl, h4, hAddEqBy_175, hU, hSe, hMap_2, frameCondition_2, hValuePos_26, hPowEqMulLeMulOfNonnegRight_23, hL]
  ·
    have hq0Impl : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have primrecGtEncode : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, evalIff_4, ez]
    have hΛ : ∀ f, aeval (fun l => (c.z l : F) / (q : F) ^ (c.w l * i)) (c.Λ f) =
        ((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i) :=
      fun f => aevalIdentity_85 _ _ _ _ _ (c.lead f).1.2.2.1
    have hLeAddRightIdentity_6 : toFunFinsupp ≤ eT := by rw [useInProof_8]; exact hByIdentity_840.trans (Nat.le_add_right _ _)
    intro j
    rcases j with j | _ | ⟨f, ψ, _ | _⟩
    · obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
      simp only [mvPolynomialExt]
      rw [aeval_rename, primrecGtEncode, aevalIdentity_85 c.w c.z (q : F) i D hD.2.2.1, hz]
      simp
    · simp only [mvPolynomialExt, map_sub, map_mul, map_sum, aeval_X, aeval_rename, primrecGtEncode, hΛ]
      simp only [valuationInProof_88, mulBoundInProof_3, valuationLePow_5, eyImpl, hInrIdentity_46, hInrEqSub, elimInr_9, hInrIdentity_18, powBoundInProof_77, eB]
      have hx : ∀ f, i + (e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.lam f * i) = eT := fun f => by
        have h1 : 10 * k ^ 3 - c.E - c.lam f + 1 + c.lam f = 10 * k ^ 3 - c.E + 1 := by have := hNormLeMul f; omega
        rw [useInProof_8, ← h1]; ring
      have t1 : ∀ f, (H.M : F) / (q : F) ^ i * (((β * H.y f : 𝓞 F) : F) / (q : F) ^ (e0 + (10 * k ^ 3 - c.E - c.lam f) * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i))) =
          ((H.M * (β * H.y f * aeval c.z (c.Λ f)) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [powIdentity_193 _ _ rfl, powIdentity_193 _ _ (hx f)]; push_cast; ring
      have t2 : ∀ f, ((B f : 𝓞 F) : F) / (q : F) ^ (eT - c.lam f * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i)) =
          ((B f * aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [powIdentity_193 _ _ (Nat.sub_add_cancel (hLamEqLeSelfPow f))]; push_cast; ring
      have t3Impl : (A0Impl : F) / (q : F) ^ (eT - toFunFinsupp) * ((H.U : F) / (q : F) ^ toFunFinsupp) = ((A0Impl * H.U : 𝓞 F) : F) / (q : F) ^ eT := by
        rw [powIdentity_193 _ _ (Nat.sub_add_cancel hLeAddRightIdentity_6)]; push_cast; ring
      rw [Finset.mul_sum]
      simp only [t1, t2, t3Impl]
      rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      have key : (∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f))) - A0Impl * H.U - ∑ f, B f * aeval c.z (c.Λ f) = 0 := by
        have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
        rw [h2, hUnivIdentity_2]; ring
      have := congrArg ((↑) : 𝓞 F → F) key
      push_cast at this ⊢
      exact this
    · by_cases h : ψ ∈ c.use f
      · simp only [mvPolynomialExt, if_pos h]
        have hμ := (c.term f ψ h).1
        have hmuImpl : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, map_add, map_one, aeval_X, aeval_rename, primrecGtEncode,
          aevalIdentity_85 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [zModMatrix, em, elimInr_9, hInrIdentity_18, elimInr_38, mvPolynomialInProof_12, valuationLePow_5, eyImpl, if_pos h, min_eq_left hmuImpl]
        have hYEqSingle : e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
            e0 + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := by ring
        rw [powIdentity_193 _ _ (Nat.sub_add_cancel hByIdentity_840), powIdentity_193 _ _ hYEqSingle, pow_add]
        rw [hAddIdentity_9]
        field_simp
        push_cast
        ring
      · simp only [mvPolynomialExt, if_neg h, map_zero]
    · by_cases h : ψ ∈ c.use f
      · simp only [mvPolynomialExt, if_pos h]
        have hμ := (c.term f ψ h).1
        have hmuImpl : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, primrecGtEncode, aevalIdentity_85 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [powBoundInProof_77, eB, vA, eA, if_pos h, elimInr_9, hInrIdentity_18, min_eq_left hmuImpl]
        have hle : toFunFinsupp ≤ eT - c.lam f * i + c.mu f ψ * i := (hByIdentity_840.trans (hLamIdentity_39 f)).trans (Nat.le_add_right _ _)
        rw [powIdentity_193 _ _ rfl, powIdentity_193 _ _ (Nat.sub_add_cancel hle), ← sub_div,
          div_eq_zero_iff]
        left
        have := congrArg ((↑) : 𝓞 F → F) (ha f ψ h)
        push_cast at this ⊢
        rw [this]; ring
      · simp only [mvPolynomialExt, if_neg h, map_zero]

end Arithmetic.Flat
