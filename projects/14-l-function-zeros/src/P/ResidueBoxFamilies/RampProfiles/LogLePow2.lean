module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RampProfiles.LogLeSqrt2


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeRpowLeRpowOfExponentLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter ArtinLSeries.ProjectiveLineCones

open Classical

theorem powLeSqrt_7 {C₀ A Θ t x o : ℝ} {r M c N : ℕ} (hC₀ : 1 ≤ C₀) (hΘ : 100 ≤ Θ) (hPowLeT : Θ ^ c ≤ t)
    (hxc : x ^ c ≤ t) (hr : (r : ℝ) ≤ x + 1) (hONonneg_2 : 0 ≤ o) (ho : o ≤ t ^ (-(6 / 10 : ℝ)))
    (hM : 1 ≤ (M : ℝ)) (hCBound_7 : 40 ≤ c) (hCNotMemAdjoin : 20 * A ≤ c) (hN : 200 * (4 * C₀ + 1) ≤ N) (cardInProof_126 : 40 * N ≤ c) :
    C₀ * r ^ 2 * o + t ^ (-(9 / 10 : ℝ)) ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
  have hc0 : 0 < c := by omega
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have ht1Impl : 1 ≤ t := le_trans (one_le_pow₀ hOneStrictBound_2) hPowLeT
  have ht0Impl : 0 ≤ t := by linarith
  set b : ℝ := t ^ ((1 : ℝ) / 40) with hb
  have hbpImpl : ∀ k : ℕ, b ^ k = t ^ ((k : ℝ) / 40) := by
    intro k
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul ht0Impl]
    congr 1
    ring
  have hb1 : 1 ≤ b := Real.one_le_rpow ht1Impl (by norm_num)
  have hb0Impl : 0 < b := by linarith
  have htbImpl : t = b ^ 40 := by rw [hbpImpl]; norm_num
  have isIntegralAdjoin_72 : 200 * (4 * C₀ + 1) ≤ b := by
    have h1 : ((100 : ℝ) ^ N) ^ 40 ≤ b ^ 40 := by
      rw [← htbImpl, ← pow_mul]
      calc (100 : ℝ) ^ (N * 40) ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
        _ ≤ t := hPowLeT
    have h2 : (100 : ℝ) ^ N ≤ b := le_of_pow_le_pow_left₀ (by norm_num) hb0Impl.le h1
    have h3 : (1 : ℝ) + N * 99 ≤ (1 + 99) ^ N := one_add_mul_le_pow (by norm_num) N
    norm_num at h3
    have h4 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hxb : x ≤ b := by
    by_contra hlt
    push_neg at hlt
    have h1 : b ^ c < x ^ c := pow_lt_pow_left₀ hlt hb0Impl.le (by omega)
    have h2 : b ^ 40 ≤ b ^ c := pow_le_pow_right₀ hb1 hCBound_7
    linarith
  have hr2Impl : (r : ℝ) ^ 2 ≤ 4 * b ^ 2 := by
    have h1 : (r : ℝ) ≤ 2 * b := by linarith
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have ho' : o ≤ (b ^ 24)⁻¹ := by
    rw [hbpImpl, ← Real.rpow_neg ht0Impl]
    convert ho using 2
    norm_num
  have hPowEqLeTrans_27 : t ^ (-(9 / 10 : ℝ)) = (b ^ 36)⁻¹ := by
    rw [hbpImpl, ← Real.rpow_neg ht0Impl]
    norm_num
  have hZModEqBy_4 : (b ^ 2)⁻¹ ≤ Θ ^ (-A) := by
    rcases le_or_gt A 0 with hA | hA
    · have h1 : 1 ≤ Θ ^ (-A) := Real.one_le_rpow hOneStrictBound_2 (by linarith)
      have h2 : (b ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
      linarith
    · rw [Real.rpow_neg (by linarith)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      have hcpos : (0 : ℝ) < c := by exact_mod_cast hc0
      calc Θ ^ A = (Θ ^ c) ^ (A / c) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1
            field_simp
        _ ≤ t ^ (A / c) := Real.rpow_le_rpow (by positivity) hPowLeT (by positivity)
        _ ≤ t ^ (((2 : ℕ) : ℝ) / 40) := by
            apply Real.rpow_le_rpow_of_exponent_le ht1Impl
            rw [div_le_iff₀ hcpos]
            push_cast
            linarith
        _ = b ^ 2 := (hbpImpl 2).symm
  have hOneLeSM : 1 ≤ Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt hM
    rwa [Real.sqrt_one] at h1
  set u : ℝ := b⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hb0Impl
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hbu : b * u = 1 := mul_inv_cancel₀ hb0Impl.ne'
  have hKMembership_3 : (4 * C₀ + 1) * u ≤ 1 / 200 := by
    have h1 : 200 * (4 * C₀ + 1) * u ≤ b * u := mul_le_mul_of_nonneg_right isIntegralAdjoin_72 hu0.le
    rw [hbu] at h1
    linarith
  have hPowEqPowAdd_3 : (b ^ 24)⁻¹ = u ^ 24 := by rw [hu, inv_pow]
  have hPowEqInvPow_2 : (b ^ 36)⁻¹ = u ^ 36 := by rw [hu, inv_pow]
  have e2 : (b ^ 2)⁻¹ = u ^ 2 := by rw [hu, inv_pow]
  have e22 : b ^ 2 * u ^ 24 = u ^ 22 := by
    have h1 : b ^ 2 * u ^ 24 = (b * u) ^ 2 * u ^ 22 := by ring
    rw [h1, hbu]
    ring
  have memComplSingletonIff_2 : u ^ 22 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have pointsInProof_13 : u ^ 36 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hAlgebraMapNeMapZero : 0 ≤ C₀ := by linarith
  have hPowEqHo : o ≤ u ^ 24 := hPowEqPowAdd_3 ▸ ho'
  have L1 : C₀ * r ^ 2 * o ≤ 4 * C₀ * u ^ 22 := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hr2Impl hAlgebraMapNeMapZero) hPowEqHo hONonneg_2 (by positivity)
    calc C₀ * r ^ 2 * o ≤ C₀ * (4 * b ^ 2) * u ^ 24 := h1
      _ = 4 * C₀ * (b ^ 2 * u ^ 24) := by ring
      _ = 4 * C₀ * u ^ 22 := by rw [e22]
  have R1Impl : u ^ 2 / 200 ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
    have hFrameIdentity_4 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    have h1 : u ^ 2 ≤ Θ ^ (-A) * Real.sqrt M := by
      rw [← e2]
      calc (b ^ 2)⁻¹ ≤ Θ ^ (-A) := hZModEqBy_4
        _ = Θ ^ (-A) * 1 := (mul_one _).symm
        _ ≤ Θ ^ (-A) * Real.sqrt M := mul_le_mul_of_nonneg_left hOneLeSM hFrameIdentity_4
    linarith
  rw [hPowEqLeTrans_27, hPowEqInvPow_2]
  have h3 : 4 * C₀ * u ^ 22 ≤ 4 * C₀ * u ^ 3 := mul_le_mul_of_nonneg_left memComplSingletonIff_2 (by linarith)
  have h4 : (4 * C₀ + 1) * u ^ 3 = u ^ 2 * ((4 * C₀ + 1) * u) := by ring
  have h5 : u ^ 2 * ((4 * C₀ + 1) * u) ≤ u ^ 2 * (1 / 200) := mul_le_mul_of_nonneg_left hKMembership_3 (by positivity)
  nlinarith

theorem logLePow_77 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (unpairPair : ℕ) (D R o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ unpairPair →
    (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.AtTopMeasureCondition sc Q₁ ((MatrixInProof.matrixInProof_42 (g a)).of_applyInProof h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : SpecAlgebraicClosureCarrier, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (famBox_5 r S.st.y)))
        ((unpairPair : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨C₀, hLogBoundIdentity_6, hC₀⟩ := ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory.logLeSqrt_2
  refine ⟨C₀, fun C hC A => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC₀ C hC ce
  refine ⟨max (max c₁ 40) (max ⌈20 * A⌉₊ (40 * ⌈200 * (4 * C₀ + 1)⌉₊)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ unpairPair D R o ε U δ hS hSt hr1 hrm hmn hD hValueNonneg_21 hOneBound_22 hq' hlq hY houseCoeff hConstL
    hε0 hSubMemPow hD0 isHomogeneousTotalDegree_4 hR1 hNeInProof hONonneg_2 ho hδ extInProof hU2Impl hByIdentity S Q₀ Q₁ _ _ h1 h2 h3 h4 h5 h6Impl J R' hPowEqLeCeil hHRIdentity v hvImpl
  have hT0Impl : 0 ≤ sc.T := le_trans (by positivity) hByIdentity.1
  have hU : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h7 := Real.rpow_nonneg hT0Impl (1 / 1000 : ℝ)
    linarith
  have hinImpl := hc₁ c (by omega) Θ B x w sc h η m r σ₀ g q q' unpairPair D R o ε U δ hS hSt hr1 hrm hmn hD hq' hlq houseCoeff hConstL
    hD0 isHomogeneousTotalDegree_4 hR1 hNeInProof hONonneg_2 ho hδ hU S v
  have hh : 0 ≤ 2 / 5 * h := by
    have h7 : 0 ≤ sc.T ^ c := by positivity
    have h8Impl := hS.hPowLeH
    linarith
  rw [Real.coe_toNNReal _ hh]
  have hx1 : 1 < ⌈x⌉₊ := by
    have h7 := hSt.hNBound
    have h8Impl := hS.addBound_6
    omega
  have hx : (1 : ℝ) < x := by exact_mod_cast Nat.lt_ceil.1 hx1
  have hr : (r : ℝ) ≤ x + 1 := by
    have h7 : (r : ℝ) ≤ m := by exact_mod_cast hrm
    have h8Impl : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.addBound_6
    have h9Impl := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    linarith
  have hM : 1 ≤ (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) := by
    haveI := hNeInProof
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (σ₀ × Fin (r + 1)))
  have hCNotMemAdjoin : 20 * A ≤ c := by
    have h7 := Nat.le_ceil (20 * A)
    have h8Impl : (⌈20 * A⌉₊ : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈20 * A⌉₊ ≤ c)
    linarith
  have hErrBound := powLeSqrt_7 (C₀ := C₀) (A := A) (N := ⌈200 * (4 * C₀ + 1)⌉₊) hLogBoundIdentity_6 hSt.ge hSt.pow_le hS.tEqLeSelfPowLe hr
    hONonneg_2 ho hM (by omega) hCNotMemAdjoin (Nat.le_ceil _) (by omega)
  exact fun X hX => (hinImpl X hX).imp fun _ hu => ⟨hu.1, hu.2.trans hErrBound⟩

end ArtinLSeries.RampProfiles.PowLeRpowLeRpowOfExponentLeTheory
