import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlCondition.filterInProof.PowBoundAddBoundLamSqLeData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition

theorem expLeCard_2 {n : ℕ} {σ : Type} [Fintype σ] (J t memOfValuationLeOne : ℝ) (z : σ → ℝ)
    (hJImpl : 20 ≤ J) (differentiableOnEqExp : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hValueNonneg_30 : memOfValuationLeOne = 11 * t)
    (hz : ∀ α, t ^ 2 ≤ z α) (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * memOfValuationLeOne - z α) ≤ J⁻¹ := by
  have hJ0Impl : 0 < J := by linarith
  have hLogIdentity_9 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht0Impl : 0 ≤ t := by linarith
  have h3 : 3 * Real.log J = Real.log (J ^ 3) := by rw [Real.log_pow]; norm_num
  have hw : Real.exp (-(3 * Real.log J)) = (J ^ 3)⁻¹ := by
    rw [Real.exp_neg, h3, Real.exp_log (by positivity)]
  have htermImpl : ∀ α, 2 * Real.exp (n * memOfValuationLeOne - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    intro α
    rw [← hw]
    have h1 : (n : ℝ) * memOfValuationLeOne - z α ≤ -(3 * Real.log J) := by
      rw [hValueNonneg_30]
      have := hz α
      nlinarith [mul_nonneg ht0Impl (sub_nonneg.2 ht)]
    have := Real.exp_le_exp.mpr h1
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * (J ^ 3)⁻¹ := by positivity
  calc ∑ α, 2 * Real.exp (n * memOfValuationLeOne - z α) ≤ ∑ _α : σ, 2 * (J ^ 3)⁻¹ :=
        Finset.sum_le_sum fun α _ => htermImpl α
    _ = (Fintype.card σ : ℝ) * (2 * (J ^ 3)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ J * (2 * (J ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hcard hc0
    _ = 2 / J * J⁻¹ := by field_simp <;> ring
    _ ≤ 1 * J⁻¹ := by
        have : 2 / J ≤ 1 := by rw [div_le_one hJ0Impl]; linarith
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 hJ0Impl.le)
    _ = J⁻¹ := one_mul _

theorem hclosureHcard_2 (hR : HeightTransferSubmoduleCondition) : SubmoduleContainsSpecialLinear_4 := by
  obtain ⟨hclosureImpl, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π hN hB hC hz hcard
  have h := hclosureImpl S Z z π hC
  have hs := expLeCard_2 (n := n) J t S.memOfValuationLeOne z hB.powBoundInProof_9 hB.logBound_7 hB.hLe_6.2.1 hN.memOfValuationLeOne hz hcard
  unfold FamImpl PrimesPminLogPminData.EvalGtNcardCondition at h ⊢
  obtain ⟨B, hBc, hq⟩ := h
  refine ⟨B, hBc, fun P hP logHeightInProof_8 => ?_⟩
  obtain ⟨E, hE1, hE2Impl⟩ := hq P hP logHeightInProof_8
  exact ⟨E, hE1, hE2Impl.trans (by linarith)⟩

theorem hclosureHcard : ArithmeticInlConditionCondition_4 := fun _ _ hR => hclosureHcard_2 hR

theorem tol (J : ℝ) (hJImpl : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have hJ0Impl : 0 < J := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = J ^ (-1 / 6 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.rpow_nonneg hJ0Impl.le _
  have hpowImpl : ∀ k : ℕ, s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    intro k; rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl.le]
  have h6Impl : s ^ 6 = J⁻¹ := by
    rw [hpowImpl, show (-1 / 6 * ((6 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by
    rw [hpowImpl, show (-1 / 6 * ((2 : ℕ) : ℝ)) = -1 / 3 by norm_num]
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by
    rw [hpowImpl, show (-1 / 6 * ((3 : ℕ) : ℝ)) = -1 / 2 by norm_num]
  have hJi : J⁻¹ ≤ 1 / 64 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hJImpl
  have hExpBound_9 : s ≤ 1 / 2 := by
    by_contra h
    push_neg at h
    have : (1 / 2 : ℝ) ^ 6 < s ^ 6 := by gcongr
    rw [h6Impl] at this
    norm_num at this
    linarith
  have zModCastHom_3 : J⁻¹ ^ 4 = s ^ 2 * s ^ 22 := by rw [← h6Impl, ← pow_mul, ← pow_add]
  have memComplSingletonIff_2 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans hExpBound_9
  rw [← h2, ← h3, zModCastHom_3]
  have hs2Impl : 0 ≤ s ^ 2 := by positivity
  constructor
  · have e : s ^ 3 = s ^ 2 * s := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left memComplSingletonIff_2 hs2Impl, mul_le_mul_of_nonneg_left hExpBound_9 hs2Impl]
  · nlinarith [mul_le_mul_of_nonneg_left hExpBound_9 hs0]

theorem cardIdentity_129 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    htKImpl S z a = (1 + S.hL) * ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α + S.reprInProof * ∑ x, (a x : ℝ) +
      Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) := by
  unfold htKImpl
  congr 1
  simp only [Ultralimits.eNNRealLeMetric, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem eNNRealIdentity_2 {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, eNNRealLeMetric n κ (fun j => a (α, j)) * z α = ∑ x : σ × Fin n,
        (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 1600000 in
theorem hcardCastNonneg (hW : MaxConditionCardConditionCondition) (hR : HeightTransferSubmoduleCondition) : SubmoduleContainsSpecialLinear_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hNS⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, hBoundedDegreeMemUniv, -, symplecticGroupInProof_18, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, htrImpl, hCardEqBy⟩ := hNS S b C J t hN hB
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTol := hB.hLe_6.2.1
  have hLogIdentity_12 : 20 ≤ t := by linarith
  have ht1Impl : 1 ≤ t := by linarith
  have ht0Impl : 0 ≤ t := by linarith
  have hnt : (n : ℝ) ≤ t := by linarith
  have hb20 : 20 ≤ b := hB.hBBound
  have hJpow : t ^ (10 * (b + 30)) ≤ J := hB.hPowLeJ
  have htJ : t ^ 2 ≤ J := (pow_le_pow_right₀ ht1Impl (by omega)).trans hJpow
  have hJBound_4 : 400 ≤ J := by nlinarith
  have hJ0Impl : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hax : ∀ x, (a x : ℝ) ≤ t ^ 3 := fun x =>
    (Finset.single_le_sum (f := fun y => (a y : ℝ)) (fun y _ => (a y).2)
        (Finset.mem_univ x)).trans ha
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK0 : (0 : ℝ) ≤ Fintype.card (σ × Fin n) := Nat.cast_nonneg _
  have hTranscendentalDistinct_2 : (0 : ℝ) ≤ t ^ b := by positivity
  have hL1Impl : t ^ b ≤ (S.lam : ℝ) := by rw [hN.lam]; exact Nat.le_ceil _
  have hL2 : (S.lam : ℝ) ≤ t ^ b + 1 := by rw [hN.lam]; exact (Nat.ceil_lt_add_one hTranscendentalDistinct_2).le
  have hL0Impl : (0 : ℝ) ≤ S.lam := S.lam.2
  have hPowEqOneLePow_36 : 1 ≤ t ^ b := one_le_pow₀ ht1Impl
  obtain ⟨hTol_4, hTol_3⟩ := tol J (by linarith)
  have hp0 : 0 ≤ J ^ (-1 / 3 : ℝ) := Real.rpow_nonneg hJ0Impl.le _
  have listHeightLog : 0 ≤ J ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hJ0Impl.le _
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ listHeightLog
  have hz' : ∀ α, z α ∈ S.sizes ∧ SizedImpl (Z α) (z α) (max π 0) := fun α =>
    ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩
  have hq0Impl : 0 ≤ S.realInProof_14 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    have := hN.realInProof_14.1; have := le_max_right π 0; linarith
  have hq1Impl : S.realInProof_14 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have := hN.realInProof_14.2; linarith
  have coeffInProof_59 : S.realInProof_14 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by linarith
  have hρ := hN.naturalInProof_4
  have hr : ∀ x, ⌈(a x : ℝ) * S.naturalInProof_4⌉₊ + 1 ≤ ⌈t ^ 3 * (S.naturalInProof_4 : ℝ)⌉₊ + 1 := fun x =>
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hax x) (Nat.cast_nonneg _))) 1
  have hrR : ((⌈t ^ 3 * (S.naturalInProof_4 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ (b + 8) + 2 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg ht0Impl 3) (Nat.cast_nonneg S.naturalInProof_4))
    have h2 : t ^ 3 * (S.naturalInProof_4 : ℝ) ≤ t ^ (b + 8) := by
      calc t ^ 3 * (S.naturalInProof_4 : ℝ) ≤ t ^ 3 * t ^ (b + 5) := mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = t ^ (b + 8) := by ring
    push_cast
    linarith
  have hKr : (((Fintype.card (σ × Fin n)) * (⌈t ^ 3 * (S.naturalInProof_4 : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤
      t ^ (b + 16) := by
    rw [Nat.cast_mul]
    have h1 : (Fintype.card (σ × Fin n) : ℝ) * ((⌈t ^ 3 * (S.naturalInProof_4 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤
        t ^ 7 * (t ^ (b + 8) + 2) :=
      mul_le_mul hK hrR (Nat.cast_nonneg _) (by positivity)
    have e1 : t ^ 7 * (t ^ (b + 8) + 2) = t ^ (b + 15) + 2 * t ^ 7 := by ring
    have e2 : t ^ (b + 16) = t * t ^ (b + 15) := by ring
    have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ ht1Impl (by omega)
    have hpos : 0 ≤ t ^ (b + 15) := by positivity
    nlinarith
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    calc (t ^ (b + 16)) ^ 4 = t ^ (4 * b + 64) := by ring
      _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Impl (by omega)
      _ ≤ J := hJpow
  have htbImpl : t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
    calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = J ^ (1 / 4 : ℝ) := by norm_num
  have isLtInProof_6 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.naturalInProof_4 : ℝ)⌉₊ + 1) ≤ S.ratFuncSubmodule := by
    rw [hN.ratFuncSubmodule]; exact Nat.le_floor (hKr.trans htbImpl)
  have hByIdentity_26 : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J := by
    have h1 : (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
      rw [hN.ratFuncSubmodule]; exact Nat.floor_le (Real.rpow_nonneg hJ0Impl.le _)
    have h2 : (J ^ (1 / 4 : ℝ)) ^ 4 = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl.le]; norm_num
    have h3 : (1 : ℝ) ≤ S.ratFuncSubmodule := by exact_mod_cast S.one_le
    calc (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (S.ratFuncSubmodule : ℝ) ^ 4 := pow_le_pow_right₀ h3 (by norm_num)
      _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      _ = J := h2
  obtain ⟨y, onePointData, hCardIdentity_16, hD, hunitInProof_4⟩ := hBoundedDegreeMemUniv S Z z (max π 0) (J ^ (-1 / 3 : ℝ)) a _ hz' hr isLtInProof_6 coeffInProof_59
  have hLogEqMulNonneg_2 : S.hL = 3 / √t := hN.hL
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hSqrtEqMulNonneg : 0 < √t := by linarith
  have h3s : 3 / √t ≤ 1 := (div_le_one hSqrtEqMulNonneg).2 hsq
  have hTol_2 : 0 ≤ 3 / √t := by positivity
  have hValueNonneg_22 := S.hValueNonneg_3
  have hκ : S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2 := hN.zilberPinkHeightsIdentity.2.1.trans hN.zilberPinkHeightsIdentity.2.2.2
  set L : ℝ := (S.lam : ℝ) with hLdef
  set M : ℝ := ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α with hMdefImpl
  have hsplit := cardIdentity_129 S z a
  rw [← hMdefImpl, hLogEqMulNonneg_2] at hsplit
  have hX : t ^ 26 ≤ L ^ 2 / t ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ (t ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ ht1Impl hb20) 2
      _ ≤ L ^ 2 := pow_le_pow_left₀ hTranscendentalDistinct_2 hL1Impl 2
  have hALeL : S.reprInProof * ∑ x, (a x : ℝ) ≤ L ^ 2 / t ^ 14 * J := by
    calc S.reprInProof * ∑ x, (a x : ℝ) ≤ L ^ 2 * J / t ^ 17 * t ^ 3 :=
          mul_le_mul hN.reprInProof.2 ha ha0 (by positivity)
      _ = L ^ 2 / t ^ 14 * J := by field_simp <;> ring
  have hc : (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ 2 * t ^ 9 * J := by
    have h1 : 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ 2 * t ^ 2 * J := by
      have hR0Impl : (0 : ℝ) ≤ (S.ratFuncSubmodule : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hN.c₀ hR0Impl
      have := mul_le_mul_of_nonneg_left hByIdentity_26 (sq_nonneg t)
      linarith
    calc (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
        ≤ (Fintype.card (σ × Fin n) : ℝ) * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have finsuppSingle_53 : S.reprInProof * ∑ x, (a x : ℝ) + (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
      ≤ L ^ 2 * J / t ^ 13 := by
    have e : L ^ 2 * J / t ^ 13 = L ^ 2 / t ^ 14 * t * J := by field_simp <;> ring
    rw [e]
    have h9Impl : t ^ 9 ≤ t ^ 26 := pow_le_pow_right₀ ht1Impl (by norm_num)
    have hClosedBallMembership : 0 ≤ L ^ 2 / t ^ 14 := by positivity
    have : 2 * t ^ 9 ≤ L ^ 2 / t ^ 14 * (t - 1) := by
      have hA : t ^ 26 * 19 ≤ t ^ 26 * (t - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hB' := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ t - 1)
      have : (0 : ℝ) ≤ t ^ 9 := by positivity
      linarith
    have hJLeIsLocalRing := mul_le_mul_of_nonneg_right this hJ0Impl.le
    have e2 : L ^ 2 / t ^ 14 * (t - 1) * J = L ^ 2 / t ^ 14 * t * J - L ^ 2 / t ^ 14 * J := by ring
    have e3Impl : 2 * t ^ 9 * J = 2 * t ^ 9 * J := rfl
    linarith
  have hPowEqBy_229 : htKImpl S z a ≤ (1 + 3 / √t) * M + L ^ 2 * J / t ^ 13 := by
    rw [hsplit]; linarith
  have hMb : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [hMdefImpl, eNNRealIdentity_2]
    have htermImpl : ∀ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1) ≤
        (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
      intro x
      have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
        have : (x.2 : ℕ) + 1 ≤ n := x.2.isLt
        have : (((x.2 : ℕ) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      have hzx := hN.sizes _ (hz x.1).1
      have hz0Impl : 0 ≤ z x.1 := (sq_nonneg t).trans hzx.1
      apply mul_le_mul_of_nonneg_left _ (a x).2
      apply mul_le_mul _ hzx.2 hz0Impl (by positivity)
      exact mul_le_mul hj hκ hValueNonneg_22 ht0Impl
    calc ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1)
        ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) :=
            Finset.sum_le_sum fun x _ => htermImpl x
      _ = (∑ x, (a x : ℝ)) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by rw [Finset.sum_mul]
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := mul_le_mul_of_nonneg_right ha (by positivity)
  have hPowEqBy_291 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by
    have := pow_le_pow_left₀ hL0Impl (by linarith : L ≤ 2 * t ^ b) 2
    linarith [show (2 * t ^ b) ^ 2 = 4 * (t ^ b) ^ 2 by ring]
  have hJ2 : t ^ (2 * b + 7) ≤ J := (pow_le_pow_right₀ ht1Impl (by omega)).trans hJpow
  have hPowEqBy_170 : htKImpl S z a ≤ J ^ 3 / 2 := by
    have h1 : (1 + 3 / √t) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := by
      calc (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_left hMb (by linarith)
        _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ ht1Impl)
    have h3 : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J ≤ t ^ (2 * b + 7) * J := by
      have e : t ^ (2 * b + 7) = (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by ring
      have addBound_7 : 8000 ≤ t ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hLogIdentity_12 3
        norm_num at this; linarith
      have idealMembershipAddBound : 1 ≤ t ^ 4 := one_le_pow₀ ht1Impl
      have hA : 0 ≤ (t ^ b) ^ 2 * t ^ 4 := by positivity
      rw [e]
      have : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
          (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
      rw [this]
      have hLogHeightIdentity_3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) :=
        mul_le_mul_of_nonneg_left hPowEqBy_291 (by positivity)
      have : (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) ≤ (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by
        have q1Impl := mul_le_mul_of_nonneg_left idealMembershipAddBound (sq_nonneg (t ^ b))
        have q2Impl := mul_le_mul_of_nonneg_right addBound_7 hA
        linarith
      have := mul_le_mul_of_nonneg_right (hLogHeightIdentity_3.trans this) hJ0Impl.le
      linarith
    have h4 : t ^ (2 * b + 7) * J ≤ J * J := mul_le_mul_of_nonneg_right hJ2 hJ0Impl.le
    have h5 : J * J ≤ J ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left hJBound_4 (mul_self_nonneg J)
      nlinarith [mul_self_nonneg J]
    linarith
  refine ⟨y, onePointData, hCardIdentity_16.mono (Nat.le_floor hKr), ⟨onePointData, hCardIdentity_16.mono isLtInProof_6, ?_⟩, hD.trans hPowEqBy_229, ?_⟩
  · rw [hN.TrdegOverCondition]; have : (0 : ℝ) ≤ J ^ 3 := by positivity
    linarith
  · refine symplecticGroupInProof_18 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ hunitInProof_4 ?_ le_rfl ?_
    ·
      have hf := hCardEqBy _ hq0Impl hq1Impl
      have hELeL := hN.eL
      have hTranscendentalEqRestrictScalars : S.algebraicIndependentEqZero ≤ 3 := by
        have : J ^ (-7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
            (by norm_num)
        linarith
      have hAnalyticAtEqFunProp : (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algebraicIndependentEqZero) ≤ 5 * t ^ 7 := by
        calc (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algebraicIndependentEqZero) ≤ (Fintype.card (σ × Fin n) : ℝ) * 5 :=
              mul_le_mul_of_nonneg_left (by linarith) hK0
          _ ≤ t ^ 7 * 5 := mul_le_mul_of_nonneg_right hK (by norm_num)
          _ = 5 * t ^ 7 := by ring
      have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
        have e : 1 / t ^ 5 + 1 / t ^ 6 = 1 / t ^ 4 * (1 / t + 1 / t ^ 2) := by field_simp <;> ring
        rw [e]
        have : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hLogIdentity_12
        have : 1 / t ^ 2 ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        have : 0 ≤ 1 / t ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / t + 1 / t ^ 2 ≤ 1) this
        linarith
      have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have : t ^ 12 ≤ t ^ b := pow_le_pow_right₀ ht1Impl (by omega)
        have e : 5 * t ^ 7 * t ^ 4 = 5 * t ^ 11 := by ring
        have e2 : t ^ 12 = t * t ^ 11 := by ring
        have : 0 ≤ t ^ 11 := by positivity
        have := mul_le_mul_of_nonneg_right hLogIdentity_12 this
        linarith
      set genSubgroupEquiv : ℝ := ∑ x, (a x : ℝ) with hIsRatBound
      calc genSubgroupEquiv * (S.eL + S.binEntropyBound (S.realInProof_14 + max π 0 + J ^ (-1 / 3 : ℝ))) +
            (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algebraicIndependentEqZero)
          ≤ genSubgroupEquiv * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add hELeL hf) ha0) hAnalyticAtEqFunProp
        _ = 4 * genSubgroupEquiv * L / t ^ 3 + genSubgroupEquiv * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
        _ ≤ 4 * genSubgroupEquiv * L / t ^ 3 + genSubgroupEquiv * L * (1 / t ^ 4) + L / t ^ 4 :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 hL0Impl))) h2
        _ = L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + genSubgroupEquiv) / t ^ 4) := by
            rw [← Finset.sum_div, ← hIsRatBound]; ring
    ·
      rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
      have : 0 ≤ J ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hPowEqBy_170 this
      linarith

theorem arithmeticInlCondition_3 : ArithmeticInlConditionCondition_5 := fun _ hW hR => hcardCastNonneg hW hR

end Arithmetic.E.InlCondition.filterInProof.PowBoundAddBoundLamSqLeData
