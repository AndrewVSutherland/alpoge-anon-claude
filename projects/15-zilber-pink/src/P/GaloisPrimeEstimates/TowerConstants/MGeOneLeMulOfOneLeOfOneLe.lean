module
public import P.GaloisPrimeEstimates.TowerConstants.TopLeMGe
public import P.GaloisPrimeEstimates.TowerConstants.TowerConstants

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane

theorem LogCondition.mono {κ κ' : ℕ} {ω : TotalDegreeRegularCondition} {m : ℕ} {ℓ S wd : ℝ} {n q : ℕ}
    (hB : LogCondition κ' ω m ℓ S wd n q) (hκ : κ ≤ κ') (h1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S) :
    LogCondition κ ω m ℓ S wd n q := by
  refine ⟨fun P hP => le_trans ?_ (hB.1 P hP), hB.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hκ) (by positivity)

namespace MGeLogTopLeData
variable {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem powLeM (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) : (10 : ℝ) ^ 6 ≤ m := hR.m_ge

theorem expPos_3 (g : TendstoFinsetSumCondition) (L : ℕ) : 0 < g.expInProof_8 L :=
  mul_pos g.hValuePos (Real.exp_pos _)

theorem oneLeS_2 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) : 1 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  exact le_trans (one_le_pow₀ hm) hR.hPowLeS

theorem kBound_9 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) : (1 : ℝ) ≤ k :=
  le_trans (one_le_pow₀ hR.oneLeS_2) hR.powLeCur

theorem expLeWd (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) : 8 * g.expInProof_8 L ≤ wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hj := expPos_3 g L
  have h8Impl : (8 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) :=
    le_trans hm (le_self_pow₀ (by linarith) (by omega))
  nlinarith [hR.hLe_7]

theorem wdPos (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) : 0 < wd := by
  have := hR.expLeWd; have := expPos_3 g L; linarith

theorem expLeMul_2 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) : 8 * g.expInProof_8 L ≤ (m : ℝ) * wd := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.expLeWd; have := hR.wdPos
  nlinarith

theorem mulLePow_25 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) :
    8 * ((m : ℝ) * wd) ≤ (m : ℝ) ^ 2 * wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.wdPos
  have : (m : ℝ) ^ 2 * wd = m * (m * wd) := by ring
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) (by assumption)
  rw [this]; nlinarith

end MGeLogTopLeData

theorem expBound_25 (g : TendstoFinsetSumCondition) : Real.exp g.η ≤ 50 / 49 := by
  have h := Real.exp_bound_div_one_sub_of_interval' g.hValuePos_2 (by linarith [g.hLe_3])
  have : 1 / (1 - g.η) ≤ 50 / 49 := by
    rw [div_le_div_iff₀ (by linarith [g.hLe_3]) (by norm_num)]; linarith [g.hLe_3]
  linarith

theorem finProdFinEquivEqSum {A : ℕ} (f : Fin A × Fin A → ℝ) :
    ∑ x : Fin (A * A), f (finProdFinEquiv.symm x) = ∑ α : Fin A, ∑ a : Fin A, f (α, a) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type]

namespace MGeLogTopLeData
variable {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem expMemIcc (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) {t : ℕ}
    (h1 : 0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (t * g.η))
    (h2 : g.β * Real.exp (t * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    g.β * Real.exp (t * g.η) / ((m : ℝ) ^ 2 * wd) ∈ Set.Icc (3 / 4 : ℝ) 2 := by
  have ha : 0 < (m : ℝ) ^ 2 * wd := by
    have := hR.wdPos
    have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
    positivity
  have he := expBound_25 g
  constructor
  · rw [le_div_iff₀ ha]; linarith
  · rw [div_le_iff₀ ha]; nlinarith

theorem powGtExp (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) {iA tA : ℕ → ℕ}
    (hE : ∀ α < 2 ^ h, iA α ≤ tA α ∧ tA α ≤ g.K ∧
      0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
      0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (tA α * g.η) ∧
      g.β * Real.exp (tA α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    MGeValuePosKPosMGeData g L m (2 ^ h) k wd (fun α => g.β * Real.exp (tA α * g.η) / ((m : ℝ) ^ 2 * wd)) iA tA where
  m_ge := by have := hR.m_ge; exact_mod_cast (show (12 : ℝ) ≤ m by linarith)
  cartanMatrixPosDef := Nat.one_le_two_pow
  hMLeA := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have : (m : ℝ) ≤ 2 ^ h := le_trans (le_self_pow₀ hm (by norm_num)) hR.rBound_4
    exact_mod_cast this
  valuePos_8 := hR.valuePos_8
  hMulLeOne := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hp : (m : ℝ) ≤ (m : ℝ) ^ 40 := le_self_pow₀ hm (by norm_num)
    have hpos : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
    calc (m : ℝ) * g.η ≤ (m : ℝ) * ((m : ℝ) ^ 40)⁻¹ :=
          mul_le_mul_of_nonneg_left hR.hLe_3 (by linarith)
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hpos]; exact hp
  k_pos := by have := hR.kBound_9; exact_mod_cast this
  valuePos_10 := hR.wdPos
  submoduleIffSub := fun α hα => hR.expMemIcc (hE α hα).2.2.2.2.1 (hE α hα).2.2.2.2.2
  tiles := by
    intro α hα
    obtain ⟨h0, h1, h2, -, -, -⟩ := hE α hα
    refine ⟨?_, h0, h1⟩
    have hM := hR.expLeMul_2
    have hj := expPos_3 g L
    have hlt : g.β * Real.exp (L * g.η) < g.β * Real.exp (iA α * g.η) := by
      have : g.expInProof_8 L = g.β * Real.exp (L * g.η) := rfl
      linarith
    have h3 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left hlt g.hValuePos.le)
    have h4 := lt_of_mul_lt_mul_right h3 g.hValuePos_2.le
    exact_mod_cast h4.le
  hMulLeExp_3 := by
    intro α hα
    obtain ⟨-, -, -, -, h1, h2⟩ := hE α hα
    obtain ⟨hr1, hr2Impl⟩ := hR.expMemIcc h1 h2
    have hWLeD := hR.wdPos
    have hk := hR.kBound_9
    have hj := expPos_3 g L
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hkj := hR.hMulLeExp
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  top_eq := by
    intro α hα
    have ha : (m : ℝ) ^ 2 * wd ≠ 0 := by
      have := hR.wdPos
      have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
      positivity
    exact div_mul_cancel₀ _ ha
  lowBound := by
    intro α hα
    obtain ⟨-, -, h2, -, -, -⟩ := hE α hα
    have hM := hR.expLeMul_2
    have hj := expPos_3 g L
    linarith


theorem expBound_40 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) : g.β ≤ g.expInProof_8 L / 3 := by
  have hk := hR.kBound_9
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have injRingHom : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hm)
  have hVrEqExp : 3 ≤ g.expInProof_11 L := by have := hR.hPowLeExp; nlinarith
  show g.β ≤ g.β * g.expInProof_11 L / 3
  have := g.hValuePos
  rw [le_div_iff₀ (by norm_num)]; nlinarith

theorem oneLePow_6 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
  have hS := hR.oneLeS_2
  have hk := hR.kBound_9
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hm2Impl : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have injRingHom : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk hm2Impl
  have hVrEqExp : 1 ≤ g.expInProof_11 L := by have := hR.hPowLeExp; nlinarith
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS hVrEqExp)) hR.hExpBound
  have hj : 1 ≤ g.expInProof_8 L := one_le_mul_of_one_le_of_one_le hβ hVrEqExp
  have hWLeD := hR.expLeWd
  have h1 : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le hm2Impl (by linarith)
  nlinarith

theorem logLePow_13 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) {c : ℕ} (hc : 2 ≤ c) :
    2000 * Real.log m ≤ ℓ ^ c := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hS : ((40 * κ : ℕ) : ℝ) * Real.log m ≤ ℓ := by
    have := Real.log_le_log (pow_pos (by linarith) _) hR.hPowLeS
    rw [Real.log_pow] at this; linarith [hR.hLogBound_9]
  have hκ : (400 : ℝ) ≤ ((40 * κ : ℕ) : ℝ) := by
    have := hR.hLe_18; exact_mod_cast (by omega : 400 ≤ 40 * κ)
  have hℓ := hR.hLe_8
  have h2 : ℓ ^ 2 ≤ ℓ ^ c := pow_le_pow_right₀ (by linarith) hc
  nlinarith [mul_le_mul_of_nonneg_right hκ hlm]

theorem powBoundInProof_219 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) : ((2 ^ h * 2 ^ h : ℕ) : ℝ) ≤ S ^ 3 := by
  have hm : (4 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hA := hR.powBoundInProof_5
  have hS := hR.oneLeS_2
  have hA0Impl : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h12 : (2 : ℝ) ^ h * 2 ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    calc (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) :=
          mul_le_mul hA hA hA0Impl (by positivity)
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h13 : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ) := by
    calc 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) * (m : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (m : ℝ) ^ 13 := by ring
      _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ (by linarith) (by have := hR.hLe_18; omega)
  push_cast
  calc (2 : ℝ) ^ h * 2 ^ h ≤ S := h12.trans (h13.trans hR.hPowLeS)
    _ ≤ S ^ 3 := le_self_pow₀ hS (by norm_num)

end MGeLogTopLeData

theorem powBoundInProof_197 {ℓ : ℝ} {κ' κ c : ℕ} (hℓ : 200 ≤ ℓ) (hκ' : κ' ≤ κ) (h10Impl : 10 ≤ κ) (hc : 3 * κ ≤ c) :
    4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ ^ c := by
  have h1 : (1 : ℝ) ≤ ℓ := by linarith
  have h2 : 200 * ℓ ≤ ℓ ^ 2 := by nlinarith
  calc 4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ * (ℓ ^ 2) ^ (κ' + 3) :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) h2 _) (pow_nonneg (by linarith) _)
          (by linarith)
    _ = ℓ ^ (2 * κ' + 7) := by ring
    _ ≤ ℓ ^ c := pow_le_pow_right₀ h1 (by omega)

end ZeroFreeHalfPlane
