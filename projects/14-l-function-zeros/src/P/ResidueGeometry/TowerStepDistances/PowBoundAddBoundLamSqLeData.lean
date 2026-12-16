module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

structure PowBoundAddBoundLamSqLeData (s : Sc) (n C₀ p : ℕ) : Prop where
  powBoundInProof_9 : 10 ≤ s.J
  hLe_6 : 2 ≤ s.t
  addBound_6 : (n : ℝ) + 1 ≤ s.t
  powBoundInProof_15 : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  powLePowRightLeTransLe : 16 * s.lam ^ 2 * zilberPinkHeightsIdentity s ≤ 1
  hLogBound_14 : ∀ k ≤ 2 * n + 51, Real.log (s.logHeightLeFinrank_2 n C₀ k) ≤ s.J
  hLogLePow : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.logHeightLeFinrank_2 n C₀ k : ℝ) * s.J ^ 5 ≤ s.logHeightLeFinrank_2 n C₀ (k + 1)
  toSubmoduleBound : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.logHeightLeFinrank_2 n C₀ (k + 1)
  hOneLeP : 1 ≤ p

theorem lamBound_11 (c : ℕ) : ∀ᶠ s : Sc in subIff_2, s.lam ^ c * zilberPinkHeightsIdentity s ≤ s.tiImpl c :=
  (nLeLam c).and (cBound 0) |>.mono fun _ h =>
    h.1 _ _ (pow_nonneg (inv_nonneg.2 h.2) 3) le_rfl le_rfl

theorem subIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in subIff_2, ∀ p : submoduleInProof_12 C₀ s.J, PowBoundAddBoundLamSqLeData s n C₀ p.1 := by
  set M : ℝ := (n + 4) * C₀ + 21
  filter_upwards [cBound 10, subIff_20 4, evalEqDep 4, evalEqDep (n + 1), evalEqDep (n * (C₀ + 1)),
    aevalIdentity_9 (1 + (2 * n + 51) * M) 1, lamBound_11 2, mulLePow_2 n (by omega : 1 ≤ C₀)]
    with s hJImpl hA h4 ht ht' hl hk ⟨hD1, hD2Impl, frameInProof_9⟩ p
  obtain ⟨-, htlImpl, hLamEqDivEqMulInv⟩ := hA
  set B : ℝ := (s.algebraMapIdentity n C₀ : ℝ)
  have hJ1 : 1 ≤ s.J := by linarith
  have hJC : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJ1
  have hB : 6 * s.J ^ 5 ≤ B := le_trans (calc
    6 * s.J ^ 5 ≤ s.J ^ 15 * s.J ^ 5 := by
        gcongr; linarith [le_self_pow₀ hJ1 (by norm_num : 15 ≠ 0)]
    _ = 1 * s.J ^ 20 := by ring
    _ ≤ _ := by gcongr; exact one_le_pow₀ (by linarith)) frameInProof_9
  have hB1 : 1 ≤ B := by nlinarith [one_le_pow₀ (n := 5) hJ1]
  have heightLeFinrank : ∀ k, (s.logHeightLeFinrank_2 n C₀ k : ℝ) = B ^ k + 2 := fun k => by simp [Sc.logHeightLeFinrank_2, B]
  have ht1Impl : 1 ≤ s.t := by linarith
  have htl' : s.t ≤ s.lam := le_trans (le_self_pow₀ ht1Impl (by norm_num)) htlImpl
  refine ⟨by linarith, by linarith, by linarith, htl', ?_, ?_, fun k hk' => ?_, ?_, fun k => ?_,
    fun k => ?_, p.1.2.one_lt.le⟩
  · nlinarith [le_self_pow₀ (by linarith : 1 ≤ s.lam) (by norm_num : 4 ≠ 0),
      le_self_pow₀ ht1Impl (by norm_num : 4 ≠ 0)]
  · have := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ (by norm_num) (by linarith) :
      s.lam⁻¹ ≤ 4⁻¹) 2
    unfold Sc.tiImpl at hk; nlinarith
  · have hD0 : 0 ≤ s.logSubIff n C₀ := by linarith
    have : s.lam ≤ s.J := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hLamEqDivEqMulInv
    rw [pow_one] at hl
    calc Real.log (s.logHeightLeFinrank_2 n C₀ k) ≤ Real.log (3 * B ^ k) :=
          Real.log_le_log (by rw [heightLeFinrank]; positivity)
            (by rw [heightLeFinrank]; linarith [one_le_pow₀ (n := k) hB1])
      _ = Real.log 3 + k * s.logSubIff n C₀ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; rfl
      _ ≤ s.t + (2 * n + 51) * (M * s.t) := by
          gcongr
          · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
          · exact_mod_cast hk'
      _ ≤ s.J := by linarith
  · have hlpImpl : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
      calc Real.log (p.1 : ℕ) ≤ Real.log (2 * s.J ^ C₀) :=
          Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
        _ = Real.log 2 + C₀ * s.t := by
            rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; rfl
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    rw [Nat.cast_pow, Real.log_pow]; have : (n : ℝ) * (C₀ + 1) ≤ s.t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlpImpl (Nat.cast_nonneg n)]
  · rw [heightLeFinrank, heightLeFinrank, pow_succ B]
    have hx : 1 ≤ B ^ k := one_le_pow₀ hB1
    nlinarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ B ^ k),
      mul_le_mul_of_nonneg_left hx (pow_pos (by linarith : 0 < s.J) 5).le]
  · calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5
          ≤ (2 * s.J ^ C₀) ^ 2 * (2 * s.J ^ C₀) ^ (n + 1) * s.J ^ 20 := by
          gcongr
          · nlinarith
          · exact p.2.2
          · norm_num
      _ = (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ B ^ (k + 1) + 2 := by linarith [le_self_pow₀ hB1 (by omega : k + 1 ≠ 0)]
      _ = _ := (heightLeFinrank _).symm

namespace PowBoundAddBoundLamSqLeData
variable {s : Sc} {n C₀ p : ℕ} (h : PowBoundAddBoundLamSqLeData s n C₀ p)
include h
theorem powBoundLamLe : 2 ≤ s.J := by linarith [h.powBoundInProof_9]
theorem lamStrictBound : 0 < s.lam := by linarith [h.hLe_6, h.powBoundInProof_15]
theorem lamIdentityEqLam : (s.lamIdentity : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBound.le
theorem valueNonneg_19 : 0 ≤ s.subringMembership ∧ s.subringMembership ≤ 1 := by
  have ht : 1 ≤ Real.log s.J := le_trans one_le_two h.hLe_6
  have : 0 ≤ (Real.log s.J)⁻¹ := inv_nonneg.2 (by linarith)
  exact ⟨pow_nonneg this 2, pow_le_one₀ this (inv_le_one_of_one_le₀ ht)⟩
theorem lamBound_17 : s.lam ≤ hiN s.subringMembership s.lam ∧ (hiN s.subringMembership s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨e0, e1⟩ := h.valueNonneg_19
  have hl := h.lamStrictBound
  rw [hiN, hiEnd, Real.coe_toNNReal _ (mul_nonneg hl.le (by linarith))]; constructor <;> nlinarith
theorem expBound_2 : windowMass s.subringMembership ≤ 1 := by
  obtain ⟨e0, e1⟩ := h.valueNonneg_19
  have hq : 0 < 1 - s.subringMembership / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hq)).trans ?_
  rw [div_sub_one hq.ne', div_le_one hq]; linarith
theorem matrixZModEqPow (r : ℕ) : 1 ≤ s.matrixZMod r ∧ (s.matrixZMod r : ℝ) = s.t ^ r := by
  have h1 : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.hLe_6])
  have h2 : (s.matrixZMod r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (by linarith)
  exact ⟨by rw [← NNReal.coe_le_coe, h2, NNReal.coe_one]; exact h1, h2⟩
theorem mulLeOne_3 {ϱ : ℝ} (hLamBound_3 : ϱ ≤ 2 * s.lam) : 4 * ϱ * zilberPinkHeightsIdentity s ≤ 1 := by
  have hk := valueNonneg_23 s
  nlinarith [h.powLePowRightLeTransLe, mul_nonneg (sub_nonneg.2 hLamBound_3) hk,
    mul_nonneg (mul_nonneg h.lamStrictBound.le hk) (by linarith [h.hLe_6, h.powBoundInProof_15] : 0 ≤ 2 * s.lam - 1)]
theorem logBound_27 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]; exact h.hLogLePow.trans h.sq_le
theorem logBound_75 {k : ℕ} (hk : k ≤ 2 * n + 51) :
    Real.log (Fintype.card (ZMod (s.logHeightLeFinrank_2 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]; exact h.hLogBound_14 k hk
theorem addBound_22 {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J ^ 5 := by have := h.powBoundLamLe; positivity
  rwa [div_le_iff₀ hq, inv_pow, inv_mul_eq_div, le_div_iff₀ this]
theorem ncardCard (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith [h.powBoundInProof_9])
  have i1Impl : s.J⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) h.powBoundInProof_9
  refine ⟨pow_nonneg i0 _, ?_⟩; rw [pow_succ]
  nlinarith [mul_nonneg (pow_nonneg i0 a) (by linarith : 0 ≤ 1 - 10 * s.J⁻¹)]
theorem powBoundInProof_87 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast h.hOneLeP) n.le_succ
theorem powLeAdd_5 (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.logHeightLeFinrank_2 n C₀ (k + 1) := by
  have : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith [h.powBoundInProof_9])
  nlinarith [h.toSubmoduleBound k, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)]
theorem powBoundInProof_144 (k : ℕ) : (p : ℝ) ^ n / s.logHeightLeFinrank_2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  have : 0 ≤ s.J ^ 5 := by have := h.powBoundLamLe; positivity
  refine h.addBound_22 (Nat.cast_pos.2 (NeZero.pos _)) ?_
  nlinarith [h.toSubmoduleBound k, mul_le_mul_of_nonneg_right h.powBoundInProof_87 this,
    mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)) this]

end PowBoundAddBoundLamSqLeData

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
