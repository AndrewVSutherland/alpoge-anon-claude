module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.CellFunctionalCalculus.CellStabilisers.TorCell
public import P.ResidueGeometry.GroupActionModules.CeilAnti
public import P.CellFunctionalCalculus.CellStabilisers.PolynomialIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PowIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.FloorAddNatCastDivEqMulOneDivTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition M}

theorem subfieldPos {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.TorCondition p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ j i : ℕ,
      LocSubmoduleCondition_2 (N.instMulIdentityCard fun a => stabInProof_2 (PrimeFieldClosure p) (-1) (-1) i (coeffFinsuppMeasurableId p j a)) (C⁻¹ • y) (C⁻¹ • y) (i / (p : ℝ) ^ j) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨addSubgroupInProof_2, hCr⟩ : ∃ addSubgroupInProof_2 : ℝ, addSubgroupInProof_2 = |c| * p + 2 * |A| * (p : ℝ) ^ (D₀ + 1) + 1 := ⟨_, rfl⟩
  have hLeMaxRightIdentity_2 : 0 < addSubgroupInProof_2 := by rw [hCr]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, (C : ℝ) = addSubgroupInProof_2 := ⟨⟨addSubgroupInProof_2, hLeMaxRightIdentity_2.le⟩, rfl⟩
  have hC0Impl : 0 < C := NNReal.coe_pos.mp (hC ▸ hLeMaxRightIdentity_2)
  refine ⟨C, hC0Impl, fun j i => ?_⟩
  have hstepImpl : ∀ a, (C⁻¹ • y).step a = y.step (addSubgroupInProof_2 * a) := by
    intro a
    rw [L2Filtration.stepBoundInProof (inv_ne_zero hC0Impl.ne')]
    congr 1
    rw [NNReal.coe_inv, hC, div_inv_eq_mul, mul_comm]
  have hPj : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hp0 j
  unfold LocSubmoduleCondition_2
  intro a
  rw [hstepImpl, hstepImpl]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  ·
    have hφ : (N.instMulIdentityCard fun a => stabInProof_2 (PrimeFieldClosure p) (-1) (-1) 0 (coeffFinsuppMeasurableId p j a)) = 1 := by
      rw [show (fun a => stabInProof_2 (PrimeFieldClosure p) (-1) (-1) 0 (coeffFinsuppMeasurableId p j a)) =
          fun a => (((1 : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p)) ^ coeffFinsuppMeasurableId p j a from funext fun a => by simp [stabInProof_2]]
      exact N.powEqOne_11 p j
    rw [hφ, SubmoduleSystem.Sub.aIdentity_4]
    simp
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log p i + 1 := ⟨_, rfl⟩
  have hik : i < p ^ k := hk ▸ Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt i
  have hki : p ^ (k - 1) ≤ i := by
    rw [hk, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self p hi.ne'
  have hk1Impl : 1 ≤ k := by omega
  have hpk : (p : ℝ) ^ k ≤ p * i := by
    have h : p ^ k ≤ p * i := by
      rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left p hki
    exact_mod_cast h
  by_cases hj : k + D₀ ≤ j
  ·
    obtain ⟨D, hD⟩ : ∃ D, D = j - k := ⟨_, rfl⟩
    have hLtSuccIffIdentity_3 : j = D + k := by omega
    have hper : PderivGtCondition p D fun a => stabInProof_2 (PrimeFieldClosure p) (-1) (-1) i (coeffFinsuppMeasurableId p j a) := by
      intro b
      have hfl : coeffFinsuppMeasurableId p j (b + 1 / (p : ℝ) ^ D) = coeffFinsuppMeasurableId p j b + ((p ^ k : ℕ) : ℤ) := by
        unfold coeffFinsuppMeasurableId
        have e : (b + 1 / (p : ℝ) ^ D) * (p : ℝ) ^ j = b * (p : ℝ) ^ j + ((p ^ k : ℕ) : ℝ) := by
          rw [hLtSuccIffIdentity_3, pow_add]
          push_cast
          field_simp
        rw [e, Int.floor_add_natCast]
      beta_reduce
      rw [hfl]
      unfold stabInProof_2
      have h := SubAddChooseEqTheory.powIdentity_88 (PrimeFieldClosure p) p (-1 * (coeffFinsuppMeasurableId p j b + ((p ^ k : ℕ) : ℤ)) + -1) hik
      rw [show -1 * (coeffFinsuppMeasurableId p j b + ((p ^ k : ℕ) : ℤ)) + -1 + ((p ^ k : ℕ) : ℤ) = -1 * coeffFinsuppMeasurableId p j b + -1 by ring] at h
      exact h.symm
    have hDslopeIdentity : MeasurableSetRangeCountableCellData fun a => stabInProof_2 (PrimeFieldClosure p) (-1) (-1) i (coeffFinsuppMeasurableId p j a) :=
      (GenerateFromOneDivMulCancelTheory.coeffFinsuppMeasurable p j).map _
    have hsh := hfp D (by omega) _ hDslopeIdentity hper (addSubgroupInProof_2 * a)
    refine hsh.trans (y.anti ?_)
    have hdInProof : (p : ℝ) ^ j = (p : ℝ) ^ D * (p : ℝ) ^ k := by rw [hLtSuccIffIdentity_3, pow_add]
    have hPowEqPowPos_39 : (0 : ℝ) < (p : ℝ) ^ D := pow_pos hp0 D
    have h1 : c / (p : ℝ) ^ D = c * (p : ℝ) ^ k / (p : ℝ) ^ j := by
      rw [hdInProof]
      field_simp
    have h2 : c * (p : ℝ) ^ k ≤ addSubgroupInProof_2 * i := by
      have hc1 : c * (p : ℝ) ^ k ≤ |c| * (p : ℝ) ^ k := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      have hc2Impl : |c| * (p : ℝ) ^ k ≤ |c| * (p * i) := mul_le_mul_of_nonneg_left hpk (abs_nonneg c)
      have hc3 : |c| * p ≤ addSubgroupInProof_2 := by rw [hCr]; nlinarith [abs_nonneg A, pow_pos hp0 (D₀ + 1)]
      have hi0Impl : (0 : ℝ) ≤ i := by positivity
      nlinarith
    have h3 : c / (p : ℝ) ^ D ≤ addSubgroupInProof_2 * (i / (p : ℝ) ^ j) := by
      rw [h1, mul_div_assoc']
      exact div_le_div_of_nonneg_right h2 hPj.le
    nlinarith
  ·
    have hjk : j ≤ (k - 1) + D₀ := by omega
    have hpj : (p : ℝ) ^ j ≤ i * (p : ℝ) ^ D₀ := by
      have h : p ^ j ≤ i * p ^ D₀ :=
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hjk).trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ hki)
      exact_mod_cast h
    have hbig : 2 * A < addSubgroupInProof_2 * (i / (p : ℝ) ^ j) := by
      have hdInProof : (0 : ℝ) < (p : ℝ) ^ D₀ := pow_pos hp0 D₀
      have hq : (1 : ℝ) / (p : ℝ) ^ D₀ ≤ i / (p : ℝ) ^ j := by
        rw [div_le_div_iff₀ hdInProof hPj]
        linarith
      have hValueNonneg_47 : addSubgroupInProof_2 / (p : ℝ) ^ D₀ ≤ addSubgroupInProof_2 * (i / (p : ℝ) ^ j) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hq hLeMaxRightIdentity_2.le
      have hCA : 2 * A < addSubgroupInProof_2 / (p : ℝ) ^ D₀ := by
        rw [lt_div_iff₀ hdInProof, hCr, pow_succ]
        have hA : 2 * A ≤ 2 * |A| := by linarith [le_abs_self A]
        have e1 : 2 * A * (p : ℝ) ^ D₀ ≤ 2 * |A| * (p : ℝ) ^ D₀ := mul_le_mul_of_nonneg_right hA hdInProof.le
        have e2 : 0 ≤ 2 * |A| * (p : ℝ) ^ D₀ * ((p : ℝ) - 1) :=
          mul_nonneg (mul_nonneg (by positivity) hdInProof.le) (by linarith)
        have e3Impl : 0 ≤ |c| * (p : ℝ) := by positivity
        nlinarith
      linarith
    by_cases hlowImpl : addSubgroupInProof_2 * (a - i / (p : ℝ) ^ j) < -A
    · rw [htop _ hlowImpl]
      exact le_top
    · have hupImpl : A < addSubgroupInProof_2 * a := by nlinarith
      rw [hbot _ hupImpl, SubmoduleSystem.Sub.subEqBot_5]
      exact bot_le

end ArtinLSeries.ProjectiveLineCones.FloorAddNatCastDivEqMulOneDivTheory
