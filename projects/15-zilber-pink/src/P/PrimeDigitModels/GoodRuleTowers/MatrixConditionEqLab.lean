module

public import P.PrimeDigitModels.GoodRuleTowers.GoodRuleTower

import P.PrimeDigitModels.GoodRuleTowers.PrimeIcoLinearIndependentIndicator

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (aevalEqRange)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}
  [W.IsDense]

variable {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {G' q x : PrimePowerFiltrationRule W (j + 1)}

include h hG

theorem liftGtAdd_2 (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowIndicator η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using
    (LiftingModel.liftGtAdd (h := h) (hG := hG) O (1 - α)).box h hG (hG'.smul h hG α)

theorem matrixEqAdd (hG' : O.Lift 1 (windowIndicator η l) G') {α α' : ℝ≥0} (hα : α ≤ 1)
    (hα' : α' ≤ 1) {E} (hE : IsUniformLocal E) : conePairing ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E)
      ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * windowMass η := by
  have i : ∫ μ, ((α • windowIndicator η l) μ * (α' • windowIndicator η l) μ : ℝ) ∂logMeasure p =
      α * α' * windowMass η := by
    rw [← h.indicatorBaseIdentity.1, ← integral_const_mul]
    congr 1; funext μ
    by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]
  rw [(liftGtAdd_2 h hG hG' hα).lowIdentity h hG (liftGtAdd_2 h hG hG' hα') hE, i]
  push_cast; ring

theorem lamBound_20 (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : IsUniformLocal E) :
    radius (q E) ≤ 2 * l * √(n + 1) := by
  have ψ : ∫ μ, (windowTent η l μ * windowTent η l μ : ℝ) ∂logMeasure p ≤
      ∫ μ, (l / 8) ^ 2 * (windowIndicator η l μ : ℝ) ∂logMeasure p := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun μ => by positivity)
      ((Integrable.of_integral_ne_zero
        (by rw [h.indicatorBaseIdentity.1]; linarith [h.eta_pos, h.expBound_2.1])).const_mul _)
      (Eventually.of_forall fun μ => ?_)
    obtain ⟨le, supp⟩ := h.memLowLe μ
    rcases eq_zero_or_pos (windowTent η l μ) with z | pos
    · simp only [z, NNReal.coe_zero, mul_zero]; positivity
    · have b : (windowTent η l μ : ℝ) ≤ l / 8 := le.trans (by nlinarith [h.eta_lt, h.expLeY])
      simpa [windowIndicator, supp.1 pos, sq] using mul_self_le_mul_self (NNReal.coe_nonneg _) b
  rw [integral_const_mul, h.indicatorBaseIdentity.1] at ψ
  have wpos : 0 ≤ windowMass η := by linarith [h.eta_pos, h.expBound_2.1]
  have sq : radius (q E) ^ 2 ≤ (2 * l * √(n + 1)) ^ 2 := by
    have a : l * (1 + η / 2) ≤ 9 / 8 * l := by nlinarith [h.eta_lt, h.expLeY]
    have A : l * (1 + η / 2) * (l * (1 + η / 2)) ≤ 81 / 64 * l ^ 2 :=
      (mul_self_le_mul_self (by nlinarith [h.eta_pos, h.expLeY]) a).trans_eq (by ring)
    have B : (j : ℝ) * windowMass η ≤ n * (1 / 4) :=
      mul_le_mul (by exact_mod_cast hn) (by linarith [h.expBound_2.2.1, h.eta_lt]) wpos (by positivity)
    have C := mul_le_mul A B (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1), ← matrixEqPow,
      hq.lowIdentity h hG hq hE, LevelLift.addIdentity_86 h]
    nlinarith [h.expLeY, ψ, h.expBound_2.2.1, h.eta_lt]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by have := h.expLeY; positivity) sq

theorem measurableSetGtToNNReal (hG' : O.Lift 1 (windowIndicator η l) G') (hx : x = lowDigitExtension G ∨ x = G') :
    ∃ S, MeasurableSet S ∧ window η l ⊆ S ∧
      O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  rcases hx with rfl | rfl
  · refine ⟨_, .univ, Set.subset_univ _, ?_⟩
    convert (O.liftInProof_5 h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨_, measurableSet_Ioo, le_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      simp only [windowIndicator, window, Pi.smul_apply, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp

theorem matrixConditionEqLab (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : window η l ⊆ S) (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    IsPolarToInvariants (fibZMod p (onePointZMod_5 p) (lab x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    aevalEqRange W (aevalIdentity_4 η l)
            (fibZMod p (onePointZMod_5 p) (lab x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      lab q (fun E => hiEndNNReal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.liftEqLab h hG hS hA hx
  refine ⟨by simpa using (hx.spanUnivGeMatrixCondition h hG hE (onePointZMod_5 p) (LevelLift.cardIdentity_4 h).ge
    (LevelLift.zModNotMem h)).2 0, ?_⟩
  rw [e E₁ E₂ hE, lab, lab, hq'.isomorphicImpl h hG hq (ae_eq_refl _) (zModInfty hE _).1.computableGt]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
