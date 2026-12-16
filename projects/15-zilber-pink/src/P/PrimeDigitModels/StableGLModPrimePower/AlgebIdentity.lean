module

public import P.PrimeDigitModels.StableGLModPrimePower.LabDist

import P.PrimeDigitModels.StableGLModPrimePower.LiftGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}
  [W.IsDense]

theorem LiftingModel.liftGt (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {q : PrimePowerFiltrationRule W (j + 1)} (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • windowTent η l)
      (shiftProj W l.toNNReal fun E => ρ • q E) := by
  have hl : (0 : ℝ) < l := by linarith [h.expLeY]
  have hR : l ≤ (hiEndNNReal η l : ℝ) := by
    rw [hiEndNNReal, Real.coe_toNNReal _ (by unfold hiEnd; nlinarith [h.eta_pos, h.expLeY])]; unfold hiEnd
    nlinarith [h.eta_pos, h.expLeY]
  refine IsDenseEqvTheory_2.liftGt_2 h hG (hq.smul h hG ρ) (by simpa using hl) ?_ (fun μ => ?_)
    (fun μ hμ => ?_)
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith [(hiEndNNReal η l).2, (show (1 : ℝ) ≤ ρ from hρ)]
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [← NNReal.coe_le_coe]; nlinarith [(h.memLowLe μ).1, h.eta_lt, h.eta_pos]) bot_le
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.memLowLe μ).2.1 e)),
      smul_eq_mul, mul_zero]

theorem LiftingModel.distLePow_6 (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {q : PrimePowerFiltrationRule W (j + 1)} (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) :
    ∃ G', O.Lift 1 (windowIndicator η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, IsUniformLocal L →
      dist (shiftProj W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.expLeY]
  set φ : ℕ → ℝ → ℝ≥0 := fun n => (fun _ => l.toNNReal) ⊓ ((n : ℝ≥0) + 1) • windowTent η l
  have lim : ∀ n : ℕ, O.Lift 1 (l.toNNReal⁻¹ • φ n)
      fun E => l.toNNReal⁻¹ • shiftProj W l.toNNReal (fun E => ((n : ℝ≥0) + 1) • q E) E := fun n => by
    have := (O.liftGt h hG hq (ρ := (n : ℝ≥0) + 1) (by simp)).smul h hG l.toNNReal⁻¹
    rwa [inv_mul_cancel₀ (by simpa using hl)] at this
  have e : Tendsto (fun n : ℕ => ∫ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - windowIndicator η l μ) ^ 2 ∂logMeasure p)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have eq : ∀ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - windowIndicator η l μ) ^ 2 =
        l⁻¹ ^ 2 * ((φ n μ : ℝ) - (l.toNNReal • windowIndicator η l) μ) ^ 2 := fun μ => by
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv,
        Real.coe_toNNReal _ hl.le]; field_simp
    simp only [eq, integral_const_mul]
    calc _ ≤ l⁻¹ ^ 2 * (l ^ 2 / (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left (IsDenseEqvTheory_2.toNNRealLePow_2 h (by simp)) (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by push_cast; field_simp
  obtain ⟨G', hG'⟩ := existsLift_2 h hG lim (indicatorBase_2 η l) e
  exact ⟨G', hG', fun ρ hρ L hL => (IsDenseEqvTheory_2.distEqIntegral_2 h hG (O.liftGt h hG hq hρ)
    (x' := fun E => l.toNNReal • G' E) (by simpa using hG'.smul h hG l.toNNReal) hL).le.trans
    (IsDenseEqvTheory_2.toNNRealLePow_2 h hρ)⟩

theorem LiftingModel.Lift.algebIdentity {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {G' : PrimePowerFiltrationRule W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') : IsGoodRule D η l (j + 1) G' := by
  refine ⟨hG'.isCenteredEquivariant, fun β E hE => hG'.mvPolynomialIdentity h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl,
    fun E hE => ?_, fun E hE => ?_, ?_⟩
  · have e : liftDigitFiltration D η l j 1 (windowIndicator η l) E = windowDigitFiltration D η l (j + 1) E := by
      refine spanIdentity fun i hi => congrArg (D.weightedFiltration · _) ?_
      have := Finset.mem_range.1 hi
      funext μ
      rw [IsDenseEqvTheory_2.mulIdentity_128 (γ := windowIndicator η l) (fun μ hμ => Set.indicator_of_notMem hμ _)]
      split_ifs <;> first | omega | rfl | simp
    exact e ▸ hG'.isAsymptotic_digitFiltration E hE
  · rw [hG'.eNNRealLeMetric h hG hE, h.indicatorBaseIdentity.1]; push_cast; ring
  · exact hG.eqvReflLeSucc h hG'.isCenteredEquivariant (by simpa using hG'.le)
      (by simpa using (liftGtAdd h hG O 1).mono h hG hG' le_rfl fun _ _ => bot_le)
      (hG'.mono h hG (liftInProof_5 O h hG) le_rfl fun μ _ => Set.indicator_le (fun _ _ => le_rfl) μ)

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
