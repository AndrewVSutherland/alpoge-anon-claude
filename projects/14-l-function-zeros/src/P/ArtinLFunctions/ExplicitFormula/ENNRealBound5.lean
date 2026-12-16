module

public import P.ArtinLFunctions.ExplicitFormula.Target
public import P.ArtinLFunctions.BrauerInduction.ArtinLSeriesCondition
public import P.ArtinLFunctions.ExplicitFormula.HformNonneg
public import P.ArtinLFunctions.ExplicitFormula.ENNRealBound2

@[expose] public section

namespace ArtinLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem MatrixInProof_3.eNNRealBound_18 (D : MatrixInProof_3 sh) (h0 : ∑ σ : G, D.aevalIdentity_4 0 σ = 0) {γ : ℝ}
    (hγ : ¬ StarRingEndCondition (D.aevalIdentity_4 γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C T1 : ℝ, ∀ T u0 : ℝ, T1 ≤ T → 1 ≤ u0 →
      u0 ≤ T →
      (∀ τ, IntervalIntegrable (target γ ψ u0 T τ) volume 0 T) ∧
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.expBoundConjIdentity T δ (target γ ψ u0 T) ≤ -(κ * logInProof_27 u0 T ^ 2) + C * (logInProof_27 u0 T + u0)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.eNNReal_4 T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * logInProof_27 u0 T ^ 2) := by
  obtain ⟨ψ, hψ, padicAlgCl_21, hValueNonneg_22, C0, carrierInProof_25⟩ := AnalyticOrderNatAtDivTheory.hformNonneg D h0 hγ
  obtain ⟨C1, hAddNonneg_4, hcomapImpl⟩ := AnalyticOrderNatAtDivTheory.eNNRealBound_14 D γ hψ
  refine ⟨ψ, hψ, Real.pi * padicAlgCl_21, mul_pos Real.pi_pos hValueNonneg_22, |Real.pi * C0| + C1, 1,
    fun T u0 _ hu0 hMulEqBy_43 => ?_⟩
  have hValueEqZero_27 : 0 < u0 := by linarith
  have hT0Impl : 0 ≤ T := by linarith
  obtain ⟨hZImpl, hS⟩ := hcomapImpl T u0 hu0 hMulEqBy_43
  have hB0 : 0 ≤ logInProof_27 u0 T :=
    (Real.log_nonneg one_le_two).trans (AnalyticOrderNatAtDivTheory.logBound_388 hu0 hMulEqBy_43)
  refine ⟨fun τ => ?_, ?_, fun δ hδ hδ1 => ?_⟩
  · have hc : ContinuousOn (fun u : ℝ => u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re))
        (Set.uIcc 0 T) := by
      refine ContinuousOn.mul (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun u hu => ?_) (Continuous.continuousOn (by fun_prop))
      rw [Set.uIcc_of_le hT0Impl] at hu
      exact (show 0 < u0 + u by linarith [hu.1]).ne'
    refine (hc.congr fun u hu => ?_).intervalIntegrable
    rw [Set.uIcc_of_le hT0Impl] at hu
    simp only [target, if_pos (And.intro hu.1 hu.2)]
  · obtain ⟨δ0, hValueNonneg, hδ⟩ := hZImpl
    refine ⟨δ0, hValueNonneg, fun δ h1 h2 => (hδ δ h1 h2).trans ?_⟩
    have hp := mul_le_mul_of_nonneg_left (carrierInProof_25 u0 T hValueEqZero_27 hT0Impl) Real.pi_pos.le
    have f1 : Real.pi * C0 * (logInProof_27 u0 T + 1) ≤ |Real.pi * C0| * (logInProof_27 u0 T + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have f2 : (|Real.pi * C0| + C1) * (logInProof_27 u0 T + 1) ≤
        (|Real.pi * C0| + C1) * (logInProof_27 u0 T + u0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : Real.pi * (-(padicAlgCl_21 * logInProof_27 u0 T ^ 2) + C0 * (logInProof_27 u0 T + 1)) =
        -(Real.pi * padicAlgCl_21 * logInProof_27 u0 T ^ 2) + Real.pi * C0 * (logInProof_27 u0 T + 1) := by ring
    have e2 : (|Real.pi * C0| + C1) * (logInProof_27 u0 T + 1) =
        |Real.pi * C0| * (logInProof_27 u0 T + 1) + C1 * (logInProof_27 u0 T + 1) := by ring
    linarith
  · refine (hS δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (sq_nonneg _)

end ArtinLSeries
