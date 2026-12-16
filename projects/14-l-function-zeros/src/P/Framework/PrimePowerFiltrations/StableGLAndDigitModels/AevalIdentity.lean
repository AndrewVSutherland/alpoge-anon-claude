module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open MeasureTheory

open scoped NNReal

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

def aevalIdentity_12 (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace DisjointLeftFactTheory

variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}


theorem pStrictBound : (1 : ℝ) < p := by
  exact_mod_cast hp.out.one_lt

omit hp in
theorem measurableAevalIdentity (c : ℝ) : Measurable (aevalIdentity_12 p c) := by
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp
      ((Real.measurable_log.comp (measurable_const.mul measurable_id)).div_const _)))

theorem logIdentity_38 (h : 0 < c * μ) :
    Real.log (aevalIdentity_12 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  rw [aevalIdentity_12, Real.log_div h.ne' (zpow_pos (by linarith [pStrictBound (p := p)]) _).ne',
    Real.log_zpow]

theorem aevalIdentityMemIco (h : 0 < c * μ) : aevalIdentity_12 p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp1 : (1 : ℝ) < p := pStrictBound
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := zpow_pos (by linarith) _
  refine ⟨by rw [aevalIdentity_12, le_div_iff₀ hpos, one_mul, ← Real.rpow_intCast,
    ← Real.le_logb_iff_rpow_le hp1 h]; exact Int.floor_le _, ?_⟩
  rw [aevalIdentity_12, div_lt_iff₀ hpos, mul_comm (p : ℝ), ← Real.rpow_intCast,
    ← Real.rpow_add_one (by linarith), ← Real.logb_lt_iff_lt_rpow hp1 h]
  exact Int.lt_floor_add_one _

theorem aevalIdentityMemIco_2 (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) :
    aevalIdentity_12 p c μ ∈ Set.Ico (1 : ℝ) p := by
  exact aevalIdentityMemIco (mul_pos hc (lt_of_lt_of_le one_pos h.1))

theorem aevalIdentity_72 {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (hc : 0 < c) :
    IsBoundedWeight p (γ ∘ aevalIdentity_12 p c) := by
  exact ⟨h.1.comp (measurableAevalIdentity c),
    h.2.mono (by rintro _ ⟨μ, hμ, rfl⟩; exact ⟨_, aevalIdentityMemIco_2 hc hμ, rfl⟩)⟩

theorem aevalIdentityEqZero_5 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (aevalIdentity_12 p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurableAevalIdentity c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ hMvPolynomialIdentity_16 => hμ (aevalIdentityMemIco_2 hc hMvPolynomialIdentity_16)) h

theorem integrableGtGaussianReal {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨⟨ϱ, hLamBound_3⟩, ⟨realInProof_38, hValueNonneg_57⟩⟩ := And.intro hγ.2 hγ'.2
  refine Integrable.of_bound
    ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable) (ϱ * realInProof_38) ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact h] with μ hμ
  rw [norm_mul]
  exact mul_le_mul (by simpa using hLamBound_3 ⟨μ, hμ, rfl⟩) (by simpa using hValueNonneg_57 ⟨μ, hμ, rfl⟩)
    (norm_nonneg _) ϱ.2

end DisjointLeftFactTheory

end ArithmeticProofFramework.ResidueGeometry
