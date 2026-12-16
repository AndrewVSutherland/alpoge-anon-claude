module

public import Mathlib

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology

theorem valueEqZero_603 {f V : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hV : ContinuousAt V ρ) (h0 : f ρ = 0)
    (hDerivEqMul : ∀ᶠ z in 𝓝 ρ, deriv f z = -(V z * f z)) :
    ∀ᶠ z in 𝓝 ρ, f z = 0 := by
  by_contra hNeInProof
  obtain ⟨n, g, hg, hNatAbsEqBy, hfg⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hNeInProof
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := hfg.self_of_nhds
    rw [pow_zero, one_smul] at h1
    exact hNatAbsEqBy (h1 ▸ h0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hfg' : f =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ (m + 1) * g z :=
    hfg.mono fun z hz => by rw [hz, smul_eq_mul]
  have hk : ∀ᶠ z in 𝓝[≠] ρ,
      ((m : ℂ) + 1) * g z + (z - ρ) * (deriv g z + V z * g z) = 0 := by
    have logHeightLeFinrank := hfg'.deriv.and (hDerivEqMul.and (hfg'.and hg.eventually_analyticAt))
    filter_upwards [nhdsWithin_le_nhds logHeightLeFinrank, self_mem_nhdsWithin] with z hz hzρ
    obtain ⟨hDistStrictBound, hHfg, hfz, hgzImpl⟩ := hz
    have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
    have hD := ((((hasDerivAt_id' z).sub_const ρ).pow (m + 1)).mul
      hgzImpl.differentiableAt.hasDerivAt).deriv
    have valuationEqOne_5 := hDistStrictBound.trans hD
    simp only [Nat.add_sub_cancel, mul_one, Pi.pow_apply] at valuationEqOne_5
    push_cast at valuationEqOne_5
    apply mul_left_cancel₀ (pow_ne_zero m hzρ')
    linear_combination -valuationEqOne_5 + hHfg - V z * hfz
  have realInProof_40 : ContinuousAt
      (fun z => ((m : ℂ) + 1) * g z + (z - ρ) * (deriv g z + V z * g z)) ρ :=
    (continuousAt_const.mul hg.continuousAt).add ((continuousAt_id.sub continuousAt_const).mul
      (hg.deriv.continuousAt.add (hV.mul hg.continuousAt)))
  have hlim := tendsto_nhds_unique (realInProof_40.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hk.mono fun z hz => hz.symm))
  simp only [sub_self, zero_mul, add_zero] at hlim
  rcases mul_eq_zero.mp hlim with h1 | h1
  · exact Nat.cast_add_one_ne_zero m h1
  · exact hNatAbsEqBy h1

end ZeroFreeHalfPlane
