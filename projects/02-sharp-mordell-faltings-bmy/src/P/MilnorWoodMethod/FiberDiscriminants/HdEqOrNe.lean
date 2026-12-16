import P.MilnorWoodMethod.FiberDiscriminants.RegularIffCoeff
import P.MilnorWoodMethod.FiberDiscriminants.EvalBound
import P.MilnorWoodMethod.FiberDiscriminants.CofiniteEqEval
import P.MilnorWoodMethod.FiberDiscriminants.PtsPos

open Set Filter Bornology

namespace Arithmetic.MilnorWood.FormsL2Norm
open PointedCurveAlgebra

theorem hdEqOrNe : ModelConditionCondition_59 := by
  intro _ e hSpanGtWithLp hgr A γ k φ f a D ω hA hk hφ hf hn hr
  obtain ⟨b, hb⟩ := (e.leadingInProof_2 A γ k φ f hA hk hφ hf).1
  have logHeightLeFinrank := ptsEqK e.leadingInProof_2 hA hk hφ hf
  obtain ⟨hd, hd'⟩ := hSpanGtWithLp A γ k φ f ω hA hk hφ hf
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl := hr.aEqZero hk hφ
    simp [ballDetIdentity, formsImpl]
  obtain ⟨n, ho⟩ : ∃ n : ℕ, a.1.order = -n := ⟨(-a.1.order).toNat, by have := hA.1 a a.2; omega⟩
  obtain ⟨c, hc, R, hR⟩ := hgr A γ k n φ a hA hk hφ ha ho
  have hbig : ∀ᶠ T : ℂ in cobounded ℂ, R < ‖T‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop R
  refine ⟨fun h => ⟨(hr.regularIffCoeff hk hφ ha ho).2 (lt_of_not_ge fun hle => h.ne ?_),
    hd' a D hr (cofiniteEqEval hb hk logHeightLeFinrank hr.1 h)⟩, fun h => topStrictBound hb
      (ptsPos hb hk logHeightLeFinrank hn hr.1 fun y => ((hd h.2).2 a D y hr).imp fun _ hQ => hQ.2) ?_⟩
  · obtain ⟨c', hc', hl⟩ := evalBoundInProof_15 hc hr.1 hk hle
    refine topIdentity_49 hc' ?_
    filter_upwards [hl, hbig, logHeightLeFinrank.filter_mono (le_cofinite ℂ)] with T hl hT hcard
    obtain ⟨x, rfl⟩ := nonempty_of_ncard_ne_zero (hcard.trans_ne hk.ne')
    exact ⟨x, rfl, hl _ (hR x hT).1⟩
  · obtain ⟨C, hu⟩ := evalLeC hc ((hr.regularIffCoeff hk hφ ha ho).1 h.1)
    refine ⟨k, C, hk, ?_⟩
    filter_upwards [hu, hbig] with T hu hT
    rintro x rfl
    exact hu _ (hR x hT).2

end Arithmetic.MilnorWood.FormsL2Norm
