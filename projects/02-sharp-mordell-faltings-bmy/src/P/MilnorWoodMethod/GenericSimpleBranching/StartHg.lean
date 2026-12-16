import P.MilnorWoodMethod.GenericSimpleBranching.IteratedComap
import P.MilnorWoodMethod.GenericSimpleBranching.AnalyticAtNeSeparable
import P.MilnorWoodMethod.GenericSimpleBranching.ContinuousAtGtEvalIff

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem hCHg : ArithmeticCondition_152 := by
  intro cl existsCastSubmatrix pf sc nm sp isUnitComap g k d N e C C' a y hg hd hM hb hy
  obtain ⟨hN, r, hr, hc, hC', Φ, hΦ, hiso⟩ := hM
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have logHeightLeFinrank : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨s₀, hs₀⟩ := logHeightLeFinrank.exists
  have hμ : ∀ n : ℤ, ContinuousOn (fun s : ℂ => s ^ n) (ball 0 r \ {0}) := fun n =>
    continuousOn_id.zpow₀ n fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, μ = s ^ e ∧ (C (s ^ N)).subsemiringDep (C' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have hyp : ∀ s, ShiftCondition_2 (C s) a 0 (y s) := fun s φ f hφ hf => (hy s).2.2 φ f hφ (hf.trans (shiftEqA _ _))
  have hκ : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ^ (-e) ≠ 0 := fun s hs => zpow_ne_zero _ hs.2
  have line := continuousAtMembership pf hk hg' hd hO ⟨s₀, hs₀⟩ (C := C') (G := (C' 0).cardLeDistBound)
    (fun s hs => (hC' s hs.1).symm) (fun j w => (hc j w).continuousOn.mono sdiff_subset)
    (continuousOnGtIteratedComap (C := fun s => C (s ^ N)) hΦ (hμ e) a)
    (continuousOnGtIteratedComap (C := fun s => C (s ^ N)) hΦ (hμ e) (0 : Fin (k + 1) → ℂ))
  have start : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∀ v : ComputableIrreducibleCondition k d, ShiftCondition_2 (C' s)
      (iteratedComap (Φ s) (s ^ e) k (shift (C (s ^ N)) k a))
      (iteratedComap (Φ s) (s ^ e) (k + 1) (shift (C (s ^ N)) (k + 1) 0)) v →
        v.evalIff (s ^ (-e)) = y (s ^ N) ∧ (orderEqLeadingCoeff v.2).Separable := fun s hs v hvImpl => by
    obtain ⟨μ, hμ, hI⟩ := hI s hs
    have h := ShiftCondition_2.shiftConditionEvalIff cl sc (hy _).1 (hC' s hs.1).2 hI hk hg' (hμ ▸ hvImpl)
    have h₁ : v.evalIff (s ^ (-e)) = y (s ^ N) := by
      rw [zpow_neg, ← hμ]
      exact ShiftCondition_2.isomorphicImpl cl pf (hy _).1 hk hg' hd h (hyp _)
    refine ⟨h₁, (sc k d _ v (hκ s hs) hk).1.1 ?_⟩
    rw [h₁]
    exact (hy _).2.1.2
  obtain ⟨v₀, hv₀⟩ := line a
  have h₀ := (hv₀ s₀ hs₀ 0).2
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  obtain ⟨b, u, hu, hcusp, hupImpl, hsep⟩ :=
    analyticAtNeSeparable cl existsCastSubmatrix pf sp isUnitComap hg hd hr hc hC' hb hs₀.1 h₀ (start s₀ hs₀ _ h₀).2
  obtain ⟨v, hvImpl⟩ := line b
  refine ⟨u, ⟨hN, hu, fun p => (v p).evalIff (p.1 ^ (-e)), ?_⟩, hcusp,
    (hupImpl 0 (mem_ball_self hr)).isIntegrallyClosedIff cl existsCastSubmatrix nm (hC' 0 (mem_ball_self hr)).2 hk hg'⟩
  filter_upwards [logHeightLeFinrank, hsep] with s hs hsep
  have hvalImpl := (hC' s hs.1).2
  have hn : IsIntegrallyClosed (C' s).ring := (isIntegrallyClosedIff_3 (hI s hs).choose_spec.2).1
    (((hyp _).isIntegrallyClosedIff cl existsCastSubmatrix nm (hy _).1 hk hg').1 (hy _).2.1.1)
  have hnorm : ∀ l, ((v (s, l)).evalIff (s ^ (-e))).SubMatrixLowRelEqCases := fun l =>
    (sc k d _ _ (hκ s hs) hk).2.1.2 (((hvImpl s hs l).2.isIntegrallyClosedIff cl existsCastSubmatrix nm hvalImpl hk hg').2 hn)
  have h₀ := (hvImpl s hs 0).2
  have h₁ := (hvImpl s hs 1).2
  simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at h₀ h₁
  refine ⟨fun l => ⟨continuousAtGtEvalIff ?_ (hvImpl s hs l).1, hnorm l⟩, ?_, (start s hs _ h₀).1, ?_,
    ((hupImpl s hs.1).isIntegrallyClosedIff cl existsCastSubmatrix nm hvalImpl hk hg').2 hn, hsep⟩
  · exact ((hμ (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl
  · refine (separableInProof cl pf hvalImpl hk hg' hd (fun l => (hvImpl s hs l).2) (start s hs _ h₀).2).subset ?_
    exact fun l hl h => hl ⟨hnorm l, (sc k d _ _ (hκ s hs) hk).1.2 h⟩
  · rw [ShiftCondition_2.isomorphicImpl cl pf hvalImpl hk hg' hd h₁ (hupImpl s hs.1)]

end Arithmetic.MilnorWood.PointedCurveAlgebra
