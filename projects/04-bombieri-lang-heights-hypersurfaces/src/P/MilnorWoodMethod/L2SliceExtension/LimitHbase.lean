import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

theorem limitHbase : ArithmeticCondition_392 := by
  intro limitInProof integralLeB arithmeticCondition_44 limit
  obtain ⟨c, hc⟩ := arithmeticCondition_44
  refine ⟨c, ?_⟩
  intro n Y _ _ C a Δ φ f M hC hbase cexpInProof_23 hanti hf hM
  obtain ⟨B, hABound_7, hHbase_2, hB⟩ := integralLeB (n + 1) Δ
  have hloc : ∀ k, ∃ F, (C.restrictImpl (B k)).OpensDifferentiableAtToMulData F ∧
      (∀ x, C.p x ∈ B k → normLeN a (C.p x) = 0 → F x = f x) ∧
      ∫⁻ x in C.p ⁻¹' B k, wt F (φ k + 2 • C.α) x ∂C.μ ≤
        c * ENNReal.ofReal (1 + Hyperbolic.detIdentity a) * M := fun k =>
    hc n Y C a (B k) (φ k) f M hC (hB k).1 (hB k).2.1 (by rw [hbase]; exact (hB k).2.2)
      (cexpInProof_23 k) hf (hM k)
  choose F hOfReal_4 hFeqImpl hIntegrableEqBy using hloc
  have hgerm := limitInProof.germ (n + 1) Y C hC
  have hContinuousOnEqMod : Continuous C.α := by
    have hp : Continuous C.p := hC.cont
    refine Continuous.log (by unfold Hyperbolic.detIdentity; fun_prop) (fun x => ?_)
    have : 0 ≤ Hyperbolic.detIdentity (C.p x) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg ‖C.p x i‖)
    linarith
  have hcont : ∀ k, ContinuousOn (φ k + 2 • C.α) C.mvPolynomialEqAdjoin := fun k =>
    ((hgerm.smooth ℝ (φ k) (cexpInProof_23 k).1).1).add (hContinuousOnEqMod.const_smul 2).continuousOn
  have hMtop : c * ENNReal.ofReal (1 + Hyperbolic.detIdentity a) * (M : ENNReal) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (by simp)
  obtain ⟨G, ν, hν, hG, hlim, hint⟩ := limit (n + 1) Y C B (fun k => φ k + 2 • C.α) F
    (c * ENNReal.ofReal (1 + Hyperbolic.detIdentity a) * M) hC hABound_7 (fun k => (hB k).1.1)
    (hHbase_2.trans hbase.symm) hcont (fun i j hij => add_le_add (hanti hij) le_rfl) hMtop
    (fun k => ⟨hOfReal_4 k, hIntegrableEqBy k⟩)
  refine ⟨G, hG, ?_, hint⟩
  intro x hx h0
  have hx' : C.p x ∈ ⋃ k, B k := by rw [hHbase_2, ← hbase]; exact hx
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hx'
  have logHeightLeFinrank : ∀ᶠ j in Filter.atTop, f x = F (ν j) x := by
    filter_upwards [Filter.eventually_ge_atTop k₀] with j hj
    exact (hFeqImpl (ν j) x (hABound_7 (hj.trans (hν.id_le j)) hk₀) h0).symm
  exact tendsto_nhds_unique (hlim x hx) (tendsto_const_nhds.congr' logHeightLeFinrank)

end Arithmetic.MilnorWood.L2Extension
