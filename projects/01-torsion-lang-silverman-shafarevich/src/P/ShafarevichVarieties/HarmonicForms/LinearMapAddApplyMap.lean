import P.ShafarevichVarieties.HarmonicForms.CompletionCompletion
import P.ShafarevichVarieties.HarmonicForms.CompletionCompletion4
set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace
namespace ProjectiveVarieties.Hodge

theorem linearMapAddApplyMap : GrpOverSubmoduleCondition → SubmoduleCompletionGrpOverCondition → FiniteDimensionalSubmoduleCondition_2 := by
  intro condInrFilterGt sl S _ _ P hP
  obtain ⟨k, e1, e2, -, -, -, -, -, -, -, -, -, -, -, -, -, nn⟩ := condInrFilterGt S P hP.1
  have st := (sl S P hP).1
  obtain ⟨J, hJImpl⟩ := hP.2
  have ad : ∀ u v, ⟪P.d u, v⟫_ℂ = ⟪u, P.d' v⟫_ℂ := fun u v => by
    rw [e1, e2, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, k.adj u v, k.kahlerInProof_2 u v]
  have addLtR : ∀ u v, ⟪P.d' u, v⟫_ℂ = ⟪u, P.d v⟫_ℂ := fun u v => by rw [← inner_conj_symm, ← ad v u, inner_conj_symm]
  obtain ⟨n, A, R, hA, hR, e⟩ := (hJImpl.homotopy (1 / 4) (by norm_num)).exists
  obtain ⟨m, F, hF⟩ := hJImpl.compact n (1 / 4) (by norm_num)
  refine B2Impl.completionIdentity (P.d + P.d') (fun u v => ?_) P.submoduleCompletion_3 (fun u => (st u).2.2.2) (fun u hu => ?_) F fun s =>
    B2Impl.evalMemMul ad hA hR (e s) (hF s) (nn s).1 (norm_nonneg _) (norm_nonneg _)
  · rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, ad, addLtR, add_comm]
  · obtain ⟨s, s1, s2⟩ := (st u).1.1 hu
    have := ((s2 P.endInProof_2 (by simp)).add (s2 P.grpOver (by simp))).add ((s2 P.endInProof_11 (by simp)).add (s2 P.endInProof_8 (by simp)))
    rw [add_zero, add_zero] at this
    refine ⟨s, s1, this.congr fun j => ?_⟩
    exact (congrArg₂ (· + ·) (LinearMap.congr_fun e1 (s j)) (LinearMap.congr_fun e2 (s j))).symm

end ProjectiveVarieties.Hodge
