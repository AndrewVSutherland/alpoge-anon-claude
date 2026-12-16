import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.DerivationLeArithmeticAction
import P.SiegelModularVarieties.UniformizingMaps.MatrixSubalgebraSubmoduleSymDataField
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem analyticAtPiIffRoot : SubfieldMatrixCondition_4 := by
  intro exactsSubmoduleIdentity coreInProof_23 G m _ U f hsep v hvImpl hinj
  obtain ⟨ψ, hψ, h1, -⟩ := coreInProof_23 _ (fun y p => U.x y (f p)) v
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.analyticAtGtPolynomial v hvImpl) _) hinj
  obtain ⟨N, hN, hNo, hNMembership⟩ := _root_.eventually_nhds_iff.1 h1
  obtain ⟨K, hK1, hK2, subgroupInProof_124⟩ := U.proper _ (isCompact_closedBall (U.x v) 1)
  have hO : IsOpen {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, submoduleInProof_13 γ y ∈ N} := isOpen_iff_mem_nhds.2 fun y ⟨hy, γ, hγ, h⟩ =>
    Filter.Eventually.and (U.isOpen.mem_nhds hy)
      ((((exactsSubmoduleIdentity G y).2 γ (U.arrGt_2 γ hγ y hy)).1.continuousAt.eventually (hNo.mem_nhds h)).mono fun _ h => ⟨γ, hγ, h⟩)
  have hc := ((hK2.diff hO).image_of_continuousOn (U.analyticAtGtPolynomial.continuousOn.mono fun _ h => hK1 h.1)).isClosed
  refine ⟨ψ, hψ, hN v hNMembership, ?_⟩
  filter_upwards [closedBall_mem_nhds (U.x v) one_pos, hc.isOpen_compl.mem_nhds (by
    rintro ⟨y, hy, h⟩
    obtain ⟨γ, hγ, h2⟩ := hsep y (hK1 hy.1) v hvImpl h
    exact hy.2 ⟨hK1 hy.1, γ, hγ, h2 ▸ hNMembership⟩)]
  rintro _ h2 h3 ⟨y, hy, rfl⟩
  obtain ⟨γ, hγ, h4⟩ := subgroupInProof_124 y hy h2
  obtain ⟨h5, δ, hδ, h6Impl⟩ : submoduleInProof_13 γ y ∈ {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, submoduleInProof_13 γ y ∈ N} :=
    by_contra fun h => h3 ⟨_, ⟨h4, h⟩, (U.intermediateFieldAlgebraicNumbers γ hγ y hy).2⟩
  rw [← (U.intermediateFieldAlgebraicNumbers γ hγ y hy).2, ← (U.intermediateFieldAlgebraicNumbers δ hδ _ h5).2]
  exact congrArg U.x (hN _ h6Impl)

end OptimalSubvarieties.UniformizingMaps
