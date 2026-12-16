import P.MilnorWoodMethod.NormalCrossingCharts.Isomorphic

open MeasureTheory Set Filter Topology

namespace Arithmetic.MilnorWood.CoversAndRothBounds

private theorem denseInProof_15 {Y : Type} [TopologicalSpace Y] {N : ℕ} (D : Fin N → Set Y)
    (hopen : ∀ γ, IsOpen (D γ)) (hdenseImpl : ∀ γ, Dense (D γ)) : Dense (⋂ γ, D γ) := by
  have key : ∀ s : Finset (Fin N), IsOpen (⋂ γ ∈ s, D γ) ∧ Dense (⋂ γ ∈ s, D γ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hopen a).inter ih.1, (hdenseImpl a).inter_of_isOpen_left ih.2 (hopen a)⟩
  simpa using (key Finset.univ).2

theorem bGtHconn : ModelConditionCondition_91 := by
  intro bGt n N X _ U V J hU hV
  obtain ⟨hPullIdentity, hconn⟩ := hU
  obtain ⟨-, -, -, -, -, hcont, hident, -⟩ := bGt.fderivIdentity_2 n X U hPullIdentity
  choose h hmodImpl mvPowerSeriesPderiv _ using fun γ => (hV γ).2.2.1
  have hNeInProof : ∀ γ, ∃ x ∈ U.Ω, h γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hV γ).2.1
    rw [mvPowerSeriesPderiv γ] at hx
    exact ⟨x, hx⟩
  have hzeroImpl : ∀ γ, U.Ω ⊆ closure {x ∈ U.Ω | h γ x ≠ 0} ∧ volume (U.p '' {x ∈ U.Ω | h γ x = 0}) = 0 :=
    fun γ => hident hconn.isPreconnected (h γ) (hmodImpl γ).1 (hNeInProof γ)
  have hc : ∀ γ, ContinuousOn (h γ) U.Ω := fun γ => hcont _ (hmodImpl γ).1
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null ?_ (measure_iUnion_null fun γ => (hzeroImpl γ).2)
    rintro _ ⟨x, ⟨hx, γ, hIntermediateFieldEqBy_3⟩, rfl⟩
    refine mem_iUnion.2 ⟨γ, x, ⟨hx, ?_⟩, rfl⟩
    by_contra h0
    exact hIntermediateFieldEqBy_3 (by rw [mvPowerSeriesPderiv γ]; exact ⟨hx, h0⟩)
  · intro γ x hx
    rw [mvPowerSeriesPderiv γ] at hx ⊢
    filter_upwards [self_mem_nhdsWithin, (hc γ x hx.1).eventually_ne hx.2] with y hy hy' using ⟨hy, hy'⟩
  · intro X' _ π e hπ z hz
    let D : Fin N → Set U.Ω := fun γ => {y | h γ y ≠ 0}
    have hopen : ∀ γ, IsOpen (D γ) := fun γ => isOpen_ne_fun (hc γ).domRestrict continuous_const
    have hdenseImpl : ∀ γ, Dense (D γ) := fun γ =>
      Subtype.dense_iff.2 ((hzeroImpl γ).1.trans (closure_mono fun x hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩))
    have hClosureEqBy : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω} := by
      refine (Subtype.dense_iff.1 (denseInProof_15 D hopen hdenseImpl)).trans (closure_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, fun γ => by rw [mvPowerSeriesPderiv γ]; exact ⟨y.2, mem_iInter.1 hy γ⟩⟩
    have hmapImpl := hπ.1.isLocalHomeomorphOn.map_nhds_eq hz
    have evalIdentity_510 := mem_closure_iff_frequently.1 (hClosureEqBy hz)
    rw [← hmapImpl] at evalIdentity_510
    exact mem_closure_iff_frequently.2 (frequently_map.1 evalIdentity_510)

end Arithmetic.MilnorWood.CoversAndRothBounds
