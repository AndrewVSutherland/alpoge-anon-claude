import P.PointedCurveHeights.FunctionFieldModels.HahnSeriesCoeffOrderEqZero
import P.PointedCurveHeights.FunctionFieldModels.OneGt
import P.PointedCurveHeights.FunctionFieldModels.MonicEqZero

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field
open GenusImpl GenusImpl.NormalForms

theorem residueFieldHC : RegularModelCondition := by
  intro c pl gp ge coeffIffRange zilberPinkConjectureEqToL ex F K _ _ _ _ g D j hg hj
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', hE⟩ := ex F K g D j hj
  replace hE : D.InfinitePlaceFinitePlaceCondition j Φ τ j' := hE
  have := (coeffIffRange F K g D).1
  obtain ⟨h1, h2, -⟩ := gp F K g j D.genusImpl.1 hj.1
  obtain ⟨h1Impl, h2', -⟩ := gp _ _ g j' D.genusImpl.2 hj'
  have hA := orderIdentityTransLeMap hΦ h1
  obtain ⟨C, hC, -, e⟩ := (c.rootIff.extensionsInProof F g _).1 hA.1 hA.2
  have off : ∀ y ∈ C.ring, ∃ f, ValuationSubringAlgebraMapCondition j f ∧ y = Φ (j f) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := e ▸ hy
    obtain ⟨f, hf, rfl⟩ := ((pl F K g j D.genusImpl.1 hj.1).1 x).1 hx
    exact ⟨f, hf, rfl⟩
  obtain ⟨C₀, h₀, e₀, -⟩ := c.model D.O F g C hg hC
    (fun d hd => e ▸ hE.monicEqZero_3 c pl gp coeffIffRange zilberPinkConjectureEqToL hΦ hτ hj.1 hj' hd.1) fun h _ => by
      obtain ⟨f, hf, e⟩ := off _ (Algebra.subset_adjoin ⟨h, rfl⟩)
      exact e ▸ hE.existsAlgebraMapRange coeffIffRange hf
  refine ⟨C₀, μ, Φ, h₀, oneGt_4 (F := F) c ge τ hτ C₀ h₀ ?_ ?_, hΦ, (e₀.trans e).symm⟩
  · rw [e₀, e]
    exact IsIntegrallyClosed.of_equiv (Φ.subalgebraMap (regularOff j)).toRingEquiv
  · have hvImpl := ((c.rootIff.genusInProof _ g C₀ h₀).2.2.2.2.2.1 _ τ).1
    have hB := (c.rootIff.extensionsInProof D.κ g _).2 _ hvImpl rfl
    rwa [aEqB_58 (A := (C₀.map τ).ring) (Algebra.adjoin_le ?_) ⟨hB.1, hB.2.1⟩ h1Impl]
    rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf, e⟩ := off _ (e₀.le (Algebra.subset_adjoin ⟨i, rfl⟩))
    exact hE.tensorProductMemAdjoin coeffIffRange hτ hf e

end Arithmetic.MilnorWood.Field
