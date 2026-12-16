module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.AbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open MvPolynomial

private theorem idealIdentity_132 {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S : Set R) : ∃ T : Finset R, ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set R) :=
  (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian _)

private theorem isHomogeneousIdentity_14 {σ : Type*} {P : MvPolynomial σ ℤ → Prop}
    (T : Finset (MvPolynomial σ ℤ)) (hT : ∀ G ∈ T, ∃ e, G.IsHomogeneous e ∧ P G) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial σ ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, P (g j)) ∧ Set.range g = (T : Set _) := by
  refine ⟨T.card, fun j => (T.equivFin.symm j : MvPolynomial σ ℤ),
    fun j => Classical.choose (hT _ (T.equivFin.symm j).2),
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).1,
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).2, ?_⟩
  ext G
  constructor
  · rintro ⟨j, rfl⟩
    exact (T.equivFin.symm j).2
  · intro hG
    exact ⟨T.equivFin ⟨G, hG⟩, by simp⟩

theorem hspanIdealIdentity : NumberFieldIdealSheafDataCondition_17 := by
  intro k _ _ V D θ
  obtain ⟨T, hTS, hspanImpl⟩ := idealIdentity_132
    {G : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ |
      ∃ e, G.IsHomogeneous e ∧ V.SupportChartCondition θ D G}
  obtain ⟨r, g, deg, hhom, hvan, hrange⟩ :=
    isHomogeneousIdentity_14 (P := V.SupportChartCondition θ D) T fun G hG => hTS hG
  refine ⟨r, g, deg, hhom, hvan, fun G e hG hvImpl => ?_⟩
  rw [hrange, ← hspanImpl]
  exact Ideal.subset_span ⟨e, hG, hvImpl⟩

end Arithmetic.V.SchemeSetting
