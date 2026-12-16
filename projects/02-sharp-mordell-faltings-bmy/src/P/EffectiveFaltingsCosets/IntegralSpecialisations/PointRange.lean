module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

theorem pointRange : MvPolynomialHomogeneousCondition_3 := by
  intro k _ r ι ρ hρ ω G E _ _ _ Γ hΓ
  classical
  obtain ⟨S, hS⟩ := hΓ
  let T : Set E := ⋃ P ∈ (S : Set (G.Point E)), Set.range fun fromBlocksIdentity : Fin (r + 1) × Fin (r + 1) =>
    (P : ω.Point E).1.rep fromBlocksIdentity.2 / (P : ω.Point E).1.rep fromBlocksIdentity.1
  have hT : T.Finite := Set.Finite.biUnion S.finite_toSet fun _ _ => Set.finite_range _
  haveI : Finite T := hT.to_subtype
  let F := IntermediateField.adjoin k T
  have hrange : Γ ≤ (G.map hρ F.val).range := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    have hrep : (P : ω.Point E).1.rep ≠ 0 := (LogForms.Point.repInProof (P : ω.Point E)).lamNeZero
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hrep
    replace hb : (P : ω.Point E).1.rep b ≠ 0 := hb
    have hx := (LogForms.Point.repInProof (P : ω.Point E)).smul (inv_ne_zero hb)
    refine (G.powerSeriesIff_2 hρ F.val (b := b) hx (by simp [hb])).2 fun l => ⟨⟨_, IntermediateField.subset_adjoin k T
      (Set.mem_biUnion hP ⟨(b, l), rfl⟩)⟩, ?_⟩
    simp [div_eq_inv_mul]
  refine ⟨F, IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, fun γ hγ x b hx hb l => ?_⟩
  obtain ⟨y, hy⟩ := (G.powerSeriesIff_2 hρ F.val hx hb).1 (hrange hγ) l
  rw [← hy]
  exact y.2

end Corollaries.LogCotangent
