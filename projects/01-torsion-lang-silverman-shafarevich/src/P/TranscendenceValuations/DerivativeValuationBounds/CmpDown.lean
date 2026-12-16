import P.TranscendenceValuations.CurvePlaces.DownForallMemRange
import P.TranscendenceValuations.TaylorEmbeddings.FgTopIffAlgebraicClosure
import P.TranscendenceValuations.TrdegIntermediateFields.Shift

set_option autoImplicit false
noncomputable section
namespace UniformBounds.EssFiniteTypeIffFgTopIffTheory
open IntermediateField GT Set
open DynamicalSetting (AlgebraicClosureCarrier)

theorem cardIdentity (q : Type) {Ω R : Type} [Field q] [Field Ω] [Field R] [Algebra q Ω] [Algebra Ω R] (f : IntermediateFieldCharZeroCondition Ω R) (aMemIntermediateField : NumberFieldHeightOneSpectrum Ω R) :
    ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R), LeadInlCarrier Ω R₀.val ∧ IntermediateFieldCharZeroCondition q Ω₀ ∧ IntermediateFieldCharZeroCondition Ω₀ R₀ ∧ NumberFieldHeightOneSpectrum Ω₀ R₀ := by
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, G, fs, subgroupInProof_16, -, top, tr⟩ := algebraMapInProof_160.algebraMapIdentity_4 f finite_empty
  obtain ⟨R₁, f₁, hs, hG⟩ : ∃ R₁ : IntermediateField q R, R₁.FG ∧ (∀ x ∈ s, algebraMap Ω R x ∈ R₁) ∧ ∀ a ∈ G, a ∈ R₁ :=
    ⟨adjoin q (algebraMap Ω R '' s ∪ G), fg_adjoin_of_finite ((fs.image _).union subgroupInProof_16), fun x m => subset_adjoin _ _ (.inl ⟨x, m, rfl⟩), fun a m => subset_adjoin _ _ (.inr m)⟩
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ R₁ := ⟨R₁.comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  refine ⟨Ω₀, adjoin Ω₀ G, ⟨top_unique (top.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin _ _ m⟩, rfl⟩)), tr Ω₀ fun x m => ⟨⟨x, (h₀ x).2 (hs x m)⟩, rfl⟩⟩,
    ?_, algebraMapInProof_160.intermediateFieldAdjoin_8 subgroupInProof_16, fun a al => ?_⟩
  · have l : Ω₀.map (IsScalarTower.toAlgHom q Ω R) ≤ R₁ := by
      rintro _ ⟨x, m, rfl⟩
      exact (h₀ x).1 m
    have := essFiniteType_iff.2 (GT.PolynomialAevalOfTranscendentalTheory.essFiniteTypeIffIntermediateField l f₁)
    exact fg_top_iff.2 (Algebra.EssFiniteType.of_surjective (Ω₀.equivMap (IsScalarTower.toAlgHom q Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
  · obtain ⟨x, hx⟩ := mem_bot.1 (aMemIntermediateField a ((al.algebraMap (A := R)).tower_top Ω))
    have m : (a : R) ∈ R₁ := adjoinIffMvPolynomial (RingHom.id R) R₁.toSubfield (fun c => (h₀ c.1).1 c.2) hG a.2
    exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ m)⟩, Subtype.ext hx⟩

theorem gen (vEqZero : MatrixIsHomogeneousCondition) (sub : GeneralTypeIsAlgebraicCondition) (down : SubringContainsSpecialLinear_2) (evalEqSum : MatrixLogAddSubgroupCondition) (pow : NumberFieldSubfieldCondition) (cmp : IntermediateFieldGeneralType) (overSpec : FiniteDimensionalFinrankCondition) (fpImpl : IntermediateFieldGeneralType_2) (q : Type) {k Ω R : Type} [Field q] [Field k] [Field Ω] [Field R] [CharZero q]
    [Algebra q AlgebraicClosureCarrier] [Algebra.IsAlgebraic q AlgebraicClosureCarrier] [Algebra q k] [Algebra k Ω] [Algebra Ω R] (aMemIntermediateField : NumberFieldHeightOneSpectrum Ω R) (g : GeneralType Ω R) :
    ∃ n₀, ∀ n ≥ n₀, CharZeroCondition_3 k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  let _ : Algebra q Ω := ((algebraMap k Ω).comp (algebraMap q k)).toAlgebra
  obtain ⟨Ω₀, R₀, fr, f, f₀, downInProof_2⟩ := cardIdentity q g.1 aMemIntermediateField
  have e (x : q) : algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x) := (IsScalarTower.algebraMap_apply q Ω₀ Ω x).symm
  exact fin (q := q) (k := k) (Ω₀ := Ω₀) (R₀ := R₀) vEqZero sub down evalEqSum pow overSpec fpImpl cmp e R₀.val fr f f₀ downInProof_2 aMemIntermediateField g

theorem uniformBounds_29 : UniformBounds.SubmoduleConditionUniformBounds := by
  intro vEqZero sub down evalEqSum pow cmp overSpec fpImpl k Ω R _ _ _ _ _ _ _ _ aMemIntermediateField g
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  exact gen (k := k) vEqZero sub down evalEqSum pow cmp overSpec fpImpl ℚ aMemIntermediateField g
end UniformBounds.EssFiniteTypeIffFgTopIffTheory
