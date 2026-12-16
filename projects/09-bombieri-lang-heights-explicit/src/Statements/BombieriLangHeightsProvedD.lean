import Statements.BombieriLangHeights
import P.BombieriLangHeights.GeneralTypeModels.BombieriLangHeightsExplicitlyComputed

namespace BombieriLangHeightsProofD

theorem definitions_agree :
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure = @_root_.Arithmetic.V.SchemeSetting.SearchProcedure ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure.val = @_root_.Arithmetic.V.SchemeSetting.SearchProcedure.val ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.Arithmetic.Hyperbolic.Space ∧
    @BombieriLangHeights.Arithmetic.SearchHeights.zerosOf = @_root_.Arithmetic.SearchHeights.zerosOf :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem bombieriLangHeightsIffRoot_2 {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ _root_.Arithmetic.Hyperbolic.Chain S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

theorem bombieriLangHeightsIffRoot {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ _root_.Arithmetic.Hyperbolic.HyperbolicModulo S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (bombieriLangHeightsIffRoot_2 S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (bombieriLangHeightsIffRoot_2 S L p q).1 hL.2⟩⟩

theorem iff : BombieriLangHeights.ExplicitlyComputed ↔ (type_of% @Arithmetic.SearchHeights.hyperbolicAlgorithm) := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((bombieriLangHeightsIffRoot _ _).2 hm)⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((bombieriLangHeightsIffRoot _ _).1 hm)⟩

theorem theoremProved : BombieriLangHeights.ExplicitlyComputed :=
  iff.2 Arithmetic.SearchHeights.hyperbolicAlgorithm

end BombieriLangHeightsProofD
