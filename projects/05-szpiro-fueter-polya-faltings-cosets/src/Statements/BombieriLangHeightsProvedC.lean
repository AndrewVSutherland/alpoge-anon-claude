import Statements.BombieriLangHeights
import P.BombieriLangHeights.DivisorialModels.SchemeSetting2

namespace BombieriLangHeightsProofC

theorem definitions_agree :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic.V.EffectiveForm.Bounded ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic.V.EffectiveForm.Exceptional ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic.V.EffectiveForm.AlgOfSize ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.Arithmetic.V.EffectiveForm.QuotOfSize ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.Arithmetic.V.EffectiveForm.Specialises ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.Arithmetic.V.SchemeSetting.IsDivisorial :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def toPair (P : BombieriLangHeights.AbcStatement.Pair) : _root_.AbcStatement.Pair :=
  @_root_.AbcStatement.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.adjoin_x P.n P.der P.r P.g P.deg P.homogeneous P.proper

def bombieriLangHeightsAbcStatement (P : _root_.AbcStatement.Pair) : BombieriLangHeights.AbcStatement.Pair :=
  @BombieriLangHeights.AbcStatement.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.hIntermediateFieldEqTop P.n P.aevalEqPolynomial P.r P.g P.deg P.homogeneous P.proper

theorem inverse : (∀ P, bombieriLangHeightsAbcStatement (toPair P) = P) ∧ ∀ P, toPair (bombieriLangHeightsAbcStatement P) = P :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem bombieriLangConjectureIffRoot (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.DivisorialModels.LangVojtaWith G ↔ _root_.Arithmetic.DivisorialModels.LangVojtaWith G :=
  ⟨fun h g P => h g (bombieriLangHeightsAbcStatement P), fun h g P => h g (toPair P)⟩

theorem bombieriLangHeightsIffArithmetic : BombieriLangHeights.LogFormsAreDivisorial ↔ (type_of% @Arithmetic.DivisorialModels.logFormsAreDivisorial) :=
  ⟨fun h {P m k f} => h (bombieriLangHeightsAbcStatement P) m k f, fun h P m k f => @h (toPair P) m k f⟩

theorem iff : BombieriLangHeights.WithForms ↔ ((type_of% @Arithmetic.DivisorialModels.langVojtaWith_ack) ∧
    (type_of% @Arithmetic.DivisorialModels.logFormsAreDivisorial)) :=
  and_congr (bombieriLangConjectureIffRoot _) bombieriLangHeightsIffArithmetic

theorem theoremProved : BombieriLangHeights.WithForms :=
  iff.2 ⟨Arithmetic.DivisorialModels.langVojtaWith_ack, @Arithmetic.DivisorialModels.logFormsAreDivisorial⟩

end BombieriLangHeightsProofC
