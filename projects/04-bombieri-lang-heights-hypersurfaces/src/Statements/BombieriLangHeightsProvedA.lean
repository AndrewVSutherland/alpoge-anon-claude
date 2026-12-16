import Statements.BombieriLangHeights
import P.TranscendenceValuations.CurvePlaces.RangeConditionImage
import P.BombieriLangHeights.GeneralTypeModels.SmoothHypersurfacesHyperbolic

namespace BombieriLangHeightsProofA

theorem definitions_agree :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic.V.EffectiveForm.Bounded ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic.V.EffectiveForm.Exceptional ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic.V.EffectiveForm.AlgOfSize ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.Arithmetic.V.EffectiveForm.Specialises ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.Arithmetic.V.SchemeSetting.wedgeD ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.Arithmetic.V.SchemeSetting.PluriForm ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.Arithmetic.V.SchemeSetting.IsRegularOn ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.Arithmetic.V.SchemeSetting.HasTrdeg ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.Arithmetic.V.SchemeSetting.IsDivisorial ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.Arithmetic.V.SchemeSetting.IndependentRatios ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.Arithmetic.V.SchemeSetting.IsGeneralType ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.count = @_root_.Arithmetic.HeightTransfer.count ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.Data = @_root_.Arithmetic.HeightTransfer.Data ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.Arithmetic.Hyperbolic.Space ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.NoEntireCurve = @_root_.Arithmetic.Hyperbolic.NoEntireCurve ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.Arithmetic.Hyperbolic.Log.OffBoundary ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.Arithmetic.Hyperbolic.Log.IsLogOn ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.Arithmetic.Hyperbolic.Log.IsLogGeneralType ∧
    @BombieriLangHeights.Arithmetic.Brody.value = @_root_.Arithmetic.Brody.value ∧
    @BombieriLangHeights.Arithmetic.Brody.IsForm = @_root_.Arithmetic.Brody.IsForm ∧
    @BombieriLangHeights.Arithmetic.Brody.cone = @_root_.Arithmetic.Brody.cone ∧
    @BombieriLangHeights.Arithmetic.Brody.boundary = @_root_.Arithmetic.Brody.boundary ∧
    @BombieriLangHeights.Arithmetic.ProjectiveHeights.zerosAt = @_root_.Arithmetic.ProjectiveHeights.zerosAt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def rootArithmetic_26 {M : ℕ} (X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M) : _root_.Arithmetic.HeightTransfer.Site M :=
  @_root_.Arithmetic.HeightTransfer.Site.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

def bombieriLangHeightsArithmetic {M : ℕ} (X : _root_.Arithmetic.HeightTransfer.Site M) : BombieriLangHeights.Arithmetic.HeightTransfer.Site M :=
  @BombieriLangHeights.Arithmetic.HeightTransfer.Site.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

theorem inverse {M : ℕ} : (∀ X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M, bombieriLangHeightsArithmetic (rootArithmetic_26 X) = X) ∧
    ∀ X : _root_.Arithmetic.HeightTransfer.Site M, rootArithmetic_26 (bombieriLangHeightsArithmetic X) = X :=
  ⟨fun _ => rfl, fun _ => rfl⟩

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

theorem bombieriLangHeightsIffRoot_4 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.LevelWith G ↔ _root_.Arithmetic.ProjectiveHeights.LevelWith G :=
  ⟨fun h g M r m B e X => h g M r m B e (bombieriLangHeightsArithmetic X),
    fun h g M r m B e X => h g M r m B e (rootArithmetic_26 X)⟩

theorem shafarevichVarietiesIffRoot_2 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.GeneralWith G ↔ _root_.Arithmetic.ProjectiveHeights.GeneralWith G :=
  ⟨fun h g M X => h g M (bombieriLangHeightsArithmetic X),
    fun h g M X => h g M (rootArithmetic_26 X)⟩

theorem bombieriLangHeightsIffRoot_8 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.SpecialWith G ↔ _root_.Arithmetic.ProjectiveHeights.SpecialWith G :=
  ⟨fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨rootArithmetic_26 X, hX⟩,
    fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨bombieriLangHeightsArithmetic X, hX⟩⟩

theorem bombieriLangHeightsIffRoot_6 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.HyperbolicWith G ↔ _root_.Arithmetic.ProjectiveHeights.HyperbolicWith G :=
  ⟨fun h g M E hM hE F _ _ σ θ hθ y hy aMemB => h g M E hM hE F σ θ hθ y hy (aMemB.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (bombieriLangHeightsIffRoot _ _).2 h3⟩),
    fun h g M E hM hE F _ _ σ θ hθ y hy aMemB => h g M E hM hE F σ θ hθ y hy (aMemB.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (bombieriLangHeightsIffRoot _ _).1 h3⟩)⟩

theorem bombieriLangHeightsIffRoot_5 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.GeneralWith G ↔ _root_.Arithmetic.LogarithmicHeights.GeneralWith G :=
  ⟨fun h g M r e B X => h g M r e B (bombieriLangHeightsArithmetic X),
    fun h g M r e B X => h g M r e B (rootArithmetic_26 X)⟩

theorem bombieriLangHeightsIffRoot_7 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.SpecialWith G ↔ _root_.Arithmetic.LogarithmicHeights.SpecialWith G :=
  ⟨fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨rootArithmetic_26 X, hX⟩,
    fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨bombieriLangHeightsArithmetic X, hX⟩⟩

theorem bombieriLangHeightsIffRoot_3 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.HyperbolicWith G ↔ _root_.Arithmetic.LogarithmicHeights.HyperbolicWith G :=
  ⟨fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((bombieriLangHeightsIffRoot _ _).2 hm),
    fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((bombieriLangHeightsIffRoot _ _).1 hm)⟩

theorem iff : BombieriLangHeights.FromEquations ↔
    ((type_of% @Arithmetic.ProjectiveHeights.level) ∧
      (type_of% @Arithmetic.ProjectiveHeights.general) ∧
      (type_of% @Arithmetic.ProjectiveHeights.special) ∧
      (type_of% @Arithmetic.ProjectiveHeights.hyperbolic) ∧
      (type_of% @Arithmetic.LogarithmicHeights.general) ∧
      (type_of% @Arithmetic.LogarithmicHeights.special) ∧
      (type_of% @Arithmetic.LogarithmicHeights.hyperbolic)) :=
  and_congr (bombieriLangHeightsIffRoot_4 _) (and_congr (shafarevichVarietiesIffRoot_2 _) (and_congr (bombieriLangHeightsIffRoot_8 _) (and_congr (bombieriLangHeightsIffRoot_6 _)
    (and_congr (bombieriLangHeightsIffRoot_5 _) (and_congr (bombieriLangHeightsIffRoot_7 _) (bombieriLangHeightsIffRoot_3 _))))))

theorem theoremProved : BombieriLangHeights.FromEquations :=
  iff.2 ⟨Arithmetic.ProjectiveHeights.level, Arithmetic.ProjectiveHeights.general, Arithmetic.ProjectiveHeights.special, Arithmetic.ProjectiveHeights.hyperbolic, Arithmetic.LogarithmicHeights.general, Arithmetic.LogarithmicHeights.special, Arithmetic.LogarithmicHeights.hyperbolic⟩

end BombieriLangHeightsProofA
