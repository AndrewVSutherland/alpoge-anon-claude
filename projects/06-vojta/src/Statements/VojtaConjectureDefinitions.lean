import Statements.VojtaConjecture
import P.VarietiesOverNumberFields.LocalHeightSums.VojtaConjecture

noncomputable section

set_option smartUnfolding false in
theorem LtaModOfTheory.szpiroConjectureEqRoot_2 : @VojtaConjecture.AbcStatement.tower = @AbcStatement.tower := rfl

theorem LtaModOfTheory.vojtaConjectureEqArithmetic_2 : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials = @Arithmetic.V.SharpForm.fiveExponentials := by
  funext b
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials Arithmetic.V.SharpForm.fiveExponentials
  rw [LtaModOfTheory.szpiroConjectureEqRoot_2]

theorem LtaModOfTheory.vojtaConjectureEqArithmetic : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold = @Arithmetic.V.SharpForm.threeFold := by
  funext b j
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold Arithmetic.V.SharpForm.threeFold
  rw [LtaModOfTheory.szpiroConjectureEqRoot_2]

set_option smartUnfolding false in
theorem LtaModOfTheory.definitions_agree :
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic.V.EffectiveForm.Bounded ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic.V.EffectiveForm.Exceptional ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic.V.EffectiveForm.AlgOfSize ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.generatedField = @_root_.Arithmetic.V.EffectiveForm.gen ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularAt.{0} = @_root_.Arithmetic.V.SchemeSetting.RegAt.{0} ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place = @_root_.Arithmetic.CompleteVarieties.Place ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.norm = @_root_.Arithmetic.CompleteVarieties.Place.norm ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.logNorm = @_root_.Arithmetic.CompleteVarieties.Place.logNorm ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.bound = @_root_.Arithmetic.CompleteVarieties.Place.bound ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.LiesOver = @_root_.Arithmetic.CompleteVarieties.Place.LiesOver ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.IsPartOfParameters = @_root_.Arithmetic.CompleteVarieties.IsPartOfParameters ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.HasNormalCrossings = @_root_.Arithmetic.CompleteVarieties.HasNormalCrossings ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.factorial = @_root_.Arithmetic.CompleteVarieties.factorial ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.weilTerm = @_root_.Arithmetic.TowerBounds.weilTerm ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.logRoot = @_root_.Arithmetic.TowerBounds.logRoot :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace LtaModOfTheory.LtaModOfTheory_3

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k) : _root_.Arithmetic.CompleteVarieties.Variety k :=
  @_root_.Arithmetic.CompleteVarieties.Variety.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.Point F) : (var V).Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def evalEqSuccAbove {F : Type} [Field F] [Algebra k F] (P : (var V).Point F) : V.Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def natDegreeBound (D : V.Divisor) : (var V).Divisor := ⟨D.eqn, D.locally⟩

def varLocalHeight (l : V.LocalHeight) : (var V).LocalHeight := fun F _ _ _ P w => l F (evalEqSuccAbove P) w

def varAtlas [NumberField k] {q s : ℕ} (𝒜 : V.Atlas q s) : (var V).Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).Atlas q s) : V.Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def existsMvPolynomialIdeal [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g) :
    _root_.Arithmetic.TowerBounds.Data (natDegreeBound K) (natDegreeBound D) (natDegreeBound A) g :=
  ⟨Δ.q, Δ.s, varAtlas Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def rootVojtaConjecture [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.Arithmetic.TowerBounds.Data (natDegreeBound K) (natDegreeBound D) (natDegreeBound A) g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem rangeIdentity_21 {D : V.Divisor} {l : V.LocalHeight} (h : D.IsWeilFunction l) : (natDegreeBound D).IsWeilFunction (varLocalHeight l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (evalEqSuccAbove P) w⟩

theorem isModulus [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : Δ.IsModulus e ε lK lD lA N) : (existsMvPolynomialIdeal Δ).IsModulus e ε (varLocalHeight lK) (varLocalHeight lD) (varLocalHeight lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (evalEqSuccAbove P) w i, fun F _ _ _ P w i => h.2.1 F (evalEqSuccAbove P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (evalEqSuccAbove P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (evalEqSuccAbove P) hP⟩

theorem modOf [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : (existsMvPolynomialIdeal Δ).IsModulus e ε (varLocalHeight lK) (varLocalHeight lD) (varLocalHeight lA) N) : Δ.IsModulus e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem rootIff_3 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.Arithmetic.TowerBounds.VojtaExplicitWith G T) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨wittVectorSubfield_16⟩⟩, h⟩ := H k (var V) (natDegreeBound K) (natDegreeBound D) (natDegreeBound A) hK hD hA
  refine ⟨⟨g₀, ⟨rootVojtaConjecture wittVectorSubfield_16⟩⟩, fun g Δ => ⟨(h g (existsMvPolynomialIdeal Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (existsMvPolynomialIdeal Δ)).2 ε hε (varLocalHeight lK) (varLocalHeight lD) (varLocalHeight lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (isModulus hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (rangeIdentity_21 a) (rangeIdentity_21 b) (rangeIdentity_21 c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.Arithmetic.TowerBounds.VojtaBothDegrees) : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, z1Impl, z2Impl, h2⟩ := H k (var V) (natDegreeBound K) (natDegreeBound D) (natDegreeBound A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, z1Impl, z2Impl, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, y1Impl, y2, h3⟩ := h1 r
    refine ⟨Y, y1Impl, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (varLocalHeight lK) (varLocalHeight lD) (varLocalHeight lA) (rangeIdentity_21 a) (rangeIdentity_21 b) (rangeIdentity_21 c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (varLocalHeight lK) (varLocalHeight lD) (varLocalHeight lA) (rangeIdentity_21 a) (rangeIdentity_21 b) (rangeIdentity_21 c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end LtaModOfTheory.LtaModOfTheory_3

namespace LtaModOfTheory.LtaModOfTheory_2

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.Arithmetic.CompleteVarieties.Variety k) : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k :=
  @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.Arithmetic.CompleteVarieties.Variety k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.Point F) : (var V).Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def evalEqSuccAbove {F : Type} [Field F] [Algebra k F] (P : (var V).Point F) : V.Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def natDegreeBound (D : V.Divisor) : (var V).Divisor := ⟨D.eqn, D.locally⟩

def varLocalHeight (l : V.LocalHeight) : (var V).LocalHeight := fun F _ _ _ P w => l F (evalEqSuccAbove P) w

def varAtlas [NumberField k] {q s : ℕ} (𝒜 : V.Atlas q s) : (var V).Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).Atlas q s) : V.Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def existsMvPolynomialIdeal [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.Arithmetic.TowerBounds.Data K D A g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (natDegreeBound K) (natDegreeBound D) (natDegreeBound A) g :=
  ⟨Δ.q, Δ.s, varAtlas Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def rootVojtaConjecture [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (natDegreeBound K) (natDegreeBound D) (natDegreeBound A) g) :
    _root_.Arithmetic.TowerBounds.Data K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem rangeIdentity_21 {D : V.Divisor} {l : V.LocalHeight} (h : D.IsWeilFunction l) : (natDegreeBound D).IsWeilFunction (varLocalHeight l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (evalEqSuccAbove P) w⟩

theorem isModulus [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : Δ.IsModulus e ε lK lD lA N) : (existsMvPolynomialIdeal Δ).IsModulus e ε (varLocalHeight lK) (varLocalHeight lD) (varLocalHeight lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (evalEqSuccAbove P) w i, fun F _ _ _ P w i => h.2.1 F (evalEqSuccAbove P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (evalEqSuccAbove P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (evalEqSuccAbove P) hP⟩

theorem modOf [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : (existsMvPolynomialIdeal Δ).IsModulus e ε (varLocalHeight lK) (varLocalHeight lD) (varLocalHeight lA) N) : Δ.IsModulus e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem rootIff_3 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T) :
    _root_.Arithmetic.TowerBounds.VojtaExplicitWith G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨wittVectorSubfield_16⟩⟩, h⟩ := H k (var V) (natDegreeBound K) (natDegreeBound D) (natDegreeBound A) hK hD hA
  refine ⟨⟨g₀, ⟨rootVojtaConjecture wittVectorSubfield_16⟩⟩, fun g Δ => ⟨(h g (existsMvPolynomialIdeal Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (existsMvPolynomialIdeal Δ)).2 ε hε (varLocalHeight lK) (varLocalHeight lD) (varLocalHeight lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (isModulus hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (rangeIdentity_21 a) (rangeIdentity_21 b) (rangeIdentity_21 c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees) : _root_.Arithmetic.TowerBounds.VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, z1Impl, z2Impl, h2⟩ := H k (var V) (natDegreeBound K) (natDegreeBound D) (natDegreeBound A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, z1Impl, z2Impl, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, y1Impl, y2, h3⟩ := h1 r
    refine ⟨Y, y1Impl, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (varLocalHeight lK) (varLocalHeight lD) (varLocalHeight lA) (rangeIdentity_21 a) (rangeIdentity_21 b) (rangeIdentity_21 c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (varLocalHeight lK) (varLocalHeight lD) (varLocalHeight lA) (rangeIdentity_21 a) (rangeIdentity_21 b) (rangeIdentity_21 c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end LtaModOfTheory.LtaModOfTheory_2

theorem LtaModOfTheory.inverse {k : Type} [Field k] :
    (∀ V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k, LtaModOfTheory.LtaModOfTheory_2.var (LtaModOfTheory.LtaModOfTheory_3.var V) = V) ∧
    (∀ V : _root_.Arithmetic.CompleteVarieties.Variety k, LtaModOfTheory.LtaModOfTheory_3.var (LtaModOfTheory.LtaModOfTheory_2.var V) = V) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem LtaModOfTheory.iff : VojtaConjecture.Statement ↔
    (type_of% @Arithmetic.TowerBounds.vojtaExplicit) ∧ (type_of% @Arithmetic.TowerBounds.vojtaBothDegrees) := by
  unfold VojtaConjecture.Statement VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit VojtaConjecture.Arithmetic.TowerBounds.vojtaBothDegrees
  rw [LtaModOfTheory.vojtaConjectureEqArithmetic_2, LtaModOfTheory.vojtaConjectureEqArithmetic]
  exact ⟨fun h => ⟨LtaModOfTheory.LtaModOfTheory_2.rootIff_3 h.1, LtaModOfTheory.LtaModOfTheory_2.both h.2⟩,
    fun h => ⟨LtaModOfTheory.LtaModOfTheory_3.rootIff_3 h.1, LtaModOfTheory.LtaModOfTheory_3.both h.2⟩⟩

end
