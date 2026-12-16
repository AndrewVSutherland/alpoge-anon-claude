import Statements.ZilberPinkConjecture
import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm
import P.MixedShimuraVarieties.CutOutByForms.CutOutInWeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace AtypFiniteAtypicalTheory

variable {n : ℕ}

def toL (L : ZilberPinkConjecture.PureShimura.LieLattice n) : PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
def zilberPinkConjecturePureShimura (L : PureShimura.LieLattice n) : ZilberPinkConjecture.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem toLEqL_2 (L : PureShimura.LieLattice n) : toL (zilberPinkConjecturePureShimura L) = L := rfl
theorem toLEqL (L : ZilberPinkConjecture.PureShimura.LieLattice n) : zilberPinkConjecturePureShimura (toL L) = L := rfl

def toD (D : ZilberPinkConjecture.MixedShimura.Datum n) : MixedShimura.Datum n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def zilberPinkConjectureMixedShimura (D : MixedShimura.Datum n) : ZilberPinkConjecture.MixedShimura.Datum n := ⟨zilberPinkConjecturePureShimura D.L, D.w, D.u, D.deg, D.cen, D.low⟩
theorem toDEqD (D : MixedShimura.Datum n) : toD (zilberPinkConjectureMixedShimura D) = D := rfl
theorem toDEqD_2 (D : ZilberPinkConjecture.MixedShimura.Datum n) : zilberPinkConjectureMixedShimura (toD D) = D := rfl

section pure
variable (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem pts : ZilberPinkConjecture.PureShimura.periodPoints L = PureShimura.pts (toL L) := rfl
theorem dom : ZilberPinkConjecture.PureShimura.hermitianDomain L J₀ = PureShimura.hermitianDomain (toL L) J₀ := rfl
theorem zilberPinkConjectureEqToL : ZilberPinkConjecture.PureShimura.complexDimension L J₀ = PureShimura.complexDimension (toL L) J₀ := rfl
theorem zilberPinkConjectureEqToL_2 : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ = PureShimura.DimCondition (toL L) J₀ Γ := rfl
theorem formallySmoothIsLocalRing : ZilberPinkConjecture.PureShimura.Special L J₀ Γ = PureShimura.Special (toL L) J₀ Γ := rfl
theorem zilberPinkConjectureEqIsForm_2 : ZilberPinkConjecture.PureShimura.IsForm L J₀ Γ = PureShimura.IsForm (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkConjecture.PureShimura.Closed L J₀ Γ = PureShimura.Closed (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Closed PureShimura.Closed
  rewrite [zilberPinkConjectureEqIsForm_2 L J₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqClosed_2 : ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ = PureShimura.Subvariety (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Subvariety PureShimura.Subvariety
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkConjecture.PureShimura.chains L J₀ Γ = PureShimura.chains (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.chains PureShimura.chains
  rewrite [zilberPinkConjectureEqClosed_2 L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ = PureShimura.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.krullDimension PureShimura.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkConjecture.PureShimura.defect L J₀ Γ = PureShimura.defect (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.defect PureShimura.defect
  rewrite [formallySmoothIsLocalRing L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqToL_3 : ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ = PureShimura.Optimal (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.PureShimura.Optimal PureShimura.Optimal
  rewrite [zilberPinkConjectureEqClosed_2 L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqToL_6 : ZilberPinkConjecture.PureShimura.Atypical L J₀ Γ = PureShimura.Atypical (toL L) J₀ Γ := by
  funext S V W
  unfold ZilberPinkConjecture.PureShimura.Atypical PureShimura.Atypical
  rewrite [formallySmoothIsLocalRing L J₀ Γ, zilberPinkConjectureEqClosed_2 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqToL_5 : ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ = PureShimura.AtypFinite (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.AtypFinite PureShimura.AtypFinite
  rewrite [formallySmoothIsLocalRing L J₀ Γ, zilberPinkConjectureEqClosed_2 L J₀ Γ, zilberPinkConjectureEqToL_6 L J₀ Γ]
  exact rfl

theorem sound : ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ = PureShimura.WellDefined (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.WellDefined PureShimura.WellDefined
  rewrite [formallySmoothIsLocalRing L J₀ Γ, zilberPinkConjectureEqClosed_2 L J₀ Γ, chains L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkConjecture.PureShimuraBounds.Comp L J₀ Γ = PureShimuraBounds.Comp (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.PureShimuraBounds.Comp PureShimuraBounds.Comp
  rewrite [zilberPinkConjectureEqClosed_2 L J₀ Γ]
  exact rfl

theorem cut : ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight L J₀ Γ = PureShimuraBounds.CutOutInWeight (toL L) J₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight PureShimuraBounds.CutOutInWeight
  rewrite [zilberPinkConjectureEqIsForm_2 L J₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqToL_4 : ZilberPinkConjecture.PureShimuraBounds.OptimalBound L J₀ Γ = PureShimuraBounds.OptimalBound (toL L) J₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.PureShimuraBounds.OptimalBound PureShimuraBounds.OptimalBound
  rewrite [closed L J₀ Γ, cut L J₀ Γ, zilberPinkConjectureEqToL_3 L J₀ Γ, comp L J₀ Γ]
  exact rfl

theorem zilberPinkConjecturePureShimura_2 :
    (ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ ∧
      (∀ V, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V → {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite) ∧
        ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ) =
    (PureShimura.WellDefined (toL L) J₀ Γ ∧
      (∀ V, PureShimura.Subvariety (toL L) J₀ Γ V → {W | PureShimura.Optimal (toL L) J₀ Γ V W}.Finite) ∧
        PureShimura.AtypFinite (toL L) J₀ Γ) := by
  rewrite [sound L J₀ Γ, zilberPinkConjectureEqClosed_2 L J₀ Γ, zilberPinkConjectureEqToL_3 L J₀ Γ, zilberPinkConjectureEqToL_5 L J₀ Γ]
  exact rfl

end pure

theorem zilberPinkConjectureEqClosed_3 : @ZilberPinkConjecture.OptimalSubvarieties.Closed = @OptimalSubvarieties.Closed := rfl
theorem zilberPinkConjectureEqClosed : @ZilberPinkConjecture.OptimalSubvarieties.Subvariety = @OptimalSubvarieties.Subvariety := rfl
theorem zilberPinkConjectureIdentity : @ZilberPinkConjecture.OptimalSubvarieties.Optimal = @OptimalSubvarieties.Optimal := rfl
theorem zilberPinkConjectureIdentity_2 : @ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds = @OptimalSubvarieties.ZilberPinkHolds := rfl

section detEqUniv
variable (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem zilberPinkConjectureEqPts : ZilberPinkConjecture.MixedShimura.periodPoints D = MixedShimura.pts (toD D) := rfl
theorem zilberPinkConjectureEqToD : ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ = MixedShimura.hermitianDomain (toD D) μ₀ := rfl
theorem zilberPinkConjectureEqToD_2 : ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ = MixedShimura.complexDimension (toD D) μ₀ := rfl
theorem zilberPinkConjectureEqToD_6 : ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ = MixedShimura.DimCondition (toD D) μ₀ Γ := rfl
theorem zilberPinkConjectureEqToD_5 : ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ = MixedShimura.Special (toD D) μ₀ Γ := rfl
theorem zilberPinkConjectureEqIsForm : ZilberPinkConjecture.MixedShimura.IsForm D μ₀ Γ = MixedShimura.IsForm (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem zilberPinkConjectureEqForms : ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ = MixedShimura.forms (toD D) μ₀ Γ := by
  unfold ZilberPinkConjecture.MixedShimura.forms MixedShimura.forms
  rewrite [zilberPinkConjectureEqIsForm D μ₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqFrameMatrix : ZilberPinkConjecture.MixedShimuraBounds.formsLe D μ₀ Γ = MixedShimuraBounds.formsLe (toD D) μ₀ Γ := by
  funext δ
  unfold ZilberPinkConjecture.MixedShimuraBounds.formsLe MixedShimuraBounds.formsLe
  rewrite [zilberPinkConjectureEqIsForm D μ₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqCutOutIn : ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight D μ₀ Γ = MixedShimuraBounds.CutOutInWeight (toD D) μ₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight MixedShimuraBounds.CutOutInWeight
  rewrite [zilberPinkConjectureEqFrameMatrix D μ₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqToD_3 : ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin D μ₀ Γ = MixedShimuraBounds.OptimalWithin (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin MixedShimuraBounds.OptimalWithin
  rewrite [zilberPinkConjectureEqForms D μ₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqToD_8 : ZilberPinkConjecture.MixedShimuraBounds.Comp D μ₀ Γ = MixedShimuraBounds.Comp (toD D) μ₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.MixedShimuraBounds.Comp MixedShimuraBounds.Comp
  rewrite [zilberPinkConjectureEqForms D μ₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqToD_7 : ZilberPinkConjecture.MixedShimuraBounds.OptimalBound D μ₀ Γ = MixedShimuraBounds.OptimalBound (toD D) μ₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalBound MixedShimuraBounds.OptimalBound
  rewrite [zilberPinkConjectureEqForms D μ₀ Γ, zilberPinkConjectureEqCutOutIn D μ₀ Γ, zilberPinkConjectureEqToD_3 D μ₀ Γ, zilberPinkConjectureEqToD_8 D μ₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqToD_4 :
    ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀) (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.OrbitEquivalent D Γ)
      (ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u) =
    OptimalSubvarieties.ZilberPinkHolds (MixedShimura.hermitianDomain (toD D) μ₀) (MixedShimura.forms (toD D) μ₀ Γ) (MixedShimura.Special (toD D) μ₀ Γ) (MixedShimura.Eqv (toD D) Γ)
      (MixedShimura.complexDimension (toD D) μ₀ - Module.finrank ℚ (toD D).u) := by
  rewrite [zilberPinkConjectureEqForms D μ₀ Γ, zilberPinkConjectureEqToD_5 D μ₀ Γ, zilberPinkConjectureEqToD D μ₀, zilberPinkConjectureEqToD_2 D μ₀, zilberPinkConjectureIdentity_2]
  exact rfl

end detEqUniv

theorem zilberPinkConjectureIff : ZilberPinkConjecture.PureShimura.ZilberPink ↔ PureShimura.ZilberPink :=
  ⟨fun h n L J₀ Γ a b => (zilberPinkConjecturePureShimura_2 (zilberPinkConjecturePureShimura L) J₀ Γ).mp (h n (zilberPinkConjecturePureShimura L) J₀ Γ a b),
   fun h n L J₀ Γ a b => (zilberPinkConjecturePureShimura_2 L J₀ Γ).mpr (h n (toL L) J₀ Γ a b)⟩

theorem zilberPinkConjectureIff_2 : ZilberPinkConjecture.MixedShimura.ZilberPink ↔ MixedShimura.ZilberPink :=
  ⟨fun h n D μ₀ Γ a b => (zilberPinkConjectureEqToD_4 (zilberPinkConjectureMixedShimura D) μ₀ Γ).mp (h n (zilberPinkConjectureMixedShimura D) μ₀ Γ a b),
   fun h n D μ₀ Γ a b => (zilberPinkConjectureEqToD_4 D μ₀ Γ).mpr (h n (toD D) μ₀ Γ a b)⟩

theorem zilberPinkConjectureIffAck : ZilberPinkConjecture.PureShimuraBounds.EffectiveBound ↔ PureShimuraBounds.EffectiveBound :=
  ⟨fun h n L J₀ Γ s a b c => (congrFun (zilberPinkConjectureEqToL_4 (zilberPinkConjecturePureShimura L) J₀ Γ) _).mp (h n (zilberPinkConjecturePureShimura L) J₀ Γ s a b c),
   fun h n L J₀ Γ s a b c => (congrFun (zilberPinkConjectureEqToL_4 L J₀ Γ) _).mpr (h n (toL L) J₀ Γ s a b c)⟩

theorem zilberPinkConjectureIffAck_2 : ZilberPinkConjecture.MixedShimuraBounds.EffectiveBound ↔ MixedShimuraBounds.EffectiveBound :=
  ⟨fun h n D μ₀ Γ s a b c => (congrFun (zilberPinkConjectureEqToD_7 (zilberPinkConjectureMixedShimura D) μ₀ Γ) _).mp (h n (zilberPinkConjectureMixedShimura D) μ₀ Γ s a b c),
   fun h n D μ₀ Γ s a b c => (congrFun (zilberPinkConjectureEqToD_7 D μ₀ Γ) _).mpr (h n (toD D) μ₀ Γ s a b c)⟩

theorem iff : ZilberPinkConjecture.Statement ↔ PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧ PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound :=
  and_congr zilberPinkConjectureIff (and_congr zilberPinkConjectureIff_2 (and_congr zilberPinkConjectureIffAck zilberPinkConjectureIffAck_2))

end AtypFiniteAtypicalTheory
