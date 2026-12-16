import Statements.ZilberPinkHeights
import P.PureShimuraBounds.ModelsAndOptimalHeights.AnyModelBoundsWithEqns
import P.MixedShimuraVarieties.CutOutByForms.Model

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace BodyAnyModelBoundsTheory

variable {n : ℕ}

def toL (L : ZilberPinkHeights.PureShimura.LieLattice n) : PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
def zilberPinkConjecturePureShimura (L : PureShimura.LieLattice n) : ZilberPinkHeights.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem toLEqL_2 (L : PureShimura.LieLattice n) : toL (zilberPinkConjecturePureShimura L) = L := rfl
theorem toLEqL (L : ZilberPinkHeights.PureShimura.LieLattice n) : zilberPinkConjecturePureShimura (toL L) = L := rfl

def toD (D : ZilberPinkHeights.MixedShimura.Datum n) : MixedShimura.Datum n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def zilberPinkConjectureMixedShimura (D : MixedShimura.Datum n) : ZilberPinkHeights.MixedShimura.Datum n := ⟨zilberPinkConjecturePureShimura D.L, D.w, D.u, D.deg, D.cen, D.low⟩
theorem toDEqD (D : MixedShimura.Datum n) : toD (zilberPinkConjectureMixedShimura D) = D := rfl
theorem toDEqD_2 (D : ZilberPinkHeights.MixedShimura.Datum n) : zilberPinkConjectureMixedShimura (toD D) = D := rfl

section pure
variable (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem pts : ZilberPinkHeights.PureShimura.periodPoints L = PureShimura.pts (toL L) := rfl
theorem dom : ZilberPinkHeights.PureShimura.hermitianDomain L J₀ = PureShimura.hermitianDomain (toL L) J₀ := rfl
theorem zilberPinkConjectureEqToL : ZilberPinkHeights.PureShimura.complexDimension L J₀ = PureShimura.complexDimension (toL L) J₀ := rfl
theorem formallySmoothIsLocalRing : ZilberPinkHeights.PureShimura.Special L J₀ Γ = PureShimura.Special (toL L) J₀ Γ := rfl
theorem zilberPinkConjectureEqIsForm_2 : ZilberPinkHeights.PureShimura.IsForm L J₀ Γ = PureShimura.IsForm (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkHeights.PureShimura.Closed L J₀ Γ = PureShimura.Closed (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Closed PureShimura.Closed
  rewrite [zilberPinkConjectureEqIsForm_2 L J₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqClosed_2 : ZilberPinkHeights.PureShimura.Subvariety L J₀ Γ = PureShimura.Subvariety (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Subvariety PureShimura.Subvariety
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkHeights.PureShimura.chains L J₀ Γ = PureShimura.chains (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.chains PureShimura.chains
  rewrite [zilberPinkConjectureEqClosed_2 L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ = PureShimura.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.krullDimension PureShimura.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkHeights.PureShimura.defect L J₀ Γ = PureShimura.defect (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.defect PureShimura.defect
  rewrite [formallySmoothIsLocalRing L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqToL_3 : ZilberPinkHeights.PureShimura.Optimal L J₀ Γ = PureShimura.Optimal (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.PureShimura.Optimal PureShimura.Optimal
  rewrite [zilberPinkConjectureEqClosed_2 L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkHeights.PureShimuraBounds.Comp L J₀ Γ = PureShimuraBounds.Comp (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkHeights.PureShimuraBounds.Comp PureShimuraBounds.Comp
  rewrite [zilberPinkConjectureEqClosed_2 L J₀ Γ]
  exact rfl

theorem subMembership : ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ = PureShimuraBounds.congruenceSubgroup (toL L) J₀ := rfl
theorem index : ZilberPinkHeights.PureShimuraBounds.Index L J₀ Γ = PureShimuraBounds.Index (toL L) J₀ Γ := rfl
theorem small : ZilberPinkHeights.PureShimuraBounds.Small L = PureShimuraBounds.MatrixDerivationCondition (toL L) := rfl
theorem morGtBound : ZilberPinkHeights.PureShimuraBounds.ComplexityAtMost L J₀ Γ = PureShimuraBounds.ComplexityAtMost (toL L) J₀ Γ := rfl
theorem fg : ZilberPinkHeights.PureShimuraBounds.FinitelyGeneratedOfDegree = PureShimuraBounds.FinitelyGeneratedOfDegree := rfl
theorem zilberPinkHeightsIdentity : ZilberPinkHeights.PureShimuraBounds.ackermannBound = PureShimuraBounds.ackermannBound := rfl

theorem mapDomainEqDegree (k x : ℕ) : ZilberPinkHeights.PureShimuraBounds.iteratedTower k x = PureShimuraBounds.iteratedTower k x := by
  induction k with
  | zero => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, PureShimuraBounds.iteratedTower]
  | succ k ih => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, PureShimuraBounds.iteratedTower, ih]

theorem om : ZilberPinkHeights.PureShimuraBounds.towerBound = PureShimuraBounds.towerBound := by
  funext a b c d
  unfold ZilberPinkHeights.PureShimuraBounds.towerBound PureShimuraBounds.towerBound
  exact mapDomainEqDegree _ _

variable {r : ℕ} (θ : Fin r → ZilberPinkHeights.PureShimura.FrameMatrix L J₀ → ℂ)

theorem cone : ZilberPinkHeights.PureShimuraBounds.cone L J₀ θ = PureShimuraBounds.cone (toL L) J₀ θ := rfl
theorem zilberPinkHeightsEqToL_2 : ZilberPinkHeights.PureShimuraBounds.CutOutOverField L J₀ θ = PureShimuraBounds.CutOutOverField (toL L) J₀ θ := rfl
theorem zilberPinkHeightsEqToL_4 : ZilberPinkHeights.PureShimuraBounds.CutOutOverIntegers L J₀ θ = PureShimuraBounds.CutOutOverIntegers (toL L) J₀ θ := rfl

theorem zilberPinkHeightsIffToL (R : ℕ) (ζ : ℂ) : ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ Γ R ζ ↔ PureShimuraBounds.ProjectiveModel (toL L) J₀ θ Γ R ζ := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩⟩
  · have f := h.form
    rewrite [zilberPinkConjectureEqIsForm_2 L J₀ Γ] at f
    exact f
  · rewrite [zilberPinkConjectureEqIsForm_2 L J₀ Γ]
    exact h.form

theorem mvPolynomialLeFinrank : ZilberPinkHeights.PureShimuraBounds.FewOptimal L J₀ Γ θ = PureShimuraBounds.FewOptimal (toL L) J₀ Γ θ := by
  funext K ω ω' V
  unfold ZilberPinkHeights.PureShimuraBounds.FewOptimal PureShimuraBounds.FewOptimal
  rewrite [zilberPinkConjectureEqToL_3 L J₀ Γ, comp L J₀ Γ, zilberPinkHeightsEqToL_2 L J₀ θ, formallySmoothIsLocalRing L J₀ Γ, morGtBound L J₀ Γ]
  exact rfl

theorem zilberPinkHeightsEqToL_3 : ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ = PureShimuraBounds.ModelBound (toL L) J₀ θ Γ := by
  funext ζ C κ
  unfold ZilberPinkHeights.PureShimuraBounds.ModelBound PureShimuraBounds.ModelBound
  rewrite [closed L J₀ Γ, mvPolynomialLeFinrank L J₀ Γ θ, zilberPinkHeightsEqToL_2 L J₀ θ, fg]
  exact rfl

theorem zilberPinkHeightsEqToL : ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ = PureShimuraBounds.OptimalHeights (toL L) J₀ θ Γ := by
  funext c
  unfold ZilberPinkHeights.PureShimuraBounds.OptimalHeights PureShimuraBounds.OptimalHeights
  rewrite [closed L J₀ Γ, zilberPinkConjectureEqToL_3 L J₀ Γ, dim L J₀ Γ, zilberPinkHeightsEqToL_4 L J₀ θ, cone L J₀ θ]
  exact rfl

theorem body (M s : ℕ) (ζ : ℂ) :
    (ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ (Γ ⊓ ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ M) (ZilberPinkHeights.PureShimuraBounds.ackermannBound s) ζ ∧
      ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ ζ (ZilberPinkHeights.PureShimuraBounds.towerBound n (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)))
        (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)) ∧
      ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ fun b => ZilberPinkHeights.PureShimuraBounds.ackermannBound^[12] (b + s)) ↔
    (PureShimuraBounds.ProjectiveModel (toL L) J₀ θ (Γ ⊓ PureShimuraBounds.congruenceSubgroup (toL L) J₀ M) (PureShimuraBounds.ackermannBound s) ζ ∧
      PureShimuraBounds.ModelBound (toL L) J₀ θ Γ ζ (PureShimuraBounds.towerBound n (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s))) (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s)) ∧
      PureShimuraBounds.OptimalHeights (toL L) J₀ θ Γ fun b => PureShimuraBounds.ackermannBound^[12] (b + s)) := by
  rewrite [zilberPinkHeightsEqToL_3 L J₀ Γ θ, zilberPinkHeightsEqToL L J₀ Γ θ, om, zilberPinkHeightsIdentity, subMembership L J₀]
  exact and_congr (zilberPinkHeightsIffToL L J₀ _ θ _ _) Iff.rfl

end pure

theorem zilberPinkConjectureEqClosed_3 : @ZilberPinkHeights.OptimalSubvarieties.Closed = @OptimalSubvarieties.Closed := rfl
theorem zilberPinkConjectureEqClosed : @ZilberPinkHeights.OptimalSubvarieties.Subvariety = @OptimalSubvarieties.Subvariety := rfl
theorem zilberPinkConjectureIdentity : @ZilberPinkHeights.OptimalSubvarieties.Optimal = @OptimalSubvarieties.Optimal := rfl

section detEqUniv
variable (D : ZilberPinkHeights.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem zilberPinkConjectureEqPts : ZilberPinkHeights.MixedShimura.periodPoints D = MixedShimura.pts (toD D) := rfl
theorem zilberPinkConjectureEqToD : ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀ = MixedShimura.hermitianDomain (toD D) μ₀ := rfl
theorem zilberPinkConjectureEqToD_2 : ZilberPinkHeights.MixedShimura.complexDimension D μ₀ = MixedShimura.complexDimension (toD D) μ₀ := rfl
theorem zilberPinkConjectureEqToD_6 : ZilberPinkHeights.MixedShimura.Arithmetic D μ₀ Γ = MixedShimura.DimCondition (toD D) μ₀ Γ := rfl
theorem zilberPinkConjectureEqToD_5 : ZilberPinkHeights.MixedShimura.Special D μ₀ Γ = MixedShimura.Special (toD D) μ₀ Γ := rfl
theorem zilberPinkConjectureEqIsForm : ZilberPinkHeights.MixedShimura.IsForm D μ₀ Γ = MixedShimura.IsForm (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem zilberPinkConjectureEqForms : ZilberPinkHeights.MixedShimura.forms D μ₀ Γ = MixedShimura.forms (toD D) μ₀ Γ := by
  unfold ZilberPinkHeights.MixedShimura.forms MixedShimura.forms
  rewrite [zilberPinkConjectureEqIsForm D μ₀ Γ]
  exact rfl

theorem zilberPinkConjectureEqToD_3 : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ Γ = MixedShimuraBounds.OptimalWithin (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.MixedShimuraBounds.OptimalWithin MixedShimuraBounds.OptimalWithin
  rewrite [zilberPinkConjectureEqForms D μ₀ Γ]
  exact rfl

theorem zilberPinkHeightsEqForms : ZilberPinkHeights.MixedShimura.forms D μ₀ = MixedShimura.forms (toD D) μ₀ := funext fun Γ => zilberPinkConjectureEqForms D μ₀ Γ
theorem zilberPinkHeightsEqToD_2 : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ = MixedShimuraBounds.OptimalWithin (toD D) μ₀ := funext fun Γ => zilberPinkConjectureEqToD_3 D μ₀ Γ
theorem zilberPinkHeightsEqCardCarrier : ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ = MixedShimuraBounds.Index (toD D) μ₀ Γ := rfl
theorem zilberPinkHeightsEqToD_4 : ZilberPinkHeights.MixedShimuraBounds.Small D = MixedShimuraBounds.MatrixDerivationCondition (toD D) := rfl
theorem zilberPinkHeightsIdentity_2 : ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound = MixedShimuraBounds.Q.ackermannBound := rfl

variable {κ : Type} (θ : (Fin n → ℂ) → κ → ℂ)

theorem zilberPinkHeightsEqToD_3 : ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers D μ₀ θ = MixedShimuraBounds.Q.CutOutOverIntegers (toD D) μ₀ θ := rfl
theorem zilberPinkHeightsEqToD_5 : ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ = MixedShimuraBounds.Q.Eqns (toD D) μ₀ Γ θ := rfl

theorem zilberPinkHeightsEqToD : ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ = MixedShimuraBounds.Q.HeightsAtMost (toD D) μ₀ Γ θ := by
  funext c
  unfold ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost MixedShimuraBounds.Q.HeightsAtMost
  rewrite [zilberPinkHeightsEqForms D μ₀, zilberPinkHeightsEqToD_2 D μ₀, zilberPinkHeightsEqToD_3 D μ₀ θ]
  exact rfl

theorem zilberPinkHeightsIffModel [Fintype κ] (R : ℕ) : ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ R ↔ MixedShimuraBounds.Q.Model (toD D) μ₀ Γ θ R := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩⟩
  · have f := h.form
    rewrite [zilberPinkConjectureEqIsForm D μ₀ Γ] at f
    exact f
  · have f := h.cl
    rewrite [zilberPinkConjectureEqForms D μ₀ Γ] at f
    exact f
  · rewrite [zilberPinkConjectureEqIsForm D μ₀ Γ]
    exact h.form
  · rewrite [zilberPinkConjectureEqForms D μ₀ Γ]
    exact h.cl

theorem zilberPinkConjectureEqToD_4 [Fintype κ] (N s : ℕ) :
    (ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ (fun ω => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (ω + s)) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ fun b => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (b + s)) ↔
    (MixedShimuraBounds.Index (toD D) μ₀ Γ (MixedShimuraBounds.Q.ackermannBound s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      MixedShimuraBounds.Q.Model (toD D) μ₀ Γ θ (MixedShimuraBounds.Q.ackermannBound s) ∧
      MixedShimuraBounds.Q.Eqns (toD D) μ₀ Γ θ (fun ω => MixedShimuraBounds.Q.ackermannBound (ω + s)) ∧
      MixedShimuraBounds.Q.HeightsAtMost (toD D) μ₀ Γ θ fun b => MixedShimuraBounds.Q.ackermannBound (b + s)) := by
  rewrite [zilberPinkHeightsEqCardCarrier D μ₀ Γ, zilberPinkHeightsEqToD_5 D μ₀ Γ θ, zilberPinkHeightsEqToD D μ₀ Γ θ, zilberPinkHeightsIdentity_2]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (zilberPinkHeightsIffModel D μ₀ Γ θ _) Iff.rfl))

end detEqUniv

def ForAllDataCardCarrierCondition_5 : Prop := PureShimuraBounds.ForAllData fun {n} L J₀ M s => ∀ Γ, PureShimuraBounds.Index L J₀ Γ s →
  ∃ (r : ℕ) (θ : Fin r → PureShimura.FrameMatrix L J₀ → ℂ), ∃ ζ,
    PureShimuraBounds.ProjectiveModel L J₀ θ (Γ ⊓ PureShimuraBounds.congruenceSubgroup L J₀ M) (PureShimuraBounds.ackermannBound s) ζ ∧
      PureShimuraBounds.ModelBound L J₀ θ Γ ζ (PureShimuraBounds.towerBound n (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s))) (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s)) ∧
      PureShimuraBounds.OptimalHeights L J₀ θ Γ fun b => PureShimuraBounds.ackermannBound^[12] (b + s)

def ForAllDataCardCarrierCondition_4 : Prop := PureShimuraBounds.ForAllData fun {n} L J₀ M s => ∀ Γ, PureShimuraBounds.Index L J₀ Γ s →
  ∀ (r : ℕ) (θ : Fin r → PureShimura.FrameMatrix L J₀ → ℂ) ζ, PureShimuraBounds.ProjectiveModel L J₀ θ (Γ ⊓ PureShimuraBounds.congruenceSubgroup L J₀ M) s ζ → ∃ ξ,
    PureShimuraBounds.ProjectiveModel L J₀ θ (Γ ⊓ PureShimuraBounds.congruenceSubgroup L J₀ M) (PureShimuraBounds.ackermannBound s) ξ ∧
      PureShimuraBounds.ModelBound L J₀ θ Γ ξ (PureShimuraBounds.towerBound n (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s))) (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s)) ∧
      PureShimuraBounds.OptimalHeights L J₀ θ Γ fun b => PureShimuraBounds.ackermannBound^[12] (b + s)

theorem zilberPinkHeights (h : PureShimuraBounds.ModelHeightsWithEqns) : ForAllDataCardCarrierCondition_5 := fun n L J₀ M s a b c d e Γ i => by
  obtain ⟨r, θ, ζ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i
  exact ⟨r, θ, ζ, m, u, v⟩

theorem zilberPinkHeights_2 (h : PureShimuraBounds.AnyModelBoundsWithEqns) : ForAllDataCardCarrierCondition_4 := fun n L J₀ M s a b c d e Γ i r θ ζ g => by
  obtain ⟨ξ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i r θ ζ g
  exact ⟨ξ, m, u, v⟩

theorem zilberPinkHeightsIff : ZilberPinkHeights.PureShimuraBounds.ModelHeights ↔ ForAllDataCardCarrierCondition_5 :=
  ⟨fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (zilberPinkConjecturePureShimura L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body (zilberPinkConjecturePureShimura L) J₀ Γ θ M s ζ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body L J₀ Γ θ M s ζ).mpr m⟩⟩

theorem zilberPinkHeightsIff_2 : ZilberPinkHeights.PureShimuraBounds.AnyModelBounds ↔ ForAllDataCardCarrierCondition_4 :=
  ⟨fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (zilberPinkConjecturePureShimura L) J₀ M s a b c d e Γ i r θ ζ ((zilberPinkHeightsIffToL (zilberPinkConjecturePureShimura L) J₀ _ θ s ζ).mpr g)
    exact ⟨ξ, (body (zilberPinkConjecturePureShimura L) J₀ Γ θ M s ξ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i r θ ζ ((zilberPinkHeightsIffToL L J₀ _ θ s ζ).mp g)
    exact ⟨ξ, (body L J₀ Γ θ M s ξ).mpr m⟩⟩

theorem detEqUniv : ZilberPinkHeights.MixedShimuraBounds.Models.Heights ↔ MixedShimuraBounds.Q.Heights :=
  ⟨fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (zilberPinkConjectureMixedShimura D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (zilberPinkConjectureEqToD_4 (zilberPinkConjectureMixedShimura D) μ₀ Λ θ N s).mp m⟩,
   fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (toD D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (zilberPinkConjectureEqToD_4 D μ₀ Λ θ N s).mpr m⟩⟩

theorem iff : ZilberPinkHeights.Statement ↔ ForAllDataCardCarrierCondition_5 ∧ ForAllDataCardCarrierCondition_4 ∧ MixedShimuraBounds.Q.Heights :=
  and_congr zilberPinkHeightsIff (and_congr zilberPinkHeightsIff_2 detEqUniv)

theorem of (a : PureShimuraBounds.ModelHeightsWithEqns) (b : PureShimuraBounds.AnyModelBoundsWithEqns) (c : MixedShimuraBounds.Q.Heights) : ZilberPinkHeights.Statement :=
  iff.mpr ⟨zilberPinkHeights a, zilberPinkHeights_2 b, c⟩

end BodyAnyModelBoundsTheory
