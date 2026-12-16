module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC
public import P.CellFunctionalCalculus.CellStabilisers.IsComplStep
public import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry

section Lattice
variable {L : Type*} [CompleteRankLattice L]

def CondSuccCondition (x y : L2Filtration L) (c : ℝ) : Prop :=
  (∀ a, x.step a ≤ y.step (a - c)) ∧ ∀ a, y.step a ≤ x.step (a - c)

def subgroupInProof_17 (L : Type*) [CompleteRankLattice L] : Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)

instance : MulAction (subgroupInProof_17 L) (L2Filtration L) where
  smul e x := L2Filtration.mapRankPreserving ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem subgroupInProof_17.stepBoundInProof (e : subgroupInProof_17 L) (x : L2Filtration L) (a : ℝ) : (e • x).step a = e.1 (x.step a) :=
  rfl
theorem subgroupInProof_17.boxIdentity (e : subgroupInProof_17 L) (x y : L2Filtration L) : e • (x ⊞₂ y) = e • x ⊞₂ e • y :=
  L2Filtration.rangeStepEq_2 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top (fun a b => e.1.map_inf a b) x y
theorem subgroupInProof_17.matrixIdentity_9 (e : subgroupInProof_17 L) (x y : L2Filtration L) : conePairing (e • x) (e • y) = conePairing x y :=
  L2Filtration.matrixIdentity_92 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top (fun a b => e.1.map_inf a b) x y
theorem subgroupInProof_17.monotoneMapTopEq (e : subgroupInProof_17 L) (S : L) : e • L2Filtration.ofLatticeElement S = L2Filtration.ofLatticeElement (e.1 S) :=
  L2Filtration.stepIdentityApplyIteEq ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
theorem subgroupInProof_17.comapBound (e : subgroupInProof_17 L) {x x' y : L2Filtration L} (h : L2Filtration.PairingsCancelOnSteps x x' y) :
    L2Filtration.PairingsCancelOnSteps (e • x) (e • x') (e • y) := fun a => by
  unfold L2Filtration.PairingsCancelAt
  rw [subgroupInProof_17.stepBoundInProof, ← subgroupInProof_17.monotoneMapTopEq, subgroupInProof_17.matrixIdentity_9, subgroupInProof_17.matrixIdentity_9]
  exact h a

theorem stepBoundInProof_50 {f : L → L} (mono : Monotone f)
    (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : L2Filtration L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [L2Filtration.stepEqIcc, L2Filtration.stepEqIcc]
  refine le_iInf₂ fun b hb => ?_
  have hb' : b + (c + c') ∈ Set.Iio a := by simp only [Set.mem_Iio] at hb ⊢; linarith
  refine (mono (iInf₂_le _ hb')).trans ((sup _).trans_le (iSup_le fun s => ?_))
  refine (mono.map_inf_le _ _).trans (le_iSup_of_le (s - c) (inf_le_inf (h s) ((h' _).trans_eq ?_)))
  congr 1; ring

namespace CondSuccCondition
variable {x y z x' y' : L2Filtration L} {c c' : ℝ}
theorem reflImpl (x : L2Filtration L) (hc : 0 ≤ c) : CondSuccCondition x x c :=
  ⟨fun a => x.anti (sub_le_self a hc), fun a => x.anti (sub_le_self a hc)⟩
theorem symm (h : CondSuccCondition x y c) : CondSuccCondition y x c := And.symm h
theorem trans (h : CondSuccCondition x y c) (h' : CondSuccCondition y z c') : CondSuccCondition x z (c + c') :=
  ⟨fun a => by simpa only [sub_sub] using (h.1 a).trans (h'.1 _),
    fun a => by simpa only [sub_sub, add_comm c] using (h'.2 a).trans (h.2 _)⟩
theorem mono (h : CondSuccCondition x y c) (hc : c ≤ c') : CondSuccCondition x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (by linarith)), fun a => (h.2 a).trans (x.anti (by linarith))⟩
theorem smul (e : subgroupInProof_17 L) (h : CondSuccCondition x y c) : CondSuccCondition (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box (h : CondSuccCondition x y c) (h' : CondSuccCondition x' y' c') : CondSuccCondition (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨stepBoundInProof_50 (f := id) monotone_id (fun _ => rfl) h.1 h'.1,
    stepBoundInProof_50 (f := id) monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem equivEqZero {z' : L2Filtration L} (hz : L2Filtration.IsOpposite z z') (hx : L2Filtration.PairingsCancelOnSteps z z' x) (hy : L2Filtration.PairingsCancelOnSteps z z' y)
    (h : CondSuccCondition (x ⊞₂ z) (y ⊞₂ z) c) : CondSuccCondition x y c := by
  have := h.box (reflImpl z' le_rfl)
  rwa [hz.xIdentity_4 hx, hz.xIdentity_4 hy, add_zero] at this
end CondSuccCondition

def AtTopCondition (p : ℕ) {ι : Type} (x y : ℕ → ι → L2Filtration L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, CondSuccCondition (x D i) (y D i) (c / (p : ℝ) ^ D)

namespace AtTopCondition
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → L2Filtration L}
theorem reflImpl (x : ℕ → ι → L2Filtration L) : AtTopCondition p x x :=
  ⟨0, .of_forall fun D i => CondSuccCondition.reflImpl _ (zero_div _).ge⟩
theorem of_eqImpl (h : ∀ D i, x D i = y D i) : AtTopCondition p x y :=
  ⟨0, .of_forall fun D i => by rw [h D i]; exact CondSuccCondition.reflImpl _ (zero_div _).ge⟩
theorem symm (h : AtTopCondition p x y) : AtTopCondition p y x :=
  h.imp fun _ hc => hc.mono fun _ h i => (h i).symm
theorem trans (h : AtTopCondition p x y) (h' : AtTopCondition p y z) : AtTopCondition p x z :=
  let ⟨c, hc⟩ := h; let ⟨c', hc'⟩ := h'
  ⟨c + c', (hc.and hc').mono fun D h i => by rw [add_div]; exact (h.1 i).trans (h.2 i)⟩
theorem smul (e : ℕ → ι → subgroupInProof_17 L) (h : AtTopCondition p x y) :
    AtTopCondition p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D h i => (h i).smul (e D i)
theorem box (h : AtTopCondition p x y) (h' : AtTopCondition p x' y') :
    AtTopCondition p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i :=
  let ⟨c, hc⟩ := h; let ⟨c', hc'⟩ := h'
  ⟨c + c', (hc.and hc').mono fun D h i => by rw [add_div]; exact (h.1 i).box (h.2 i)⟩
theorem comp (h : AtTopCondition p x y) (f : ℕ → ι' → ι) :
    AtTopCondition p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D h i => h (f D i)
theorem finiteRangeBddAbove {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, AtTopCondition p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : AtTopCondition p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, (eventually_all.2 hc).mono fun D h i =>
    (h (f i) ⟨i, rfl⟩).mono (by gcongr; exact hC ⟨f i, rfl⟩)⟩
theorem equivEqZero {z z' : L2Filtration L} (hz : L2Filtration.IsOpposite z z') (hx : ∀ D i, L2Filtration.PairingsCancelOnSteps z z' (x D i))
    (hy : ∀ D i, L2Filtration.PairingsCancelOnSteps z z' (y D i))
    (h : AtTopCondition p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : AtTopCondition p x y :=
  h.imp fun _ hc => hc.mono fun D h i => CondSuccCondition.equivEqZero hz (hx D i) (hy D i) (h i)
end AtTopCondition
end Lattice

variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{0} K}

abbrev mvPolynomialMatrix (M : FiniteMassSubmoduleSystem.{0} K) := M.toSubmoduleSystem.subalgebraEnd

def LocSubmoduleCondition_2 (φ : mvPolynomialMatrix M) (x y : M.F) (c : ℝ) : Prop := ∀ a, (x.step a).subInProof_3 φ ≤ y.step (a - c)

def subgroupSub : (mvPolynomialMatrix M)ˣ →* subgroupInProof_17 (M.Sub Unit) where
  toFun u := ⟨{ toFun := SubmoduleSystem.Sub.subInProof_3 u.1, invFun := SubmoduleSystem.Sub.subInProof_3 u⁻¹.1
                left_inv := SubmoduleSystem.Sub.aIdentity_30 u, right_inv := SubmoduleSystem.Sub.aIdentity_40 u
                map_rel_iff' := fun {a b} => ⟨fun h => (SubmoduleSystem.Sub.aIdentity_30 u a).ge.trans
                  ((SubmoduleSystem.Sub.monotoneLLe u⁻¹.1 h).trans (SubmoduleSystem.Sub.aIdentity_30 u b).le),
                  SubmoduleSystem.Sub.monotoneLLe _⟩ },
    appIdentitySubalgebraEnd u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext SubmoduleSystem.Sub.aIdentity_4))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (SubmoduleSystem.Sub.mulIdentity_15 u.1 v.1)))
theorem subgroupSubEqStep (u : (mvPolynomialMatrix M)ˣ) (x : M.F) (a : ℝ) :
    (subgroupSub u • x).step a = (x.step a).subInProof_3 u.1 := rfl

section Action
variable {G : Type} [Group G] (b : FiniteMassSubmoduleSystem.ClosedAppSubAppData G M)
theorem appEqS_4 (g : G) (S : M.Sub Unit) :
    (b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
def subgroupSub_2 : G →* subgroupInProof_17 (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := appEqS_4 b g,
                right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.coneStep g).valuationIffComap }, b.logLeNatAbs g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end Action

def appIdentitySub (Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem) : mvPolynomialMatrix M →ₐ[K] mvPolynomialMatrix M' := Φ.appIdentity_29.choose
theorem appIdentity_20 (Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem) (φ : mvPolynomialMatrix M) (S : M.Sub Unit) :
    Φ.app Unit (S.subInProof_3 φ) = (Φ.app Unit S).subInProof_3 (appIdentitySub Φ φ) :=
  Φ.appIdentity_29.choose_spec.2.1 φ Unit S
abbrev isHomogeneousInProof {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (x : M.F) : M'.F :=
  FiniteMassSubmoduleSystem.mapFiltration Φ (h Unit) x
theorem isHomogeneousEqApp {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (x : M.F) (a : ℝ) :
    (isHomogeneousInProof h x).step a = Φ.app Unit (x.step a) := rfl
theorem isHomogeneousEqSubgroupSub {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (u : (mvPolynomialMatrix M)ˣ) (x : M.F) :
    isHomogeneousInProof h (subgroupSub u • x) = subgroupSub (Units.map (appIdentitySub Φ).toMonoidHom u) • isHomogeneousInProof h x :=
  L2Filtration.ext (funext fun a => appIdentity_20 Φ u.1 (x.step a))
theorem isHomogeneousIff {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) {x y : M.F} {c : ℝ} :
    CondSuccCondition (isHomogeneousInProof h x) (isHomogeneousInProof h y) c ↔ CondSuccCondition x y c := by
  simp only [CondSuccCondition, isHomogeneousEqApp, h.valuationIffComap]
theorem isHomogeneousIff_3 {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) {φ : mvPolynomialMatrix M} {x y : M.F}
    {c : ℝ} : LocSubmoduleCondition_2 (appIdentitySub Φ φ) (isHomogeneousInProof h x) (isHomogeneousInProof h y) c ↔ LocSubmoduleCondition_2 φ x y c := by
  simp only [LocSubmoduleCondition_2, isHomogeneousEqApp, ← appIdentity_20, h.valuationIffComap]
theorem subgroupSubIdentity {G : Type} [Group G] (b : FiniteMassSubmoduleSystem.ClosedAppSubAppData G M) (g : G) (u : (mvPolynomialMatrix M)ˣ) :
    subgroupSub_2 b g * subgroupSub u = subgroupSub (Units.map (appIdentitySub (b.hom g)).toMonoidHom u) * subgroupSub_2 b g :=
  Subtype.ext (OrderIso.ext (funext fun S => appIdentity_20 (b.hom g) u.1 S))

namespace LocSubmoduleCondition_2
variable {φ ψ : mvPolynomialMatrix M} {x y z x' y' : M.F} {c c' : ℝ}
theorem mono (h : LocSubmoduleCondition_2 φ x y c) (hc : c ≤ c') : LocSubmoduleCondition_2 φ x y c' :=
  fun a => (h a).trans (y.anti (by linarith))
theorem subZeroSubmoduleSystem (h : ∀ a, Stab φ (x.step a)) : LocSubmoduleCondition_2 φ x x 0 := fun a => by
  rw [sub_zero]; exact h a
theorem mul (h : LocSubmoduleCondition_2 φ y z c) (h' : LocSubmoduleCondition_2 ψ x y c') : LocSubmoduleCondition_2 (φ * ψ) x z (c + c') := fun a => by
  rw [SubmoduleSystem.Sub.mulIdentity_15, show a - (c + c') = a - c' - c by ring]
  exact (SubmoduleSystem.Sub.monotoneLLe φ (h' a)).trans (h _)
theorem aevalIff : LocSubmoduleCondition_2 0 x y c := fun _ => (SubmoduleSystem.Sub.botIdentity _).trans_le bot_le
theorem add (h : LocSubmoduleCondition_2 φ x y c) (h' : LocSubmoduleCondition_2 ψ x y c) : LocSubmoduleCondition_2 (φ + ψ) x y c :=
  fun a => (SubmoduleSystem.Sub.addBound_11 φ ψ _).trans (sup_le (h a) (h' a))
theorem smul (a : K) (h : LocSubmoduleCondition_2 φ x y c) : LocSubmoduleCondition_2 (a • φ) x y c :=
  fun t => (SubmoduleSystem.Sub.smulMemLe a φ _).trans (h t)
theorem box (h : LocSubmoduleCondition_2 φ x y c) (h' : LocSubmoduleCondition_2 φ x' y' c') :
    LocSubmoduleCondition_2 φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  stepBoundInProof_50 (f := fun S => SubmoduleSystem.Sub.subInProof_3 φ S) (fun _ _ => SubmoduleSystem.Sub.monotoneLLe φ)
    (fun A => FiniteMassSubmoduleSystem.subIdentity_11 φ A) h h'
theorem addCommSubSub (h : LocSubmoduleCondition_2 φ y z c) (h' : CondSuccCondition x y c') : LocSubmoduleCondition_2 φ x z (c + c') := fun a => by
  rw [show a - (c + c') = a - c' - c by ring]
  exact (SubmoduleSystem.Sub.monotoneLLe φ (h'.1 a)).trans (h _)
theorem subSubSubgroupSub (h : LocSubmoduleCondition_2 φ x y c) (h' : CondSuccCondition y z c') : LocSubmoduleCondition_2 φ x z (c + c') := fun a => by
  rw [← sub_sub]; exact (h a).trans (h'.1 _)
theorem conj (h : LocSubmoduleCondition_2 φ x y c) {u : (mvPolynomialMatrix M)ˣ} (hu : Commute φ u.1) :
    LocSubmoduleCondition_2 φ (subgroupSub u • x) (subgroupSub u • y) c := fun a => by
  rw [subgroupSubEqStep, subgroupSubEqStep, ← SubmoduleSystem.Sub.mulIdentity_15, hu.eq, SubmoduleSystem.Sub.mulIdentity_15]
  exact SubmoduleSystem.Sub.monotoneLLe _ (h a)
theorem equivEqZero {z' : M.F} (hz : L2Filtration.IsOpposite z z') (hx : L2Filtration.PairingsCancelOnSteps z z' x) (hy : L2Filtration.PairingsCancelOnSteps z z' y)
    (hφ : ∀ a, Stab φ (z'.step a)) (h : LocSubmoduleCondition_2 φ (x ⊞₂ z) (y ⊞₂ z) c) : LocSubmoduleCondition_2 φ x y c := by
  have := h.box (subZeroSubmoduleSystem hφ)
  rwa [hz.xIdentity_4 hx, hz.xIdentity_4 hy, add_zero] at this
end LocSubmoduleCondition_2
theorem subgroupSubIff {u : (mvPolynomialMatrix M)ˣ} {x y : M.F} {c : ℝ} :
    CondSuccCondition (subgroupSub u • x) y c ↔ LocSubmoduleCondition_2 u.1 x y c ∧ LocSubmoduleCondition_2 u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => ((subgroupSub u).1.symm_apply_le).symm)

end ArithmeticProofFramework.PrimePowerModules
