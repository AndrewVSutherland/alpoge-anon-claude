import P.ResidueGeometry.WittVectorReduction.ArithmeticAllDegreesFormCondition4

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure ResidueGaussianGeometry Core)

namespace PrimeNeZeroCondition_63
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (c : Core W) {n : ℕ}

theorem torInProof_7 : FiniteMassSubmoduleSystem.SubAppCondition c.φ := c.logLeNatAbs

theorem torIdentity_8 (N : MatrixZModCondition c.W'.M) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (x : c.W'.M.F) :
    c.evalEqZero_2 (subgroupSub (N.tor p D t) • x) = subgroupSub ((N.map (torInProof_7 c)).tor p D t) • c.evalEqZero_2 x := by
  rw [← N.unitsEqTor (torInProof_7 c)]
  exact isHomogeneousEqSubgroupSub (torInProof_7 c) _ x

theorem iffTor {x y : c.W'.M.F} {δ : ℝ} : CondSuccCondition (c.evalEqZero_2 x) (c.evalEqZero_2 y) δ ↔ CondSuccCondition x y δ := isHomogeneousIff (torInProof_7 c)

theorem coneInProof_29 (N : MatrixZModCondition c.W'.M) {x : c.W'.M.F} (h : N.DifferentiableOnIccCondition x) : (N.map (torInProof_7 c)).DifferentiableOnIccCondition (c.evalEqZero_2 x) :=
  (ResidueGeometry.coneInProof_4 c.φ ((torInProof_7 c) Unit)).2 h

theorem coneMonoGt {ζ : BotStepLinesCases c.W' n} {ξ : SubmoduleZModCarrier c.W' n} {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MixedSampleSpace → ZMod (p ^ n)} {l : A} {N : MatrixZModCondition c.W'.M} (h : MatrixSubfieldCondition ζ ξ Z l N) :
    MatrixSubfieldCondition (backInProof c ζ) (fun Z w a => c.evalEqZero_2 (ξ Z w a)) Z l (N.map (torInProof_7 c)) := by
  refine ⟨fun a => coneInProof_29 c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← torIdentity_8]
  exact (iffTor c).2 hD

variable [NeZero p]

theorem basePullGt {ζ : BotStepLinesCases c.W' n} {ξ : SubmoduleZModCarrier c.W' n} (h : BaseSubmoduleZModRuleData ζ ξ) :
    BaseSubmoduleZModRuleData (backInProof c ζ) fun Z w a => c.evalEqZero_2 (ξ Z w a) where
  base E a hE := congrArg c.evalEqZero_2 (h.base E a hE)
  pull Z L w a hZImpl hL hw := congrArg c.evalEqZero_2 (h.pull Z L w a hZImpl hL hw)
  zMod_5 Z w a g hZImpl hw := (c.submoduleLocEq g _).symm.trans (congrArg c.evalEqZero_2 (h.zMod_5 Z w a g hZImpl hw))
  congr Z w w' a hZImpl hw hd := congrArg c.evalEqZero_2 (h.congr Z w w' a hZImpl hw hd)
  submoduleLeSum Z l hZImpl := by
    obtain ⟨_, hN⟩ := h.submoduleLeSum Z l hZImpl
    exact ⟨_, coneMonoGt c hN⟩
  indepFunGt := by
    intro _ B _ _ _ _ Z Z' hZImpl hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.indepFunGt (B := B) Z Z' hZImpl hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, coneMonoGt c k, coneMonoGt c k'⟩
  mvPolynomialDvdAeval E a α γ i χ ne hE hl := congrArg c.evalEqZero_2 (h.mvPolynomialDvdAeval E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem coneIdentity_21 {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleSystem.Hom c.W'.M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition φ) (x : Ω.F) :
    FiniteMassSubmoduleSystem.mapFiltration (c.φ.comp φ) (h.comp (torInProof_7 c) Unit) x = c.evalEqZero_2 (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) x) := L2Filtration.ext rfl

def supportIdentityHN {ζ : BotStepLinesCases c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}
    (b : SubmoduleZModSubfieldModulesData ζ κ j E) : SubmoduleZModSubfieldModulesData (backInProof c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  logLeNatAbs β := (b.logLeNatAbs β).comp (torInProof_7 c)
  supportIdentity β β' N N' ne hN hN' := by
    rw [coneIdentity_21 c (b.logLeNatAbs β), coneIdentity_21 c (b.logLeNatAbs β'), (c.isometryDistEqEq_2 _ _).1, b.supportIdentity β β' N N' ne hN hN']
  zMod_27 β y i hi := by rw [coneIdentity_21 c (b.logLeNatAbs β), b.zMod_27 β y i hi]; rfl
  pairInProof β i hi := by rw [coneIdentity_21 c (b.logLeNatAbs β), b.pairInProof β i hi]; rfl

theorem monoKeyGt {ζ : BotStepLinesCases c.W' n} {ξ : SubmoduleZModCarrier c.W' n} {κ : ℝ} (h : SubmoduleZModCondition_8 ζ ξ κ) :
    SubmoduleZModCondition_8 (backInProof c ζ) (fun Z w a => c.evalEqZero_2 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨supportIdentityHN c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (isHomogeneousIff (torInProof_7 c)).2 (hD x hx)
  rw [isHomogeneousEqSubgroupSub (torInProof_7 c), unitsIdentity _ _ (torInProof_7 c)] at key
  exact key

end PrimeNeZeroCondition_63

theorem torInProof_2 : PrimeNeZeroCondition_63 := fun _ _ _ _ c _ _ _ _ =>
  ⟨PrimeNeZeroCondition_63.basePullGt c, PrimeNeZeroCondition_63.monoKeyGt c⟩

end Arithmetic.AllDegreesForm
