module
public import P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
public import P.Framework.PrimePowerFiltrations.LiftingModels.TagMove
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Core
import P.ResidueGeometry.AdaptedBases.FiniteSingletonMass
import all P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Core

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime]

theorem gamIdentity_4 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : subringInProof_5 p m → M.F} (h : SubfieldSubringFlatModulesData m κ ζ)
    (inv : SupportedEqSpanSingleSupportSingleTheory.MatrixCondition_17 (fun N : {N : subringInProof_5 p m // ModulesCondition N} => ζ N.1)
      fun (g : stableGLModPow p m) N => ⟨valuationStrictBound g N.1, N.2.valuationStrictBound g⟩)
    (zMod_10 : ∀ l j, j ≤ m + 1 → ∃ o, L2Filtration.IsOpposite (ζ (isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j') ∨ FinrankIdentityCondition 1 l N →
        L2Filtration.PairingsCancelOnSteps (ζ (isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j)) o (ζ N)) :
    ∃ (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (X : SubfieldActSubgroupZModModulesData m Ω κ) (φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ),
      ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = ζ N := by
  obtain ⟨Ω, φ, hφ, a, x, mass, hx, move⟩ := SupportedEqSpanSingleSupportSingleTheory.existsSub_5
    (fun N => Subtype.ext (nIdentity_2 N.1)) (fun g g' N => Subtype.ext (mulIdentity_18 g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [moveEqBot] using h.bot
  classical
  let isOfFinOrderInProof_8 : subringInProof_5 p m → Ω.F := fun N => if hN : ModulesCondition N then x ⟨N, hN⟩ else 0
  have e₀ : ∀ N (hN : ModulesCondition N), isOfFinOrderInProof_8 N = x ⟨N, hN⟩ := fun N hN => dite_eq_left hN
  have e : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (isOfFinOrderInProof_8 N) = ζ N := fun N hN => by rw [e₀ N hN, hx]
  refine ⟨Ω, ⟨⟨a.toAction, a.rank_hom_app⟩, isOfFinOrderInProof_8, h.pull φ (hφ Unit) e mass, fun g N hN => ?_, fun g l j hj => ?_⟩,
    φ, hφ, e⟩
  · rw [e₀ N hN, e₀ _ (hN.valuationStrictBound g)]; exact move g _
  obtain ⟨o, topInProof, comapBound⟩ := zMod_10 l j hj
  have kl : FiniteMassSubmoduleSystem.SubAppCondition (φ.comp (a.hom g⁻¹)) := fun ι _ S => (hφ ι _).trans (a.rank_hom_app g⁻¹ ι S)
  have back : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration _ (kl Unit) (isOfFinOrderInProof_8 N) = ζ (valuationStrictBound g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.valuationStrictBound g⁻¹), e₀ N hN, e₀ _ (hN.valuationStrictBound g⁻¹), ← move g⁻¹ ⟨N, hN⟩]
    rfl
  have algebraMapInProof_147 : ∀ i, valuationStrictBound g⁻¹ (isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) i) = isHomogeneousMemAlgebraMap (ResidueGeometry.column 1 l) i := fun i => by
    rw [spanIdentityImageSingletonEq, ← inv_mul_cancel g]; rfl
  have hg : ∀ i, ModulesCondition (isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) i) := fun _ => submoduleSpanInProof_15 (Set.toFinite _)
  refine ⟨M, _, kl, o, by rw [back _ (hg j), algebraMapInProof_147]; exact topInProof, fun N hN => ?_⟩
  have hN' : ModulesCondition N := hN.elim (fun ⟨i, _, hi⟩ => hi ▸ hg i) FinrankIdentityCondition.inlInr_11
  rw [back _ (hg j), back _ hN', algebraMapInProof_147]
  refine comapBound _ (hN.imp (fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [e, algebraMapInProof_147]⟩) fun h => ?_)
  simpa only [inv_mul_cancel] using h.valuationStrictBound g⁻¹

variable [NeZero p] {W : ResidueGaussianGeometry p} (c : Core W) {n : ℕ}

def backInProof (ζ : Ultralimits.BotStepLinesCases c.W' n) : Ultralimits.BotStepLinesCases W n := fun E a => c.evalEqZero_2 (ζ E a)

omit [NeZero p] in
private theorem labIdentity_26 (l : ℝ≥0) {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) :
    c.evalEqZero_2 (Ultralimits.lab c.W' l Z) = Ultralimits.lab W l Z := by
  rw [Ultralimits.lab, c.isometryDistEqEq]
  exact congrArg (l • ·) (c.rangeStepEq h)

omit [NeZero p] in
private theorem coneIdentity_21 {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleSystem.Hom c.W'.M.toSubmoduleSystem}
    (h : FiniteMassSubmoduleSystem.SubAppCondition φ) (x : Ω.F) :
    FiniteMassSubmoduleSystem.mapFiltration (c.φ.comp φ) (h.comp c.logLeNatAbs Unit) x = c.evalEqZero_2 (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) x) := rfl

theorem smulGram {ζ : Ultralimits.BotStepLinesCases c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : Ultralimits.SubmoduleZModSmulOnePointData ζ κ κ₁ l) :
    Ultralimits.SubmoduleZModSmulOnePointData (backInProof c ζ) κ κ₁ l where
  add E a b hE := by simp only [backInProof, h.add E a b hE, c.coneIdentityMatrixEq]
  smul E t a hE := by simp only [backInProof, h.smul E t a hE, c.isometryDistEqEq]
  gram E a b hE := by simp only [backInProof, (c.isometryDistEqEq_2 _ _).1, h.gram E a b hE]
  sub E i a hE ha := by simp only [backInProof, h.sub E i a hE ha]
  zMod_5 E a g hE := by simp only [backInProof, ← c.submoduleLocEq, h.zMod_5 E a g hE]
  mvPolynomialDvdAeval E a α γ β χ ne hβ hE hl := by simp only [backInProof, h.mvPolynomialDvdAeval E a α γ β χ ne hβ hE hl]
  submoduleZMod_22 E Z f a hE hZImpl ha := by
    simp only [backInProof, ← labIdentity_26 c l hZImpl.2.1, ← c.coneIdentityMatrixEq, h.submoduleZMod_22 E Z f a hE hZImpl ha]
  mod E E' a hE hEImpl := by simpa only [backInProof, c.isometryInProof.dist_eq] using h.mod E E' a hE hEImpl
  submoduleZMod_45 E Z a hE hZImpl := by
    show conePairing (c.evalEqZero_2 _) _ = _
    rw [← labIdentity_26 c 1 (hZImpl.1.evalEqZero hZImpl.2.1), (c.isometryDistEqEq_2 _ _).1]
    exact h.submoduleZMod_45 E Z a hE hZImpl
  yMembership E a _ := (c.rangeIff_10 _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE hZImpl hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.iffRangeIffDense.1 hy
    obtain ⟨x', hx', rfl⟩ := c.iffRangeIffDense.1 hy'
    simpa only [backInProof, ← c.coneIdentityMatrixEq, c.isometryInProof.dist_eq] using h.prod E Z a b x x' hE hZImpl hx hx'
  mean E a hE := by simp only [backInProof, (c.submoduleLocEq_2 _).2, h.mean E a hE]
  tail E a A hE := by
    simp only [backInProof, ← c.submoduleLocEq_3, c.isometryInProof.dist_eq, (c.isometryDistEqEq_2 (ζ E a) (ζ E a)).2]
    exact h.tail E a A hE

private def supportIdentityHN {ζ : Ultralimits.BotStepLinesCases c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ}
    {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)} (b : SubmoduleZModSubfieldModulesData ζ κ j E) : SubmoduleZModSubfieldModulesData (backInProof c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  logLeNatAbs β := (b.logLeNatAbs β).comp c.logLeNatAbs
  supportIdentity β β' N N' ne hN hN' := by
    rw [coneIdentity_21 c (b.logLeNatAbs β), coneIdentity_21 c (b.logLeNatAbs β'), (c.isometryDistEqEq_2 _ _).1]
    exact b.supportIdentity β β' N N' ne hN hN'
  zMod_27 β y i hi := congrArg c.evalEqZero_2 (b.zMod_27 β y i hi)
  pairInProof β i hi := congrArg c.evalEqZero_2 (b.pairInProof β i hi)

theorem ValuationSubringMvPolynomial.evalEqZero_2 {ζ : Ultralimits.BotStepLinesCases c.W' n} {κ : ℝ} (h : ValuationSubringMvPolynomial ζ κ) : ValuationSubringMvPolynomial (backInProof c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, hz⟩ := h.zeta; ⟨κ₁, l, smulGram c hz⟩
  normal E a hE := by
    show SubMatrixLowRelEqCases (c.evalEqZero_2 (ζ E a))
    rw [SubMatrixLowRelEqCases, (c.submoduleLocEq_2 _).1, (c.isometryDistEqEq_2 (ζ E a) (ζ E a)).2]
    exact h.normal E a hE
  blocks j E hj hE := let ⟨b⟩ := h.blocks j E hj hE; ⟨supportIdentityHN c b⟩

end ArithmeticProofFramework.PrimePowerModules
