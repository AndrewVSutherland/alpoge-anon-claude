module
public import P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry FiniteMassSubmoduleSystem
variable {p m : ℕ} [Fact p.Prime] {Ω M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem)
  (h : ∀ A : Ω.Sub Unit, rank (M := M) (φ.app Unit A) = rank A)

theorem distEqEq (x : Ω.F) : radius (mapFiltration φ h x) = radius x := by
  rw [radius, radius, ← (isometryCone φ h).dist_eq x 0, FiniteMassSubmoduleSystem.coneEqZero]

theorem coneIff_2 {x : Ω.F} : SubMatrixLowRelEqCases (mapFiltration φ h x) ↔ SubMatrixLowRelEqCases x := by
  rw [SubMatrixLowRelEqCases, SubMatrixLowRelEqCases, FiniteMassSubmoduleSystem.coneIdentity_3, distEqEq]

theorem Cone.coneInProof {gen : Set Ω.F} {vEqAdd : Set M.F} (e : ∀ y ∈ gen, mapFiltration φ h y ∈ vEqAdd)
    {y : Ω.F} (hy : Cone gen y) : Cone vEqAdd (mapFiltration φ h y) := by
  induction hy with
  | gen hg => exact .gen (e _ hg)
  | zero => exact FiniteMassSubmoduleSystem.coneEqZero φ h ▸ .zero
  | box _ _ ih ih' => exact FiniteMassSubmoduleSystem.coneIdentity φ h _ _ ▸ .box ih ih'
  | smul c _ ih => exact FiniteMassSubmoduleSystem.coneIdentity_2 φ h c _ ▸ .smul c ih

theorem coneIdentity_45 (a b c : Ω.F) :
    (fun v => mapFiltration φ h (onePointZMod_8 a b c v)) = onePointZMod_8 (mapFiltration φ h a) (mapFiltration φ h b) (mapFiltration φ h c) := by
  ext1 v; unfold onePointZMod_8; split_ifs <;> rfl

theorem supportMonomialInjectiveEq {N : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → Ω.F}
    (e : submoduleInProof_34 p N (fun v => mapFiltration φ h (z v)) = submoduleInProof_34 p N fun v => mapFiltration φ h (z' v)) :
    submoduleInProof_34 p N z = submoduleInProof_34 p N z' := by
  refine BinaryForms.submonoidEnd.submonoidEndStepEq _ _ fun s => (isometryCone φ h).injective ?_
  simpa only [submoduleIdentity_2, appRangeCondition] using congrArg (BinaryForms.submonoidEnd.ringHomBound · s) e

omit [Fact p.Prime] in
theorem submoduleSpanInProof_15 {s : Set (VectorModPow p m)} (hs : s.Finite) : ModulesCondition (Submodule.span _ s : subringInProof_5 p m) :=
  Or.inl (Submodule.fg_def.2 ⟨s, hs, rfl⟩)

omit [Fact p.Prime] in
theorem subringInProof_248 (g : stableGLModPow p m) (s : ZMod (p ^ (m + 1))) : ModulesCondition (subringInProof_63 g s) :=
  submoduleSpanInProof_15 ((Set.finite_singleton _).insert _)

variable {κ : ℝ} {isOfFinOrderInProof_8 : subringInProof_5 p m → Ω.F} {ζ : subringInProof_5 p m → M.F}
  (e : ∀ N, ModulesCondition N → mapFiltration φ h (isOfFinOrderInProof_8 N) = ζ N)
include e

private theorem pullEqApprox {N : subringInProof_5 p m} (hN : ModulesCondition N) {y : Ω.F} (hy : ζ N = mapFiltration φ h y) :
    isOfFinOrderInProof_8 N = y :=
  (isometryCone φ h).injective ((e N hN).trans hy)

private theorem matrixIdentity_1183 {N N' : subringInProof_5 p m} (hN : ModulesCondition N) (hN' : ModulesCondition N') :
    conePairing (isOfFinOrderInProof_8 N) (isOfFinOrderInProof_8 N') = conePairing (ζ N) (ζ N') := by
  rw [← e N hN, ← e N' hN', FiniteMassSubmoduleSystem.matrixIdentity_43]

private theorem coneEqSubmodule_4 (s : Set (VectorModPow p m)) [Finite s] :
    mapFiltration φ h (isOfFinOrderInProof_8 (Submodule.span _ s)) = ζ (Submodule.span _ s) :=
  e _ (submoduleSpanInProof_15 (Set.toFinite s))

theorem SubfieldSubringMassModulesData.pull (mass : Ω.mass = M.mass) (z : SubfieldSubringMassModulesData m κ ζ) : SubfieldSubringMassModulesData m κ isOfFinOrderInProof_8 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := pullEqApprox φ h e (.inl Submodule.fg_bot) (z.bot.trans (FiniteMassSubmoduleSystem.coneEqZero φ h).symm)
  top := pullEqApprox φ h e (.inr ofForallFilterUpwards) (z.top.trans (FiniteMassSubmoduleSystem.coneEqZero φ h).symm)
  mod N N' hN hN' := (isometryCone φ h).injective <| by
    rw [FiniteMassSubmoduleSystem.coneIdentity, FiniteMassSubmoduleSystem.coneIdentity, e N hN, e N' hN', e _ (hN.submoduleEqTop hN'), e _ (hN.degreeOfLeN hN')]
    exact z.mod N N' hN hN'
  hMatrixEqBot N N' hN hN' := (matrixIdentity_1183 φ h e (.inl hN) (.inl hN')).trans (z.hMatrixEqBot N N' hN hN')
  matrixEqMul_10 N C hN hC := (matrixIdentity_1183 φ h e (.inl hN) (.inr hC)).trans (z.matrixEqMul_10 N C hN hC)
  matrixEqTop C C' hC hC' := (matrixIdentity_1183 φ h e (.inr hC) (.inr hC')).trans (z.matrixEqTop C C' hC hC')

theorem coneInProof_28 (g : stableGLModPow p m) {y : Ω.F} (hy : Cone (isOfFinOrderInProof_8 '' {N | ArithmeticCondition g N}) y) :
    Cone (ζ '' {N | ArithmeticCondition g N}) (mapFiltration φ h y) := by
  refine Cone.coneInProof φ h ?_ hy
  rintro _ ⟨N, hN, rfl⟩
  exact ⟨N, hN, (e N hN.inlInr_11).symm⟩

theorem SubfieldSubringFlatModulesData.pull (mass : Ω.mass = M.mass) (z : SubfieldSubringFlatModulesData m κ ζ) : SubfieldSubringFlatModulesData m κ isOfFinOrderInProof_8 where
  toSubfieldSubringMassModulesData := SubfieldSubringMassModulesData.pull φ h e mass z.toSubfieldSubringMassModulesData
  flat g :=
    { zero := .zero
      smul a _ := .smul a
      box _ hx _ := .box hx
      add _ hx _ hy _ hw := by
        simpa only [← FiniteMassSubmoduleSystem.coneIdentity, FiniteMassSubmoduleSystem.matrixIdentity_43] using (z.flat g).add _
          (coneInProof_28 φ h e g hx) _ (coneInProof_28 φ h e g hy) _ (coneInProof_28 φ h e g hw) }
  normal g y hy := (coneIff_2 φ h).1 (z.normal g _ (coneInProof_28 φ h e g hy))
  base g := supportMonomialInjectiveEq φ h <| by
    simpa only [coneIdentity_45, subringInProof_63, coneEqSubmodule_4 φ h e] using z.base g
  zMod_43 g s := (isometryCone φ h).injective <| by
    simpa only [← appRangeCondition, coneIdentity_45, FiniteMassSubmoduleSystem.coneIdentity, subringInProof_63, coneEqSubmodule_4 φ h e] using
      z.zMod_43 g s

end ArithmeticProofFramework.PrimePowerModules
