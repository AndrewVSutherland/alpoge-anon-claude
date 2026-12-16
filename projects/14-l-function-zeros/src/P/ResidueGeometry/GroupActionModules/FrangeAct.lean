module

public import P.ResidueGeometry.AdaptedBases.PrimeZModWittVectorStabData
public import P.CellFunctionalCalculus.CellStabilisers.TorCell
import P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
import P.ResidueGeometry.AdaptedBases.SupportedEqSpanSingleCodisjointIff
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.FEqSubMembership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry

section Modules
variable {p m : ℕ}
abbrev aevalIdentity_2 (v : VectorModPow p m) : subringInProof_5 p m := Submodule.span _ {v}
def subringInProof_44 (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : subringInProof_5 p m := Finsupp.supported _ _ {l | k l = c}
def SubringSubmoduleSubfieldCondition (g : stableGLModPow p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, valuationStrictBound g (subringInProof_44 p m k c) = subringInProof_44 p m k' c
def ConstantHAbcStatementCondition (k : ℕ →₀ ℤ) (N : subringInProof_5 p m) : Prop := N = ⨆ c, N ⊓ subringInProof_44 p m k c
def submoduleSubfieldZMod (a : ℕ) (u : VectorModPow p m) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem eraseIdentity_3 (a : ℕ) (u v : VectorModPow p m) : submoduleSubfieldZMod a u v = v + v a • u.erase a := rfl
theorem vIdentity_21 (a : ℕ) (u v : VectorModPow p m) : submoduleSubfieldZMod a (-u) (submoduleSubfieldZMod a u v) = v := by
  simp [eraseIdentity_3, Finsupp.erase_neg]
def submoduleInProof_42 (a : ℕ) (u : VectorModPow p m) : stableGLModPow p m :=
  ⟨{ submoduleSubfieldZMod a u with
      invFun := submoduleSubfieldZMod a (-u), left_inv := vIdentity_21 a u,
      right_inv := fun v => by simpa using vIdentity_21 a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change submoduleSubfieldZMod a u _ = _
      simp [eraseIdentity_3, Finsupp.single_eq_of_ne hl.ne]⟩
theorem submoduleEqErase (a : ℕ) (u v : VectorModPow p m) : (submoduleInProof_42 a u).1 v = v + v a • u.erase a := rfl
theorem submoduleIdentity_21 (a : ℕ) (u u' : VectorModPow p m) : submoduleInProof_42 a (u + u') = submoduleInProof_42 a u * submoduleInProof_42 a u' :=
  Subtype.ext <| LinearEquiv.ext fun v => by
    simp [submoduleEqErase, Finsupp.erase_add, smul_add]; abel
theorem submoduleEqZ (a : ℕ) : submoduleInProof_42 a (0 : VectorModPow p m) = 1 :=
  Subtype.ext <| LinearEquiv.ext fun v => by simp [submoduleEqErase]
theorem subgroupZModIff {a : ℕ} {v : VectorModPow p m} : v ∈ hyp (1 : stableGLModPow p m) a ↔ v a = 0 :=
  SupportedIUnionMemFrangeTheory.subgroupZModIff_2
def continuousLinearMapProj (a : ℕ) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
  LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def primrecGtUnpair_2 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : subringInProof_5 p m :=
  aevalIdentity_2 (p ^ i • (basisVec a + s • basisVec b)) ⊔ aevalIdentity_2 (p ^ (i + 1) • basisVec b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

namespace SubfieldActSubgroupZModModulesData
def a : stableGLModPow p m →* subgroupInProof_17 (Ω.Sub Unit) := subgroupSub_2 X.act
theorem zModSubfieldEq (g : stableGLModPow p m) {N : subringInProof_5 p m} (h : ModulesCondition N) : X.a g • X.ζ N = X.ζ (valuationStrictBound g N) :=
  X.zMod_5 g N h
def subfieldInProof_8 (g : stableGLModPow p m) (N : MatrixZModCondition Ω) : MatrixZModCondition Ω := N.map (X.act.coneStep g)
theorem torEqSubfield (g : stableGLModPow p m) (N : MatrixZModCondition Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.a g * subgroupSub (N.tor p D t) = subgroupSub ((X.subfieldInProof_8 g N).tor p D t) * X.a g :=
  (subgroupSubIdentity _ g _).trans (congrArg (subgroupSub · * X.a g) (Units.ext (N.measurableIdCellIdentityEq _ _)))
theorem subfieldGt {g : stableGLModPow p m} {N : MatrixZModCondition Ω} {y : ℕ → ι → Ω.F} (h : AtTopOfForallCondition N p y) :
    AtTopOfForallCondition (X.subfieldInProof_8 g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (MatrixZModCondition.TorCondition.isHomogeneousIff_2 _).2 (hD i)
theorem bGtTop {A A' : subringInProof_5 p m} (hA : A.FG) (hA' : AtTopCondition_4 A') (h : IsCompl A A') :
    L2Filtration.IsOpposite (X.ζ A) (X.ζ A') :=
  X.bGt.topInProof (.inl hA) (.inr hA') h
def oneLtLog {A A' : subringInProof_5 p m} (hA : A.FG) (hA' : AtTopCondition_4 A') (h : IsCompl A A') : MatrixZModCondition Ω :=
  ⟨_, _, X.bGtTop hA hA' h⟩
theorem hAInProof {A A' N : subringInProof_5 p m} (hA : A.FG) (hA' : AtTopCondition_4 A') (h : IsCompl A A') (hN : ModulesCondition N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.oneLtLog hA hA' h).DifferentiableOnIccCondition (X.ζ N) :=
  X.bGt.comapBound hA hA' h hN e
theorem aevalIdentityIdentity_11 {N N' : subringInProof_5 p m} (h : ModulesCondition N) (h' : ModulesCondition N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' :=
  (X.bGt.modHNEq h h' d).symm
private theorem aevalIdentityIdentity_61 {a : ℕ} {v w : VectorModPow p m} (hvImpl : v a = 1) (hw : w a = 1) :
    (X.ζ (aevalIdentity_2 v)).rankMeasure = (X.ζ (aevalIdentity_2 w)).rankMeasure :=
  (X.bGtTop (Submodule.fg_span_singleton v) (SupportedIUnionMemFrangeTheory.subgroupZMod_11 a)
    (SupportedIUnionMemFrangeTheory.isComplSubmodule hvImpl)).symm.castGtNeSec.trans
    (X.bGtTop (Submodule.fg_span_singleton w) (SupportedIUnionMemFrangeTheory.subgroupZMod_11 a)
      (SupportedIUnionMemFrangeTheory.isComplSubmodule hw)).symm.castGtNeSec.symm
theorem aevalIdentityIdentity_27 {a : ℕ} {v : VectorModPow p m} (h : v a = 1) : (X.ζ (aevalIdentity_2 v)).rankMeasure = (X.ζ (aevalIdentity_2 (basisVec 0))).rankMeasure := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact X.aevalIdentityIdentity_61 h (by simp)
  exact (X.aevalIdentityIdentity_61 h (w := basisVec 0 + basisVec a) (by simp [Finsupp.single_apply, ha])).trans
    (X.aevalIdentityIdentity_61 (a := 0) (by simp [Finsupp.single_apply, ha, ha.symm]) (by simp))
theorem aevalIdentityEqZero_2 (c : ℝ) : (X.ζ (aevalIdentity_2 (basisVec 0))).rankMeasure {c} = 0 :=
  X.bGt.subInProof_2 (.inl (Submodule.fg_span_singleton _)) (fun h0 => by
    have e := X.bGt.powEqBot (N := aevalIdentity_2 (basisVec 0)) (Submodule.fg_span_singleton _)
    have l : logbToAddSubgroup (isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1)) ⊥ = _ := botEqI (finrankIdentity_4 1 0) le_rfl
    simp [isHomogeneousMemAlgebraMap] at l
    simp [h0, l] at e
    exact e.elim X.bGt.pos.ne' (by positivity)) c
theorem cellIff : ∃ C : MeasurableSpaceMeasureFinCellData (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (aevalIdentity_2 (basisVec l))).step c ∧
      C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c := by
  obtain ⟨C, h, -⟩ := (X.bGt.spanGt_3 1).cellIff
  exact ⟨C, h⟩
def C : MeasurableSpaceMeasureFinCellData (ℕ → ℝ) (Ω.Sub Unit) := X.cellIff.choose
def _root_.ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem cellEqAevalIdentity (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (aevalIdentity_2 (basisVec l))).step c :=
  (X.cellIff.choose_spec l c).1
private theorem cellEqStep_2 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.cellIff.choose_spec l c).2
private theorem measurablePiApplyMemLpGt (a : ℕ) : SubMeasurableMemCellData X.C fun x => x a :=
  ⟨measurable_pi_apply a, MeasurableSetIciMeasureRealComplTheory.memLpInProof_3 _ (measurable_pi_apply a) (X.cellEqAevalIdentity a)⟩
private theorem lEqZero : natDegreeNeEval 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem matrixIdentity_396 (a : ℕ) : natDegreeNeEval (Finsupp.single a 1) = fun x => x a :=
  funext fun x => by simp [natDegreeNeEval]
private theorem addEqBox (k k' : ℕ →₀ ℤ) : natDegreeNeEval (k + k') = natDegreeNeEval k + natDegreeNeEval k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) fun _ _ _ => by push_cast; ring
private theorem smulApplyAddApplyEq (c : ℤ) (k : ℕ →₀ ℤ) : natDegreeNeEval (c • k) = fun x => c * natDegreeNeEval k x :=
  funext fun x => by simp [natDegreeNeEval, Finsupp.sum_smul_index, Finsupp.mul_sum, mul_assoc]
private theorem measurableSumMeasurablePiApplyEq (k : ℕ →₀ ℤ) : natDegreeNeEval (-k) = -natDegreeNeEval k :=
  funext fun x => by simp [natDegreeNeEval, Finsupp.sum_neg_index, Finsupp.sum]
theorem measurableSumMeasurablePiApply (k : ℕ →₀ ℤ) : SubMeasurableMemCellData X.C (natDegreeNeEval k) := by
  induction k using Finsupp.induction_linear with
  | zero => rw [lEqZero]; exact ⟨measurable_zero, .zero⟩
  | add k k' h h' => rw [addEqBox]; exact h.add h'
  | single a c =>
    rw [← Finsupp.smul_single_one, smulApplyAddApplyEq]; exact (matrixIdentity_396 a ▸ X.measurablePiApplyMemLpGt a).mul c
def powBoundInProof_16 (k : ℕ →₀ ℤ) : MatrixZModCondition Ω := subMembershipMem (X.measurableSumMeasurablePiApply k)
def nlImpl (a : ℕ) : MatrixZModCondition Ω := X.powBoundInProof_16 (Finsupp.single a 1)
private theorem powBoundIdentity_6 {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : natDegreeNeEval k = f)
    (hf : SubMeasurableMemCellData X.C f) : X.powBoundInProof_16 k = subMembershipMem hf := by
  subst e; rfl
private theorem submoduleIdentity_134 (a : ℕ) :
    X.nlImpl a = X.oneLtLog (Submodule.fg_span_singleton (basisVec a)) (SupportedIUnionMemFrangeTheory.subgroupZMod_11 a)
      (SupportedIUnionMemFrangeTheory.isComplSubmodule (by simp)) :=
  (X.powBoundIdentity_6 (matrixIdentity_396 a) (X.measurablePiApplyMemLpGt a)).trans (nIdentity_8 _ (X.cellEqAevalIdentity a) (X.cellEqStep_2 a))
private theorem powBoundIdentity_9 (k k' : ℕ →₀ ℤ) :
    (X.powBoundInProof_16 (k + k')).up = (X.powBoundInProof_16 k).up ⊞₂ (X.powBoundInProof_16 k').up ∧
      (X.powBoundInProof_16 (k + k')).totalDegreeIffEval = (X.powBoundInProof_16 k).totalDegreeIffEval ⊞₂ (X.powBoundInProof_16 k').totalDegreeIffEval := by
  have h : (X.measurableSumMeasurablePiApply (k + k')).mem.toLp _ =
      (X.measurableSumMeasurablePiApply k).mem.toLp _ + (X.measurableSumMeasurablePiApply k').mem.toLp _ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, addEqBox]
  exact ⟨(congrArg X.C.subMembership h).trans (X.C.subMembershipIdentity _ _),
    (congrArg (X.C.subMembership <| - ·) h).trans ((congrArg X.C.subMembership (neg_add _ _)).trans (X.C.subMembershipIdentity _ _))⟩
private theorem powBoundIdentity_5 : (X.powBoundInProof_16 0).up = 0 ∧ (X.powBoundInProof_16 0).totalDegreeIffEval = 0 := by
  have h : (X.measurableSumMeasurablePiApply 0).mem.toLp _ = 0 :=
    Lp.eq_zero_iff_ae_eq_zero.2 ((MemLp.coeFn_toLp _).trans (by rw [lEqZero]))
  exact ⟨(congrArg X.C.subMembership h).trans X.C.subMembershipEqZero,
    (congrArg (X.C.subMembership <| - ·) h).trans ((congrArg X.C.subMembership neg_zero).trans X.C.subMembershipEqZero)⟩
theorem aevalIdentityIdentity_2 (a : ℕ) : (X.nlImpl a).up = X.ζ (aevalIdentity_2 (basisVec a)) := congrArg MatrixZModCondition.up (X.submoduleIdentity_134 a)
theorem submoduleIdentityPowBoundEq (a : ℕ) : (X.nlImpl a).totalDegreeIffEval = X.ζ (hyp 1 a) := congrArg MatrixZModCondition.totalDegreeIffEval (X.submoduleIdentity_134 a)
private theorem powBoundIdentity_10 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.powBoundInProof_16 k).up = X.ζ (SupportedIUnionMemFrangeTheory.co p m s) ∧
      (X.powBoundInProof_16 k).totalDegreeIffEval = X.ζ (SupportedIUnionMemFrangeTheory.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext fun l => by simp [hk]
    simp [X.powBoundIdentity_5, X.bGt.bot, X.bGt.top]
  | insert a s ha ih =>
    obtain ⟨u, d⟩ := ih (k := k - Finsupp.single a 1) fun l => by
      simp [hk, Finsupp.single_apply]; split_ifs <;> simp_all
    have w := X.powBoundIdentity_9 (k - Finsupp.single a 1) (Finsupp.single a 1)
    have cd :
        Codisjoint (SupportedIUnionMemFrangeTheory.co p m (s : Set ℕ)ᶜ) (SupportedIUnionMemFrangeTheory.co p m {a}ᶜ) := by
      rw [codisjoint_iff, ← Finsupp.supported_union, ← Set.compl_inter,
        Set.inter_singleton_eq_empty.2 ha, Set.compl_empty, Finsupp.supported_univ]
    rw [sub_add_cancel, u, d, show X.powBoundInProof_16 (Finsupp.single a 1) = X.nlImpl a from rfl, aevalIdentityIdentity_2, submoduleIdentityPowBoundEq, aevalIdentity_2,
      SupportedIUnionMemFrangeTheory.submoduleIdentity_68, SupportedIUnionMemFrangeTheory.subgroupZModEqFinsupp,
      X.bGt.modHNEq (.inl (SupportedIUnionMemFrangeTheory.finsuppSupportedEqSpanSingle s))
        (.inl (by simpa using SupportedIUnionMemFrangeTheory.finsuppSupportedEqSpanSingle {a}))
        (Finsupp.disjoint_supported_supported (Set.disjoint_singleton_right.2 ha)),
      X.bGt.modHNEq_2 (.inr (SupportedIUnionMemFrangeTheory.cofiniteEqAtTopSubset (by simp)))
        (.inr (SupportedIUnionMemFrangeTheory.cofiniteEqAtTopSubset (by simp))) cd,
      ← Finsupp.supported_union, ← Finsupp.supported_inter, ← Set.compl_union, Set.union_singleton,
      ← Finset.coe_insert] at w
    exact w
theorem powBoundEqSubring (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.powBoundInProof_16 k).up = X.ζ (subringInProof_44 p m k 1) ∧ (X.powBoundInProof_16 k).totalDegreeIffEval = X.ζ (subringInProof_44 p m k 0) := by
  have e1 : {l | k l = 1} = (s : Set ℕ) := by ext l; by_cases l ∈ s <;> simp [hk, *]
  have e0 : {l | k l = 0} = (s : Set ℕ)ᶜ := by ext l; by_cases l ∈ s <;> simp [hk, *]
  rw [subringInProof_44, subringInProof_44, e1, e0]
  exact X.powBoundIdentity_10 s hk
theorem mvPolynomialIdentity_33 : X.mvPolynomialInProof_3 0 = X.nlImpl 0 := by
  rw [submoduleIdentity_134]; exact MatrixZModCondition.ext (by simp [SubfieldActSubgroupZModModulesData.mvPolynomialInProof_3, SubfieldActSubgroupZModModulesData.oneLtLog]) rfl
theorem powBoundIdentity (k : ℕ →₀ ℤ) : X.powBoundInProof_16 (-k) = (X.powBoundInProof_16 k).existsCharZeroIsAlgClosed := by
  have h : (X.measurableSumMeasurablePiApply (-k)).mem.toLp _ = -(X.measurableSumMeasurablePiApply k).mem.toLp _ := by
    rw [← MemLp.toLp_neg, MemLp.toLp_eq_toLp_iff, measurableSumMeasurablePiApplyEq]
  exact MatrixZModCondition.ext (congrArg X.C.subMembership h)
    ((congrArg (X.C.subMembership <| - ·) h).trans (congrArg X.C.subMembership (neg_neg _)))
theorem powBoundInProof_86 (k k' : ℕ →₀ ℤ) : (X.powBoundInProof_16 k).DifferentiableOnIccCondition (X.powBoundInProof_16 k').up ∧ (X.powBoundInProof_16 k).DifferentiableOnIccCondition (X.powBoundInProof_16 k').totalDegreeIffEval :=
  ⟨X.C.subMembership_11 _ _, X.C.subMembership_11 _ _⟩
private theorem powBoundIdentity_11 (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((SupportedIUnionMemFrangeTheory.co p m {l | k l = c}).FG ∧ AtTopCondition_4 (SupportedIUnionMemFrangeTheory.co p m {l | k l = c}ᶜ)) ∧
    (X.powBoundInProof_16 (SupportedIUnionMemFrangeTheory.adjoinEqTop k c)).up = X.ζ (SupportedIUnionMemFrangeTheory.co p m {l | k l = c}) ∧
      (X.powBoundInProof_16 (SupportedIUnionMemFrangeTheory.adjoinEqTop k c)).totalDegreeIffEval = X.ζ (SupportedIUnionMemFrangeTheory.co p m {l | k l = c}ᶜ) := by
  have fin : {l | k l = c}.Finite :=
    k.finite_support.subset fun l (h : k l = c) => Function.mem_support.2 (h ▸ hc)
  obtain ⟨u, d⟩ := X.powBoundIdentity_10 fin.toFinset (k := SupportedIUnionMemFrangeTheory.adjoinEqTop k c) fun l => by
    simp [SupportedIUnionMemFrangeTheory.finsuppMapRangeApplyEq k hc]
  rw [fin.coe_toFinset] at u d
  exact ⟨⟨fin.coe_toFinset ▸ SupportedIUnionMemFrangeTheory.finsuppSupportedEqSpanSingle _,
    SupportedIUnionMemFrangeTheory.cofiniteEqAtTopSubset (by simpa using fin)⟩, u, d⟩
private def addSubgroupInProof_40 (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.powBoundInProof_16 k).DifferentiableOnIccCondition z}
  zero_mem' := by
    change L2Filtration.PairingsCancelOnSteps _ _ z
    rw [X.powBoundIdentity_5.1, X.powBoundIdentity_5.2]
    exact fun a => by simp [L2Filtration.PairingsCancelAt]
  add_mem' {k k'} h h' := by
    change L2Filtration.PairingsCancelOnSteps _ _ z
    rw [(X.powBoundIdentity_9 k k').1, (X.powBoundIdentity_9 k k').2]
    exact (X.powBoundInProof_16 k').topInProof.boxHz (X.powBoundInProof_16 k).topInProof (X.powBoundInProof_86 k' k).1 (X.powBoundInProof_86 k' k).2 h' h
  neg_mem' {k} h := by
    change (X.powBoundInProof_16 (-k)).DifferentiableOnIccCondition z
    rw [powBoundIdentity]
    exact L2Filtration.PairingsCancelOnSteps.symm h
theorem powBoundInProof_24 {k : ℕ →₀ ℤ} {N : subringInProof_5 p m} (h : ModulesCondition N) (e : ConstantHAbcStatementCondition k N) :
    (X.powBoundInProof_16 k).DifferentiableOnIccCondition (X.ζ N) := by
  have mem : ∀ c, SupportedIUnionMemFrangeTheory.adjoinEqTop k c ∈ X.addSubgroupInProof_40 (X.ζ N) := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [SupportedIUnionMemFrangeTheory.valueEqZero_113]; exact zero_mem _
    obtain ⟨⟨fg, cof⟩, u, d⟩ := X.powBoundIdentity_11 k hc
    change L2Filtration.PairingsCancelOnSteps (X.powBoundInProof_16 _).up (X.powBoundInProof_16 _).totalDegreeIffEval _
    rw [u, d]
    exact X.bGt.comapBound fg cof (SupportedIUnionMemFrangeTheory.isComplInProof_2 _) h
      (SupportedIUnionMemFrangeTheory.nIdentity_14 e c)
  rw [← SupportedIUnionMemFrangeTheory.sumEqCountP k subset_rfl]
  show _ ∈ X.addSubgroupInProof_40 (X.ζ N)
  exact sum_mem fun c _ => zsmul_mem (mem c) c
theorem powBoundInProof_116 (k k' : ℕ →₀ ℤ) (f : ℝ → PrimeFieldClosure p) : (X.powBoundInProof_16 k).CommuteIsHomogeneousCondition ((X.powBoundInProof_16 k').instMulIdentityCard f) :=
  MatrixZModCondition.topStabIff (X.powBoundInProof_86 k k').1 (X.powBoundInProof_86 k k').2 f
private def addSubgroupInProof_37 (g : stableGLModPow p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.subfieldInProof_8 g (X.powBoundInProof_16 q.1) = X.powBoundInProof_16 q.2}
  zero_mem' :=
    MatrixZModCondition.ext ((congrArg (X.act.linearMapIff g) X.powBoundIdentity_5.1).trans ((X.act.valueEqZero_66 g).trans X.powBoundIdentity_5.1.symm))
    ((congrArg (X.act.linearMapIff g) X.powBoundIdentity_5.2).trans ((X.act.valueEqZero_66 g).trans X.powBoundIdentity_5.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.subfieldInProof_8 g N = N' → X.act.linearMapIff g N.up = N'.up := congrArg MatrixZModCondition.up
    have totalDegreeIffEval : ∀ {N N'}, X.subfieldInProof_8 g N = N' → X.act.linearMapIff g N.totalDegreeIffEval = N'.totalDegreeIffEval := congrArg MatrixZModCondition.totalDegreeIffEval
    refine MatrixZModCondition.ext ?_ ?_
    · change X.act.linearMapIff g (X.powBoundInProof_16 (q.1 + q'.1)).up = (X.powBoundInProof_16 (q.2 + q'.2)).up
      rw [(X.powBoundIdentity_9 _ _).1, (X.powBoundIdentity_9 _ _).1, X.act.continuousContinuousEq, up h, up h']
    · change X.act.linearMapIff g (X.powBoundInProof_16 (q.1 + q'.1)).totalDegreeIffEval = (X.powBoundInProof_16 (q.2 + q'.2)).totalDegreeIffEval
      rw [(X.powBoundIdentity_9 _ _).2, (X.powBoundIdentity_9 _ _).2, X.act.continuousContinuousEq, totalDegreeIffEval h, totalDegreeIffEval h']
  neg_mem' {q} h := by
    change X.subfieldInProof_8 g (X.powBoundInProof_16 (-q.1)) = X.powBoundInProof_16 (-q.2)
    rw [powBoundIdentity, powBoundIdentity]
    exact congrArg MatrixZModCondition.existsCharZeroIsAlgClosed h
private theorem addSubgroupMembership_19 {g : stableGLModPow p m} {k k' : ℕ →₀ ℤ} (h : SubringSubmoduleSubfieldCondition g k k') (c : ℤ) :
    (SupportedIUnionMemFrangeTheory.adjoinEqTop k c, SupportedIUnionMemFrangeTheory.adjoinEqTop k' c) ∈ X.addSubgroupInProof_37 g := by
  show X.subfieldInProof_8 g _ = _
  rcases eq_or_ne c 0 with rfl | hc
  · rw [SupportedIUnionMemFrangeTheory.valueEqZero_113, SupportedIUnionMemFrangeTheory.valueEqZero_113]; exact (X.addSubgroupInProof_37 g).zero_mem
  obtain ⟨⟨f, cf⟩, u, d⟩ := X.powBoundIdentity_11 k hc
  obtain ⟨-, u', d'⟩ := X.powBoundIdentity_11 k' hc
  refine MatrixZModCondition.ext ?_ ?_
  · change X.act.linearMapIff g _ = _
    rw [u, u', X.zMod_5 g _ (.inl f)]
    exact congrArg X.ζ (h c)
  · change X.act.linearMapIff g _ = _
    rw [d, d', X.zMod_5 g _ (.inr cf), SupportedIUnionMemFrangeTheory.finsuppSupportedIUnionNe, SupportedIUnionMemFrangeTheory.finsuppSupportedIUnionNe]
    simp only [valuationStrictBound, Submodule.map_iSup]
    exact congrArg X.ζ (iSup_congr fun c' => h c')
theorem subfieldEqPowBound {g : stableGLModPow p m} {k k' : ℕ →₀ ℤ} (h : SubringSubmoduleSubfieldCondition g k k') : X.subfieldInProof_8 g (X.powBoundInProof_16 k) = X.powBoundInProof_16 k' := by
  have e : ((k, k') : _ × _) = ∑ c ∈ k.frange ∪ k'.frange,
      c • (SupportedIUnionMemFrangeTheory.adjoinEqTop k c, SupportedIUnionMemFrangeTheory.adjoinEqTop k' c) :=
    Prod.ext (by simp [Prod.fst_sum, SupportedIUnionMemFrangeTheory.sumEqCountP k Finset.subset_union_left])
      (by simp [Prod.snd_sum, SupportedIUnionMemFrangeTheory.sumEqCountP k' Finset.subset_union_right])
  have : (k, k') ∈ X.addSubgroupInProof_37 g := by
    rw [e]; exact sum_mem fun c _ => zsmul_mem (X.addSubgroupMembership_19 h c) c
  exact this
theorem subfieldEqMvPolynomial_2 {g : stableGLModPow p m} (h : valuationStrictBound g (hyp 1 0) = hyp 1 0) {u : VectorModPow p m}
    (hu : g.1 (basisVec 0) = basisVec 0 + u.erase 0) (v : VectorModPow p m) :
    X.subfieldInProof_8 g (X.mvPolynomialInProof_3 v) = X.mvPolynomialInProof_3 (u + g.1 (v.erase 0)) := by
  have m0 : (g.1 (v.erase 0)) 0 = 0 :=
    subgroupZModIff.1 (h ▸ (Submodule.mem_map_of_mem (subgroupZModIff.2 (by simp)) :
      g.1 (v.erase 0) ∈ valuationStrictBound g (hyp 1 0)))
  refine MatrixZModCondition.ext ?_ ((X.zMod_5 g _ (.inr (SupportedIUnionMemFrangeTheory.subgroupZMod_11 0))).trans (congrArg X.ζ h))
  show X.act.linearMapIff g (X.ζ (.span _ {_})) = X.ζ (.span _ {_})
  rw [X.zMod_5 g _ (.inl (Submodule.fg_span_singleton _)), valuationStrictBound, Submodule.map_span,
    Set.image_singleton]
  congr 3
  rw [LinearEquiv.coe_toLinearMap, map_add, hu, Finsupp.erase_add, add_assoc]
  congr 2
  ext l
  rcases eq_or_ne l 0 with rfl | hl <;> simp [*]
theorem mvPolynomialInProof_196 (v : VectorModPow p m) {N : subringInProof_5 p m} (h : ModulesCondition N) (hN : N ≤ hyp 1 0) :
    (X.mvPolynomialInProof_3 v).DifferentiableOnIccCondition (X.ζ N) :=
  X.bGt.comapBoundHA (Submodule.fg_span_singleton _) (SupportedIUnionMemFrangeTheory.subgroupZMod_11 0)
    (SupportedIUnionMemFrangeTheory.isComplSubmodule (by simp)) h (.inr hN)
variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem powBoundInProof_167 (h : AtTopOfForallCondition (X.powBoundInProof_16 k) p y) (h' : AtTopOfForallCondition (X.powBoundInProof_16 k') p y) : AtTopOfForallCondition (X.powBoundInProof_16 (k + k')) p y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD i =>
    X.powBoundIdentity_6 (addEqBox k k') ((X.measurableSumMeasurablePiApply k).add (X.measurableSumMeasurablePiApply k')) ▸ measurableFstMeasurableSnd _ _ (hD.1 i) (hD.2 i)⟩
theorem powBoundInProof_180 (h : AtTopOfForallCondition (X.powBoundInProof_16 k) p y) : AtTopOfForallCondition (X.powBoundInProof_16 (-k)) p y := X.powBoundIdentity k ▸ h.existsCharZeroIsAlgClosed
theorem powBoundGt (h : AtTopOfForallCondition (X.powBoundInProof_16 k) p y) (h' : AtTopOfForallCondition (X.powBoundInProof_16 k') p y) (t : ι → (PrimeFieldClosure p)ˣ) :
    AtTopCondition p (fun D i => subgroupSub ((X.powBoundInProof_16 (k + k')).tor p D (t i)) • y D i)
      fun D i => subgroupSub ((X.powBoundInProof_16 k).tor p D (t i) * (X.powBoundInProof_16 k').tor p D (t i)) • y D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD i =>
    X.powBoundIdentity_6 (addEqBox k k') ((X.measurableSumMeasurablePiApply k).add (X.measurableSumMeasurablePiApply k')) ▸
      torInProof _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem powBoundGtY {y : Ω.F} (e : ℕ)
    (h : AtTopOfForallCondition (X.powBoundInProof_16 ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : Unit) => y := by
  have he : natDegreeNeEval ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * natDegreeNeEval k x := by
    rw [smulApplyAddApplyEq]; push_cast; rfl
  obtain ⟨c, hc⟩ := h
  refine ⟨c * p ^ e, (((tendsto_sub_atTop_nat e).eventually hc).and (eventually_ge_atTop e)).mono
    fun D hD => ?_⟩
  rw [← Nat.sub_add_cancel hD.2]
  exact fun _ => powNeZeroMeasurableId _ (Fact.out : p.Prime).ne_zero e
    (X.powBoundIdentity_6 he ((X.measurableSumMeasurablePiApply k).mul _) ▸ hD.1 ())
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
