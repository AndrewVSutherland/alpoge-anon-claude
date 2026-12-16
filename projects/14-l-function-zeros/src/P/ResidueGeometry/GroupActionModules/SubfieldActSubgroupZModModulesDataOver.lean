module

public import P.ResidueGeometry.GroupActionModules.FrangeAct
import P.ResidueGeometry.GroupActionModules.AevalIdentitySubmoduleSubfield

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

namespace SubfieldActSubgroupZModModulesData
def Over (𝒩 : Set (subringInProof_5 p m)) (x : Ω.F) : Prop :=
  ∀ (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem) (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (n : MatrixZModCondition M),
    (∀ N ∈ 𝒩, n.DifferentiableOnIccCondition (isHomogeneousInProof h (X.ζ N))) → n.DifferentiableOnIccCondition (isHomogeneousInProof h x)
def SubfieldIsHomogeneousCondition (𝒩 : Set (subringInProof_5 p m)) (φ : mvPolynomialMatrix Ω) : Prop :=
  ∀ (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem) (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (n : MatrixZModCondition M),
    (∀ N ∈ 𝒩, n.DifferentiableOnIccCondition (isHomogeneousInProof h (X.ζ N))) → n.CommuteIsHomogeneousCondition (appIdentitySub Φ φ)
variable {X} {𝒩 subringInProof_515 : Set (subringInProof_5 p m)} {x y : Ω.F} {φ ψ : mvPolynomialMatrix Ω} {c : ℝ}
theorem Over.zeta {N : subringInProof_5 p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hN => hN N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ hΦ n hN => by
  rw [isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity]; exact n.topInProof.stepInProof (h M Φ hΦ n hN) (h' M Φ hΦ n hN)
theorem Over.aevalIff : X.Over 𝒩 0 := fun _ Φ hΦ n _ => by
  rw [isHomogeneousInProof, FiniteMassSubmoduleSystem.coneEqZero, ← RadialMetricAction.valueEqZero_3 n.up]; exact n.topInProof.smulStep n.topInProof.constSmul 0
theorem Over.mvPolynomialIdentity {u : (mvPolynomialMatrix Ω)ˣ} (hu : X.SubfieldIsHomogeneousCondition 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (subgroupSub u • x) :=
  fun M Φ hΦ n hN => by rw [isHomogeneousEqSubgroupSub]; exact (hu M Φ hΦ n hN).comapBound (h M Φ hΦ n hN)
theorem SubfieldIsHomogeneousCondition.ackMembership : X.SubfieldIsHomogeneousCondition 𝒩 1 := fun _ _ _ _ _ _ => by rw [map_one]; exact .one_right _
theorem SubfieldIsHomogeneousCondition.mul (h : X.SubfieldIsHomogeneousCondition 𝒩 φ) (h' : X.SubfieldIsHomogeneousCondition 𝒩 ψ) : X.SubfieldIsHomogeneousCondition 𝒩 (φ * ψ) :=
  fun M Φ hΦ n hN => by rw [map_mul]; exact (h M Φ hΦ n hN).mul (h' M Φ hΦ n hN)
theorem SubfieldIsHomogeneousCondition.fderivIdentity {u : (mvPolynomialMatrix Ω)ˣ} (h : X.SubfieldIsHomogeneousCondition 𝒩 u.1) : X.SubfieldIsHomogeneousCondition 𝒩 u⁻¹.1 :=
  fun M Φ hΦ n hN => MatrixZModCondition.CommuteIsHomogeneousCondition.fderivIdentity (u := Units.map (appIdentitySub Φ).toMonoidHom u) (h M Φ hΦ n hN)
theorem SubfieldIsHomogeneousCondition.instMulIdentityCard {N : MatrixZModCondition Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.totalDegreeIffEval) (f : ℝ → PrimeFieldClosure p) :
    X.SubfieldIsHomogeneousCondition 𝒩 (N.instMulIdentityCard f) := fun M Φ hΦ n hN => by
  rw [N.measurableIdCellIdentityEq hΦ]; exact MatrixZModCondition.topStabIff (m := N.map hΦ) (h M Φ hΦ n hN) (h' M Φ hΦ n hN) f
private theorem addIdentity_451 (k k' : ℕ →₀ ℤ) : (X.powBoundInProof_16 (k + k')).up = (X.powBoundInProof_16 k).up ⊞₂ (X.powBoundInProof_16 k').up := by
  have e : natDegreeNeEval (k + k') = natDegreeNeEval k + natDegreeNeEval k' :=
    funext fun _ => by simp [natDegreeNeEval, Finsupp.sum_add_index', add_mul]
  unfold SubfieldActSubgroupZModModulesData.powBoundInProof_16 subMembershipMem
  dsimp only
  rw [← MeasurableSpaceMeasureFinCellData.subMembershipIdentity, ← MemLp.toLp_add]
  exact congrArg _ (MemLp.toLp_congr _ _ (.of_forall (congrFun e)))
private theorem valueEqZero_703 : (X.powBoundInProof_16 0).up = 0 := by
  have e : natDegreeNeEval (0 : ℕ →₀ ℤ) = 0 := funext fun _ => by simp [natDegreeNeEval]
  unfold SubfieldActSubgroupZModModulesData.powBoundInProof_16 subMembershipMem
  dsimp only
  rw [MemLp.toLp_congr (X.measurableSumMeasurablePiApply 0).mem MemLp.zero (.of_forall (congrFun e)), MemLp.toLp_zero,
    MeasurableSpaceMeasureFinCellData.subMembershipEqZero]
private def addSubgroupInProof_42 (X : SubfieldActSubgroupZModModulesData m Ω κ) (𝒩 : Set (subringInProof_5 p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.powBoundInProof_16 k).up ∧ X.Over 𝒩 (X.powBoundInProof_16 (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, valueEqZero_703]; exact ⟨.aevalIff, .aevalIff⟩
  add_mem' h h' := by
    rw [Set.mem_ofPred_eq, neg_add, addIdentity_451, addIdentity_451]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem overInProof_18 {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → aevalIdentity_2 (basisVec l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.powBoundInProof_16 k).up ∧ X.Over 𝒩 (X.powBoundInProof_16 k).totalDegreeIffEval := by
  have hk : k ∈ addSubgroupInProof_42 X 𝒩 := by
    rw [← Finsupp.sum_single k]
    refine (addSubgroupInProof_42 X 𝒩).sum_mem fun l hl => ?_
    rw [← Finsupp.smul_single_one]
    obtain ⟨h1, h2⟩ := h l (Finsupp.mem_support_iff.1 hl)
    refine zsmul_mem (?_ : _ ∧ _) _
    rw [X.powBoundIdentity]
    show X.Over 𝒩 (X.nlImpl l).up ∧ X.Over 𝒩 (X.nlImpl l).totalDegreeIffEval
    rw [X.aevalIdentityIdentity_2, X.submoduleIdentityPowBoundEq]; exact ⟨.zeta h1, .zeta h2⟩
  exact ⟨hk.1, by simpa [X.powBoundIdentity, MatrixZModCondition.existsCharZeroIsAlgClosed] using hk.2⟩

private theorem isHomogeneousIdentity_8 (X : SubfieldActSubgroupZModModulesData m Ω κ) (g : stableGLModPow p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem) (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (n : MatrixZModCondition M),
      (∀ N ∈ {N | FinrankIdentityCondition g l N}, n.DifferentiableOnIccCondition (isHomogeneousInProof h (X.ζ N))) ∧
      ∀ {N : subringInProof_5 p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | FinrankIdentityCondition g l N} x →
        n.DifferentiableOnIccCondition (isHomogeneousInProof h (x ⊞₂ X.ζ N)) ∧
        isHomogeneousInProof h (x ⊞₂ X.ζ (N ⊔ isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j)) = isHomogeneousInProof h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, hΦ, o, topInProof, comapBound⟩ := X.zMod_10 g l j hj
  let n : MatrixZModCondition M := ⟨_, o, topInProof⟩
  have off : ∀ N ∈ {N | FinrankIdentityCondition g l N}, n.DifferentiableOnIccCondition (isHomogeneousInProof hΦ (X.ζ N)) := fun N hN => comapBound N (.inr hN)
  refine ⟨M, Φ, hΦ, n, off, fun {N x} hN hN' hx =>
    ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ hΦ n off, ?_⟩⟩
  rw [X.aevalIdentityIdentity_11 (.inl hN) (.inl (submoduleFgSpanSingleton _ _)) (SpanSingletonEqRangeMapComapEqSelfTheory.disjointInProof_6 hN' j)]
  simp only [isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity]
  exact (n.topInProof.elimShiftEq (hx M Φ hΦ n off) (off N (.inl ⟨hN, hN'⟩))).symm
section ratFuncSubmodule
variable {g : stableGLModPow p m} {l j : ℕ} (hj : j ≤ m + 1) {N : subringInProof_5 p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | FinrankIdentityCondition g l N} x) (hy : X.Over {N | FinrankIdentityCondition g l N} y)
include hj hN hN' hx hy
theorem hNTop
    (h : CondSuccCondition (x ⊞₂ X.ζ (N ⊔ isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j)) (y ⊞₂ X.ζ (N ⊔ isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j)) c) :
    CondSuccCondition (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, hΦ, n, -, e⟩ := isHomogeneousIdentity_8 X g l hj
  rw [← isHomogeneousIff hΦ, (e hN hN' hx).2, (e hN hN' hy).2] at h
  exact (isHomogeneousIff hΦ).1 (h.equivEqZero n.topInProof (e hN hN' hx).1 (e hN hN' hy).1)
theorem offHN (hφ : X.SubfieldIsHomogeneousCondition {N | FinrankIdentityCondition g l N} φ)
    (h : LocSubmoduleCondition_2 φ (x ⊞₂ X.ζ (N ⊔ isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j))
      (y ⊞₂ X.ζ (N ⊔ isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j)) c) :
    LocSubmoduleCondition_2 φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, hΦ, n, off, e⟩ := isHomogeneousIdentity_8 X g l hj
  rw [← isHomogeneousIff_3 hΦ, (e hN hN' hx).2, (e hN hN' hy).2] at h
  exact (isHomogeneousIff_3 hΦ).1
    (h.equivEqZero n.topInProof (e hN hN' hx).1 (e hN hN' hy).1 (MatrixZModCondition.stabIff.1 (hφ M Φ hΦ n off)).2)
end ratFuncSubmodule
theorem inductionOnEmpty (g : stableGLModPow p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | FinrankIdentityCondition g l N} x) (hy : ∀ l ∈ s, X.Over {N | FinrankIdentityCondition g l N} y)
    (h : CondSuccCondition (x ⊞₂ X.ζ (⨆ l ∈ s, isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) (j l)))
      (y ⊞₂ X.ζ (⨆ l ∈ s, isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) (j l))) c) :
    CondSuccCondition x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.bGt.bot] using h
  | insert l s hl ih =>
    have hl' := Finset.mem_insert_self l s
    have sub {P : ℕ → Prop} (hP : ∀ a ∈ insert l s, P a) : ∀ a ∈ s, P a :=
      fun a ha => hP a (Finset.mem_insert_of_mem ha)
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (sub hj) (sub hx) (sub hy) (hNTop (hj l hl') ?_ ?_ (hx l hl') (hy l hl') h)
    · exact Submodule.fg_biSup _ _ fun a _ => submoduleFgSpanSingleton _ _
    · exact iSup₂_le fun a ha =>
        (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentityBound_2 _ _).trans (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentityBound g fun e => hl (e ▸ ha))

variable (X) in
def SubringCondition_6 (k : ℕ →₀ ℤ) (B : subringInProof_5 p m) : Prop := AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : Unit) => X.ζ B
namespace SubringCondition_6
variable {k k' : ℕ →₀ ℤ} {B B' : subringInProof_5 p m}
theorem subringCondition_2 (h : ModulesCondition B) (e : ConstantHAbcStatementCondition k B) : X.SubringCondition_6 k B := AtTopOfForallCondition.zeroDivStab fun _ _ => X.powBoundInProof_24 h e
theorem add (h : X.SubringCondition_6 k B) (h' : X.SubringCondition_6 k' B) : X.SubringCondition_6 (k + k') B := powBoundInProof_167 h h'
theorem squareAlt (e : ℕ) (h : X.SubringCondition_6 ((p ^ e : ℤ) • k) B) : X.SubringCondition_6 k B := powBoundGtY e h
theorem map {g : stableGLModPow p m} (hg : SubringSubmoduleSubfieldCondition g k k') (hB : ModulesCondition B) (h : X.SubringCondition_6 k B) : X.SubringCondition_6 k' (valuationStrictBound g B) := by
  have existsMatrixFull := X.subfieldGt (g := g) h
  simp only [X.subfieldEqPowBound hg, X.zModSubfieldEq g hB] at existsMatrixFull
  exact existsMatrixFull
theorem submoduleEqTop (hB : ModulesCondition B) (hB' : ModulesCondition B') (d : Disjoint B B') (h : X.SubringCondition_6 k B) (h' : X.SubringCondition_6 k B') :
    X.SubringCondition_6 k (B ⊔ B') := by
  rw [SubringCondition_6, X.aevalIdentityIdentity_11 hB hB' d]; exact h.box h'
private theorem swap {A : subringInProof_5 p m} (n : MatrixZModCondition Ω) (hn : n.up = X.ζ A) (hA : ModulesCondition A) (hB : ModulesCondition B)
    (hB' : ModulesCondition B') (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (comapBound : n.DifferentiableOnIccCondition (X.ζ B'))
    (up : (X.powBoundInProof_16 k).DifferentiableOnIccCondition n.up)
    (mvPolynomialNeAeval : n.DifferentiableOnIccCondition (X.powBoundInProof_16 k).up ∧ n.DifferentiableOnIccCondition (X.powBoundInProof_16 k).totalDegreeIffEval) (h : X.SubringCondition_6 k B) : X.SubringCondition_6 k B' := by
  obtain ⟨c, hc⟩ := h.box (AtTopOfForallCondition.zeroDivStab fun _ _ => up)
  have e : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by
    rw [hn, X.bGt.mod _ _ hB hA, X.bGt.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => MatrixZModCondition.TorCondition.equivEqZero comapBound mvPolynomialNeAeval.1 mvPolynomialNeAeval.2 (e ▸ hD i)⟩
private theorem subringConditionErase {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ aevalIdentity_2 (basisVec a))
    (h : X.SubringCondition_6 k (B ⊔ B')) :
    X.SubringCondition_6 (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := SpanSingletonEqRangeMapComapEqSelfTheory.nIdentity_15 line
  have e : k + Finsupp.single a (-k a) = k.erase a := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := e ▸ h.add (subringCondition_2 (.inl (hB.sup (submoduleFgSpanSingleton _ _)))
    (SpanSingletonEqRangeMapComapEqSelfTheory.finsuppSingle_8 off line (-k a)))
  have w := overInProof_18 (X := X) (𝒩 := {N | FinrankIdentityCondition 1 a N}) (k := k.erase a) fun l hl =>
    SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentitySubmoduleSubfield fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf mapsToIdentity => ?_⟩
  simpa only [xIdentity] using offHN (g := 1) hj hB off .aevalIff .aevalIff (.instMulIdentityCard w.1 w.2 f)
    (by rw [xIdentity]; exact hD i f hf mapsToIdentity)
theorem proj (hB : B.FG) (a : ℕ) (h : X.SubringCondition_6 k B) : X.SubringCondition_6 (k.erase a) (B.map (continuousLinearMapProj a)) := by
  have line : (aevalIdentity_2 (basisVec a) : subringInProof_5 p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ aevalIdentity_2 (basisVec a)) ⊓ hyp 1 a).FG := leLowIff (hB.sup line) inf_le_left
  have adm : ModulesCondition ((B ⊔ aevalIdentity_2 (basisVec a)) ⊓ hyp 1 a ⊔ B ⊓ aevalIdentity_2 (basisVec a)) :=
    .inl (fg.sup (leLowIff hB inf_le_left))
  have hc := SpanSingletonEqRangeMapComapEqSelfTheory.isComplAevalIdentity (p := p) (m := m) a
  rw [SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentityIdentity_46]
  refine subringConditionErase fg inf_le_right (B' := B ⊓ aevalIdentity_2 (basisVec a)) inf_le_right ?_
  exact swap (X.nlImpl a) (X.aevalIdentityIdentity_2 a) (.inl line) (.inl hB) adm (SpanSingletonEqRangeMapComapEqSelfTheory.supAssocSupEqRightEq hc B)
    (SpanSingletonEqRangeMapComapEqSelfTheory.supCommSupInfAssocOfLeEq hc B)
    (X.powBoundInProof_24 adm (SpanSingletonEqRangeMapComapEqSelfTheory.finsuppSingle_8 inf_le_right inf_le_right 1)) (X.powBoundInProof_86 k _).1
    (X.powBoundInProof_86 _ k) h
theorem degreeOfLeN (hB : B.FG) (a : ℕ) (h : X.SubringCondition_6 k B) : X.SubringCondition_6 (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := leLowIff hB inf_le_left
  have adm : ModulesCondition (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ aevalIdentity_2 (basisVec a)) :=
    .inl (fg.sup (leLowIff (Submodule.fg_span_singleton _) inf_le_right))
  have hc := (SpanSingletonEqRangeMapComapEqSelfTheory.isComplAevalIdentity (p := p) (m := m) a).symm
  refine subringConditionErase fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ aevalIdentity_2 (basisVec a)) inf_le_right ?_
  refine swap (X.nlImpl a).existsCharZeroIsAlgClosed (X.submoduleIdentityPowBoundEq a) (.inr (filterUpwardsEventuallyNeAtTop 1 a)) (.inl hB) adm ?_ ?_
    (X.powBoundInProof_24 adm (SpanSingletonEqRangeMapComapEqSelfTheory.finsuppSingle_8 inf_le_right inf_le_right 1)).symm
    (X.powBoundInProof_86 k _).2
    ⟨(X.powBoundInProof_86 _ k).1.symm, (X.powBoundInProof_86 _ k).2.symm⟩ h
  all_goals rw [sup_comm (B ⊓ hyp 1 a)]
  exacts [SpanSingletonEqRangeMapComapEqSelfTheory.supAssocSupEqRightEq hc B, SpanSingletonEqRangeMapComapEqSelfTheory.supCommSupInfAssocOfLeEq hc B]
theorem evalEqZero_3 (h : X.SubringCondition_6 k B) (ι : Type) : AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : ι) => X.ζ B :=
  h.comp fun _ _ => ()
end SubringCondition_6
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
