module

public import P.ResidueGeometry.GroupActionModules.SubfieldSubmoduleCondition
public import P.ResidueGeometry.GroupActionModules.EraseOfNotMemSupportSpanSingletonSmulLe
import P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl

@[expose] public section

open Filter
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.DisjointEraseApplyTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : subringInProof_5 p m} {s q : ZMod (p ^ (m + 1))}

theorem torEqY {n : MatrixZModCondition Ω} {y : Ω.F} (h : n.DifferentiableOnIccCondition y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    subgroupSub (n.tor p D t) • y = y :=
  subgroupSubEqX fun a => MatrixZModCondition.stabInProof (h a) _
theorem torEqY_2 {n : MatrixZModCondition Ω} {y : Ω.F} (h : n.DifferentiableOnIccCondition y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    subgroupSub (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv]
  exact torEqY h D t⁻¹
theorem torEqSubfield_3 (g : stableGLModPow p m) (n : MatrixZModCondition Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (y : Ω.F) :
    X.a g • subgroupSub (n.tor p D t)⁻¹ • y = subgroupSub ((X.subfieldInProof_8 g n).tor p D t)⁻¹ • X.a g • y := by
  simp only [← map_inv, ← mul_smul, X.torEqSubfield]
theorem powBoundIdentity_8 {g : stableGLModPow p m} (h : SubringSubmoduleSubfieldCondition g k k) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (y : Ω.F) :
    X.a g • subgroupSub ((X.powBoundInProof_16 k).tor p D t)⁻¹ • y = subgroupSub ((X.powBoundInProof_16 k).tor p D t)⁻¹ • X.a g • y := by
  rw [torEqSubfield_3, X.subfieldEqPowBound h]
theorem mulIdentity_844 {g g' : stableGLModPow p m} (h : SubringSubmoduleSubfieldCondition g k k) (h' : SubringSubmoduleSubfieldCondition g' k k) : SubringSubmoduleSubfieldCondition (g * g') k k :=
  fun w => by rw [mulIdentity_18, h' w, h w]
abbrev starIdentity (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem starIdentity_31 (h : SubIffFamCondition a b c d) : SubringSubmoduleSubfieldCondition (subgroupZMod_16 q a b c d) (starIdentity a c) (starIdentity a c) :=
  mulIdentity_844 (submoduleInProof_133 (by simp [Finsupp.single_apply, h.ac, h.ac.symm]) q)
    (submoduleInProof_133 (by simp [Finsupp.single_apply, h.differentiableOnIdentity, h.toAffinePoint.symm, h.ad, h.cd]) q)
private theorem submoduleIdentity_269 (h : SubIffFamCondition a b c d) :
    (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d) : stableGLModPow p m) = submoduleInProof_42 c (basisVec d) * submoduleInProof_42 a (basisVec b) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mulIdentity_106, submoduleEqErase, Finsupp.erase_single_ne h.differentiableOnIdentity, Finsupp.erase_single_ne h.cd,
    Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply, h.ad.symm, h.toAffinePoint, if_false, smul_eq_mul, mul_zero,
    add_zero]
  abel

theorem subringConditionFinsupp_2 (h : a ≠ b) (hs : IsUnit s) : X.SubringCondition_6 (Finsupp.single a 1) (primrecGtUnpair_2 i a b s) := by
  obtain ⟨c, d, f⟩ := existsEraseOfNotMemSupport h
  have fg := aevalIdentitySup 0 c d s
  have h1 := ((((SubfieldActSubgroupZModModulesData.SubringCondition_6.subringCondition_2 (X := X) (.inl fg) (finsuppSingle_15 (supLeLe_2 f.ac f.ad))).add
    (X.subringConditionFinsupp_3 f.cd hs)).map (starIdentity_31 (q := p ^ i) f) (.inl fg)).proj (fg.map _) c).proj
      ((fg.map _).map _) d
  erw [subgroupZModIdentity_2 f] at h1
  rwa [starIdentity, Finsupp.erase_add, Finsupp.erase_add, Finsupp.erase_single_ne f.ac.symm,
    Finsupp.erase_single, Finsupp.erase_zero, add_zero, Finsupp.erase_single_ne f.ad.symm] at h1
def aevalIff_5 (a c : ℕ) (N : subringInProof_5 p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : Ω.F :=
  subgroupSub ((X.powBoundInProof_16 (starIdentity a c)).tor p D t)⁻¹ • X.ζ N

theorem aevalIffGt_2 (h : SubIffFamCondition a b c d) (hs : IsUnit s) (t : ι → (PrimeFieldClosure p)ˣ) :
    AtTopCondition p (fun D x => aevalIff_5 X a c (primrecGtUnpair_2 i a b s) D (t x)) fun D x => X.argInProof_4 i a b s D (t x) := by
  have e := finsuppSingle_15 (supLeLe_2 (i := i) (s := s) h.ac.symm h.toAffinePoint.symm)
  refine (AtTopCondition.of_eqImpl fun D x => ?_).trans ((SubfieldActSubgroupZModModulesData.powBoundGt ((subringConditionFinsupp_2 X h.differentiableOnIdentity hs).evalEqZero_3 ι)
    ((SubfieldActSubgroupZModModulesData.SubringCondition_6.subringCondition_2 (.inl (aevalIdentitySup i a b s)) e).evalEqZero_3 ι) fun x => (t x)⁻¹).trans
      (AtTopCondition.of_eqImpl fun D x => ?_))
  · simp only [aevalIff_5, map_inv]
  · rw [map_mul, mul_smul, torEqY (X.powBoundInProof_24 (.inl (aevalIdentitySup i a b s)) e)]
    simp only [SubfieldActSubgroupZModModulesData.argInProof_4, SubfieldActSubgroupZModModulesData.nlImpl, map_inv]
theorem submoduleIdentity_173 (h : SubIffFamCondition a b c d) (t : (PrimeFieldClosure p)ˣ) :
    X.a (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d)) • X.argInProof_4 i a b s D t =
      X.a (submoduleInProof_42 a (basisVec b)) • X.argInProof_4 i a b s D t := by
  have g := submoduleInProof_133 (a := c) (b := d) (k := Finsupp.single a 1)
    (by simp [Finsupp.single_apply, h.ac, h.ad]) (1 : ZMod (p ^ (m + 1)))
  rw [one_smul] at g
  rw [map_mul, mul_smul, SubfieldActSubgroupZModModulesData.argInProof_4, SubfieldActSubgroupZModModulesData.nlImpl, powBoundIdentity_8 X g, X.zModSubfieldEq _ (.inl (aevalIdentitySup _ _ _ _)),
    submoduleEqN _ (supLeLe_2 h.ac.symm h.toAffinePoint.symm)]
abbrev IsCMCondition (p : ℕ) [Fact p.Prime] : Type := {q : (PrimeFieldClosure p)ˣ × (PrimeFieldClosure p)ˣ // (q.1 : PrimeFieldClosure p) + q.2 = 1}

theorem isCMConditionSubmodule_2 (h : SubIffFamCondition a b c d) : AtTopCondition p (ι := IsCMCondition p)
    (fun D x => X.a (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d)) •
      aevalIff_5 X a c (valuationStrictBound (subgroupZMod_16 q a b c d) (primrecGtUnpair_2 0 c d (-1))) D x.1.1)
    fun D x => aevalIff_5 X a c (valuationStrictBound (subgroupZMod_16 q a b c d) (primrecGtUnpair_2 0 c d 1)) D x.1.2 := by
  have algebraMapIdentity_3 : ∀ N D t, aevalIff_5 X c a N D t = aevalIff_5 X a c N D t := fun _ _ _ => by
    simp only [aevalIff_5, starIdentity, add_comm]
  have e := fun (s : ZMod (p ^ (m + 1))) (hs : IsUnit s) (t : IsCMCondition p → (PrimeFieldClosure p)ˣ) =>
    (AtTopCondition.of_eqImpl fun D x => algebraMapIdentity_3 _ _ _).symm.trans (aevalIffGt_2 X (i := 0) h.symm hs t)
  have r := ((e _ isUnit_one.neg fun x => x.1.1).smul fun _ _ =>
      X.a (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d))).trans ((AtTopCondition.of_eqImpl fun D x => by
        rw [submoduleIdentity_269 h]; exact submoduleIdentity_173 X h.symm _).trans
          ((X.ofForallSubmoduleTor h.cd).trans (e _ isUnit_one fun x => x.1.2).symm))
  refine (AtTopCondition.of_eqImpl fun D x => ?_).trans ((r.smul fun _ _ => X.a (subgroupZMod_16 q a b c d)).trans
    (AtTopCondition.of_eqImpl fun D x => ?_))
  rw [← mul_smul, ← map_mul, ← submoduleEqSubgroupZMod h, map_mul _ _ (subgroupZMod_16 q a b c d), mul_smul]
  all_goals simp only [aevalIff_5, powBoundIdentity_8 X (starIdentity_31 h), X.zModSubfieldEq _ (.inl (aevalIdentitySup _ _ _ _))]
theorem aevalIffIdentity_9 (h : SubIffFamCondition a b c d) (hi : i ≤ m) (t : (PrimeFieldClosure p)ˣ) :
    aevalIff_5 X a c (valuationStrictBound (subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (primrecGtUnpair_2 0 c d s)) D t ⊞₂
        X.ζ (natDegreeNeEval_2 1 c d) =
      aevalIff_5 X a c (primrecGtUnpair_2 i a b s) D t ⊞₂ X.ζ (natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (natDegreeNeEval_2 1 c d) := by
  have fg := aevalIdentitySup i a b s
  have e := X.bGt.mod (primrecGtUnpair_2 i a b s ⊔ natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) (natDegreeNeEval_2 1 c d) (.inl (fg.sup aevalIdentitySup_2))
    (.inl aevalIdentitySup_2)
  rw [sup_assoc, sup_eq_right.2 oneSmulSupLeSupLe, disjointMonoLeftEq h, X.aevalIdentityIdentity_11 (.inl fg) (.inl aevalIdentitySup_2)
    ((isComplSubring h.cd).disjoint.symm.mono (le_inf (supLeLe_2 h.ac.symm h.toAffinePoint.symm)
      (supLeLe_2 h.ad.symm h.valuationLePow.symm)) (oneSmulSupLeSupLe (q := p ^ (m + 1 - i))))] at e
  have e' := X.bGt.mod (valuationStrictBound (subgroupZMod_16 (p ^ i) a b c d) (primrecGtUnpair_2 0 c d s)) (natDegreeNeEval_2 1 c d)
    (.inl ((aevalIdentitySup 0 c d s).map _)) (.inl aevalIdentitySup_2)
  rw [subgroupZModIdentity_4 h, subgroupZModEqZMod h hi] at e'
  have := congrArg (subgroupSub ((X.powBoundInProof_16 (starIdentity a c)).tor p D t)⁻¹ • ·) (e'.trans e.symm)
  simpa only [aevalIff_5, subgroupInProof_17.boxIdentity, torEqY_2 (X.powBoundInProof_24 (.inl aevalIdentitySup_2) (finsuppSingleSupLe _))] using this
theorem submoduleIdentity_117 (h : SubIffFamCondition a b c d) :
    X.a (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d)) • X.ζ (natDegreeNeEval_2 q c d) = X.ζ (natDegreeNeEval_2 q c d) := by
  rw [X.zModSubfieldEq _ (.inl aevalIdentitySup_2), mulIdentity_18, submoduleIdentity_64 h.cd, submoduleEqN _ (supLeSubmoduleSubfieldLe h.ac h.ad)]
theorem isCMConditionSubmodule (h : SubIffFamCondition a b c d) (hi : i ≤ m) : AtTopCondition p (ι := IsCMCondition p)
    (fun D x => X.a (submoduleInProof_42 a (basisVec b)) • X.argInProof_4 i a b (-1) D x.1.1 ⊞₂
      X.ζ (natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (natDegreeNeEval_2 1 c d))
    fun D x => X.argInProof_4 i a b 1 D x.1.2 ⊞₂ X.ζ (natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (natDegreeNeEval_2 1 c d) := by
  have z := fun q => AtTopCondition.reflImpl (p := p) fun _ (_ : IsCMCondition p) => X.ζ (natDegreeNeEval_2 q c d)
  have s₁ := ((aevalIffGt_2 X (i := i) h isUnit_one.neg fun x : IsCMCondition p => x.1.1).smul fun _ _ =>
    X.a (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d))).symm.box (z (p ^ (m + 1 - i))) |>.box (z 1)
  have s₂ := (aevalIffGt_2 X (i := i) h isUnit_one fun x : IsCMCondition p => x.1.2).box (z (p ^ (m + 1 - i)))
    |>.box (z 1)
  refine (AtTopCondition.of_eqImpl fun D x => ?_).trans (s₁.trans ((AtTopCondition.of_eqImpl fun D x => ?_).trans
    (((isCMConditionSubmodule_2 X (q := p ^ i) h).box (z 1)).trans
      ((AtTopCondition.of_eqImpl fun D x => aevalIffIdentity_9 X h hi _).trans s₂))))
  · rw [submoduleIdentity_173 X h]
  · have e := congrArg (X.a (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d)) • ·)
      (aevalIffIdentity_9 X h hi (s := -1) (D := D) x.1.1)
    simp only [subgroupInProof_17.boxIdentity, submoduleIdentity_117 X h] at e
    exact e.symm
def SubringSubfieldCondition_2 (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : subringInProof_5 p m) (n : MatrixZModCondition Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧
    n.totalDegreeIffEval = X.ζ (hyp 1 a) ∧
    x = subgroupSub (n.tor p D t)⁻¹ • X.ζ B

theorem leInfInProof (h : SubIffFamCondition a b c d) (t : (PrimeFieldClosure p)ˣ) : SubringSubfieldCondition_2 X a c d (X.argInProof_4 i a b s D t) :=
  ⟨_, _, X.nlImpl a, D, t, ⟨aevalIdentity_141 _, le_inf (aevalIdentityBound (by simp [h.ac])) (aevalIdentityBound (by simp [h.ad]))⟩,
    ⟨aevalIdentitySup i a b s, le_inf (supLeLe_2 h.ac.symm h.toAffinePoint.symm) (supLeLe_2 h.ad.symm h.valuationLePow.symm)⟩,
    X.aevalIdentityIdentity_2 a, X.submoduleIdentityPowBoundEq a, rfl⟩
theorem submoduleInProof_409 (h : SubIffFamCondition a b c d) (t : (PrimeFieldClosure p)ˣ) :
    SubringSubfieldCondition_2 X a c d (X.a (submoduleInProof_42 a (basisVec b)) • X.argInProof_4 i a b s D t) := by
  have hm : valuationStrictBound (submoduleInProof_42 a (basisVec b)) (primrecGtUnpair_2 i a b s) = primrecGtUnpair_2 i a b (s + 1) := by
    simpa using submoduleEqAdd (i := i) h.differentiableOnIdentity s 1
  refine ⟨valuationStrictBound (submoduleInProof_42 a (basisVec b)) (aevalIdentity_2 (basisVec a)), primrecGtUnpair_2 i a b (s + 1), X.subfieldInProof_8 (submoduleInProof_42 a (basisVec b)) (X.nlImpl a), D, t,
    ⟨(aevalIdentity_141 _).map _, ?_⟩, ⟨aevalIdentitySup _ _ _ _, le_inf (supLeLe_2 h.ac.symm h.toAffinePoint.symm)
      (supLeLe_2 h.ad.symm h.valuationLePow.symm)⟩, ?_, ?_, ?_⟩
  · rw [aevalIdentityIdentity_3]
    exact le_inf (aevalIdentityBound (by simp [submoduleEqErase, Finsupp.erase_apply, h.ac, h.ac.symm, h.toAffinePoint]))
      (aevalIdentityBound (by simp [submoduleEqErase, Finsupp.erase_apply, h.ad, h.ad.symm, h.valuationLePow]))
  · change X.act.linearMapIff _ (X.nlImpl a).up = _
    rw [X.aevalIdentityIdentity_2, X.zMod_5 _ _ (.inl (aevalIdentity_141 _))]
  · change X.act.linearMapIff _ (X.nlImpl a).totalDegreeIffEval = _
    rw [X.submoduleIdentityPowBoundEq, X.zMod_5 _ _ (.inr (filterUpwardsEventuallyNeAtTop 1 a)), submoduleEqN _ le_rfl]
  · rw [SubfieldActSubgroupZModModulesData.argInProof_4, torEqSubfield_3, X.zModSubfieldEq _ (.inl (aevalIdentitySup _ _ _ _)), hm]
variable {X} {x : Ω.F}

theorem subringInProof_263 : AtTopCondition_4 (hyp 1 c ⊓ hyp 1 d : subringInProof_5 p m) :=
  (filterUpwardsEventuallyNeAtTop 1 c).and (filterUpwardsEventuallyNeAtTop 1 d)
theorem SubringSubfieldCondition_2.comapBound (h : SubIffFamCondition a b c d) (hx : SubringSubfieldCondition_2 X a c d x) :
    (X.oneLtLog aevalIdentitySup_2 subringInProof_263 (isComplSubring h.cd)).DifferentiableOnIccCondition x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, totalDegreeIffEval, rfl⟩ := hx
  have k := fun N hN e =>
    X.bGt.toSubfieldSubringMassModulesData.comapBoundHA (aevalIdentitySup_2 (q := 1)) subringInProof_263 (isComplSubring h.cd) (N := N) hN (.inr e)
  refine MatrixZModCondition.CommuteIsHomogeneousCondition.comapBound (MatrixZModCondition.CommuteIsHomogeneousCondition.fderivIdentity (MatrixZModCondition.topStabIff (m := n) ?_ ?_ _)) (k _ (.inl hB) hB')
  · rw [up]
    exact k _ (.inl hA) hA'
  · rw [totalDegreeIffEval]
    exact X.bGt.toSubfieldSubringMassModulesData.comapBoundHA_2 aevalIdentitySup_2 subringInProof_263 (isComplSubring h.cd) (.inr (filterUpwardsEventuallyNeAtTop 1 a))
      (.inl (supLeSubmoduleSubfieldLe h.ac h.ad))
theorem SubringSubfieldCondition_2.over (h : SubIffFamCondition a b c d) (hx : SubringSubfieldCondition_2 X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | FinrankIdentityCondition 1 l N} x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, totalDegreeIffEval, rfl⟩ := hx
  intro l hl
  have hl' : hyp 1 c ⊓ hyp 1 d ≤ (hyp 1 l : subringInProof_5 p m) ∧ l ≠ a := by
    simp at hl
    rcases hl with rfl | rfl <;> simp [h.ac.symm, h.ad.symm]
  refine SubfieldActSubgroupZModModulesData.Over.mvPolynomialIdentity (SubfieldActSubgroupZModModulesData.SubfieldIsHomogeneousCondition.fderivIdentity (SubfieldActSubgroupZModModulesData.SubfieldIsHomogeneousCondition.instMulIdentityCard (N := n) ?_ ?_ _))
    (SubfieldActSubgroupZModModulesData.Over.zeta (.inl ⟨hB, hB'.trans hl'.1⟩))
  · rw [up]
    exact SubfieldActSubgroupZModModulesData.Over.zeta (.inl ⟨hA, hA'.trans hl'.1⟩)
  · rw [totalDegreeIffEval]
    exact SubfieldActSubgroupZModModulesData.Over.zeta (.inr ⟨filterUpwardsEventuallyNeAtTop 1 a, (subgroupZModIff (v := basisVec l)).2 (by simp [hl'.2])⟩)
theorem subringBGt (h : SubIffFamCondition a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F}
    (hx : ∀ D l, SubringSubfieldCondition_2 X a c d (x D l))
    (hy : ∀ D l, SubringSubfieldCondition_2 X a c d (y D l))
    (r : AtTopCondition p (fun D l => x D l ⊞₂ X.ζ (natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (natDegreeNeEval_2 1 c d))
      fun D l => y D l ⊞₂ X.ζ (natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (natDegreeNeEval_2 1 c d)) : AtTopCondition p x y := by
  have o := X.bGtTop aevalIdentitySup_2 subringInProof_263 (isComplSubring h.cd)
  have k := X.bGt.toSubfieldSubringMassModulesData.comapBoundHA aevalIdentitySup_2 subringInProof_263 (isComplSubring h.cd)
    (N := natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) (.inl aevalIdentitySup_2) (.inl oneSmulSupLeSupLe)
  obtain ⟨e, he⟩ := AtTopCondition.equivEqZero o (fun D l => o.stepInProof ((hx D l).comapBound h) k)
    (fun D l => o.stepInProof ((hy D l).comapBound h) k) r
  refine ⟨e, he.mono fun D hD l => SubfieldActSubgroupZModModulesData.inductionOnEmpty 1 {c, d} (j := fun _ => i)
    (fun _ _ => hi.trans m.le_succ)
    ((hx D l).over h) ((hy D l).over h) ?_⟩
  rw [← zModEqFinrankIdentity]
  exact hD l
variable (X) in
theorem subringBGtSubmodule (hi : i ≤ m) (h : a ≠ b) : X.SubfieldSubmoduleCondition i a b := by
  obtain ⟨c, d, f⟩ := existsEraseOfNotMemSupport h
  exact subringBGt f hi (fun D l => submoduleInProof_409 X f _) (fun D l => leInfInProof X f _) (isCMConditionSubmodule X f hi)
end ArithmeticProofFramework.PrimePowerModules.DisjointEraseApplyTheory
