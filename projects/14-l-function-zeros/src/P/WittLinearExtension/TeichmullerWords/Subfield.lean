module

public import P.WittLinearExtension.TeichmullerWords.ArithmeticAllDegreesFormCondition
public import P.ResidueGeometry.GroupActionModules.RhsTor
public import P.ResidueGeometry.GroupActionModules.EraseNeTor
public import P.ResidueGeometry.GroupActionModules.DomLCongrSingleK
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.ResidueGeometry.GroupActionModules.ColIdentityCoeff
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit
public import P.ResidueGeometry.GroupActionModules.RhsHl
public import P.ResidueGeometry.GroupActionModules.MonoidAlgebraMapDomainAdd
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import P.WittLinearExtension.TeichmullerWords.PowMembership

@[expose] public section

open Filter
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry ArtinLSeries.WittLinearExtension

namespace ArithmeticAllDegreesFormCondition_9


section Swap
variable {p m : ℕ}

def finsuppDomLCongr_2 (a b : ℕ) : stableGLModPow p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

theorem equivIdentity_18 (a b : ℕ) (v : VectorModPow p m) (l : ℕ) : (finsuppDomLCongr_2 a b : stableGLModPow p m).1 v l = v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

theorem equivIdentity_16 (a b l : ℕ) : (finsuppDomLCongr_2 a b : stableGLModPow p m).1 (basisVec l) = basisVec (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]

variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem equivIff (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm

theorem equivIdentityEquivEq_2 (v : VectorModPow p m) : (finsuppDomLCongr_2 a b : stableGLModPow p m).1 v 0 = v 0 := by
  rw [equivIdentity_18, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem equivIdentityEquivEq : (finsuppDomLCongr_2 a b : stableGLModPow p m).1 (basisVec 0) = basisVec 0 := by
  rw [equivIdentity_16, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem submoduleIdentity_84 (u : VectorModPow p m) :
    finsuppDomLCongr_2 a b * submoduleInProof_42 0 u = submoduleInProof_42 0 ((finsuppDomLCongr_2 a b : stableGLModPow p m).1 u) * finsuppDomLCongr_2 a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (finsuppDomLCongr_2 a b : stableGLModPow p m).1 (u.erase 0) = ((finsuppDomLCongr_2 a b : stableGLModPow p m).1 u).erase 0 := by
    ext l
    rw [equivIdentity_18, Finsupp.erase_apply, Finsupp.erase_apply, equivIdentity_18]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((equivIff ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (equivIff ha hb l).1 hl)]
  rw [submoduleEqErase, submoduleEqErase, map_add, map_smul, e, equivIdentityEquivEq_2 ha hb]

theorem finsuppSingle_21 : SubringSubmoduleSubfieldCondition (finsuppDomLCongr_2 a b : stableGLModPow p m) (Finsupp.single 0 1) (Finsupp.single 0 1) := fun c => by
  have e : (finsuppDomLCongr_2 a b : stableGLModPow p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [valuationStrictBound, subringInProof_44, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (equivIff ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (equivIff ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap

section PhaseMapZeroEvenPhaseData
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type} {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem gamIdentity_21 (u : VectorModPow p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.a (finsuppDomLCongr_2 a b) * X.gam 0 u D t = X.gam 0 ((finsuppDomLCongr_2 a b : stableGLModPow p m).1 u) D t * X.a (finsuppDomLCongr_2 a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [SubfieldActSubgroupZModModulesData.gamEqOne, SubfieldActSubgroupZModModulesData.gamEqOne, mul_one, one_mul]
  · have c := UnitsValIffRightTheory.commutePowBound X (finsuppSingle_21 (p := p) (m := m) ha hb) D t
    have hS : X.a (finsuppDomLCongr_2 a b) * X.a (submoduleInProof_42 0 u) = X.a (submoduleInProof_42 0 ((finsuppDomLCongr_2 a b : stableGLModPow p m).1 u)) * X.a (finsuppDomLCongr_2 a b) := by
      rw [← map_mul, ← map_mul, submoduleIdentity_84 ha hb]
    rw [SubfieldActSubgroupZModModulesData.gam, SubfieldActSubgroupZModModulesData.gam, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val, map_inv]
    set A := X.a (finsuppDomLCongr_2 a b)
    set T := subgroupSub ((X.nlImpl 0).tor p D t)
    have gam_2 : A * T = T * A := c.eq
    have hEncardEqTranscendental : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (submoduleInProof_42 0 u) * T) = (A * T⁻¹) * X.a (submoduleInProof_42 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (submoduleInProof_42 0 u)) * T := by rw [hEncardEqTranscendental]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (submoduleInProof_42 0 ((finsuppDomLCongr_2 a b : stableGLModPow p m).1 u)) * (A * T) := by rw  [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (submoduleInProof_42 0 ((finsuppDomLCongr_2 a b : stableGLModPow p m).1 u)) * T * A := by rw [gam_2]; simp only [mul_assoc]

theorem mulIdentity_488 (D : ℕ) (w : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.a (finsuppDomLCongr_2 a b) * X.subInProof_6 D w =
      X.subInProof_6 D (w.map fun l => ((finsuppDomLCongr_2 a b : stableGLModPow p m).1 l.1, l.2)) * X.a (finsuppDomLCongr_2 a b) := by
  induction w with
  | nil => simp [SubfieldActSubgroupZModModulesData.subInProof_6]
  | cons l w ih =>
    simp only [SubfieldActSubgroupZModModulesData.subInProof_6, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, gamIdentity_21 X ha hb, mul_assoc, ih, mul_assoc]

theorem aevalIdentityIdentity_54 : X.a (finsuppDomLCongr_2 a b) • X.ζ (aevalIdentity_2 (basisVec 0)) = X.ζ (aevalIdentity_2 (basisVec 0)) := by
  rw [X.zModSubfieldEq _ (aevalIdentity_59 _), aevalIdentityIdentity_3, equivIdentityEquivEq ha hb]

theorem valuationBoundIdentity_32 (w : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) :
    X.a (finsuppDomLCongr_2 a b) • X.valuationBound_13 w D i = X.valuationBound_13 (w.map fun l => ((finsuppDomLCongr_2 a b : stableGLModPow p m).1 l.1, l.2)) D i := by
  rw [SubfieldActSubgroupZModModulesData.valuationBound_13, SubfieldActSubgroupZModModulesData.valuationBound_13, SubfieldActSubgroupZModModulesData.finrankEqSubmodule, SubfieldActSubgroupZModModulesData.finrankEqSubmodule, ← mul_smul, mulIdentity_488 X ha hb, mul_smul, aevalIdentityIdentity_54 X ha hb]
  simp [submoduleSubfieldSubfield_2.at, List.map_map, Function.comp_def]

omit ha hb in
theorem finsuppIdentity_49 (w : submoduleSubfieldSubfield_2 p m ι) :
    finiteDimensionalAdjoin (w.map fun l => ((finsuppDomLCongr_2 a b : stableGLModPow p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 a b : stableGLModPow p m).1.toLinearMap.toAddMonoidHom (finiteDimensionalAdjoin w) := by
  induction w with
  | nil => simp [finiteDimensionalAdjoin]
  | cons l w ih =>
    rw [List.map_cons, finsuppIdentity_17, finsuppIdentity_17, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl

theorem finsuppGt (x : toAffinePoint_9 p m ι) :
    AtTopCondition p (fun D i => X.a (finsuppDomLCongr_2 a b) • X.pxImpl x D i)
      (X.pxImpl (Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 a b : stableGLModPow p m).1.toLinearMap.toAddMonoidHom x)) :=
  (AtTopCondition.of_eqImpl fun D i => by rw [SubfieldActSubgroupZModModulesData.pxImpl, valuationBoundIdentity_32 X ha hb]).trans
    ((X.valuationBound_35 _).trans (AtTopCondition.of_eqImpl fun D i => by rw [finsuppIdentity_49, xIdentity_44]))
end PhaseMapZeroEvenPhaseData

theorem finsuppMapRange {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)} (hδ : δ ∈ colLeSpan (ι → PrimeFieldClosure p) ^ (m + 1)) :
    AtTopCondition p (X.pxImpl (smImpl δ (basisVec a))) (X.pxImpl (0 : toAffinePoint_9 p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 1 a : stableGLModPow p m).1.toLinearMap.toAddMonoidHom (smImpl δ (basisVec 1)) =
      smImpl δ (basisVec a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, coeffIdentity_20, coeffIdentity_20]
    change (finsuppDomLCongr_2 1 a : stableGLModPow p m).1 (δ.coeff t • basisVec 1) = _
    rw [map_zsmul, equivIdentity_16, Equiv.swap_apply_left]
  have h₁ := (X.submoduleSubfield_15 (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ => X.a (finsuppDomLCongr_2 1 a)
  rw [subringMvPowerSeries_3] at h₁
  have h₂ := finsuppGt X one_ne_zero ha (smImpl δ (basisVec 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (AtTopCondition.of_eqImpl fun D i => ?_))
  rw [SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_18, aevalIdentityIdentity_54 X one_ne_zero ha]

section CMFieldPropertiesImpl
variable {p m : ℕ} [Fact p.Prime]

def subfieldInProof_42 (p : ℕ) [Fact p.Prime] : PrimeFieldClosure p →+* (ℕ → PrimeFieldClosure p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (PrimeFieldClosure p) p i).symm : PrimeFieldClosure p ≃+* PrimeFieldClosure p).toRingHom

def subfieldInProof_78 (u : List (VectorModPow p m × PrimeFieldClosure p)) : submoduleSubfieldSubfield_2 p m ℕ := u.map fun l => (l.1, subfieldInProof_42 p l.2)

theorem valuationBoundIdentity_28 {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) (D : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.finrankEqSubmodule D (submoduleSubfieldSubfield D u) = X.valuationBound_13 (subfieldInProof_78 u) D D := by
  simp only [SubfieldActSubgroupZModModulesData.valuationBound_13, submoduleSubfieldSubfield_2.at, subfieldInProof_78, submoduleSubfieldSubfield, List.map_map, Function.comp_def]
  rfl

def subfieldInProof_75 (a : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) : monoidAlgebraColIdentity (ℕ → PrimeFieldClosure p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • colIdentity (subfieldInProof_42 p l.2)).sum

theorem submoduleSubfieldEqW (S : Finset ℕ) (w : VectorModPow p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (basisVec a : VectorModPow p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)), smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))

theorem subfieldIdentity_10 (S : Finset ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    finiteDimensionalAdjoin (subfieldInProof_78 u) = ∑ a ∈ S, smImpl (subfieldInProof_75 a u) (basisVec a) := by
  induction u with
  | nil => simp [subfieldInProof_78, finiteDimensionalAdjoin, subfieldInProof_75, subringMvPowerSeries_3]
  | cons l u ih =>
    have e : subfieldInProof_78 (l :: u) = (l.1, subfieldInProof_42 p l.2) :: subfieldInProof_78 u := rfl
    rw [e, finsuppIdentity_17, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [subfieldInProof_75, List.map_cons, List.sum_cons, addIdentity_37, Finset.sum_add_distrib, colIdentityEqFinsupp]
    rw [← Finsupp.single_finsetSum, submoduleSubfieldEqW S l.1 (hS l List.mem_cons_self)]

theorem subfieldEqWittVector (a : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    aevalIdentity_4 p (ℕ → PrimeFieldClosure p) (subfieldInProof_75 a u) = WittVector.map (subfieldInProof_42 p) (wittVectorTeichmuller u a) := by
  induction u with
  | nil => simp [subfieldInProof_75, wittVectorTeichmuller]
  | cons l u ih =>
    have e : wittVectorTeichmuller (l :: u) = WittVector.teichmuller p l.2 • mvPolynomialInProof_30 l.1 + wittVectorTeichmuller u := by
      simp [wittVectorTeichmuller]
    simp only [subfieldInProof_75, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, aevalIdentityEqWittVector, Finsupp.smul_apply, mvPolynomialInProof_30, Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast, mul_comm]
end CMFieldPropertiesImpl

private theorem perfectRingSubfield (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → PrimeFieldClosure p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PrimeFieldClosure p) (p := p)).comp_left⟩

theorem subfieldInProof_80 {p m : ℕ} [Fact p.Prime] {u u' : List (VectorModPow p m × PrimeFieldClosure p)}
    (h : (wittVectorTeichmuller u).RealZMODCondition (m + 1) (wittVectorTeichmuller u')) (a : ℕ) :
    subfieldInProof_75 a u - subfieldInProof_75 a u' ∈ colLeSpan (ℕ → PrimeFieldClosure p) ^ (m + 1) := by
  have := perfectRingSubfield p
  refine powMembership_8 p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (subfieldInProof_42 p) c, ?_⟩
  rw [map_sub, subfieldEqWittVector, subfieldEqWittVector, ← map_sub, hc, map_mul, map_pow, map_natCast]

section TopologicalSpaceIccCondition
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

theorem smulMvPolynomial (z : toAffinePoint_9 p m ι) {a : ℕ} (ha : a ≠ 0) {δ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)}
    (hδ : δ ∈ colLeSpan (ι → PrimeFieldClosure p) ^ (m + 1)) : AtTopCondition p (X.pxImpl (z + smImpl δ (basisVec a))) (X.pxImpl z) :=
  (X.mvPolynomialGt_5 z _).symm.trans (((finsuppMapRange X ha hδ).smul fun D i => X.mvPolynomialInProof_10 z D i).trans
    ((X.mvPolynomialGt_5 z 0).trans (AtTopCondition.of_eqImpl fun D i => by rw [add_zero])))

theorem sumMembership_27 (z : toAffinePoint_9 p m ι) (S : Finset ℕ) (δ : ℕ → monoidAlgebraColIdentity (ι → PrimeFieldClosure p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ colLeSpan (ι → PrimeFieldClosure p) ^ (m + 1)) :
    AtTopCondition p (X.pxImpl (z + ∑ a ∈ S, smImpl (δ a) (basisVec a))) (X.pxImpl z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using AtTopCondition.reflImpl _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (smImpl _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (smulMvPolynomial X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end TopologicalSpaceIccCondition

end ArithmeticAllDegreesFormCondition_9

open ArithmeticAllDegreesFormCondition_9 in
theorem huToFinset : ArithmeticAllDegreesFormCondition_9 := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (VectorModPow p m × PrimeFieldClosure p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 hvImpl l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (hvImpl l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : finiteDimensionalAdjoin (subfieldInProof_78 u) = finiteDimensionalAdjoin (subfieldInProof_78 u') + ∑ a ∈ S, smImpl (subfieldInProof_75 a u - subfieldInProof_75 a u') (basisVec a) := by
    rw [subfieldIdentity_10 S u (hS u hu fun l hl => List.mem_append_left _ hl),
      subfieldIdentity_10 S u' (hS u' hu' fun l hl => List.mem_append_right _ hl), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, addIdentity_37, submoduleSubfieldSubfieldEq]
    abel
  have isOpenMemTarget := sumMembership_27 X (finiteDimensionalAdjoin (subfieldInProof_78 u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, subfieldInProof_80 hc a⟩
  rw [← e] at isOpenMemTarget
  obtain ⟨c, hc⟩ := ((X.valuationBound_35 _).trans isOpenMemTarget).trans (X.valuationBound_35 _).symm
  exact ⟨c, hc.mono fun D hD => by rw [valuationBoundIdentity_28, valuationBoundIdentity_28]; exact hD D⟩

end ArtinLSeries.WittLinearExtension.ModuleRealization
