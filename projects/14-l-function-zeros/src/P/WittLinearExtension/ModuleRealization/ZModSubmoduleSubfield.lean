module

public import P.WittLinearExtension.ModuleRealization.PrimeSubmoduleSubfieldCondition
public import P.ResidueGeometry.AdaptedBases.Box
public import P.ResidueGeometry.GroupActionModules.DomLCongrSingleK
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.ResidueGeometry.GroupActionModules.RhsHl
public import P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import P.ResidueGeometry.GroupActionModules.SubfieldActSubgroupZModModulesDataOver

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_7
variable {p m : ℕ}

theorem cEqZero_9 {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) : c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • basisVec 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem aevalIdentityEqBot {a : VectorModPow p m} (h0 : a 0 = 0) (j : ℕ) : aevalIdentity_2 (basisVec 0) ⊓ isHomogeneousMemAlgebraMap a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem aevalIdentityEqAdd_2 {a : VectorModPow p m} (h0 : a 0 = 0) (ha : SubgroupZModFinrankIdentityCondition a) {j : ℕ} (hj : j ≤ m + 1) :
    aevalIdentity_2 (basisVec 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ aevalIdentity_2 (basisVec 0) = isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, AddOrderOfCoeIsComplIffTheory.zModEqZero le_rfl, zero_smul]
  rw [isHomogeneousMemAlgebraMap, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ aevalIdentity_2 (basisVec 0) ⊓ isHomogeneousMemAlgebraMap a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (basisVec 0 : VectorModPow p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [aevalIdentityEqBot h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := cEqZero_9 ha hcb
    rw [mul_comm, ← AddOrderOfCoeIsComplIffTheory.zModIff_3, AddOrderOfCoeIsComplIffTheory.zModIff_2 le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (aevalIdentity_2 (basisVec 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j) (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem mvPolynomialZMod_3 (a : VectorModPow p m) (k : ℕ) :
    (mvPolynomialInProof_30 ((p : ZMod (p ^ (m + 1))) ^ k • a)).RealZMODCondition (m + 1) ((p : WittVectorSubfieldCarrier p) ^ k • mvPolynomialInProof_30 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : WittVectorSubfieldCarrier p) = ((p ^ (m + 1) : ℕ) : WittVectorSubfieldCarrier p) * (n / p ^ (m + 1) : ℕ) + (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : WittVectorSubfieldCarrier p) ^ k * ((a l).val : WittVectorSubfieldCarrier p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : WittVectorSubfieldCarrier p), ?_⟩
  simp only [mvPolynomialInProof_30, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast, ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

theorem subfieldEqTor {b : VectorModPow p m} (hb : b 0 = 0) (D : ℕ) :
    X.finrankEqSubmodule D (submoduleSubfieldSubfield D [(b, 1)]) = X.ζ (aevalIdentity_2 (basisVec 0 + b)) := by
  have h1 : Units.mk0 (1 : PrimeFieldClosure p) one_ne_zero = 1 := Units.ext rfl
  have hr : subfieldInProof_7 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).symm
  simp only [submoduleSubfieldSubfield, List.map_cons, List.map_nil, hr, SubfieldActSubgroupZModModulesData.finrankEqSubmodule, SubfieldActSubgroupZModModulesData.subInProof_6, List.prod_cons, List.prod_nil, mul_one]
  rw [SubfieldActSubgroupZModModulesData.gam, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.zModSubfieldEq _ (Or.inl (Submodule.fg_span_singleton _)), aevalIdentityIdentity_3, submoduleEqErase, Finsupp.single_eq_same, one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem wittVectorIdentity (hL : PrimeSubfieldCondition_2) (O : WordSubmoduleSubfieldSubfieldRule X) {a : VectorModPow p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : WittVectorSubfieldCarrier p) ^ k • mvPolynomialInProof_30 a) = X.ζ (aevalIdentity_2 (basisVec 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with hbdImpl
  have hb : b 0 = 0 := by simp [hbdImpl, h0]
  have hw : (wittVectorTeichmuller [(b, (1 : PrimeFieldClosure p))]).RealZMODCondition (m + 1) ((p : WittVectorSubfieldCarrier p) ^ k • mvPolynomialInProof_30 a) := by
    simpa [wittVectorTeichmuller] using mvPolynomialZMod_3 a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : AtTopCondition_2 p (fun D => X.finrankEqSubmodule D (submoduleSubfieldSubfield D [(b, 1)])) (X.ζ (aevalIdentity_2 (basisVec 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [subfieldEqTor hb]; exact CondSuccCondition.reflImpl _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end PrimeSubfieldCondition_7

open PrimeSubfieldCondition_7 in
theorem zModSubmoduleSubfield : PrimeSubfieldCondition_7 := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hbdImpl
  have fg : ∀ v : VectorModPow p m, ModulesCondition (aevalIdentity_2 v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j) ≤ aevalIdentity_2 (basisVec 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have disjointSpan := aevalIdentityEqBot h0 j
  refine ⟨SubfieldActSubgroupZModModulesData.Over.zeta (X := X) (show FinrankIdentityCondition 1 0 (isHomogeneousMemAlgebraMap a j) from Or.inl ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (subgroupZModIff.2 (by simp [h0]))
  have hLE : isHomogeneousMemAlgebraMap a j ⊓ isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (disjointSpan ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : isHomogeneousMemAlgebraMap a j ⊔ isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j) ⊔ aevalIdentity_2 (basisVec 0) = aevalIdentity_2 (basisVec 0 + b) ⊔ aevalIdentity_2 (basisVec 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (basisVec 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (basisVec 0 : VectorModPow p m)) :
          (basisVec 0 : VectorModPow p m) ∈ aevalIdentity_2 (basisVec 0 + b) ⊔ aevalIdentity_2 (basisVec 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (isHomogeneousMemAlgebraMap a j ⊔ isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j)) ⊓ aevalIdentity_2 (basisVec 0) = isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, disjointSpan, sup_bot_eq]
  rw [X.bGt.mod (isHomogeneousMemAlgebraMap a j) (isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j)) (fg _) (fg _), hLE, X.bGt.bot, boxEqTop,
    X.bGt.mod (isHomogeneousMemAlgebraMap a j ⊔ isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j)) (aevalIdentity_2 (basisVec 0 : VectorModPow p m)) (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    wittVectorIdentity hL O h0, X.bGt.mod (aevalIdentity_2 (basisVec 0 + b)) (aevalIdentity_2 (basisVec 0 : VectorModPow p m)) (fg _) (fg _), hsup, hinf, aevalIdentityEqAdd_2 h0 ha hj]

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
