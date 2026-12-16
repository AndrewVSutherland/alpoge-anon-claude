import P.ResidueGeometry.ModuleRealizations.SubmoduleSubfieldSubfield
import P.ResidueGeometry.GroupActionModules.TorEraseNe

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_12

theorem realZMODConditionV {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : IsUnitRealZMODConditionCarrier p} (huv : u.RealZMODCondition n v)
    (hvw : v.RealZMODCondition n w) : u.RealZMODCondition n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end PrimeSubfieldCondition_12

theorem wordInProof_3 : PrimeSubfieldCondition_12 := by
  intro subfieldInProof_129 hcardInProof_6 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := hcardInProof_6 p m w hw
  exact (subfieldInProof_129 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (PrimeSubfieldCondition_12.realZMODConditionV huw hc))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_7
variable {p m : ℕ}

theorem cEqZero_9 {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) :
    c = 0 := by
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
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self (basisVec 0 : VectorModPow p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [aevalIdentityEqBot h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := cEqZero_9 ha hcb
    rw [mul_comm, ← AddOrderOfCoeIsComplIffTheory.zModIff_3, AddOrderOfCoeIsComplIffTheory.zModIff_2 le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (aevalIdentity_2 (basisVec 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j)
        (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem mvPolynomialZMod_3 (a : VectorModPow p m) (k : ℕ) :
    (mvPolynomialInProof_30 ((p : ZMod (p ^ (m + 1))) ^ k • a)).RealZMODCondition (m + 1) ((p : WittVectorSubfieldCarrier p) ^ k • mvPolynomialInProof_30 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : WittVectorSubfieldCarrier p) = ((p ^ (m + 1) : ℕ) : WittVectorSubfieldCarrier p) * (n / p ^ (m + 1) : ℕ) +
      (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : WittVectorSubfieldCarrier p) ^ k * ((a l).val : WittVectorSubfieldCarrier p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : WittVectorSubfieldCarrier p), ?_⟩
  simp only [mvPolynomialInProof_30, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast,
      ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

theorem subfieldEqTor {b : VectorModPow p m} (hb : b 0 = 0) (D : ℕ) :
    X.finrankEqSubmodule D (submoduleSubfieldSubfield D [(b, 1)]) = X.ζ (aevalIdentity_2 (basisVec 0 + b)) := by
  have h1 : Units.mk0 (1 : PrimeFieldClosure p) one_ne_zero = 1 := Units.ext rfl
  have hr : subfieldInProof_7 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).symm
  simp only [submoduleSubfieldSubfield, List.map_cons, List.map_nil, hr, SubfieldActSubgroupZModModulesData.finrankEqSubmodule, SubfieldActSubgroupZModModulesData.subInProof_6, List.prod_cons,
      List.prod_nil, mul_one]
  rw [SubfieldActSubgroupZModModulesData.gam, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.zModSubfieldEq _ (Or.inl (Submodule.fg_span_singleton _)), aevalIdentityIdentity_3, submoduleEqErase, Finsupp.single_eq_same,
        one_smul,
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
    (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have disjointSpan := aevalIdentityEqBot h0 j
  refine ⟨SubfieldActSubgroupZModModulesData.Over.zeta (X := X) (show FinrankIdentityCondition 1 0 (isHomogeneousMemAlgebraMap a j) from Or.inl
      ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (subgroupZModIff.2 (by simp [h0]))
  have hLE : isHomogeneousMemAlgebraMap a j ⊓ isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (disjointSpan ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : isHomogeneousMemAlgebraMap a j ⊔ isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j) ⊔ aevalIdentity_2 (basisVec 0) = aevalIdentity_2 (basisVec 0 + b) ⊔ aevalIdentity_2 (basisVec 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left
          (Submodule.mem_span_singleton_self (basisVec 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (basisVec 0 : VectorModPow p m)) :
          (basisVec 0 : VectorModPow p m) ∈ aevalIdentity_2 (basisVec 0 + b) ⊔ aevalIdentity_2 (basisVec 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (isHomogeneousMemAlgebraMap a j ⊔ isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j)) ⊓ aevalIdentity_2 (basisVec 0) =
      isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, disjointSpan, sup_bot_eq]
  rw [X.bGt.mod (isHomogeneousMemAlgebraMap a j) (isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j)) (fg _) (fg _), hLE, X.bGt.bot, boxEqTop,
    X.bGt.mod (isHomogeneousMemAlgebraMap a j ⊔ isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1 - j)) (aevalIdentity_2 (basisVec 0 : VectorModPow p m))
        (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    wittVectorIdentity hL O h0, X.bGt.mod (aevalIdentity_2 (basisVec 0 + b)) (aevalIdentity_2 (basisVec 0 : VectorModPow p m)) (fg _) (fg _), hsup, hinf,
        aevalIdentityEqAdd_2 h0 ha hj]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_11

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem finsuppSumSmulIndexEq (g : stableGLModPow p m) (c : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODConditionCarrier p) : sumMvPolynomial g (c • v) =
    c • sumMvPolynomial g v := by
  unfold sumMvPolynomial
  rw [Finsupp.sum_smul_index (h := fun l x => x • mvPolynomialInProof_30 (g.1 (basisVec l))) fun _ => zero_smul _ _,
      Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem submoduleSubfieldIdentity_5 (g : stableGLModPow p m) (hg : g.1 (basisVec 0) = basisVec 0) (k : ℕ) : valuationStrictBound g (isHomogeneousMemAlgebraMap (basisVec 0) k) =
    isHomogeneousMemAlgebraMap (basisVec 0) k := by
  rw [spanIdentityImageSingletonEq, hg]

theorem aevalIdentityIdentity_50 (g : stableGLModPow p m) (hg : g.1 (basisVec 0) = basisVec 0) : valuationStrictBound g (aevalIdentity_2 (basisVec 0 : VectorModPow p m)) = aevalIdentity_2 (basisVec 0) := by
  rw [aevalIdentity_2, spanIdentity_21, Set.image_singleton, hg]

theorem hypEqMulIdentity {g : stableGLModPow p m} (hg : g.1 (basisVec 0) = basisVec 0) (hh : valuationStrictBound g (hyp 1 0) = hyp 1 0) {N : subringInProof_5 p m}
    (h : FinrankIdentityCondition 1 0 N) : FinrankIdentityCondition 1 0 (valuationStrictBound g N) := by
  have existsMatrixFull := h.valuationStrictBound g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← mulIdentity_72, hh]
  unfold FinrankIdentityCondition at existsMatrixFull ⊢
  rw [hyp_eq] at existsMatrixFull
  simp only [ResidueGeometry.column, mul_one, hg] at existsMatrixFull
  exact existsMatrixFull

variable {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

theorem actIdentity_4 (g : stableGLModPow p m) {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ)
    (x : Ω.F) :
    isHomogeneousInProof h (X.a g • x) = isHomogeneousInProof ((X.act.coneStep g).comp h) x :=
  L2Filtration.ext (funext fun _ => rfl)

theorem overInProof_13 {g : stableGLModPow p m} (hg : g.1 (basisVec 0) = basisVec 0) (hh : valuationStrictBound g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | FinrankIdentityCondition 1 0 N} y) : X.Over {N | FinrankIdentityCondition 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [actIdentity_4]
  refine hy M _ _ n fun N hN => ?_
  rw [← actIdentity_4, X.zModSubfieldEq g (FinrankIdentityCondition.inlInr_11 hN)]
  exact hn _ (hypEqMulIdentity hg hh hN)

end PrimeSubfieldCondition_11

open PrimeSubfieldCondition_11 in
theorem overLineLaw : PrimeSubfieldCondition_11 := by
  intro p _ m Ω κ X O g v j y hvImpl hg hh hy
  obtain ⟨overLine, law⟩ := hy
  refine ⟨overInProof_13 hg hh overLine, ?_⟩
  have off : ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) 0 = 0 := by
    rw [Finsupp.smul_apply, hvImpl, _root_.smul_zero]
  have isHomogeneousDvdCastRingHom := X.zModSubfieldEq g (.inl (submoduleFgSpanSingleton (basisVec 0) (m + 1 - j)))
  have logDetEqMax := X.zModSubfieldEq g (.inl (Submodule.fg_span_singleton (basisVec 0 : VectorModPow p m)))
  rw [submoduleSubfieldIdentity_5 g hg] at isHomogeneousDvdCastRingHom
  rw [aevalIdentityIdentity_50 g hg] at logDetEqMax
  rw [← finsuppSumSmulIndexEq, ← O.move g _ off hg hh, ← isHomogeneousDvdCastRingHom, ← logDetEqMax, ← subgroupInProof_17.boxIdentity, ← subgroupInProof_17.boxIdentity,
      ← subgroupInProof_17.boxIdentity, law]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

private theorem updateIdentity_15 (c s : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODConditionCarrier p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem evalDistinctBotLe {a : ℕ} (ha : a ≠ 0) {N : subringInProof_5 p m} (hN : N.FG) (h : N ≤ aevalIdentity_2 (basisVec 0)) :
    (X.nlImpl a).DifferentiableOnIccCondition (X.ζ N) := by
  have evalDistinct_2 := SpanSingletonEqRangeMapComapEqSelfTheory.finsuppSingle_8 (N := N) (N' := ⊥) (a := a)
    (h.trans (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentityBound 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at evalDistinct_2
  exact X.powBoundInProof_24 (.inl hN) evalDistinct_2

private theorem overTor {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (PrimeFieldClosure p)ˣ) {y : Ω.F}
    (hy : X.Over {N | FinrankIdentityCondition 1 0 N} y) :
    X.Over {N | FinrankIdentityCondition 1 0 N} (subgroupSub ((X.nlImpl a).tor p D r) • y) := by
  refine SubfieldActSubgroupZModModulesData.Over.mvPolynomialIdentity ?_ hy
  rw [MatrixZModCondition.torEqPow]
  refine SubfieldActSubgroupZModModulesData.SubfieldIsHomogeneousCondition.instMulIdentityCard ?_ ?_ _
  · rw [X.aevalIdentityIdentity_2]
    exact SubfieldActSubgroupZModModulesData.Over.zeta (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentitySubmoduleSubfield ha).1
  · rw [X.submoduleIdentityPowBoundEq]
    exact SubfieldActSubgroupZModModulesData.Over.zeta (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentitySubmoduleSubfield ha).2

theorem limCancel : PrimeSubfieldCondition_13 := by
  intro lim cancel limCancel_2 p _ m Ω κ X O a t v j y ha hv0Impl hj ⟨hy, hmodImpl⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have hMonoIdentity_7 : ∀ D, subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j)) =
      X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j)) := fun D =>
    DisjointEraseApplyTheory.torEqY (evalDistinctBotLe ha (submoduleFgSpanSingleton _ _) (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentityBound_2 _ _)) D _
  have starStarMulEq : ∀ D, subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • X.ζ (aevalIdentity_2 (basisVec 0)) = X.ζ (aevalIdentity_2 (basisVec 0)) :=
      fun D =>
    DisjointEraseApplyTheory.torEqY (evalDistinctBotLe ha (Submodule.fg_span_singleton _) le_rfl) D _
  have existsMatrixFull : ∀ D, (subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j))) ⊞₂
      X.ζ (aevalIdentity_2 (basisVec 0)) =
      subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) ⊞₂ X.ζ
          (aevalIdentity_2 (basisVec 0)) := by
    intro D
    calc _ = subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) •
          ((y ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j))) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0))) := by
          rw [subgroupInProof_17.boxIdentity, subgroupInProof_17.boxIdentity, hMonoIdentity_7, starStarMulEq]
      _ = _ := by rw [hmodImpl, subgroupInProof_17.boxIdentity, starStarMulEq]
  have h0 : ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) 0 = 0 := by simp [hv0Impl]
  obtain ⟨c, hc⟩ := O.submoduleLeSum a t _ ha h0
  rw [updateIdentity_15] at hc
  have tendstoGtEval : ∀ᶠ D in atTop, CondSuccCondition ((subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y ⊞₂ X.ζ
      (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j))) ⊞₂
      X.ζ (aevalIdentity_2 (basisVec 0))) (O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v.update a
          (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) ⊞₂
      X.ζ (aevalIdentity_2 (basisVec 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [existsMatrixFull]
    refine (hD.box (CondSuccCondition.reflImpl _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, hFactorialIdentity⟩ := eventually_atTop.1 tendstoGtEval
  have rangeBound_2 : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
      CondSuccCondition (subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y)
      (subgroupSub ((X.nlImpl a).tor p D' (adjoinRoot D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (overTor ha D _ hy) (overTor ha D' _ hy) ?_
    refine ((hFactorialIdentity D hD).trans (hFactorialIdentity D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 rangeBound_2
  refine ⟨y', ⟨limCancel_2 p m Ω κ X _ _ y' (fun D => overTor ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, tendstoGtEval⟩
  simpa using (hD.box (CondSuccCondition.reflImpl (X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j))) le_rfl)).box
      (CondSuccCondition.reflImpl (X.ζ (aevalIdentity_2 (basisVec 0))) le_rfl)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_14

variable {p m : ℕ}

theorem aIdentity_56 {g : stableGLModPow p m} {i : ℕ} {a : VectorModPow p m} (h0 : a 0 = 0) (hi : a i = 0)
    (hg : EquivSwapCondition g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have hAlgebraMapNeZero : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • basisVec (p := p) (j := m) l := by simp [basisVec]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne hAlgebraMapNeZero hli]

theorem spanIdentityImageSingletonEq {g : stableGLModPow p m} {i : ℕ} {a : VectorModPow p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : EquivSwapCondition g i)
    (j : ℕ) :
    valuationStrictBound g (isHomogeneousMemAlgebraMap a j) = isHomogeneousMemAlgebraMap a j := by
  rw [valuationStrictBound, isHomogeneousMemAlgebraMap, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul,
      aIdentity_56 h0 hi hg]

end PrimeSubfieldCondition_14

theorem inlInProof_23 : PrimeSubfieldCondition_14 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.zModSubfieldEq g (Or.inl (submoduleFgSpanSingleton a j)), PrimeSubfieldCondition_14.spanIdentityImageSingletonEq h0 hi hg]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (VectorModPow stableGLModPow basisVec)

variable {p m : ℕ}

private lemma submoduleSubsetSpanMem_3 {k l : ℕ} (existsDenCast : k ≠ l) : (basisVec k : VectorModPow p m) ∈ hyp (1 : stableGLModPow p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 existsDenCast, rfl⟩

private lemma valueEqZero_405 {l : ℕ} {x : VectorModPow p m} (hx : x ∈ hyp (1 : stableGLModPow p m) l) :
    x l = 0 := by
  have hle : hyp (1 : stableGLModPow p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have existsDenCast : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [ArithmeticProofFramework.ResidueGeometry.column, basisVec, existsDenCast]
  simpa using hle hx

private lemma finsuppIdentity_47 {s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) (k : ℕ)
    (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : VectorModPow p m) = c • basisVec k := by simp [basisVec]
  rw [hk, map_smul, hs k]
  simp [basisVec]

private lemma xIdentity_79 {s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) {x : VectorModPow p m}
    (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0Impl : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [finsuppIdentity_47 hs, Equiv.swap_apply_of_ne_of_ne hk0Impl hki]

private lemma equivSwapApplyLeftEq_2 {g s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) (hg0 : g.1 (basisVec 0) = basisVec 0)
    (hgi : g.1 (basisVec i) = basisVec i) (listHeightLog : valuationStrictBound g (hyp 1 0) = hyp 1 0) (hhi : valuationStrictBound g (hyp 1 i) = hyp 1 i)
    (k : ℕ) :
    s.1 (g.1 (basisVec k)) = g.1 (s.1 (basisVec k)) := by
  by_cases hk0Impl : k = 0
  · subst hk0Impl
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have hmem0 : g.1 (basisVec k) ∈ hyp (1 : stableGLModPow p m) 0 := by
    rw [← listHeightLog]; exact Submodule.mem_map_of_mem (submoduleSubsetSpanMem_3 hk0Impl)
  have hSubmoduleSubfieldEqBy : g.1 (basisVec k) ∈ hyp (1 : stableGLModPow p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (submoduleSubsetSpanMem_3 hki)
  rw [xIdentity_79 hs (valueEqZero_405 hmem0)
      (valueEqZero_405 hSubmoduleSubfieldEqBy), hs k,
    Equiv.swap_apply_of_ne_of_ne hk0Impl hki]

theorem subtypeLinearEquiv : PrimeSubgroupZModCondition := by
  intro p _ m g s i hs hg0 hgi listHeightLog hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : VectorModPow p m) = c • basisVec k := by simp [basisVec]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [equivSwapApplyLeftEq_2 hs hg0 hgi listHeightLog hhi k]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end
