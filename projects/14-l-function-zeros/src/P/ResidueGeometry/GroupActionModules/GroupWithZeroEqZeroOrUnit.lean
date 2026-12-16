module

public import P.ResidueGeometry.GroupActionModules.SubfieldSubmoduleCondition
import P.ResidueGeometry.GroupActionModules.TorEraseNe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

namespace SubfieldActSubgroupZModModulesData
open Classical in
def gam (a : ℕ) (u : VectorModPow p m) (D : ℕ) (t : PrimeFieldClosure p) : subgroupInProof_17 (Ω.Sub Unit) :=
  if h : t = 0 then 1 else subgroupSub ((X.nlImpl a).tor p D (Units.mk0 t h))⁻¹ * X.a (submoduleInProof_42 a u) *
    subgroupSub ((X.nlImpl a).tor p D (Units.mk0 t h))
theorem gamEqOne (a : ℕ) (u : VectorModPow p m) (D : ℕ) : X.gam a u D 0 = 1 := dif_pos rfl
private theorem gamEqTor_2 (a : ℕ) (u : VectorModPow p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.gam a u D t =
      subgroupSub ((X.nlImpl a).tor p D t)⁻¹ * X.a (submoduleInProof_42 a u) * subgroupSub ((X.nlImpl a).tor p D t) := by
  rw [gam, dif_neg t.ne_zero, Units.mk0_val]
theorem gamEqOne_2 (a D : ℕ) (t : PrimeFieldClosure p) : X.gam a 0 D t = 1 := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t <;> simp [gamEqOne, gamEqTor_2, submoduleEqZ]
theorem gamIdentity_7 (a : ℕ) (u u' : VectorModPow p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.gam a (u + u') D t = X.gam a u D t * X.gam a u' D t := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t <;> simp [gamEqOne, gamEqTor_2, submoduleIdentity_21]
  group
theorem torEqGam (a : ℕ) (u : VectorModPow p m) (D : ℕ) (r : (PrimeFieldClosure p)ˣ) (t : PrimeFieldClosure p) :
    subgroupSub ((X.nlImpl a).tor p D r)⁻¹ * X.gam a u D t * subgroupSub ((X.nlImpl a).tor p D r) =
      X.gam a u D (r * t) := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
  · simp [gamEqOne]
  rw [← Units.val_mul, mul_comm r t, gamEqTor_2, gamEqTor_2]
  simp only [map_mul, mul_inv_rev, map_inv]
  group
private theorem gamEqTor (a : ℕ) (u : VectorModPow p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) {N : subringInProof_5 p m} (h : ModulesCondition N)
    (hN : ConstantHAbcStatementCondition (Finsupp.single a 1) N) :
    X.gam a u D t • X.ζ N = subgroupSub ((X.nlImpl a).tor p D t)⁻¹ • X.ζ (valuationStrictBound (submoduleInProof_42 a u) N) := by
  rw [gamEqTor_2, mul_smul, mul_smul, DisjointEraseApplyTheory.torEqY (n := X.nlImpl a) (X.powBoundInProof_24 h hN),
    X.zModSubfieldEq _ h]
theorem gamIdentity_10 (a : ℕ) (u : VectorModPow p m) (D : ℕ) (t : PrimeFieldClosure p) {N : subringInProof_5 p m} (h : ModulesCondition N)
    (hN : N ≤ hyp 1 a) : X.gam a u D t • X.ζ N = X.ζ N := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
  · rw [gamEqOne, one_smul]
  have k := DisjointEraseApplyTheory.finsuppSingle_15 hN
  rw [X.gamEqTor a u D t h k, DisjointEraseApplyTheory.submoduleEqN _ hN,
    DisjointEraseApplyTheory.torEqY_2 (n := X.nlImpl a) (X.powBoundInProof_24 h k)]

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem gamIdentity_35 (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.gam a (basisVec b) D t • X.ζ (primrecGtUnpair_2 i a b 0) = X.argInProof_4 i a b 1 D t ∧
      (X.gam a (basisVec b) D t)⁻¹ • X.ζ (primrecGtUnpair_2 i a b 0) = X.argInProof_4 i a b (-1) D t := by
  have e := X.gamIdentity_7 a (basisVec b) (-basisVec b) D t
  rw [add_neg_cancel, gamEqOne_2, eq_comm, mul_eq_one_iff_inv_eq] at e
  have f := DisjointEraseApplyTheory.submoduleEqAdd (i := i) h (0 : ZMod (p ^ (m + 1)))
  have g := fun u => X.gamEqTor a u D t (.inl (DisjointEraseApplyTheory.aevalIdentitySup i a b 0)) (DisjointEraseApplyTheory.zMod_93 _)
  rw [e, g, g, ← neg_one_smul (ZMod (p ^ (m + 1))), f, ← one_smul (ZMod (p ^ (m + 1))) (basisVec b), f,
    zero_add, zero_add]
  exact ⟨rfl, rfl⟩
private theorem mulEqTor_2 (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (PrimeFieldClosure p)ˣ) :
    X.argInProof_4 i a b s D (t * r) = subgroupSub ((X.nlImpl a).tor p D r)⁻¹ • X.argInProof_4 i a b s D t := by
  simp only [argInProof_4, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem subringConditionFinsupp_2 {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.SubringCondition_6 (Finsupp.single a 1) (primrecGtUnpair_2 i a b s) :=
  DisjointEraseApplyTheory.subringConditionFinsupp_2 X h hs
private theorem gamGt_5 (s t r : ι → (PrimeFieldClosure p)ˣ) (hr : ∀ x, (s x : PrimeFieldClosure p) + t x = r x) :
    AtTopCondition p (fun D x => ((X.gam a (basisVec b) D (t x))⁻¹ * X.gam a (basisVec b) D (r x) *
      (X.gam a (basisVec b) D (s x))⁻¹) • X.ζ (primrecGtUnpair_2 i a b 0)) fun _ _ => X.ζ (primrecGtUnpair_2 i a b 0) := by
  refine (AtTopCondition.of_eqImpl fun D x => ?_).trans (((AtTopCondition.comp (DisjointEraseApplyTheory.subringBGtSubmodule X hi h)
    fun _ x => ⟨(s x * (r x)⁻¹, t x * (r x)⁻¹), by simp [← add_mul, hr]⟩).smul fun D x =>
      (X.gam a (basisVec b) D (t x))⁻¹ * subgroupSub ((X.nlImpl a).tor p D (r x))⁻¹).trans
    (AtTopCondition.of_eqImpl fun D x => ?_))
  · have e := X.mulEqTor_2 (i := i) (a := a) (b := b) (-1) D (r x) (s x * (r x)⁻¹)
    rw [inv_mul_cancel_right] at e
    rw [mul_smul, mul_smul, (X.gamIdentity_35 h D (s x)).2, e, X.gamEqTor_2 a _ D (r x)]
    simp only [map_inv, mul_smul, smul_inv_smul]
  · dsimp only
    rw [mul_smul, ← X.mulEqTor_2, inv_mul_cancel_right, ← (X.gamIdentity_35 h D (t x)).1, inv_smul_smul]
theorem gamGt_2 (s t : ι → PrimeFieldClosure p) (hst : ∀ x, s x + t x ≠ 0) :
    AtTopCondition p (fun D x => ((X.gam a (basisVec b) D (t x))⁻¹ * X.gam a (basisVec b) D (s x + t x) *
      (X.gam a (basisVec b) D (s x))⁻¹) • X.ζ (primrecGtUnpair_2 i a b 0)) fun _ _ => X.ζ (primrecGtUnpair_2 i a b 0) := by
  refine AtTopCondition.finiteRangeBddAbove (fun x => s x = 0 ∨ t x = 0) fun j => ?_
  by_cases hj : j
  · exact AtTopCondition.of_eqImpl fun D x => by obtain e | e := x.2.mpr hj <;> simp [e, gamEqOne]
  have n (x : {x // (s x = 0 ∨ t x = 0) = j}) := not_or.1 (hj ∘ x.2.mp)
  exact X.gamGt_5 hi h (ι := {x // _ = j}) (fun x => .mk0 (s x) (n x).1)
    (fun x => .mk0 (t x) (n x).2) (fun x => .mk0 (s x + t x) (hst x)) fun _ => rfl
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
