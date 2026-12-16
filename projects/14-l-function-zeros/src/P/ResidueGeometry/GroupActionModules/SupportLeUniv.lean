module

public import P.ResidueGeometry.GroupActionModules.RhsHl
public import P.ResidueGeometry.GroupActionModules.StabIci
import P.ResidueGeometry.GroupActionModules.MapEqConsIffDiteEqRight

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

namespace SubfieldActSubgroupZModModulesData
open Classical in
def maxLeRange (D : ℕ) : VectorModPow p m → List (VectorModPow p m × PrimeFieldClosure p) → (mvPolynomialMatrix Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then maxLeRange D v 𝔴 else
      ((X.mvPolynomialInProof_3 v).tor p D (Units.mk0 _ h))⁻¹ * (X.mvPolynomialInProof_3 (v + l.1)).tor p D (Units.mk0 _ h) *
        maxLeRange D (v + l.1) 𝔴
open Classical in
def _root_.ArithmeticProofFramework.PrimePowerModules.supportLeUniv (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) : VectorModPow p m :=
  (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem diteEqLeftSubmoduleSubfieldEq (D : ℕ) (v : VectorModPow p m) {l : VectorModPow p m × PrimeFieldClosure p} (h : l.2 = 0)
    (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.maxLeRange D v (l :: 𝔴) = X.maxLeRange D v 𝔴 := by
  rw [maxLeRange]; exact dite_eq_left h
private theorem mvPolynomialIdentity_234 (D : ℕ) (v : VectorModPow p m) {l : VectorModPow p m × PrimeFieldClosure p} (h : l.2 ≠ 0)
    (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.maxLeRange D v (l :: 𝔴) =
      ((X.mvPolynomialInProof_3 v).tor p D (Units.mk0 _ h))⁻¹ * (X.mvPolynomialInProof_3 (v + l.1)).tor p D (Units.mk0 _ h) *
      X.maxLeRange D (v + l.1) 𝔴 := by
  rw [maxLeRange]; exact dite_eq_right h
private theorem submoduleSubfieldSubfieldEq_2 {l : VectorModPow p m × PrimeFieldClosure p} (h : l.2 = 0) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    supportLeUniv (l :: 𝔴) = supportLeUniv 𝔴 := by
  simp [supportLeUniv, h]
private theorem addIdentity_429 {l : VectorModPow p m × PrimeFieldClosure p} (h : l.2 ≠ 0) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    supportLeUniv (l :: 𝔴) = l.1 + supportLeUniv 𝔴 := by
  simp [supportLeUniv, h]

private theorem submoduleEqSubgroupSub_2 (D : ℕ) (v w : VectorModPow p m) {t : PrimeFieldClosure p} (h : t ≠ 0) :
    X.a (submoduleInProof_42 0 v) * X.gam 0 w D t =
      subgroupSub (((X.mvPolynomialInProof_3 v).tor p D (Units.mk0 _ h))⁻¹ * (X.mvPolynomialInProof_3 (v + w)).tor p D (Units.mk0 _ h)) *
        X.a (submoduleInProof_42 0 (v + w)) := by
  have e := eq_mul_inv_of_mul_eq (X.torEqSubfield (submoduleInProof_42 0 v) (X.nlImpl 0) D (Units.mk0 _ h)).symm
  have e' := eq_mul_inv_of_mul_eq (X.torEqSubfield (submoduleInProof_42 0 (v + w)) (X.nlImpl 0) D (Units.mk0 _ h)).symm
  rw [subfieldEqMvPolynomial_3] at e e'
  rw [gam, dite_eq_right h, map_mul, map_inv, map_inv, e, e', submoduleIdentity_21, map_mul]
  group

theorem submoduleEqSubgroupSub (D : ℕ) (v : VectorModPow p m) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.a (submoduleInProof_42 0 v) • X.finrankEqSubmodule D 𝔴 = subgroupSub (X.maxLeRange D v 𝔴) • (X.mvPolynomialInProof_3 (v + supportLeUniv 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil => simp [finrankEqSubmodule, subInProof_6, supportLeUniv, maxLeRange, submoduleEqMvPolynomial]
  | cons l 𝔴 ih =>
    have e : X.finrankEqSubmodule D (l :: 𝔴) = X.gam 0 l.1 D l.2 • X.finrankEqSubmodule D 𝔴 := by
      simp only [finrankEqSubmodule, subInProof_6, List.map_cons, List.prod_cons, mul_smul]
    rw [e]
    by_cases h : l.2 = 0
    · rw [X.diteEqLeftSubmoduleSubfieldEq D v h, submoduleSubfieldSubfieldEq_2 h, h, gamEqOne, one_smul, ih]
    · rw [X.mvPolynomialIdentity_234 D v h, addIdentity_429 h, ← mul_smul, X.submoduleEqSubgroupSub_2 D v l.1 h, mul_smul, ih,
        ← mul_smul, ← map_mul, add_assoc]

private theorem mvPolynomialIdentity_48 (D : ℕ) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.finrankEqSubmodule D 𝔴 = subgroupSub (X.maxLeRange D 0 𝔴) • (X.mvPolynomialInProof_3 (supportLeUniv 𝔴)).up := by
  simpa [submoduleEqZ] using X.submoduleEqSubgroupSub D 0 𝔴

private theorem torMvPolynomial {𝒩 : Set (subringInProof_5 p m)} {W : subringInProof_5 p m} (hW : ∀ u ∈ W, aevalIdentity_2 (basisVec 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (VectorModPow p m × PrimeFieldClosure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : VectorModPow p m}
    (hvImpl : v ∈ W) :
    X.SubfieldIsHomogeneousCondition 𝒩 (X.maxLeRange D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.SubfieldIsHomogeneousCondition 𝒩 ((X.mvPolynomialInProof_3 u).tor p D t).1 := fun u hu t => by
    rw [MatrixZModCondition.torEqPow]; exact SubfieldIsHomogeneousCondition.instMulIdentityCard (N := X.mvPolynomialInProof_3 u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => rw [maxLeRange]; exact SubfieldIsHomogeneousCondition.ackMembership
  | cons l 𝔴 ih =>
    have h' : ∀ l' ∈ 𝔴, l'.1 ∈ W := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 = 0
    · rw [X.diteEqLeftSubmoduleSubfieldEq D v hl]; exact ih h' hvImpl
    · have hw : v + l.1 ∈ W := W.add_mem hvImpl (h l List.mem_cons_self)
      rw [X.mvPolynomialIdentity_234 D v hl]
      exact ((tor v hvImpl _).fderivIdentity.mul (tor _ hw _)).mul (ih h' hw)

theorem overInProof_9 {𝒩 : Set (subringInProof_5 p m)} {W : subringInProof_5 p m} (hW : ∀ u ∈ W, aevalIdentity_2 (basisVec 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (VectorModPow p m × PrimeFieldClosure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.finrankEqSubmodule D 𝔴) := by
  rw [mvPolynomialIdentity_48]
  refine Over.mvPolynomialIdentity (X.torMvPolynomial hW hH D h W.zero_mem)
    (Over.zeta (hW _ (list_sum_mem fun x hx => ?_)))
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [W.zero_mem, h l hl]

section ActsBelow
variable {π : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m}

private theorem mapListSumMapMapGt_2 (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    supportLeUniv (𝔴.map fun l => (π l.1, l.2)) = π (supportLeUniv 𝔴) := by
  simp only [supportLeUniv, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => by
    simp only [Function.comp_apply]; split_ifs <;> simp

private theorem nilAckMembershipGt (hπ : SubmoduleSubfieldZModIdemMapEqCons π) (D : ℕ) (v : VectorModPow p m) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    (X.mapEqConsIff hπ).AckMembershipFderivIdentityCondition (X.maxLeRange D v 𝔴) (X.maxLeRange D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => rw [List.map_nil, maxLeRange, maxLeRange]; exact .ackMembership
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases hl : l.2 = 0
    · rw [X.diteEqLeftSubmoduleSubfieldEq D v hl, X.diteEqLeftSubmoduleSubfieldEq D (π v) (l := (π l.1, l.2)) hl]; exact ih v
    · rw [X.mvPolynomialIdentity_234 D v hl, X.mvPolynomialIdentity_234 D (π v) (l := (π l.1, l.2)) hl, ← map_add π v l.1]
      exact ((X.mvPolynomialTor hπ v D _).fderivIdentity.mul (X.mvPolynomialTor hπ (v + l.1) D _)).mul (ih (v + l.1))

private theorem mapZeroMvPolynomialGt (hπ : SubmoduleSubfieldZModIdemMapEqCons π) (D : ℕ) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    (X.mapEqConsIff hπ).TendstoStepCondition (X.finrankEqSubmodule D 𝔴) (X.finrankEqSubmodule D (𝔴.map fun l => (π l.1, l.2))) := by
  have c := X.nilAckMembershipGt hπ D 0 𝔴
  rw [map_zero] at c
  rw [mvPolynomialIdentity_48, mvPolynomialIdentity_48, mapListSumMapMapGt_2]
  exact .mvPolynomialIdentity c.1 c.2 (X.mvPolynomialInProof_360 hπ _)

private def cardLeMul (z : List ((VectorModPow p m × (ι → PrimeFieldClosure p)) × ℕ)) : List (ℕ × (ι → PrimeFieldClosure p)) :=
  z.map fun q => (q.2, q.1.2)

private theorem valuationBoundSubfieldNodup_3 (hπ : SubmoduleSubfieldZModIdemMapEqCons π) {z : List ((VectorModPow p m × (ι → PrimeFieldClosure p)) × ℕ)}
    (hz : ∀ q ∈ z, π (basisVec q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.mapEqConsIff hπ).TendstoStepCondition (X.valuationBound_13 (subfieldNodup p m (cardLeMul z)) D i) (X.valuationBound_13 (z.map Prod.fst) D i) := by
  have e : ((subfieldNodup p m (cardLeMul z)).at i).map (fun l => (π l.1, l.2)) =
      (submoduleSubfieldSubfield_2.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [subfieldNodup, cardLeMul, submoduleSubfieldSubfield_2.at, List.map_map]
    exact List.map_congr_left fun q hq => by simp [hz q hq]
  have c := X.mapZeroMvPolynomialGt hπ D ((subfieldNodup p m (cardLeMul z)).at i)
  rw [e, X.eraseIdentity] at c
  exact c
end ActsBelow

private theorem valueNeZero_313 {z : List ((VectorModPow p m × (ι → PrimeFieldClosure p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) :
    ∀ l ∈ cardLeMul z, l.1 ≠ 0 := fun l hl => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem valuationBound_47 {𝔴 mulIdentity_1576 : submoduleSubfieldSubfield_2 p m ι} (h : 𝔴.Perm mulIdentity_1576) : AtTopCondition p (X.valuationBound_13 𝔴) (X.valuationBound_13 mulIdentity_1576) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := submoduleSubfieldEqNodup 𝔴
  obtain ⟨z', hzzImpl, rfl⟩ := permIdentity Prod.fst h z rfl
  have aEqZero_2 : ((cardLeMul z).map Prod.fst).Nodup := by simpa [cardLeMul, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.valuationBoundSubfieldNodup aEqZero_2 (valueNeZero_313 fun q hq => (hz q hq).1) (hzzImpl.map _)
  have hz' : ∀ q ∈ z', π (basisVec q.2) = q.1.1.erase 0 := fun q hq => (hz q (hzzImpl.mem_iff.2 hq)).2
  exact ⟨c, hc.mono fun D hD i => MatrixZModCondition.ofForall_2 (X.valuationBoundSubfieldNodup_3 hπ (fun q hq => (hz q hq).2) D i)
    (X.valuationBoundSubfieldNodup_3 hπ hz' D i) (hD i)⟩

theorem valuationBound_38 (𝔴 : submoduleSubfieldSubfield_2 p m ι) : AtTopOfForallCondition (X.nlImpl 0) p (X.valuationBound_13 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := submoduleSubfieldEqNodup 𝔴
  have aEqZero_2 : ((cardLeMul z).map Prod.fst).Nodup := by simpa [cardLeMul, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.valuationBoundSubfieldNodup_2 aEqZero_2 (valueNeZero_313 fun q hq => (hz q hq).1)
  have cp := X.valuationBoundSubfieldNodup_3 hπ fun q hq => (hz q hq).2
  refine ⟨c, hc.mono fun D hD i f hf hper => ?_⟩
  have cf := X.mvPolynomialInProof_304 hπ 0 f
  rw [map_zero, X.mvPolynomialIdentity_33] at cf
  exact MatrixZModCondition.tendstoGtOfForall cf (cp D i) (cp D i) (hD i f hf hper)
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
