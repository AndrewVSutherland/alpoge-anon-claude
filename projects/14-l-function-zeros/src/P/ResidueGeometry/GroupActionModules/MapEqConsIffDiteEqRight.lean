module

public import P.ResidueGeometry.GroupActionModules.RhsHl
public import P.ResidueGeometry.GroupActionModules.StabIci
import P.ResidueGeometry.GroupActionModules.Low
import P.ResidueGeometry.GroupActionModules.DomLCongrSingleK

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ}

theorem submoduleIdentity_31 [Fact p.Prime] (a : ℕ) (u : VectorModPow p m) : valuationStrictBound (submoduleInProof_42 a u) (hyp 1 a) = hyp 1 a :=
  submoduleLinearEquivEq fun v => by simp [subgroupZModIff, submoduleEqErase]

theorem submoduleIdentity_193 (a : ℕ) (u : VectorModPow p m) : submoduleInProof_42 a (u.erase a) = submoduleInProof_42 a u :=
  Subtype.ext (LinearEquiv.ext fun v => by simp [submoduleEqErase])

structure SubmoduleSubfieldZModIdemMapEqCons (π : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m) : Prop where
  idem : ∀ v, π (π v) = π v
  signIdentity : ∀ᶠ l in atTop, π (basisVec l) = basisVec l
  centre : π (basisVec 0) = basisVec 0
  coord : ∀ v, π v 0 = v 0

namespace SubmoduleSubfieldZModIdemMapEqCons
variable {π : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} (h : SubmoduleSubfieldZModIdemMapEqCons π)
include h

theorem subMemLinearMap (v : VectorModPow p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem isComplLinearMap : IsCompl (LinearMap.ker π) (LinearMap.range π) :=
  (LinearMap.IsIdempotentElem.isCompl (LinearMap.ext h.idem)).symm

theorem linearMapRange_2 : AtTopCondition_4 (LinearMap.range π) := h.signIdentity.mono fun _ hl => ⟨_, hl⟩

theorem linearMapKer_5 : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.signIdentity
  rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub (LinearMap.ext h.idem),
    LinearMap.range_eq_map,
    ← Finsupp.basisSingleOne.span_eq, Submodule.map_span, ← Set.range_comp]
  refine Submodule.fg_span ((((Set.finite_Iio d).image fun l => (1 - π) (basisVec l)).insert 0).subset ?_)
  rintro _ ⟨l, rfl⟩
  rcases lt_or_ge l d with hl | hl
  · exact Or.inr ⟨l, hl, rfl⟩
  · exact Or.inl (show basisVec l - π (basisVec l) = 0 from sub_eq_zero.2 (hd l hl).symm)

theorem valueEqZero_730 {v : VectorModPow p m} (hvImpl : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord, LinearMap.mem_ker.1 hvImpl, Finsupp.zero_apply]

private theorem linearMapBound_4 : LinearMap.ker π ≤ hyp 1 0 := fun _ hvImpl => subgroupZModIff.2 (h.valueEqZero_730 hvImpl)

theorem eraseIdentity_6 (v : VectorModPow p m) : π (basisVec 0 + v.erase 0) = basisVec 0 + (π v).erase 0 := by
  have e (w : VectorModPow p m) : w.erase 0 = w - w 0 • basisVec 0 := by
    rw [Finsupp.smul_single_one]
    exact eq_sub_of_add_eq' (Finsupp.single_add_erase 0 w)
  rw [e, e, map_add, map_sub, map_smul, h.centre, h.coord]

theorem aevalIdentityIdentity_65 (x : VectorModPow p m) : aevalIdentity_2 x ⊔ LinearMap.ker π = aevalIdentity_2 (π x) ⊔ LinearMap.ker π := by
  have k := h.subMemLinearMap x
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (π x)) k
  · simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self x) k

theorem disjointAevalIdentity {x : VectorModPow p m} (hx : x 0 = 1) : Disjoint (aevalIdentity_2 x) (LinearMap.ker π) := by
  rw [Submodule.disjoint_def]
  rintro _ hy hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have := h.valueEqZero_730 hk
  simp_all
end SubmoduleSubfieldZModIdemMapEqCons

theorem submoduleSubfieldEqNodup {β : Type} (𝔴 : List (VectorModPow p m × β)) :
    ∃ π : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m, SubmoduleSubfieldZModIdemMapEqCons π ∧ ∃ z : List ((VectorModPow p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧
        ∀ q ∈ z, q.2 ≠ 0 ∧ π (basisVec q.2) = q.1.1.erase 0 := by
  obtain ⟨d, d0, lt⟩ : ∃ d, 0 < d ∧ ∀ q ∈ 𝔴, ∀ j ∈ q.1.support, j < d :=
    ⟨(𝔴.map fun q => q.1.support.sup id).sum + 1, Nat.succ_pos _, fun q hq j hj => Nat.lt_succ_of_le
      ((Finset.le_sup (f := id) hj).trans (List.le_sum_of_mem (List.mem_map_of_mem hq)))⟩
  let f : ℕ → VectorModPow p m := fun k =>
    if h : d ≤ k ∧ k - d < 𝔴.length then (𝔴[k - d]'h.2).1.erase 0 else basisVec k
  let π := Finsupp.linearCombination (ZMod (p ^ (m + 1))) f
  have algebraicNumbersOfBijective (k : ℕ) : π (basisVec k) = f k := by simp [π]
  have fix (v : VectorModPow p m) (hvImpl : ∀ j ∈ v.support, j < d) : π v = v := by
    conv_rhs => rw [← v.sum_single]
    exact Finsupp.sum_congr fun j hj => by simp [f, (hvImpl j hj).not_ge]
  have cases (k : ℕ) (c : d ≤ k ∧ k - d < 𝔴.length) : f k = (𝔴[k - d]'c.2).1.erase 0 :=
    dite_eq_left c
  have idem (k : ℕ) : π (π (basisVec k)) = π (basisVec k) := by
    rw [algebraicNumbersOfBijective]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c]
      refine fix _ fun j hj => lt _ (List.getElem_mem c.2) j ?_
      rw [Finsupp.support_erase] at hj
      exact Finset.mem_of_mem_erase hj
    · rw [show f k = basisVec k from dite_eq_right c, algebraicNumbersOfBijective, show f k = basisVec k from dite_eq_right c]
  have coord (k : ℕ) : π (basisVec k) 0 = basisVec k 0 := by
    rw [algebraicNumbersOfBijective]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c, Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · rw [show f k = basisVec k from dite_eq_right c]
  have mulEqSub_2 : π ∘ₗ π = π := Finsupp.lhom_ext' fun k => LinearMap.ext_ring (idem k)
  have coord' : Finsupp.lapply 0 ∘ₗ π = Finsupp.lapply 0 :=
    Finsupp.lhom_ext' fun k => LinearMap.ext_ring (coord k)
  refine ⟨π, ⟨LinearMap.congr_fun mulEqSub_2,
    eventually_atTop.2 ⟨d + 𝔴.length, fun l hl => (algebraicNumbersOfBijective l).trans (dite_eq_right (by omega))⟩,
    (algebraicNumbersOfBijective 0).trans (dite_eq_right (by omega)), LinearMap.congr_fun coord'⟩,
    𝔴.zipIdx d, List.zipIdx_map_fst .., ?_, fun q hq => ?_⟩
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hq
    exact ⟨by omega, (algebraicNumbersOfBijective _).trans ((cases _ ⟨h1, by omega⟩).trans (by rw [h3]))⟩

theorem permIdentity {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  rintro z rfl
  obtain ⟨z', e, hz⟩ := (congrFun₂ (List.eq_map_comp_perm f) l' z).mpr h.symm
  exact ⟨z', hz.symm, e.symm⟩

namespace MatrixZModCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {n : MatrixZModCondition M} {u u₀ v v₀ : (mvPolynomialMatrix M)ˣ}
def AckMembershipFderivIdentityCondition (n : MatrixZModCondition M) (u u₀ : (mvPolynomialMatrix M)ˣ) : Prop := n.StabStepCondition u.1 u₀.1 ∧ n.StabStepCondition u⁻¹.1 u₀⁻¹.1
theorem AckMembershipFderivIdentityCondition.ackMembership : n.AckMembershipFderivIdentityCondition 1 1 := ⟨.ackMembership, .ackMembership⟩
theorem AckMembershipFderivIdentityCondition.fderivIdentity (h : n.AckMembershipFderivIdentityCondition u u₀) : n.AckMembershipFderivIdentityCondition u⁻¹ u₀⁻¹ := ⟨h.2, by simpa only [inv_inv] using h.1⟩
theorem AckMembershipFderivIdentityCondition.mul (h : n.AckMembershipFderivIdentityCondition u u₀) (h' : n.AckMembershipFderivIdentityCondition v v₀) : n.AckMembershipFderivIdentityCondition (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, h'.2.mul h.2⟩
end MatrixZModCondition

namespace SubfieldActSubgroupZModModulesData
variable [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

theorem subfieldEqMvPolynomial_3 (v : VectorModPow p m) : X.subfieldInProof_8 (submoduleInProof_42 0 v) (X.nlImpl 0) = X.mvPolynomialInProof_3 v := by
  rw [← mvPolynomialIdentity_33, X.subfieldEqMvPolynomial_2 (submoduleIdentity_31 0 v) (submoduleEqErase_2 0 v), Finsupp.erase_zero, map_zero,
    add_zero]

theorem submoduleEqMvPolynomial (v : VectorModPow p m) : X.a (submoduleInProof_42 0 v) • X.ζ (aevalIdentity_2 (basisVec 0)) = (X.mvPolynomialInProof_3 v).up := by
  rw [X.zModSubfieldEq _ (.inl (Submodule.fg_span_singleton _)), aevalIdentityIdentity_3, submoduleEqErase_2]
  rfl

theorem eraseIdentity (D : ℕ) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.finrankEqSubmodule D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.finrankEqSubmodule D 𝔴 := by
  simp [finrankEqSubmodule, subInProof_6, gam, submoduleIdentity_193, Function.comp_def]

variable {π : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} (h : SubmoduleSubfieldZModIdemMapEqCons π)
def mapEqConsIff : MatrixZModCondition Ω := X.oneLtLog h.linearMapKer_5 h.linearMapRange_2 h.isComplLinearMap

theorem mvPolynomialInProof_360 (v : VectorModPow p m) : (X.mapEqConsIff h).TendstoStepCondition (X.mvPolynomialInProof_3 v).up (X.mvPolynomialInProof_3 (π v)).up := by
  have one (w : VectorModPow p m) : (basisVec 0 + w.erase 0 : VectorModPow p m) 0 = 1 := by simp
  have ad (w : VectorModPow p m) : ModulesCondition (aevalIdentity_2 w) := .inl (Submodule.fg_span_singleton w)
  have e := h.eraseIdentity_6 v
  refine .limSubConst (X.hAInProof _ _ _ (ad _) ?_)
    ((X.aevalIdentityIdentity_27 (one v)).trans (X.aevalIdentityIdentity_27 (one _)).symm) ?_
  · have hN : aevalIdentity_2 (basisVec 0 + (π v).erase 0) ≤ LinearMap.range π :=
      (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, e⟩
    rw [inf_eq_left.2 hN, sup_eq_right.2 inf_le_left]
  · change X.ζ (aevalIdentity_2 _) ⊞₂ X.ζ (LinearMap.ker π) = X.ζ (aevalIdentity_2 _) ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.aevalIdentityIdentity_11 (ad _) (.inl h.linearMapKer_5) (h.disjointAevalIdentity (one v)),
      ← X.aevalIdentityIdentity_11 (ad _) (.inl h.linearMapKer_5) (h.disjointAevalIdentity (one _)), h.aevalIdentityIdentity_65, e]

theorem mvPolynomialInProof_670 (v : VectorModPow p m) : (X.mapEqConsIff h).TendstoStepCondition (X.mvPolynomialInProof_3 v).totalDegreeIffEval (X.mvPolynomialInProof_3 (π v)).totalDegreeIffEval := by
  refine .zeroDivStab (X.hAInProof _ _ _ (.inr ((eventually_gt_atTop 0).mono fun _ hl =>
    subgroupZModIff.2 (Finsupp.single_eq_of_ne (by omega)))) ?_)
  rw [inf_eq_right.2 h.linearMapBound_4, inf_comm, ← sup_inf_assoc_of_le _ h.linearMapBound_4,
    h.isComplLinearMap.sup_eq_top, top_inf_eq]

theorem mvPolynomialInProof_304 (v : VectorModPow p m) (f : ℝ → PrimeFieldClosure p) : (X.mapEqConsIff h).StabStepCondition ((X.mvPolynomialInProof_3 v).instMulIdentityCard f) ((X.mvPolynomialInProof_3 (π v)).instMulIdentityCard f) :=
by
  have k : (X.mvPolynomialInProof_3 v).DifferentiableOnIccCondition (X.mapEqConsIff h).up := X.mvPolynomialInProof_196 v (.inl h.linearMapKer_5) h.linearMapBound_4
  exact MatrixZModCondition.StabStepCondition.instMulIdentityCard k (X.mvPolynomialInProof_360 h v) (X.mvPolynomialInProof_670 h v) f

theorem mvPolynomialTor (v : VectorModPow p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    (X.mapEqConsIff h).AckMembershipFderivIdentityCondition ((X.mvPolynomialInProof_3 v).tor p D t) ((X.mvPolynomialInProof_3 (π v)).tor p D t) := by
  rw [MatrixZModCondition.AckMembershipFderivIdentityCondition, ← map_inv, ← map_inv, MatrixZModCondition.torEqPow, MatrixZModCondition.torEqPow, MatrixZModCondition.torEqPow, MatrixZModCondition.torEqPow]
  exact ⟨X.mvPolynomialInProof_304 h v _, X.mvPolynomialInProof_304 h v _⟩
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
