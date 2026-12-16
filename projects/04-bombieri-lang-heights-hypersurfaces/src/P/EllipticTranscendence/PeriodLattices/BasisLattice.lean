import Mathlib
import P.EllipticTranscendence.PeriodLattices.ExistsMulMemOfAlgebraMapMemMap
import P.EllipticTranscendence.PeriodLattices.IsIntegral
import P.EllipticTranscendence.PeriodLattices.PeriodPairDerivWeierstrassP
import P.EllipticTranscendence.IsogenyEstimates.MulLtOneRatFunc

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

noncomputable section

theorem arrIdentityIffLattice (l : ℂ) (L : PeriodPair) (hf : lIdentity L (arrIdentity l) = f l) :
    (∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) = toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b) ∧
      (∀ z : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z = 0 ↔ z ∈ L.lattice) ∧
      Function.Surjective (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l)) := by
  have h := IsogenyEstimates.TranscendenceMethod.analyticAtMemSingleton L (arrIdentity l)
  rw [weierstrassCurveIdentity L l hf] at h
  exact h

section Sums

variable (l : ℂ) (L L' : PeriodPair)

theorem periodPairEqPointSubmodule (haddImpl : ∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) =
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b)
    (hkerImpl : ∀ z : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z = 0 ↔ z ∈ L.lattice) (hlength : L.lattice ≤ L'.lattice)
    [Finite (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    PeriodPair.weierstrassP L' z - arrIdentity l / 3 =
      pointSubmodule (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z) + ∑ T ∈ (subsetToFinite l (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l))).toFinset,
        (pointSubmodule (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z + T) - pointSubmodule T) := by
  set C := addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) with hC
  set S := toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z with hS
  have hfin : (C : Set (weierstrassCurveSubmodule l).toAffine.Point).Finite := Set.toFinite _
  have hLz : z ∉ L.lattice := fun h => hz (hlength h)
  have key := aEqToFinset l L L' haddImpl hkerImpl hlength hfin (fun w => 1 / (z - w) ^ 2 - 1 / w ^ 2) _
    (L'.hasSum_weierstrassP z)
  simp only [latticeEqPeriodPair_3 L] at key
  rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, toAffineEqToFinset l C] at key
  obtain ⟨hPowerSeriesIdentity_8, hZeroMem⟩ := repEqT l L L' haddImpl 0 C.zero_mem
  have hRepIdentity_2 : rep l L L' 0 ∈ L.lattice := (hkerImpl _).mp hZeroMem
  rw [PeriodPair.weierstrassP_sub_coe L z ⟨_, hRepIdentity_2⟩,
    PeriodPair.weierstrassP_coe L ⟨_, hRepIdentity_2⟩, sub_zero] at key
  have htermImpl : ∀ T ∈ (subsetToFinite l C).toFinset,
      PeriodPair.weierstrassP L (z - rep l L L' T) - PeriodPair.weierstrassP L (rep l L L' T) =
        pointSubmodule (S - T) - pointSubmodule T := by
    intro T hT
    rw [toFinsetIff] at hT
    obtain ⟨hm, hψ⟩ := repEqT l L L' haddImpl T hT.1
    have hltImpl : rep l L L' T ∉ L.lattice := fun h => hT.2 (hψ ▸ (hkerImpl _).mpr h)
    have hznImpl : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (hlength h) hm; rwa [sub_add_cancel] at this)
    have e1 := (pointSubmoduleEqArrIdentity l L hkerImpl _ hznImpl).1
    have e2 := (pointSubmoduleEqArrIdentity l L hkerImpl _ hltImpl).1
    rw [subMemLattice l L haddImpl, hψ] at e1
    rw [hψ] at e2
    rw [e1, e2]
    simp only [periodPairWeierstrassP_2]
    ring
  rw [Finset.sum_congr rfl htermImpl] at key
  have hS' := (pointSubmoduleEqArrIdentity l L hkerImpl z hLz).1
  have hr := toFinsetIdentity_5 l C (fun T => pointSubmodule (S + T) - pointSubmodule T)
  simp only [pointSubmoduleIdentity, ← sub_eq_add_neg] at hr
  rw [← hr, key, hS']
  simp only [periodPairWeierstrassP_2]
  ring

theorem arrIdentityIdentity_4 (haddImpl : ∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) =
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b)
    (hkerImpl : ∀ z : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z = 0 ↔ z ∈ L.lattice) (hlength : L.lattice ≤ L'.lattice)
    [Finite (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    periodPairDerivWeierstrassP L' z = ∑ᶠ T ∈ (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) : Set (weierstrassCurveSubmodule l).toAffine.Point),
      IsogenyEstimates.V.pointSubmodule_2 (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z + T) := by
  set C := addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) with hC
  set S := toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z with hS
  have hfin : (C : Set (weierstrassCurveSubmodule l).toAffine.Point).Finite := Set.toFinite _
  have key := aEqToFinset l L L' haddImpl hkerImpl hlength hfin (fun w => -2 / (z - w) ^ 3) _
    (L'.hasSum_derivWeierstrassP z)
  simp only [latticeEqPeriodPair_2 L] at key
  have htermImpl : ∀ T ∈ hfin.toFinset,
      PeriodPair.derivWeierstrassP L (z - rep l L L' T) / 2 = IsogenyEstimates.V.pointSubmodule_2 (S + -T) := by
    intro T hT
    rw [Set.Finite.mem_toFinset] at hT
    obtain ⟨hm, hψ⟩ := repEqT l L L' haddImpl T hT
    have hznImpl : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (hlength h) hm; rwa [sub_add_cancel] at this)
    have e1 := (pointSubmoduleEqArrIdentity l L hkerImpl _ hznImpl).2
    rw [subMemLattice l L haddImpl, hψ, sub_eq_add_neg] at e1
    rw [e1]; rfl
  have hneg : ∑ T ∈ hfin.toFinset, IsogenyEstimates.V.pointSubmodule_2 (S + -T) = ∑ T ∈ hfin.toFinset, IsogenyEstimates.V.pointSubmodule_2 (S + T) := by
    apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T _; simp
    · intro T _; simp
    · intro T _; rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hneg, ← Finset.sum_congr rfl htermImpl,
    ← Finset.sum_div, ← key]
  rfl

end Sums

end

end IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

namespace IsogenyEstimates.TranscendenceMethod

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

theorem hlengthArrIdentity_2 : IsogenyEstimates.TranscendenceMethod.U.PeriodPairLIdentityCondition_2 := by
  intro l L L' hf hlength
  obtain ⟨haddImpl, hkerImpl, -⟩ := arrIdentityIffLattice l L hf
  obtain ⟨hAlgebraMapNeZero, hl1Impl⟩ := inrNeZero_2 l L haddImpl hkerImpl
  have := arrIdentity_2 l L L' haddImpl hkerImpl hlength
  refine ⟨inferInstance, fun z hz => ?_⟩
  have hLz : z ∉ L.lattice := fun h => hz (hlength h)
  have hSC : ∀ T ∈ addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l), toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z ≠ IsogenyEstimates.V.toAffinePoint l ℂ T := by
    intro T hT he
    rw [tIdentity_12] at he
    obtain ⟨w, hw, rfl⟩ := (arrIdentityIffLattice_3 l L L' haddImpl T).mp hT
    have := (arrIdentityIffLattice_2 l L haddImpl hkerImpl z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (hlength this) hw; rwa [sub_add_cancel] at h2)
  have h1 := IsogenyEstimates.V.submoduleKey_2 ℂ l hAlgebraMapNeZero hl1Impl (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l)) ℂ
    (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z) hSC
  simp only [tIdentity_12, Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [finsum_mem_eq_finite_toFinset_sum _ (IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory.subsetToFinite l _)] at h1
  rw [periodPairEqPointSubmodule l L L' haddImpl hkerImpl hlength z hz, ← (pointSubmoduleEqArrIdentity l L hkerImpl z hLz).1]
  exact h1.symm

theorem hlengthArrIdentity_3 : IsogenyEstimates.TranscendenceMethod.U.PeriodPairLIdentityCondition_6 := by
  intro l L L' hf hlength z hz
  obtain ⟨haddImpl, hkerImpl, -⟩ := arrIdentityIffLattice l L hf
  obtain ⟨hAlgebraMapNeZero, hl1Impl⟩ := inrNeZero_2 l L haddImpl hkerImpl
  have := arrIdentity_2 l L L' haddImpl hkerImpl hlength
  have hLz : z ∉ L.lattice := fun h => hz (hlength h)
  have hSC : ∀ T ∈ addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l), toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z ≠ IsogenyEstimates.V.toAffinePoint l ℂ T := by
    intro T hT he
    rw [tIdentity_12] at he
    obtain ⟨w, hw, rfl⟩ := (arrIdentityIffLattice_3 l L L' haddImpl T).mp hT
    have := (arrIdentityIffLattice_2 l L haddImpl hkerImpl z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (hlength this) hw; rwa [sub_add_cancel] at h2)
  have h1 := IsogenyEstimates.V.submoduleKey ℂ l hAlgebraMapNeZero hl1Impl (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l)) ℂ
    (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z) hSC
  simp only [tIdentity_12, Algebra.algebraMap_self] at h1
  rw [arrIdentityIdentity_4 l L L' haddImpl hkerImpl hlength z hz, ← (pointSubmoduleEqArrIdentity l L hkerImpl z hLz).1,
    ← (pointSubmoduleEqArrIdentity l L hkerImpl z hLz).2]
  exact h1.symm

end IsogenyEstimates.TranscendenceMethod

namespace IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

noncomputable section

theorem evalEqPeriodPair (L : PeriodPair) (c z : ℂ) (hz : z ∉ L.lattice) :
    periodPairDerivWeierstrassP L z ^ 2 = (lIdentity L c).eval (periodPairWeierstrassP_2 L c z) := by
  have h := L.derivWeierstrassP_sq z hz
  simp only [periodPairDerivWeierstrassP, periodPairWeierstrassP_2, lIdentity, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination h / 4

theorem evalEqExpSym (l : ℂ) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) (expSym : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point)
    [Finite expSym] (a v w : ℂ) (h : MatrixConditionZModCondition (RingHom.id ℂ) a (IsogenyEstimates.V.submoduleZMod_4 l expSym) v w) :
    (f l).eval a * w ^ 2 = (g l expSym).eval v := by
  obtain ⟨p, q, hq, hz, hvImpl, hw⟩ := h
  have hq0Impl : q ≠ 0 := by rintro rfl; simp at hq
  have H := IsogenyEstimates.V.submoduleSubEqZero ℂ l hAlgebraMapNeZero hl1Impl expSym
  rw [hz, algebraMapIdentity_85 p q hq0Impl] at H
  have hqa := algebraMapNeZero_9 hq0Impl
  simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C] at H
  generalize hP : derivative p * q - p * derivative q = P at H hw
  have H2 : algebraMap ℂ[X] (RatFunc ℂ) (f l * P ^ 2) =
      algebraMap ℂ[X] (RatFunc ℂ) ((p ^ 3 + C (arrIdentity l) * p ^ 2 * q + C (l - 5 * linearIndependentIff l expSym) * p * q ^ 2 +
        C (-4 * arrIdentity l * linearIndependentIff l expSym - 7 * spanIff l expSym) * q ^ 3) * q) := by
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C] at H ⊢
    field_simp at H
    linear_combination H
  have E := congrArg (Polynomial.eval a) (injectiveAlgebraMap_14 H2)
  simp only [eval_mul, eval_pow, eval_add, eval_C] at E
  simp only [Polynomial.eval₂_id] at hq hvImpl hw
  rw [hvImpl, hw]
  simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  field_simp
  linear_combination E

end

end IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

namespace IsogenyEstimates.TranscendenceMethod

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

theorem hlengthArrIdentity : IsogenyEstimates.TranscendenceMethod.U.PeriodPairLIdentityCondition_4 := by
  intro l L L' hf hlength
  obtain ⟨haddImpl, hkerImpl, -⟩ := arrIdentityIffLattice l L hf
  obtain ⟨hAlgebraMapNeZero, hl1Impl⟩ := inrNeZero_2 l L haddImpl hkerImpl
  have := arrIdentity_2 l L L' haddImpl hkerImpl hlength
  have key : ∀ z : ℂ, z ∉ L'.lattice →
      (lIdentity L' (arrIdentity l)).eval (periodPairWeierstrassP_2 L' (arrIdentity l) z) = (g l (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l))).eval (periodPairWeierstrassP_2 L' (arrIdentity l) z) := by
    intro z hz
    have hLz : z ∉ L.lattice := fun h => hz (hlength h)
    have hSC : ∀ T ∈ addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l), toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z ≠ IsogenyEstimates.V.toAffinePoint l ℂ T := by
      intro T hT he
      rw [tIdentity_12] at he
      obtain ⟨w, hw, rfl⟩ := (arrIdentityIffLattice_3 l L L' haddImpl T).mp hT
      have := (arrIdentityIffLattice_2 l L haddImpl hkerImpl z w).mp he
      exact hz (by have h2 := L'.lattice.add_mem (hlength this) hw; rwa [sub_add_cancel] at h2)
    obtain ⟨-, hkeyImpl⟩ := sNeToFinset l (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l)) (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z) hSC
    have hrep := algebraMapMemToFinset l (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l)) (pointSubmodule (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z))
      (fun T hT => (hkeyImpl T hT).1)
    simp only [Algebra.algebraMap_self] at hrep
    have hvImpl := evalEqExpSym l hAlgebraMapNeZero hl1Impl _ _ _ _ hrep
    have ev := hrep.ratFuncIdentity
    have ha := (hlengthArrIdentity_2 l L L' hf hlength).2 z hz
    have hb := hlengthArrIdentity_3 l L L' hf hlength z hz
    rw [← (pointSubmoduleEqArrIdentity l L hkerImpl z hLz).1, ev.1] at ha
    rw [← (pointSubmoduleEqArrIdentity l L hkerImpl z hLz).1, ev.2] at hb
    have hy := evalEqPeriodPair L (arrIdentity l) z hLz
    rw [hf, ← (pointSubmoduleEqArrIdentity l L hkerImpl z hLz).1] at hy
    rw [← evalEqPeriodPair L' (arrIdentity l) z hz, show periodPairWeierstrassP_2 L' (arrIdentity l) z = PeriodPair.weierstrassP L' z - arrIdentity l / 3 from rfl,
      ha, hb, mul_pow, hy, hvImpl]
  apply Polynomial.funext
  intro t
  obtain ⟨z, hz, hzt⟩ := IsogenyEstimates.TranscendenceMethod.weierstrassPInProof_2 L' (t + arrIdentity l / 3)
  have e : periodPairWeierstrassP_2 L' (arrIdentity l) z = t := by simp only [periodPairWeierstrassP_2, hzt]; ring
  rw [← e]
  exact key z hz

end IsogenyEstimates.TranscendenceMethod

namespace IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U

noncomputable section

def basisLattice (L : PeriodPair) : Module.Basis (Fin 2) ℤ L.lattice.toAddSubgroup.toIntSubmodule :=
  L.latticeBasis.map (LinearEquiv.ofEq _ _ (by ext; rfl))

theorem basisLatticeIdentity (L : PeriodPair) (i : Fin 2) : ((basisLattice L i : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ) =
    ![L.ω₁, L.ω₂] i := by
  change ((L.latticeBasis i : L.lattice) : ℂ) = _
  fin_cases i <;> simp

theorem basisLatticeEqFinsupp (L : PeriodPair) (a b : ℤ)
    (h : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ ∈ L.lattice.toAddSubgroup.toIntSubmodule) :
    (basisLattice L).repr ⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ = Finsupp.single 0 a + Finsupp.single 1 b := by
  have e : (⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ : L.lattice.toAddSubgroup.toIntSubmodule) =
      a • basisLattice L 0 + b • basisLattice L 1 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, basisLatticeIdentity, zsmul_eq_mul]
    simp
  rw [e, map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Finsupp.smul_single]

theorem valuationIdentityEqDet (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ) (hf : lIdentity L (arrIdentity l) = f l)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    IsogenyEstimates.valuationIdentity l (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l)) = M.det.natAbs := by
  obtain ⟨haddImpl, hkerImpl, -⟩ := arrIdentityIffLattice l L hf
  have hm0 : L.ω₁ ∈ L'.lattice := by rw [h0]; exact PeriodPair.mem_lattice.mpr ⟨M 0 0, M 0 1, rfl⟩
  have hm1 : L.ω₂ ∈ L'.lattice := by rw [h1]; exact PeriodPair.mem_lattice.mpr ⟨M 1 0, M 1 1, rfl⟩
  have hlength : L.lattice ≤ L'.lattice := by
    show Submodule.span ℤ {L.ω₁, L.ω₂} ≤ L'.lattice
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm0
    · exact hm1
  set φ : L'.lattice.toAddSubgroup →+ (weierstrassCurveSubmodule l).toAffine.Point :=
    (toAffinePoint_21 l L haddImpl).comp L'.lattice.toAddSubgroup.subtype with hφ
  have hrange : addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) = φ.range := by
    rw [arrIdentityEqLattice l L L' haddImpl, hφ, AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have hkerImpl_2 : φ.ker = L.lattice.toAddSubgroup.addSubgroupOf L'.lattice.toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hφ, AddMonoidHom.comp_apply,
      AddSubgroup.coe_subtype, toAffinePoint_21, AddMonoidHom.mk'_apply, hkerImpl]
    rfl
  show Nat.card (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l)) = _
  rw [hrange, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, hkerImpl_2]
  have H := AddSubgroup.relIndex_eq_natAbs_det L.lattice.toAddSubgroup L'.lattice.toAddSubgroup
    (fun x hx => hlength hx) (basisLattice L) (basisLattice L')
  rw [AddSubgroup.relIndex, AddSubgroup.index] at H
  rw [H]
  congr 1
  have v0 : (⟨((basisLattice L 0 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), hlength (basisLattice L 0).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂, by rw [← h0]; exact hm0⟩ :=
    Subtype.ext (by rw [basisLatticeIdentity]; simp [h0])
  have v1 : (⟨((basisLattice L 1 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), hlength (basisLattice L 1).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂, by rw [← h1]; exact hm1⟩ :=
    Subtype.ext (by rw [basisLatticeIdentity]; simp [h1])
  rw [Module.Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply]
  erw [v0, v1]
  rw [basisLatticeEqFinsupp, basisLatticeEqFinsupp]
  simp
  ring

end

end IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

namespace IsogenyEstimates.TranscendenceMethod

theorem latticeInProof_3 : IsogenyEstimates.TranscendenceMethod.U.PeriodPairMatrixCondition_3 := by
  intro l L L' M hf h0 h1
  exact MemLatticePeriodPairTheory.valuationIdentityEqDet l L L' M hf h0 h1

theorem submonoidInProof_28 : IsogenyEstimates.TranscendenceMethod.U.submonoidInProof_8 :=
  ⟨hlengthArrIdentity_2, hlengthArrIdentity_3, hlengthArrIdentity, latticeInProof_3, periodPair_23⟩

end IsogenyEstimates.TranscendenceMethod
