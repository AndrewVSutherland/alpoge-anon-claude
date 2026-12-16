import Mathlib
import P.EllipticTranscendence.PeriodLattices.ExistsMatrixTrace
import P.EllipticTranscendence.PeriodLattices.ToAffinePoint
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleToAffine
import P.EllipticTranscendence.IsogenyEstimates.TermSubfieldInProof3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

noncomputable section

section AlgImpl

variable {K : Type} [Field K] [NumberField K]

theorem isAlgebraicInProof_99 (w : AlgebraicClosure K) : IsAlgebraic ℚ w := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  exact Algebra.IsAlgebraic.isAlgebraic w

theorem isAlgebraicInProof_95 (ι : AlgebraicClosure K →+* ℂ) (w : AlgebraicClosure K) : IsAlgebraic ℚ (ι w) := by
  obtain ⟨p, hp0, hp⟩ := isAlgebraicInProof_99 w
  refine ⟨p, hp0, ?_⟩
  have := Polynomial.aeval_algHom_apply ι.toRatAlgHom w p
  rw [hp, map_zero] at this
  exact this

theorem zIdentity_84 (ι : AlgebraicClosure K →+* ℂ) (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ w, ι w = z := by
  obtain ⟨p, hp0, hp⟩ := hz
  set q := p.map (algebraMap ℚ (AlgebraicClosure K)) with hq
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hroots := hsplit.roots_map ι
  have hqm : q.map ι = p.map (algebraMap ℚ ℂ) := by
    rw [hq, Polynomial.map_map]
    congr 1
    ext r
    simp
  have hz' : z ∈ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hp0), IsRoot, eval_map, ← aeval_def]
    exact hp
  rw [← hqm, hroots, Multiset.mem_map] at hz'
  obtain ⟨w, -, hw⟩ := hz'
  exact ⟨w, hw⟩

end AlgImpl

section Transfer

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

def toAffinePoint_10 : (weierstrassCurveSubmodule l).toAffine.Point →+ (weierstrassCurveSubmodule (ι l)).toAffine.Point :=
  (IsogenyEstimates.C.submoduleToAffine (AlgebraicClosure K) ℂ ι l).choose

theorem injectiveInProof_225 : Function.Injective (toAffinePoint_10 ι l) :=
  (IsogenyEstimates.C.submoduleToAffine (AlgebraicClosure K) ℂ ι l).choose_spec.1

theorem existsToAffineNonsingular_5 (x y : AlgebraicClosure K) (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y) :
    ∃ h' : (weierstrassCurveSubmodule (ι l)).toAffine.Nonsingular (ι x) (ι y), toAffinePoint_10 ι l (.some x y h) = .some _ _ h' :=
  (IsogenyEstimates.C.submoduleToAffine (AlgebraicClosure K) ℂ ι l).choose_spec.2 x y h

theorem toAffineIff_3 (x y : AlgebraicClosure K) :
    (weierstrassCurveSubmodule (ι l)).toAffine.Nonsingular (ι x) (ι y) ↔ (weierstrassCurveSubmodule l).toAffine.Nonsingular x y := by
  have hW : (weierstrassCurveSubmodule l).toAffine.map ι = (weierstrassCurveSubmodule (ι l)).toAffine := by
    ext <;> simp [weierstrassCurveSubmodule, arrIdentity]
  rw [← hW]
  exact (weierstrassCurveSubmodule l).toAffine.map_nonsingular ι.injective x y

theorem pointMemRange (x y : ℂ) (h : (weierstrassCurveSubmodule (ι l)).toAffine.Nonsingular x y)
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : Point.some x y h ∈ (toAffinePoint_10 ι l).range := by
  obtain ⟨a, rfl⟩ := zIdentity_84 ι x hx
  obtain ⟨b, rfl⟩ := zIdentity_84 ι y hy
  have hab := (toAffineIff_3 ι l a b).mp h
  obtain ⟨h', e⟩ := existsToAffineNonsingular_5 ι l a b hab
  exact ⟨_, e⟩

theorem isAlgebraicPointSubmodule (R : (weierstrassCurveSubmodule (ι l)).toAffine.Point) (hR : R ∈ (toAffinePoint_10 ι l).range) :
    IsAlgebraic ℚ (pointSubmodule R) ∧ IsAlgebraic ℚ (IsogenyEstimates.V.pointSubmodule_2 R) := by
  obtain ⟨Q, rfl⟩ := hR
  rcases Q with _ | ⟨x, y, h⟩
  · show IsAlgebraic ℚ (pointSubmodule (toAffinePoint_10 ι l 0)) ∧ IsAlgebraic ℚ (IsogenyEstimates.V.pointSubmodule_2 (toAffinePoint_10 ι l 0))
    rw [map_zero]; exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
  · obtain ⟨h', e⟩ := existsToAffineNonsingular_5 ι l x y h
    rw [e]; exact ⟨isAlgebraicInProof_95 ι x, isAlgebraicInProof_95 ι y⟩

theorem tMemRange_2 (T : (weierstrassCurveSubmodule (ι l)).toAffine.Point) (hT : addOrderOf T ≠ 0) :
    T ∈ (toAffinePoint_10 ι l).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨hx, hy⟩ := IsogenyEstimates.TranscendenceMethod.memIsAlgebraic (ι l) (isAlgebraicInProof_95 ι l) x y h hT
    exact pointMemRange ι l x y h hx hy

theorem isAlgebraicIffAlgebraicClosure_2 (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  (mem_algebraicClosure_iff).symm

end Transfer

section SubmoduleCutOutInWeightCondition

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : lIdentity L (arrIdentity (ι l)) = f (ι l)) (β : ℂ)

include hf in
theorem tMemRange_4 (hβ : β ≠ 0) (hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (T : (weierstrassCurveSubmodule (ι l)).toAffine.Point) (hT : T ∈ addSubgroupToAffine_2 L (periodPair_26 L β hβ) (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l))) :
    T ∈ (toAffinePoint_10 ι l).range := by
  obtain ⟨haddImpl, hkerImpl, -⟩ := arrIdentityIffLattice (ι l) L hf
  have := arrIdentity_2 (ι l) L (periodPair_26 L β hβ) haddImpl hkerImpl (latticeLePeriodPair L β hβ hMulMemLattice_3)
  apply tMemRange_2 ι l T
  have h1 := (isOfFinAddOrder_of_finite (⟨T, hT⟩ : addSubgroupToAffine_2 L (periodPair_26 L β hβ) (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l))))
  have hk := h1.addOrderOf_pos
  have hk0Impl := addOrderOf_nsmul_eq_zero (⟨T, hT⟩ : addSubgroupToAffine_2 L (periodPair_26 L β hβ) (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)))
  have h3 : (addOrderOf (⟨T, hT⟩ : addSubgroupToAffine_2 L (periodPair_26 L β hβ) (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)))) • T = 0 := by
    have := congrArg Subtype.val hk0Impl; simpa using this
  exact (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hk, h3⟩).addOrderOf_pos.ne'

theorem algebraicClosureMembership_2 (hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : β ∈ algebraicClosure ℚ ℂ := by
  rw [← isAlgebraicIffAlgebraicClosure_2]
  exact ((isIntegralInProof_55 L β hMulMemLattice_3).tower_top (A := ℚ)).isAlgebraic

theorem rangeMembership_31 (hβ : β ≠ 0) (hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (weierstrassCurveSubmodule l).toAffine.Point) :
    existsMatrixTrace (ι l) L hf β hMulMemLattice_3 (toAffinePoint_10 ι l Q) ∈ (toAffinePoint_10 ι l).range := by
  obtain ⟨haddImpl, hkerImpl, hsurj⟩ := arrIdentityIffLattice (ι l) L hf
  set L' := periodPair_26 L β hβ with hL'
  have hlength := latticeLePeriodPair L β hβ hMulMemLattice_3
  have := arrIdentity_2 (ι l) L L' haddImpl hkerImpl hlength
  have hA : ∀ R ∈ (toAffinePoint_10 ι l).range, pointSubmodule R ∈ algebraicClosure ℚ ℂ ∧
      IsogenyEstimates.V.pointSubmodule_2 R ∈ algebraicClosure ℚ ℂ := fun R hR => by
    obtain ⟨a, b⟩ := isAlgebraicPointSubmodule ι l R hR
    exact ⟨(isAlgebraicIffAlgebraicClosure_2 _).mp a, (isAlgebraicIffAlgebraicClosure_2 _).mp b⟩
  have hCr := tMemRange_4 ι l L hf β hβ hMulMemLattice_3
  have hSubringMembership_2 := algebraicClosureMembership_2 L β hMulMemLattice_3
  have hCNotMemAdjoin : arrIdentity (ι l) ∈ algebraicClosure ℚ ℂ := by
    simp only [arrIdentity]; exact neg_mem (add_mem (one_mem _) ((isAlgebraicIffAlgebraicClosure_2 _).mp (isAlgebraicInProof_95 ι l)))
  have hP : toAffinePoint_10 ι l Q ∈ (toAffinePoint_10 ι l).range := ⟨Q, rfl⟩
  obtain ⟨z, hz⟩ := hsurj (toAffinePoint_10 ι l Q)
  rw [← hz, arrIdentityIdentity_6]
  by_cases hLatticeEqHL_2 : z ∈ L'.lattice
  · rw [(hkerImpl _).mpr ((periodPairIffLattice_3 L β hβ z).mp hLatticeEqHL_2)]; exact ⟨0, map_zero _⟩
  have hIntermediateFieldMembership : z ∉ L.lattice := fun h => hLatticeEqHL_2 (hlength h)
  have hLatticeEqHL : β * z ∉ L.lattice := fun h => hLatticeEqHL_2 ((periodPairIffLattice_3 L β hβ z).mpr h)
  obtain ⟨h2, e2⟩ := arrIdentityIdentity_2 (ι l) L hkerImpl (β * z) hLatticeEqHL
  rw [e2]
  rw [← hz] at hP
  have hPdimT : ∀ T ∈ addSubgroupToAffine_2 L L' (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)),
      toAffinePoint_17 L (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)) z + T ∈ (toAffinePoint_10 ι l).range :=
    fun T hT => add_mem hP (hCr T hT)
  apply pointMemRange
  · rw [isAlgebraicIffAlgebraicClosure_2]
    have e := periodPairEqPointSubmodule (ι l) L L' haddImpl hkerImpl hlength z hLatticeEqHL_2
    have ex : periodPairWeierstrassP_2 L (arrIdentity (ι l)) (β * z) = β⁻¹ ^ 2 * (PeriodPair.weierstrassP L' z - arrIdentity (ι l) / 3) +
        β⁻¹ ^ 2 * (arrIdentity (ι l) / 3) - arrIdentity (ι l) / 3 := by
      simp only [periodPairWeierstrassP_2]; rw [periodPairIdentity_9 L β hβ z, ← hL']; ring
    rw [ex, e]
    have h3 : (3 : ℂ) ∈ algebraicClosure ℚ ℂ := by
      have : (3 : ℂ) = algebraMap ℚ ℂ 3 := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    refine sub_mem (add_mem (mul_mem (pow_mem (inv_mem hSubringMembership_2) 2) (add_mem (hA _ hP).1
      (sum_mem fun T hT => sub_mem (hA _ (hPdimT T ?_)).1 (hA _ (hCr T ?_)).1)))
      (mul_mem (pow_mem (inv_mem hSubringMembership_2) 2) (div_mem hCNotMemAdjoin h3))) (div_mem hCNotMemAdjoin h3)
    · rw [toFinsetIff] at hT; exact hT.1
    · rw [toFinsetIff] at hT; exact hT.1
  · rw [isAlgebraicIffAlgebraicClosure_2]
    have e := arrIdentityIdentity_4 (ι l) L L' haddImpl hkerImpl hlength z hLatticeEqHL_2
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at e
    have eyImpl : periodPairDerivWeierstrassP L (β * z) = β⁻¹ ^ 3 * periodPairDerivWeierstrassP L' z := by
      simp only [periodPairDerivWeierstrassP]; rw [periodPairIdentity_7 L β hβ z, ← hL']; ring
    rw [eyImpl, e]
    refine mul_mem (pow_mem (inv_mem hSubringMembership_2) 3) (sum_mem fun T hT => (hA _ (hPdimT T ?_)).2)
    simpa using hT

def toAffinePoint_46 (hβ : β ≠ 0) (hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (weierstrassCurveSubmodule l).toAffine.Point →+ (weierstrassCurveSubmodule l).toAffine.Point :=
  AddMonoidHom.mk' (fun Q => (rangeMembership_31 ι l L hf β hβ hMulMemLattice_3 Q).choose) (by
    intro P Q
    apply injectiveInProof_225 ι l
    have h1 := (rangeMembership_31 ι l L hf β hβ hMulMemLattice_3 (P + Q)).choose_spec
    have h2 := (rangeMembership_31 ι l L hf β hβ hMulMemLattice_3 P).choose_spec
    have h3 := (rangeMembership_31 ι l L hf β hβ hMulMemLattice_3 Q).choose_spec
    calc _ = existsMatrixTrace (ι l) L hf β hMulMemLattice_3 (toAffinePoint_10 ι l (P + Q)) := h1
      _ = existsMatrixTrace (ι l) L hf β hMulMemLattice_3 (toAffinePoint_10 ι l P) + existsMatrixTrace (ι l) L hf β hMulMemLattice_3 (toAffinePoint_10 ι l Q) := by
          rw [map_add, map_add]
      _ = toAffinePoint_10 ι l (rangeMembership_31 ι l L hf β hβ hMulMemLattice_3 P).choose +
          toAffinePoint_10 ι l (rangeMembership_31 ι l L hf β hβ hMulMemLattice_3 Q).choose := congrArg₂ (· + ·) h2.symm h3.symm
      _ = _ := (map_add _ _ _).symm)

theorem rangeMembershipEq (hβ : β ≠ 0) (hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (weierstrassCurveSubmodule l).toAffine.Point) :
    toAffinePoint_10 ι l (toAffinePoint_46 ι l L hf β hβ hMulMemLattice_3 Q) = existsMatrixTrace (ι l) L hf β hMulMemLattice_3 (toAffinePoint_10 ι l Q) :=
  (rangeMembership_31 ι l L hf β hβ hMulMemLattice_3 Q).choose_spec

end SubmoduleCutOutInWeightCondition

section toAffineInProof_15

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

theorem pointSubmoduleIdentity_13 (T : (weierstrassCurveSubmodule l).toAffine.Point) : pointSubmodule (toAffinePoint_10 ι l T) = ι (pointSubmodule T) := by
  rcases T with _ | ⟨x, y, h⟩
  · show pointSubmodule (toAffinePoint_10 ι l 0) = ι 0; rw [map_zero, map_zero]; rfl
  · obtain ⟨h', e⟩ := existsToAffineNonsingular_5 ι l x y h
    rw [e]; rfl

theorem evalIdentity_260 (c : AlgebraicClosure K) : (f (ι l)).eval (ι c) = ι ((f l).eval c) := by
  rw [evalEqMul_3, evalEqMul_3]; simp

theorem derivativeIdentity_8 (c : AlgebraicClosure K) :
    (derivative (f (ι l))).eval (ι c) = ι ((derivative (f l)).eval c) := by
  rw [derivativeEqPow, derivativeEqPow]; simp [map_ofNat]

end toAffineInProof_15

section toAffineInProof_16

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : lIdentity L (arrIdentity (ι l)) = f (ι l)) (β : ℂ) (hβ : β ≠ 0)
  (hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)

def addSubgroupToAffine_3 : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point :=
  (addSubgroupToAffine_2 L (periodPair_26 L β hβ) (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l))).comap (toAffinePoint_10 ι l)

include hf hMulMemLattice_3 in
theorem arrIdentityPeriodPair : Finite (addSubgroupToAffine_3 ι l L β hβ) := by
  obtain ⟨haddImpl, hkerImpl, -⟩ := arrIdentityIffLattice (ι l) L hf
  have := arrIdentity_2 (ι l) L (periodPair_26 L β hβ) haddImpl hkerImpl (latticeLePeriodPair L β hβ hMulMemLattice_3)
  exact Finite.of_injective (fun T : addSubgroupToAffine_3 ι l L β hβ =>
    (⟨toAffinePoint_10 ι l T, T.2⟩ : addSubgroupToAffine_2 L (periodPair_26 L β hβ) (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l))))
    (fun a b h => Subtype.ext (injectiveInProof_225 ι l (congrArg Subtype.val h)))

def algebraicClosureInProof_16 : AlgebraicClosure K := (zIdentity_84 ι β ((isAlgebraicIffAlgebraicClosure_2 β).mpr (algebraicClosureMembership_2 L β hMulMemLattice_3))).choose

theorem algebraicClosureIdentity_12 : ι (algebraicClosureInProof_16 ι L β hMulMemLattice_3) = β :=
  (zIdentity_84 ι β ((isAlgebraicIffAlgebraicClosure_2 β).mpr (algebraicClosureMembership_2 L β hMulMemLattice_3))).choose_spec

def ratFuncAlgebraicClosure [Finite (addSubgroupToAffine_3 ι l L β hβ)] : RatFunc (AlgebraicClosure K) :=
  algebraMap _ (RatFunc (AlgebraicClosure K)) ((algebraicClosureInProof_16 ι L β hMulMemLattice_3)⁻¹ ^ 2) *
    (IsogenyEstimates.V.submoduleZMod_4 l (addSubgroupToAffine_3 ι l L β hβ) + algebraMap _ (RatFunc (AlgebraicClosure K)) (arrIdentity l / 3)) -
      algebraMap _ (RatFunc (AlgebraicClosure K)) (arrIdentity l / 3)

def algebraicClosureInProof_4 [Finite (addSubgroupToAffine_3 ι l L β hβ)] : (AlgebraicClosure K)[X] :=
  ∏ T ∈ (subsetToFinite l (addSubgroupToAffine_3 ι l L β hβ)).toFinset, (X - C (pointSubmodule T))

theorem zModIdentity_85 [Finite (addSubgroupToAffine_3 ι l L β hβ)]
    [Finite (addSubgroupToAffine_2 L (periodPair_26 L β hβ) (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)))]
    (hCr : ∀ T ∈ addSubgroupToAffine_2 L (periodPair_26 L β hβ) (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)), T ∈ (toAffinePoint_10 ι l).range)
    (g : (weierstrassCurveSubmodule (ι l)).toAffine.Point → ℂ) :
    ∑ T ∈ (subsetToFinite (ι l) (addSubgroupToAffine_2 L (periodPair_26 L β hβ) (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)))).toFinset, g T =
      ∑ T ∈ (subsetToFinite l (addSubgroupToAffine_3 ι l L β hβ)).toFinset, g (toAffinePoint_10 ι l T) := by
  symm
  apply Finset.sum_bij (fun T _ => toAffinePoint_10 ι l T)
  · intro T hT
    rw [toFinsetIff] at hT ⊢
    refine ⟨hT.1, fun h0 => hT.2 (injectiveInProof_225 ι l (by rw [h0, map_zero]))⟩
  · intro a _ b _ h; exact injectiveInProof_225 ι l h
  · intro T hT
    rw [toFinsetIff] at hT
    obtain ⟨T', rfl⟩ := hCr T hT.1
    refine ⟨T', ?_, rfl⟩
    rw [toFinsetIff]
    refine ⟨hT.1, fun h0 => hT.2 (by rw [h0, map_zero])⟩
  · intro _ _; rfl

theorem existsAlgebraicClosureToAffine [Finite (addSubgroupToAffine_3 ι l L β hβ)] (x y : AlgebraicClosure K)
    (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y)
    (hb : ((ratFuncAlgebraicClosure ι l L β hβ hMulMemLattice_3).denom * algebraicClosureInProof_4 ι l L β hβ).eval x ≠ 0) :
    ∃ (y' : AlgebraicClosure K) (h' : (weierstrassCurveSubmodule l).toAffine.Nonsingular
      (((ratFuncAlgebraicClosure ι l L β hβ hMulMemLattice_3).num * algebraicClosureInProof_4 ι l L β hβ).eval x /
        ((ratFuncAlgebraicClosure ι l L β hβ hMulMemLattice_3).denom * algebraicClosureInProof_4 ι l L β hβ).eval x) y'),
      toAffinePoint_46 ι l L hf β hβ hMulMemLattice_3 (.some x y h) = .some _ _ h' := by
  obtain ⟨haddImpl, hkerImpl, hsurj⟩ := arrIdentityIffLattice (ι l) L hf
  set L' := periodPair_26 L β hβ with hL'
  have hlength := latticeLePeriodPair L β hβ hMulMemLattice_3
  have := arrIdentity_2 (ι l) L L' haddImpl hkerImpl hlength
  set expSym := addSubgroupToAffine_2 L L' (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)) with hExpSymNonneg
  have hCr := tMemRange_4 ι l L hf β hβ hMulMemLattice_3
  rw [eval_mul] at hb
  obtain ⟨hdx, hDx⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨h1, e1⟩ := existsToAffineNonsingular_5 ι l x y h
  obtain ⟨z, hz⟩ := hsurj (toAffinePoint_10 ι l (.some x y h))
  have hIntermediateFieldMembership : z ∉ L.lattice := by
    intro hm
    rw [(hkerImpl z).mpr hm, e1] at hz
    cases hz
  obtain ⟨h1Impl, e1'⟩ := arrIdentityIdentity_2 (ι l) L hkerImpl z hIntermediateFieldMembership
  have hxz : periodPairWeierstrassP_2 L (arrIdentity (ι l)) z = ι x := by
    have := hz; rw [e1, e1'] at this; simp only [Point.some.injEq] at this; exact this.1
  have hLatticeEqHL_2 : z ∉ L'.lattice := by
    intro hm
    apply hDx
    rw [algebraicClosureInProof_4, eval_prod]
    apply Finset.prod_eq_zero (i := Point.some x y h)
    · rw [toFinsetIff]
      refine ⟨?_, fun h0 => by cases h0⟩
      show toAffinePoint_10 ι l (.some x y h) ∈ expSym
      rw [← hz]; exact (arrIdentityIffLattice_3 (ι l) L L' haddImpl _).mpr ⟨z, hm, rfl⟩
    · simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have hLatticeEqHL : β * z ∉ L.lattice := fun hm => hLatticeEqHL_2 ((periodPairIffLattice_3 L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := arrIdentityIdentity_2 (ι l) L hkerImpl (β * z) hLatticeEqHL
  have hspec := rangeMembershipEq ι l L hf β hβ hMulMemLattice_3 (.some x y h)
  rw [← hz, arrIdentityIdentity_6, e2] at hspec
  have hkeyImpl : ∀ T ∈ (subsetToFinite l (addSubgroupToAffine_3 ι l L β hβ)).toFinset,
      x - algebraMap (AlgebraicClosure K) (AlgebraicClosure K) (pointSubmodule T) ≠ 0 := by
    rw [algebraicClosureInProof_4, eval_prod, Finset.prod_ne_zero_iff] at hDx
    intro T hT
    have := hDx T hT
    simpa using this
  have hIntermediateFieldAdjoin_2 := algebraMapMemToFinset l (addSubgroupToAffine_3 ι l L β hβ) x hkeyImpl
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hIntermediateFieldAdjoin_2
  have hExpEqBy_18 := hIntermediateFieldAdjoin_2.ratFuncIdentity.1
  obtain ⟨p, q, hq, hXv, hvImpl, -⟩ := hIntermediateFieldAdjoin_2
  have hq0Impl : q ≠ 0 := by rintro rfl; simp at hq
  set algebraicClosureInProof_21 := algebraicClosureInProof_16 ι L β hMulMemLattice_3 with realInProof_93
  have hAevalIdentity_18 : ratFuncAlgebraicClosure ι l L β hβ hMulMemLattice_3 = algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K))
      (C (algebraicClosureInProof_21⁻¹ ^ 2) * (p + C (arrIdentity l / 3) * q) - C (arrIdentity l / 3) * q) /
        algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K)) q := by
    rw [ratFuncAlgebraicClosure, hXv]
    have := algebraMapNeZero_9 hq0Impl
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have hRingHomIdentity_8 := ratFuncEqEval (RingHom.id (AlgebraicClosure K)) x
    (C (algebraicClosureInProof_21⁻¹ ^ 2) * (p + C (arrIdentity l / 3) * q) - C (arrIdentity l / 3) * q) q hq
  rw [← hAevalIdentity_18] at hRingHomIdentity_8
  have hab : ((ratFuncAlgebraicClosure ι l L β hβ hMulMemLattice_3).num * algebraicClosureInProof_4 ι l L β hβ).eval x /
      ((ratFuncAlgebraicClosure ι l L β hβ hMulMemLattice_3).denom * algebraicClosureInProof_4 ι l L β hβ).eval x = algebraicClosureInProof_21⁻¹ ^ 2 *
        (RatFunc.eval (RingHom.id _) x (IsogenyEstimates.V.submoduleZMod_4 l (addSubgroupToAffine_3 ι l L β hβ)) + arrIdentity l / 3) - arrIdentity l / 3 := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ hDx]
    have e3Impl : RatFunc.eval (RingHom.id _) x (ratFuncAlgebraicClosure ι l L β hβ hMulMemLattice_3) =
        (ratFuncAlgebraicClosure ι l L β hβ hMulMemLattice_3).num.eval x / (ratFuncAlgebraicClosure ι l L β hβ hMulMemLattice_3).denom.eval x := rfl
    rw [← e3Impl, hRingHomIdentity_8, hExpEqBy_18, hvImpl]
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at hq ⊢
    field_simp
  have hSC : ∀ T ∈ expSym, toAffinePoint_17 L (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)) z ≠ IsogenyEstimates.V.toAffinePoint (ι l) ℂ T := by
    intro T hT he
    rw [tIdentity_12] at he
    obtain ⟨w, hw, rfl⟩ := (arrIdentityIffLattice_3 (ι l) L L' haddImpl T).mp hT
    have := (arrIdentityIffLattice_2 (ι l) L haddImpl hkerImpl z w).mp he
    exact hLatticeEqHL_2 (by have h3 := L'.lattice.add_mem (hlength this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, hAddSubmonoidEqKey⟩ := sNeToFinset (ι l) expSym (toAffinePoint_17 L (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)) z) hSC
  have hExpSymIdentity_2 := algebraMapMemToFinset (ι l) expSym (pointSubmodule (toAffinePoint_17 L (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)) z)) (fun T hT => (hAddSubmonoidEqKey T hT).1)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hExpSymIdentity_2
  have hPolynomialEqMvPolynomial := hExpSymIdentity_2.ratFuncIdentity.1
  have ha := (hlengthArrIdentity_2 (ι l) L L' hf hlength).2 z hLatticeEqHL_2
  rw [← (pointSubmoduleEqArrIdentity (ι l) L hkerImpl z hIntermediateFieldMembership).1, hPolynomialEqMvPolynomial] at ha
  rw [(pointSubmoduleEqArrIdentity (ι l) L hkerImpl z hIntermediateFieldMembership).1, hxz] at ha
  rw [zModIdentity_85 ι l L β hβ hCr] at ha
  simp only [pointSubmoduleIdentity_13, derivativeIdentity_8, evalIdentity_260] at ha
  have hOneStrictBound_6 : periodPairWeierstrassP_2 L (arrIdentity (ι l)) (β * z) = ι (algebraicClosureInProof_21⁻¹ ^ 2 *
      (RatFunc.eval (RingHom.id _) x (IsogenyEstimates.V.submoduleZMod_4 l (addSubgroupToAffine_3 ι l L β hβ)) + arrIdentity l / 3) - arrIdentity l / 3) := by
    rw [hExpEqBy_18]
    simp only [map_sub, map_mul, map_add, map_pow, map_inv₀, map_div₀, map_sum, map_ofNat]
    rw [realInProof_93, algebraicClosureIdentity_12 ι L β hMulMemLattice_3]
    have e4 : ι (arrIdentity l) = arrIdentity (ι l) := by simp [arrIdentity]
    rw [e4]
    simp only [periodPairWeierstrassP_2]
    rw [periodPairIdentity_9 L β hβ z, ← hL']
    rw [show PeriodPair.weierstrassP L' z = (PeriodPair.weierstrassP L' z - arrIdentity (ι l) / 3) + arrIdentity (ι l) / 3
      by ring, ha]
    try ring
  rcases hQ : toAffinePoint_46 ι l L hf β hβ hMulMemLattice_3 (.some x y h) with _ | ⟨x₀, y₀, h₀⟩
  · rw [hQ] at hspec
    change toAffinePoint_10 ι l 0 = _ at hspec
    rw [map_zero] at hspec
    cases hspec
  · rw [hQ] at hspec
    obtain ⟨h₀', e₀⟩ := existsToAffineNonsingular_5 ι l x₀ y₀ h₀
    rw [e₀] at hspec
    simp only [Point.some.injEq] at hspec
    have hx0 : x₀ = ((ratFuncAlgebraicClosure ι l L β hβ hMulMemLattice_3).num * algebraicClosureInProof_4 ι l L β hβ).eval x /
        ((ratFuncAlgebraicClosure ι l L β hβ hMulMemLattice_3).denom * algebraicClosureInProof_4 ι l L β hβ).eval x := by
      apply ι.injective
      rw [hspec.1, hOneStrictBound_6, hab]
    subst hx0
    exact ⟨y₀, h₀, rfl⟩

theorem existsHsurjLattice (hPowBound_87 : ∀ n : ℤ, β ≠ n) (n : ℤ) :
    ∃ P, toAffinePoint_46 ι l L hf β hβ hMulMemLattice_3 P ≠ n • P := by
  obtain ⟨haddImpl, hkerImpl, hsurj⟩ := arrIdentityIffLattice (ι l) L hf
  have hm1 : (β - n) * L.ω₁ ∈ L.lattice := by
    rw [sub_mul]
    refine sub_mem (hMulMemLattice_3 _ L.ω₁_mem_lattice) ?_
    rw [← zsmul_eq_mul]; exact L.lattice.smul_mem n L.ω₁_mem_lattice
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hm1
  have hAlgebraMapNeHv : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at hab
    rcases mul_eq_zero.mp hab.symm with h | h
    · exact hPowBound_87 n (by linear_combination h)
    · exact valueNeZero_87 L h
  set p : ℕ := a.natAbs + b.natAbs + 1 with hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  set w := L.ω₁ / p with hw
  have hValuePos_33 : (β - n) * w ∉ L.lattice := by
    intro hm
    obtain ⟨a', b', h'⟩ := PeriodPair.mem_lattice.mp hm
    have e : ((a - p * a' : ℤ) : ℂ) * L.ω₁ + ((b - p * b' : ℤ) : ℂ) * L.ω₂ = 0 := by
      have : (p : ℂ) * ((β - n) * w) = (β - n) * L.ω₁ := by rw [hw]; field_simp
      push_cast
      linear_combination hab - this - (p : ℂ) * h'
    obtain ⟨singleIdentity, evalIdentity⟩ := mIdentity_9 L _ _ e
    have ha : a.natAbs = p * a'.natAbs := by
      rw [show a = p * a' by omega, Int.natAbs_mul]; simp
    have hb : b.natAbs = p * b'.natAbs := by
      rw [show b = p * b' by omega, Int.natAbs_mul]; simp
    have ha' : a'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ a.natAbs := ha ▸ h1
      have h3 : a.natAbs < p := by rw [hp]; omega
      omega
    have hb' : b'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ b.natAbs := hb ▸ h1
      have h3 : b.natAbs < p := by rw [hp]; omega
      omega
    apply hAlgebraMapNeHv
    exact ⟨Int.natAbs_eq_zero.mp (by rw [ha, ha', mul_zero]),
      Int.natAbs_eq_zero.mp (by rw [hb, hb', mul_zero])⟩
  have hdescInProof : p • toAffinePoint_17 L (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)) w = 0 := by
    have := map_nsmul (toAffinePoint_21 (ι l) L haddImpl) p w
    simp only [toAffinePoint_21, AddMonoidHom.mk'_apply] at this
    rw [← this, nsmul_eq_mul, hw, mul_div_cancel₀ _ hp0]
    exact (hkerImpl _).mpr L.ω₁_mem_lattice
  have hordImpl : addOrderOf (toAffinePoint_17 L (arrIdentity (ι l)) (weierstrassCurveSubmodule (ι l)) w) ≠ 0 :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, by omega, hdescInProof⟩).addOrderOf_pos.ne'
  obtain ⟨ConeCondition, hPK⟩ := tMemRange_2 ι l _ hordImpl
  refine ⟨ConeCondition, fun heq => hValuePos_33 ?_⟩
  have h2 := congrArg (toAffinePoint_10 ι l) heq
  rw [rangeMembershipEq, hPK, map_zsmul, hPK, arrIdentityIdentity_6] at h2
  have h3 := map_zsmul (toAffinePoint_21 (ι l) L haddImpl) n w
  simp only [toAffinePoint_21, AddMonoidHom.mk'_apply] at h3
  rw [← h3, zsmul_eq_mul, arrIdentityIffLattice_2 (ι l) L haddImpl hkerImpl] at h2
  rw [sub_mul]; exact h2

end toAffineInProof_16

section toAffineInProof_10

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem lamEqL_2 (l : AlgebraicClosure K)
    (submonoidEnd_2 : WeierstrassCurve.VariableChange (AlgebraicClosure K))
    (hcoverAdm : submonoidEnd_2 • W.baseChange (AlgebraicClosure K) = weierstrassCurveSubmodule l) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) :
    ∃ fr : F.Frame W, fr.lam = l := by
  set u : AlgebraicClosure K := (submonoidEnd_2.u : AlgebraicClosure K) with hu
  have hu0 : u ≠ 0 := submonoidEnd_2.u.ne_zero
  set r := submonoidEnd_2.r with hr
  set φ := algebraMap K (AlgebraicClosure K) with hφ
  have E2 := congrArg WeierstrassCurve.b₂ hcoverAdm
  have SubPairwiseCondition := congrArg WeierstrassCurve.b₄ hcoverAdm
  have E6 := congrArg WeierstrassCurve.b₆ hcoverAdm
  rw [WeierstrassCurve.variableChange_b₂] at E2
  rw [WeierstrassCurve.variableChange_b₄] at SubPairwiseCondition
  rw [WeierstrassCurve.variableChange_b₆] at E6
  have sizedSubring : (weierstrassCurveSubmodule l).b₂ = 4 * arrIdentity l := by simp [WeierstrassCurve.b₂, weierstrassCurveSubmodule]
  have hWeierstrassCurveIdentity_5 : (weierstrassCurveSubmodule l).b₄ = 2 * l := by simp [WeierstrassCurve.b₄, weierstrassCurveSubmodule]
  have hWeierstrassCurveIdentity_6 : (weierstrassCurveSubmodule l).b₆ = 0 := by simp [WeierstrassCurve.b₆, weierstrassCurveSubmodule]
  rw [sizedSubring] at E2
  rw [hWeierstrassCurveIdentity_5] at SubPairwiseCondition
  rw [hWeierstrassCurveIdentity_6] at E6
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, Units.val_inv_eq_inv_val] at E2 SubPairwiseCondition E6
  rw [← hu, ← hr, ← hφ] at E2 SubPairwiseCondition E6
  have hB2 : φ W.b₂ = 4 * arrIdentity l * u ^ 2 - 12 * r := by
    field_simp at E2; linear_combination E2
  have frameInProof_8 : φ W.b₄ = 2 * l * u ^ 4 - r * φ W.b₂ - 6 * r ^ 2 := by
    field_simp at SubPairwiseCondition; linear_combination SubPairwiseCondition
  have integerInProof_24 : φ W.b₆ = -(2 * r * φ W.b₄ + r ^ 2 * φ W.b₂ + 4 * r ^ 3) := by
    field_simp at E6; linear_combination E6
  have root : ∀ ρ : AlgebraicClosure K, ρ * (ρ - 1) * (ρ - l) = 0 →
      4 * (r + u ^ 2 * ρ) ^ 3 + φ W.b₂ * (r + u ^ 2 * ρ) ^ 2 + 2 * φ W.b₄ * (r + u ^ 2 * ρ) +
        φ W.b₆ = 0 := by
    intro ρ hρ
    rw [integerInProof_24, frameInProof_8, hB2]
    simp only [arrIdentity]
    linear_combination (4 * u ^ 6) * hρ
  let e : Fin 3 → AlgebraicClosure K := ![r + u ^ 2 * 0, r + u ^ 2 * 1, r + u ^ 2 * l]
  have oneLeExpExp : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0 := by
    intro i
    simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow,
      aeval_C, aeval_X, map_ofNat]
    fin_cases i
    · exact root 0 (by ring)
    · exact root 1 (by ring)
    · exact root l (by ring)
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hij ⊢
    all_goals first
      | rfl
      | exact absurd (by linear_combination hij) hu2
      | exact absurd (by linear_combination -hij) hu2
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 hAlgebraMapNeZero)
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 hAlgebraMapNeZero)
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 (sub_ne_zero.mpr hl1Impl))
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 (sub_ne_zero.mpr hl1Impl))
  refine ⟨⟨e, u, oneLeExpExp, hinj, by simp [e]⟩, ?_⟩
  simp only [F.Frame.lam, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem addEquivOfBijective_3 (fr : F.Frame W)
    (ψ : (weierstrassCurveSubmodule fr.lam).toAffine.Point →+ (weierstrassCurveSubmodule fr.lam).toAffine.Point)
    (hn : ∀ n : ℤ, ∃ P, ψ P ≠ n • P) (a b : (AlgebraicClosure K)[X]) (hb0Impl : b ≠ 0)
    (hx : ∀ (x y : AlgebraicClosure K) (h : (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular x y), b.eval x ≠ 0 →
      ∃ (y' : AlgebraicClosure K) (h' : (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (a.eval x / b.eval x) y'),
        ψ (.some x y h) = .some _ _ h') : AlgebraicClosureToAffineCondition W := by
  obtain ⟨hns, haddImpl, hbij⟩ := IsogenyEstimates.C.addIdentityBijective K W fr
  set e := AddEquiv.ofBijective (AddMonoidHom.mk' fr.mvPolynomialEqAeval haddImpl) hbij with he
  have hptImpl : ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
      e (.some x y h) = .some (fr.X x) (fr.Y x y) (hns x y h) := by
    intro x y h
    change fr.mvPolynomialEqAeval (.some x y h) = _
    classical
    show (if h' : (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (weierstrassCurveSubmodule fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (hns x y h)]
  have hom : fr.subringIdentity ≠ 0 := by
    rw [F.Frame.subringIdentity]; exact IsogenyEstimates.C.AddYEquationTheory.subNeZero_3 fr
  set σ : (AlgebraicClosure K)[X] := C fr.subringIdentity⁻¹ * (X - C (fr.e 0)) with hσ
  have hOneLeAlgebraMap : ∀ x, σ.eval x = fr.X x := by
    intro x; simp only [hσ, eval_mul, eval_C, eval_sub, eval_X, F.Frame.X]; ring
  refine ⟨e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom), ?_, ?_⟩
  · intro n
    obtain ⟨P, hP⟩ := hn n
    refine ⟨e.symm P, fun h => hP ?_⟩
    have := congrArg e h
    simpa [map_zsmul] using this
  · refine ⟨C fr.subringIdentity * a.comp σ + C (fr.e 0) * b.comp σ, b.comp σ, ?_, ?_⟩
    · intro h0
      rw [Polynomial.comp_eq_zero_iff] at h0
      rcases h0 with h0 | ⟨-, h0⟩
      · exact hb0Impl h0
      · have := congrArg natDegree h0
        rw [hσ, natDegree_C, natDegree_C_mul (inv_ne_zero hom), natDegree_X_sub_C] at this
        exact one_ne_zero this
    · intro x y h hbx
      rw [eval_comp, hOneLeAlgebraMap] at hbx
      obtain ⟨y', h', hψ⟩ := hx (fr.X x) (fr.Y x y) (hns x y h) hbx
      set Q := e.symm (.some _ _ h') with hQ
      have hAddEquivIdentity : e Q = .some _ _ h' := by rw [hQ, AddEquiv.apply_symm_apply]
      have hφ : (e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom)) (.some x y h) = Q := by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hptImpl, hψ, hQ]
      rw [hφ]
      rcases hAddBound_19 : Q with _ | ⟨x₀, y₀, h₀⟩
      · rw [hAddBound_19] at hAddEquivIdentity
        change e 0 = _ at hAddEquivIdentity
        rw [map_zero] at hAddEquivIdentity
        cases hAddEquivIdentity
      · rw [hAddBound_19, hptImpl] at hAddEquivIdentity
        simp only [Point.some.injEq] at hAddEquivIdentity
        have hx0 : x₀ = (C fr.subringIdentity * a.comp σ + C (fr.e 0) * b.comp σ).eval x / (b.comp σ).eval x := by
          rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_comp, hOneLeAlgebraMap]
          have hClosedBallMembership : x₀ = fr.subringIdentity * fr.X x₀ + fr.e 0 := by
            unfold F.Frame.X; field_simp; ring
          rw [hClosedBallMembership, hAddEquivIdentity.1]
          field_simp
        subst hx0
        exact ⟨y₀, h₀, rfl⟩

end toAffineInProof_10

end

end IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

namespace IsogenyEstimates.TranscendenceMethod

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

theorem submonoidEndHcoverAdm_2 : IsogenyEstimates.TranscendenceMethod.U.NumberFieldWeierstrassCurveCondition_18 := by
  intro K _ _ W _ l hValueNeZero_21 ι L hf β hMulMemLattice_3 hPowBound_87
  obtain ⟨submonoidEnd_2, hcoverAdm⟩ := hValueNeZero_21
  obtain ⟨haddImpl, hkerImpl, -⟩ := arrIdentityIffLattice (ι l) L hf
  obtain ⟨hAlgebraMapNeZero, hl1Impl⟩ := inrNeZero_2 (ι l) L haddImpl hkerImpl
  have integerInProof_23 : l ≠ 0 := fun h => hAlgebraMapNeZero (by rw [h, map_zero])
  have hLogEqLogNonneg_7 : l ≠ 1 := fun h => hl1Impl (by rw [h, map_one])
  obtain ⟨fr, hfr⟩ := lamEqL_2 W l submonoidEnd_2 hcoverAdm integerInProof_23 hLogEqLogNonneg_7
  subst hfr
  have hβ : β ≠ 0 := by have := hPowBound_87 0; simpa using this
  have := arrIdentityPeriodPair ι fr.lam L hf β hβ hMulMemLattice_3
  refine addEquivOfBijective_3 W fr (toAffinePoint_46 ι fr.lam L hf β hβ hMulMemLattice_3)
    (existsHsurjLattice ι fr.lam L hf β hβ hMulMemLattice_3 hPowBound_87)
    ((ratFuncAlgebraicClosure ι fr.lam L β hβ hMulMemLattice_3).num * algebraicClosureInProof_4 ι fr.lam L β hβ)
    ((ratFuncAlgebraicClosure ι fr.lam L β hβ hMulMemLattice_3).denom * algebraicClosureInProof_4 ι fr.lam L β hβ) ?_
    (existsAlgebraicClosureToAffine ι fr.lam L hf β hβ hMulMemLattice_3)
  exact mul_ne_zero (RatFunc.denom_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _))

end IsogenyEstimates.TranscendenceMethod
