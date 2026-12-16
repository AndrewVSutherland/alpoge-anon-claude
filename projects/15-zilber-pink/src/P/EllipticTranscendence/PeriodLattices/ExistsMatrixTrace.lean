import Mathlib
import P.EllipticTranscendence.PeriodLattices.BasisLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

noncomputable section

section UltrafilterTendstoAtTopRepData

variable (L : PeriodPair) (β : ℂ) (hβ : β ≠ 0)

def periodPair_26 : PeriodPair where
  ω₁ := β⁻¹ * L.ω₁
  ω₂ := β⁻¹ * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h' : s • L.ω₁ + t • L.ω₂ = 0 := by
      have := congrArg (fun x => β * x) h
      simp only [Complex.real_smul, mul_zero] at this ⊢
      rw [← this]; field_simp
    exact LinearIndependent.pair_iff.mp L.indep s t h'

theorem periodPairIffLattice_3 (z : ℂ) : z ∈ (periodPair_26 L β hβ).lattice ↔ β * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, periodPair_26]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by
      have : z = β⁻¹ * (β * z) := by field_simp
      rw [this, ← h]; ring⟩

def weierstrassCurveToAffine_2 : L.lattice ≃ (periodPair_26 L β hβ).lattice where
  toFun u := ⟨β⁻¹ * u, (periodPairIffLattice_3 L β hβ _).mpr (by rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul]; exact u.2)⟩
  invFun w := ⟨β * w, (periodPairIffLattice_3 L β hβ _).mp w.2⟩
  left_inv u := by ext; simp only; field_simp
  right_inv w := by ext; simp only; field_simp

theorem periodPairIdentity_9 (z : ℂ) :
    PeriodPair.weierstrassP L (β * z) = β⁻¹ ^ 2 * PeriodPair.weierstrassP (periodPair_26 L β hβ) z := by
  unfold PeriodPair.weierstrassP
  rw [← tsum_mul_left, ← (weierstrassCurveToAffine_2 L β hβ).tsum_eq]
  congr 1
  funext u
  simp only [weierstrassCurveToAffine_2, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  simp only [one_div, mul_pow, mul_inv, inv_pow, inv_inv]
  have hb : β ^ 2 * (β ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hβ)
  linear_combination ((↑u : ℂ) ^ 2)⁻¹ * hb

theorem periodPairIdentity_7 (z : ℂ) :
    PeriodPair.derivWeierstrassP L (β * z) =
      β⁻¹ ^ 3 * PeriodPair.derivWeierstrassP (periodPair_26 L β hβ) z := by
  unfold PeriodPair.derivWeierstrassP
  rw [mul_neg, ← tsum_mul_left, ← (weierstrassCurveToAffine_2 L β hβ).tsum_eq]
  congr 2
  funext u
  simp only [weierstrassCurveToAffine_2, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  ring

theorem latticeLePeriodPair (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : L.lattice ≤ (periodPair_26 L β hβ).lattice :=
  fun z hz => (periodPairIffLattice_3 L β hβ z).mpr (h z hz)

end UltrafilterTendstoAtTopRepData

end

end IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

namespace IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

noncomputable section

section FiniteDimensionalStarCondition

variable (l : ℂ) (L : PeriodPair) (hf : lIdentity L (arrIdentity l) = f l) (β : ℂ)

def toAffinePoint_48 (P : (weierstrassCurveSubmodule l).toAffine.Point) : (weierstrassCurveSubmodule l).toAffine.Point :=
  toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (β * ((arrIdentityIffLattice l L hf).2.2 P).choose)

theorem arrIdentityIdentity_8 (hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    toAffinePoint_48 l L hf β (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z) = toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (β * z) := by
  obtain ⟨haddImpl, hkerImpl, hsurj⟩ := arrIdentityIffLattice l L hf
  have hc := (hsurj (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z)).choose_spec
  unfold toAffinePoint_48
  rw [arrIdentityIffLattice_2 l L haddImpl hkerImpl] at hc ⊢
  rw [← mul_sub]
  exact hMulMemLattice_3 _ hc

def existsMatrixTrace (hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (weierstrassCurveSubmodule l).toAffine.Point →+ (weierstrassCurveSubmodule l).toAffine.Point :=
  AddMonoidHom.mk' (toAffinePoint_48 l L hf β) (by
    intro P Q
    obtain ⟨haddImpl, hkerImpl, hsurj⟩ := arrIdentityIffLattice l L hf
    obtain ⟨p, rfl⟩ := hsurj P
    obtain ⟨q, rfl⟩ := hsurj Q
    rw [← haddImpl, arrIdentityIdentity_8 l L hf β hMulMemLattice_3, arrIdentityIdentity_8 l L hf β hMulMemLattice_3, arrIdentityIdentity_8 l L hf β hMulMemLattice_3, mul_add,
      haddImpl])

theorem arrIdentityIdentity_6 (hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    existsMatrixTrace l L hf β hMulMemLattice_3 (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z) = toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (β * z) :=
  arrIdentityIdentity_8 l L hf β hMulMemLattice_3 z

end FiniteDimensionalStarCondition

end

end IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

namespace IsogenyEstimates.TranscendenceMethod

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

theorem hsurjPeriodPair : IsogenyEstimates.TranscendenceMethod.U.PeriodPairLIdentityCondition_5 := by
  intro l L hf β hβ hMulMemLattice_3
  obtain ⟨haddImpl, hkerImpl, hsurj⟩ := arrIdentityIffLattice l L hf
  obtain ⟨hAlgebraMapNeZero, hl1Impl⟩ := inrNeZero_2 l L haddImpl hkerImpl
  set L' := periodPair_26 L β hβ with hL'
  have hlength := latticeLePeriodPair L β hβ hMulMemLattice_3
  have hfin := arrIdentity_2 l L L' haddImpl hkerImpl hlength
  set expSym := addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) with hExpSymNonneg
  refine ⟨existsMatrixTrace l L hf β hMulMemLattice_3, arrIdentityIdentity_6 l L hf β hMulMemLattice_3, ?_⟩
  set R : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) (β⁻¹ ^ 2) *
      (IsogenyEstimates.V.submoduleZMod_4 l expSym + algebraMap ℂ (RatFunc ℂ) (arrIdentity l / 3)) - algebraMap ℂ (RatFunc ℂ) (arrIdentity l / 3) with hR
  set D : ℂ[X] := ∏ T ∈ (subsetToFinite l expSym).toFinset, (X - C (pointSubmodule T)) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _)
  refine ⟨R.num * D, R.denom * D, mul_ne_zero (RatFunc.denom_ne_zero R) hD0, ?_⟩
  intro x y h hb
  rw [eval_mul] at hb
  obtain ⟨hdx, hDx⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨z, hz⟩ := hsurj (.some x y h)
  have hIntermediateFieldMembership : z ∉ L.lattice := by
    intro hm
    rw [(hkerImpl z).mpr hm] at hz
    cases hz
  obtain ⟨h1, e1⟩ := arrIdentityIdentity_2 l L hkerImpl z hIntermediateFieldMembership
  rw [e1] at hz
  simp only [Point.some.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  have hLatticeEqHL_2 : z ∉ L'.lattice := by
    intro hm
    apply hDx
    rw [hD, eval_prod]
    apply Finset.prod_eq_zero (i := toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z)
    · rw [toFinsetIff]
      refine ⟨(arrIdentityIffLattice_3 l L L' haddImpl _).mpr ⟨z, hm, rfl⟩, ?_⟩
      intro h0; exact hIntermediateFieldMembership ((hkerImpl z).mp h0)
    · rw [e1]; simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have hLatticeEqHL : β * z ∉ L.lattice := fun hm => hLatticeEqHL_2 ((periodPairIffLattice_3 L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := arrIdentityIdentity_2 l L hkerImpl (β * z) hLatticeEqHL
  have hSC : ∀ T ∈ expSym, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z ≠ IsogenyEstimates.V.toAffinePoint l ℂ T := by
    intro T hT he
    rw [tIdentity_12] at he
    obtain ⟨w, hw, rfl⟩ := (arrIdentityIffLattice_3 l L L' haddImpl T).mp hT
    have := (arrIdentityIffLattice_2 l L haddImpl hkerImpl z w).mp he
    exact hLatticeEqHL_2 (by have h3 := L'.lattice.add_mem (hlength this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, hkeyImpl⟩ := sNeToFinset l expSym (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z) hSC
  have hrep := algebraMapMemToFinset l expSym (pointSubmodule (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z)) (fun T hT => (hkeyImpl T hT).1)
  simp only [Algebra.algebraMap_self] at hrep
  have logHeightLeFinrank := hrep.ratFuncIdentity.1
  obtain ⟨p, q, hq, hXv, hvImpl, -⟩ := hrep
  rw [e1] at hq hvImpl logHeightLeFinrank
  simp only [pointSubmodule] at hq hvImpl logHeightLeFinrank
  have hq0Impl : q ≠ 0 := by rintro rfl; simp at hq
  have hAevalIdentity_18 : R = algebraMap ℂ[X] (RatFunc ℂ)
      (C (β⁻¹ ^ 2) * (p + C (arrIdentity l / 3) * q) - C (arrIdentity l / 3) * q) / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [hR, hXv]
    have := algebraMapNeZero_9 hq0Impl
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have hRingHomIdentity_8 := ratFuncEqEval (RingHom.id ℂ) (periodPairWeierstrassP_2 L (arrIdentity l) z)
    (C (β⁻¹ ^ 2) * (p + C (arrIdentity l / 3) * q) - C (arrIdentity l / 3) * q) q hq
  rw [← hAevalIdentity_18] at hRingHomIdentity_8
  have ha := (hlengthArrIdentity_2 l L L' hf hlength).2 z hLatticeEqHL_2
  have evalNeZero_7 : periodPairWeierstrassP_2 L (arrIdentity l) (β * z) =
      (R.num * D).eval (periodPairWeierstrassP_2 L (arrIdentity l) z) / (R.denom * D).eval (periodPairWeierstrassP_2 L (arrIdentity l) z) := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ hDx]
    have e3Impl : RatFunc.eval (RingHom.id ℂ) (periodPairWeierstrassP_2 L (arrIdentity l) z) R =
        R.num.eval (periodPairWeierstrassP_2 L (arrIdentity l) z) / R.denom.eval (periodPairWeierstrassP_2 L (arrIdentity l) z) := rfl
    rw [← e3Impl, hRingHomIdentity_8]
    rw [← hExpSymNonneg, logHeightLeFinrank, hvImpl] at ha
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at ha hq ⊢
    rw [show periodPairWeierstrassP_2 L (arrIdentity l) (β * z) = PeriodPair.weierstrassP L (β * z) - arrIdentity l / 3 from rfl,
      periodPairIdentity_9 L β hβ z, ← hL']
    generalize eval (periodPairWeierstrassP_2 L (arrIdentity l) z) p = P0 at *
    generalize eval (periodPairWeierstrassP_2 L (arrIdentity l) z) q = LatticeSubmoduleCondition at *
    generalize PeriodPair.weierstrassP L' z = W at *
    have hW : W = P0 / LatticeSubmoduleCondition + arrIdentity l / 3 := by rw [← ha]; ring
    rw [hW]
    field_simp
  refine ⟨periodPairDerivWeierstrassP L (β * z), evalNeZero_7 ▸ h2, ?_⟩
  have e1' : toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z = Point.some _ _ h := e1
  rw [← e1', arrIdentityIdentity_6 l L hf β hMulMemLattice_3, e2]
  simp only [Point.some.injEq, and_true]
  exact evalNeZero_7

end IsogenyEstimates.TranscendenceMethod
