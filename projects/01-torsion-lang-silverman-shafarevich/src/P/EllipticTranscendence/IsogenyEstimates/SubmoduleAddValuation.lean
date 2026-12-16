import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine2
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.C.MaxSynthPendingDepthAddLeftCancelTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

noncomputable section

variable {submoduleInProof : Type} [Field submoduleInProof] [DecidableEq submoduleInProof]

theorem mvPolynomialEqAeval_8 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    V.gam l C = l * ∏ T ∈ (subsetToFinite l C).toFinset, (l / pointSubmodule T ^ 2) := by
  rw [V.gam, finprod_mem_eq_finite_toFinset_prod _ (subsetToFinite l C)]

theorem toFinsetIdentity_2 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    MvPolynomialIsHomogeneousCondition_2 l C = ∏ T ∈ (subsetToFinite l C).toFinset, (X - Polynomial.C (pointSubmodule T)) := by
  rw [MvPolynomialIsHomogeneousCondition_2, finprod_mem_eq_finite_toFinset_prod _ (subsetToFinite l C)]

theorem coeffEqToFinset (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    (MvPolynomialIsHomogeneousCondition_2 l C).coeff 0 = ∏ T ∈ (subsetToFinite l C).toFinset, (-pointSubmodule T) := by
  rw [coeff_zero_eq_eval_zero, toFinsetIdentity_2, eval_prod]
  simp

theorem gamEqToFinset (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    V.gam l C = l * (l ^ (subsetToFinite l C).toFinset.card / ((MvPolynomialIsHomogeneousCondition_2 l C).coeff 0) ^ 2) := by
  rw [mvPolynomialEqAeval_8, coeffEqToFinset, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [neg_sq]

omit [DecidableEq submoduleInProof] in
theorem prodEqSum_21 {ι : Type} (w : AddValuation submoduleInProof (WithTop ℤ)) (s : Finset ι) (g : ι → submoduleInProof) :
    w (∏ i ∈ s, g i) = ∑ i ∈ s, w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

end

end IsogenyEstimates.C.MaxSynthPendingDepthAddLeftCancelTheory

namespace IsogenyEstimates.C

open Polynomial IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory IsogenyEstimates.C.MaxSynthPendingDepthAddLeftCancelTheory

theorem submoduleMulMem : SubmoduleCharZeroCondition_14 := by
  intro submoduleInProof _ _ _ l _ _ C _ _ K0 hl hcoImpl
  rw [gamEqToFinset]
  exact K0.mul_mem hl (K0.div_mem (K0.pow_mem hl _) (K0.pow_mem (hcoImpl 0) _))

theorem submoduleAddValuation : SubmoduleCharZeroCondition_15 := by
  intro submoduleInProof _ _ _ w l _ _ C _ hx
  rw [mvPolynomialEqAeval_8, valuationIdentityEqToFinset, AddValuation.map_mul, prodEqSum_21]
  have key : ∀ T ∈ (subsetToFinite l C).toFinset, w (l / pointSubmodule T ^ 2) = w l := by
    intro T hT
    have h0 : w (pointSubmodule T) = 0 := hx T (by simpa using hT)
    rw [AddValuation.map_div, AddValuation.map_pow, h0, smul_zero, sub_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_const, add_smul, one_smul, add_comm]

end IsogenyEstimates.C
