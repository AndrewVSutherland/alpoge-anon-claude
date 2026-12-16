import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.IsogenyEstimates.Frame
import P.EllipticTranscendence.IsogenyEstimates.Subfield
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldAlgebraicNumbersCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F.OneLtAbsNormMaxSynthPendingDepthTheory

open IsogenyEstimates IsogenyEstimates.F IsogenyEstimates.G Polynomial WeierstrassCurve.Affine

theorem submoduleAbsurd_2 : SubmoduleCharZeroCondition_24 := by
  intro submoduleInProof submoduleCharZero _ _ _ _ _ _ φ l m hm C _
  have hm0 : ∀ P, m P = 0 → P = 0 := by
    intro P hP
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e] at hP
      exact absurd hP (Point.some_ne_zero _)
  have hinj : Function.Injective m := (injective_iff_map_eq_zero m).2 hm0
  have hxc : ∀ P, pointSubmodule (m P) = φ (pointSubmodule P) := by
    intro P
    cases P with
    | zero =>
      have : m Point.zero = 0 := map_zero m
      rw [this]
      exact (map_zero φ).symm
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e]
      rfl
  have hsetImpl : toAffinePoint_12 (φ l) (C.map m) = m '' toAffinePoint_12 l C := by
    have h0 : toAffinePoint_12 (φ l) (C.map m) = ((C.map m : AddSubgroup _) : Set _) \ {0} := rfl
    rw [h0, AddSubgroup.coe_map, Set.image_sdiff hinj, Set.image_singleton, map_zero]
  have hfin : (toAffinePoint_12 l C).Finite := (Set.toFinite (C : Set _)).subset Set.sdiff_subset
  have hsum : ∀ (g : submoduleInProof → submoduleInProof) (g' : submoduleCharZero → submoduleCharZero), (∀ x, g' (φ x) = φ (g x)) →
      ∑ᶠ T ∈ toAffinePoint_12 (φ l) (C.map m), g' (pointSubmodule T) = φ (∑ᶠ T ∈ toAffinePoint_12 l C, g (pointSubmodule T)) := by
    intro g g' hg
    rw [hsetImpl, finsum_mem_image hinj.injOn]
    have := φ.toAddMonoidHom.map_finsum_mem (fun T => g (pointSubmodule T)) hfin
    refine Eq.trans ?_ this.symm
    exact finsum_mem_congr rfl (fun T _ => by rw [hxc, hg]; rfl)
  have hordImpl : valuationIdentity (φ l) (C.map m) = valuationIdentity l C :=
    Nat.card_congr (C.equivMapOfInjective m hinj).toEquiv.symm
  have hValuationIdentityIdentity_26 : ((valuationIdentity (φ l) (C.map m) : ℕ) : submoduleCharZero) = φ (valuationIdentity l C : submoduleInProof) := by rw [hordImpl, map_natCast]
  have hf : f (φ l) = (f l).map φ := by simp [f]
  have hfe : ∀ x, (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
    intro x; rw [hf, eval_map, eval₂_at_apply]
  have hfd : ∀ x, (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
    intro x; rw [hf, derivative_map, eval_map, eval₂_at_apply]
  have ha2Impl : arrIdentity (φ l) = φ (arrIdentity l) := by simp [arrIdentity]
  have hsx : mvPolynomialBound_2 (φ l) (C.map m) = φ (mvPolynomialBound_2 l C) := by
    unfold mvPolynomialBound_2; exact hsum (fun x => x) (fun x => x) (fun _ => rfl)
  have ht1Impl : linearIndependentIff (φ l) (C.map m) = φ (linearIndependentIff l C) := by
    unfold linearIndependentIff
    exact hsum (fun x => (derivative (f l)).eval x) (fun x => (derivative (f (φ l))).eval x) hfd
  have ht2Impl : spanIff (φ l) (C.map m) = φ (spanIff l C) := by
    unfold spanIff
    exact hsum (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x)
      (fun x => by rw [map_add, map_mul, map_mul, hfe, hfd, map_ofNat])
  refine ⟨⟨hordImpl, ?_, ?_, ?_⟩, hsx, ht1Impl, ht2Impl, by simp [g, ht1Impl, ht2Impl, ha2Impl, map_ofNat, Polynomial.map_ofNat]⟩
  · intro i
    fin_cases i
    · simp [elimGt]
    · simp [elimGt, a, map_ofNat]
    · simp [elimGt, P, p, hsx, hValuationIdentityIdentity_26, ha2Impl, map_ofNat]
    · simp [elimGt, Q, ht1Impl, hValuationIdentityIdentity_26, ha2Impl, map_ofNat]
    · simp [elimGt, R, ht1Impl, ht2Impl, hValuationIdentityIdentity_26, ha2Impl, map_ofNat]
  · unfold MvPolynomialIsHomogeneousCondition_2
    rw [hsetImpl, finprod_mem_image hinj.injOn]
    have := (Polynomial.mapRingHom φ).toMonoidHom.map_finprod_mem (fun T => X - Polynomial.C (pointSubmodule T)) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)
  · unfold V.gam
    rw [hsetImpl, finprod_mem_image hinj.injOn, map_mul]
    congr 1
    have := φ.toMonoidHom.map_finprod_mem (fun T => l / pointSubmodule T ^ 2) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)


open Polynomial in
theorem hsplitTwoTorsionPolynomial : NumberFieldWeierstrassCurveCondition_41 := by
  intro K _ _ W
  have hsplit : ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  have : Fact ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits := ⟨hsplit⟩
  have : (W.twoTorsionPolynomial.toPoly).IsSplittingField K (intermediateFieldAlgebraicClosure W) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    Normal.of_isSplittingField (W.twoTorsionPolynomial.toPoly)
  have : IsGalois K (W.twoTorsionPolynomial.toPoly).SplittingField := {}
  have h1 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal =
      Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    IsGalois.card_aut_eq_finrank K _
  have h2 : Module.finrank K (intermediateFieldAlgebraicClosure W) = Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    (IsSplittingField.algEquiv (intermediateFieldAlgebraicClosure W) (W.twoTorsionPolynomial.toPoly)).toLinearEquiv.finrank_eq
  have h3 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal ≤
      Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective (W.twoTorsionPolynomial.toPoly) (AlgebraicClosure K))
  have h4 : Nat.card ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K)) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    refine (Polynomial.ncard_rootSet_le _ _).trans ?_
    exact (Cubic.natDegree_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial])).le
  have h5 : Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  have h6Impl : Module.finrank K (intermediateFieldAlgebraicClosure W) ≤ 6 := by omega
  have h7 : Module.finrank ℚ K * Module.finrank K (intermediateFieldAlgebraicClosure W) = Module.finrank ℚ (intermediateFieldAlgebraicClosure W) :=
    Module.finrank_mul_finrank ℚ K (intermediateFieldAlgebraicClosure W)
  rw [← h7]
  nlinarith



end IsogenyEstimates.F.OneLtAbsNormMaxSynthPendingDepthTheory

namespace IsogenyEstimates.F

theorem submoduleAbsurd : SubmoduleCharZeroCondition_24 := OneLtAbsNormMaxSynthPendingDepthTheory.submoduleAbsurd_2

theorem submoduleSubmoduleAbsurd : SubmoduleCharZeroCondition_12 := fun submoduleInProof submoduleCharZero _ _ _ _ _ _ φ l m hm C _ =>
  (submoduleAbsurd submoduleInProof submoduleCharZero φ l m hm C).1

theorem twoTorsionPolynomialInProof : NumberFieldWeierstrassCurveCondition_41 := OneLtAbsNormMaxSynthPendingDepthTheory.hsplitTwoTorsionPolynomial

end IsogenyEstimates.F
