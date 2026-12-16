import Mathlib
import P.EllipticTranscendence.PeriodLattices.PowBoundInlInr
import P.EllipticTranscendence.PeriodLattices.AddGt4
import P.EllipticTranscendence.PeriodLattices.ToAffinePoint
import P.EllipticTranscendence.PeriodLattices.BasisLattice
import P.EllipticTranscendence.IsogenyEstimates.TwoTorsionPolynomial
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleToAffine

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem analyticAtEqAlgebraMap (analyticAtInProof : algebraicClosure ℚ ℂ) :
    (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).map (algebraMap (algebraicClosure ℚ ℂ) ℂ) =
      IsogenyEstimates.weierstrassCurveSubmodule (algebraMap (algebraicClosure ℚ ℂ) ℂ analyticAtInProof) := by
  ext <;> simp [IsogenyEstimates.weierstrassCurveSubmodule, IsogenyEstimates.arrIdentity]

theorem hLAnalyticAt : JInvariantUnlikelyIntersections.G.PeriodPairIsAlgebraicCondition := by
  intro l L hl hc w N hN hw L' hL'
  obtain ⟨analyticAtInProof, rfl⟩ : ∃ analyticAtInProof : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) ℂ analyticAtInProof = l :=
    ⟨⟨l, mem_algebraicClosure_iff.2 hl⟩, rfl⟩
  set ι := algebraMap (algebraicClosure ℚ ℂ) ℂ with algebraicClosureAlgebraMap_2
  obtain ⟨m, hInjectiveEqPolynomial, hAnalyticAt_9⟩ := IsogenyEstimates.C.submoduleToAffine (algebraicClosure ℚ ℂ) ℂ ι analyticAtInProof
  have hfin := isOfFinAddOrderInProof_2 (ι analyticAtInProof) L hc w N hN hw
  have hT0Impl : ∃ powerSeries : (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).toAffine.Point, m powerSeries = toAffinePoint_19 L (ι analyticAtInProof) w := by
    cases hT : toAffinePoint_19 L (ι analyticAtInProof) w with
    | zero => exact ⟨0, map_zero m⟩
    | some x y h =>
      have hordImpl : addOrderOf (Point.some x y h : (IsogenyEstimates.weierstrassCurveSubmodule (ι analyticAtInProof)).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := IsogenyEstimates.TranscendenceMethod.memIsAlgebraic (ι analyticAtInProof) hl x y h hordImpl
      obtain ⟨x0, rfl⟩ : ∃ x0 : algebraicClosure ℚ ℂ, ι x0 = x :=
        ⟨⟨x, mem_algebraicClosure_iff.2 hx⟩, rfl⟩
      obtain ⟨y0Impl, rfl⟩ : ∃ y0Impl : algebraicClosure ℚ ℂ, ι y0Impl = y :=
        ⟨⟨y, mem_algebraicClosure_iff.2 hy⟩, rfl⟩
      have h0 : (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular x0 y0Impl := by
        refine (WeierstrassCurve.Affine.map_nonsingular (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).toAffine ι.injective x0 y0Impl).1 ?_
        convert h using 2
        exact analyticAtEqAlgebraMap analyticAtInProof
      obtain ⟨h', e⟩ := hAnalyticAt_9 x0 y0Impl h0
      exact ⟨_, e⟩
  obtain ⟨powerSeries, hT0Impl⟩ := hT0Impl
  have hToAffineEqSubset : IsOfFinAddOrder powerSeries := by
    rw [← addOrderOf_pos_iff, ← addOrderOf_injective m hInjectiveEqPolynomial, hT0Impl, addOrderOf_pos_iff]
    exact hfin
  have : Finite (AddSubgroup.zmultiples powerSeries) := hToAffineEqSubset.finite_zmultiples
  have hvImpl := (IsogenyEstimates.F.submoduleAbsurd (algebraicClosure ℚ ℂ) ℂ ι analyticAtInProof m hAnalyticAt_9
    (AddSubgroup.zmultiples powerSeries)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, hT0Impl] at hvImpl
  have hCardinalIdentity_2 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := IsogenyEstimates.TranscendenceMethod.hlengthArrIdentity (ι analyticAtInProof) L L' hc hCardinalIdentity_2
  rw [arrIdentityEqAddSubgroup (ι analyticAtInProof) L L' hc w hL'] at h1
  have hPolynomialIdentity_6 : IsogenyEstimates.TranscendenceMethod.lIdentity L' (IsogenyEstimates.arrIdentity (ι analyticAtInProof)) = (IsogenyEstimates.g analyticAtInProof (AddSubgroup.zmultiples powerSeries)).map ι := by
    rw [h1]
    convert hvImpl using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) hPolynomialIdentity_6
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) hPolynomialIdentity_6
  simp only [coeff_map, (coeffIdentity_85 L' _).1, (coeffIdentity_85 L' _).2] at c1 c0
  have ha : IsogenyEstimates.arrIdentity (ι analyticAtInProof) = ι (IsogenyEstimates.arrIdentity analyticAtInProof) := by simp [IsogenyEstimates.arrIdentity]
  rw [ha] at c1 c0
  set q1Impl := (IsogenyEstimates.g analyticAtInProof (AddSubgroup.zmultiples powerSeries)).coeff 1
  set q0 := (IsogenyEstimates.g analyticAtInProof (AddSubgroup.zmultiples powerSeries)).coeff 0
  have hg2 : L'.g₂ = ι (4 * (IsogenyEstimates.arrIdentity analyticAtInProof ^ 2 / 3 - q1Impl)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι (4 * (IsogenyEstimates.arrIdentity analyticAtInProof ^ 3 / 27 - 4 * (IsogenyEstimates.arrIdentity analyticAtInProof ^ 2 / 3 - q1Impl) * IsogenyEstimates.arrIdentity analyticAtInProof / 12 - q0)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c0 + (4 * ι (IsogenyEstimates.arrIdentity analyticAtInProof) / 3) * c1
  have hK : ∀ q : algebraicClosure ℚ ℂ, IsAlgebraic ℚ (ι q) := fun q =>
    mem_algebraicClosure_iff.1 (by rw [algebraicClosureAlgebraMap_2, IntermediateField.algebraMap_apply]; exact q.2)
  rw [hg2, hg3]
  exact ⟨hK _, hK _⟩

end

end JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory

namespace JInvariantUnlikelyIntersections.G

theorem filterUpwardsEventuallyGeAtTop_2 : PeriodPairIsAlgebraicCondition := FiniteZmultiplesMapZmultiplesTheory.hLAnalyticAt

theorem cardTotalDegree : submonoidInProof := ⟨powBoundInlInr, addGt_6, filterUpwardsEventuallyGeAtTop_2⟩

end JInvariantUnlikelyIntersections.G
