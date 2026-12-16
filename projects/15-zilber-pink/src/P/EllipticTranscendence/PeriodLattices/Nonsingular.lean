import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition
import P.EllipticTranscendence.PeriodLattices.EvalEvalCondition
import P.EllipticTranscendence.PeriodLattices.RangeStepCondition
import P.EllipticTranscendence.PeriodLattices.ToAffinePoint

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory

open WeierstrassCurve.Affine

noncomputable section

theorem injectiveIdentity_2 (uniformPointsIffValuationSubring IsOpenConvexCondition : WeierstrassCurve.Affine ℂ) (e : uniformPointsIffValuationSubring = IsOpenConvexCondition) :
    ∃ m : uniformPointsIffValuationSubring.Point →+ IsOpenConvexCondition.Point, Function.Injective m ∧
      ∀ (x y : ℂ) (h : uniformPointsIffValuationSubring.Nonsingular x y), ∃ h' : IsOpenConvexCondition.Nonsingular x y,
        m (.some x y h) = .some x y h' := by
  subst e
  exact ⟨AddMonoidHom.id _, Function.injective_id, fun x y h => ⟨h, rfl⟩⟩

theorem castEqPoint (a b : ℂ) (e : a = b) (x y : ℂ) (h : (IsogenyEstimates.weierstrassCurveSubmodule a).toAffine.Nonsingular x y) :
    ∃ h' : (IsogenyEstimates.weierstrassCurveSubmodule b).toAffine.Nonsingular x y,
      cast (congrArg (fun m : ℂ => (IsogenyEstimates.weierstrassCurveSubmodule m).toAffine.Point) e) (Point.some x y h) =
        Point.some x y h' := by
  subst e
  exact ⟨h, rfl⟩

theorem toAffineIdentity_20 (F : IntermediateField ℚ ℂ) (l : F) :
    ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄ℂ) = (IsogenyEstimates.weierstrassCurveSubmodule (l : ℂ)).toAffine := by
  ext <;> simp [IsogenyEstimates.weierstrassCurveSubmodule, IsogenyEstimates.arrIdentity, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem rangeIffPresheaf (F : IntermediateField ℚ ℂ) (ι : AlgebraicClosure F →ₐ[F] ℂ) (z : ℂ)
    (hz : IsAlgebraic F z) : ∃ z0 : AlgebraicClosure F, ι z0 = z := by
  have hi : IsIntegral F z := hz.isIntegral
  set f := (minpoly F z).map (algebraMap F (AlgebraicClosure F)) with hf
  have hs : f.Splits := IsAlgClosed.splits f
  have rEqZero : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have hr : (f.map (ι : AlgebraicClosure F →+* ℂ)).IsRoot z := by
    rw [hf, Polynomial.map_map, AlgHom.comp_algebraMap_of_tower]
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F z
  obtain ⟨z0, hz0Impl⟩ := hs.mem_range_of_isRoot rEqZero hr
  exact ⟨z0, hz0Impl⟩

theorem affineIdentity {W : WeierstrassCurve.Affine ℂ} {x y x' y' : ℂ} (hx : x = x') (hy : y = y')
    (h : W.Nonsingular x y) : ∃ h' : W.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, rfl⟩

theorem hstabAlgebraicClosure : JInvariantUnlikelyIntersections.G.idealMvPowerSeries_3 := by
  intro F hF l _ _ T N hN hT hstab
  classical
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hE := toAffineIdentity_20 F l
  obtain ⟨prodEqMul, hInjectiveIdentity_58, hPowEqBy_43⟩ := injectiveIdentity_2 _ _ hE
  let m : IsogenyEstimates.Pt (IsogenyEstimates.weierstrassCurveSubmodule l) →+ (IsogenyEstimates.weierstrassCurveSubmodule (l : ℂ)).toAffine.Point :=
    prodEqMul.comp (Point.map (W' := (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine) ι)
  have hmi : Function.Injective m := hInjectiveIdentity_58.comp (Point.map_injective _)
  have hms : ∀ (x0 y0Impl : AlgebraicClosure F)
      (h : ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 y0Impl),
      ∃ h', m (.some x0 y0Impl h) = .some (ι x0) (ι y0Impl) h' := by
    intro x0 y0Impl h
    obtain ⟨h', e⟩ := hPowEqBy_43 _ _ ((WeierstrassCurve.Affine.baseChange_nonsingular
      (W := (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine) ι.injective x0 y0Impl).mpr h)
    exact ⟨h', by
      show prodEqMul (Point.map ι (.some x0 y0Impl h)) = _
      rw [Point.map_some]
      exact e⟩
  rcases T with _ | ⟨x, y, hxy⟩
  · change addOrderOf (0 : (IsogenyEstimates.weierstrassCurveSubmodule (l : ℂ)).toAffine.Point) = N at hT
    rw [addOrderOf_zero] at hT
    subst hT
    refine ⟨0, addOrderOf_zero, fun σ => ?_⟩
    rw [map_zero]
    exact AddSubgroup.zero_mem _
  · have hl' : IsAlgebraic ℚ (l : ℂ) :=
      IsAlgebraic.algHom F.val (Algebra.IsAlgebraic.isAlgebraic l)
    have hordImpl : addOrderOf (Point.some x y hxy : (IsogenyEstimates.weierstrassCurveSubmodule (l : ℂ)).toAffine.Point) ≠ 0 := by
      rw [hT]; omega
    obtain ⟨hx, hy⟩ := IsogenyEstimates.TranscendenceMethod.memIsAlgebraic (l : ℂ) hl' x y hxy hordImpl
    obtain ⟨x0, rfl⟩ := rangeIffPresheaf F ι x (hx.extendScalars (algebraMap ℚ F).injective)
    obtain ⟨y0Impl, rfl⟩ := rangeIffPresheaf F ι y (hy.extendScalars (algebraMap ℚ F).injective)
    have h0 : ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 y0Impl :=
      (WeierstrassCurve.Affine.baseChange_nonsingular (W := (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine)
        ι.injective x0 y0Impl).mp (hE ▸ hxy)
    obtain ⟨h0Impl, hm0⟩ := hms x0 y0Impl h0
    have hMulLeT : m (.some x0 y0Impl h0) = .some (ι x0) (ι y0Impl) hxy := hm0
    refine ⟨.some x0 y0Impl h0, ?_, fun σ => ?_⟩
    · rw [← addOrderOf_injective m hmi, hMulLeT, hT]
    · obtain ⟨τ, hτ⟩ := JInvariantUnlikelyIntersections.C.arootsInProof_2 F (AlgebraicClosure F) ι (ι.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))
      have hF' : ∀ z ∈ F, (τ : ℂ →+* ℂ) z = z := fun z hz => by
        have := τ.commutes ⟨z, hz⟩
        simpa using this
      have hs := hstab (τ : ℂ →+* ℂ) hF'
      obtain ⟨h1, e1⟩ := JInvariantUnlikelyIntersections.G.existsToAffineNonsingular_3 (τ : ℂ →+* ℂ) (l : ℂ) (ι x0) (ι y0Impl) hxy
      obtain ⟨h2, e2⟩ := castEqPoint _ _ (hF' (l : ℂ) l.2) _ _ h1
      have hx' : (τ : ℂ →+* ℂ) (ι x0) = ι (σ x0) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g x0) hτ
        simpa using this
      have hy' : (τ : ℂ →+* ℂ) (ι y0Impl) = ι (σ y0Impl) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g y0Impl) hτ
        simpa using this
      obtain ⟨h3, e3Impl⟩ := affineIdentity hx' hy' h2
      have hg0 : ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄(AlgebraicClosure F)).Nonsingular (σ x0) (σ y0Impl) :=
        (WeierstrassCurve.Affine.baseChange_nonsingular (W := (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine)
          (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).injective x0 y0Impl).mpr h0
      have hOverSpecIdentity : IsogenyEstimates.overSpec (IsogenyEstimates.weierstrassCurveSubmodule l) σ (.some x0 y0Impl h0) = .some (σ x0) (σ y0Impl) hg0 := rfl
      obtain ⟨h4, e4⟩ := hms (σ x0) (σ y0Impl) hg0
      have hMem_20 : m (IsogenyEstimates.overSpec (IsogenyEstimates.weierstrassCurveSubmodule l) σ (.some x0 y0Impl h0)) =
          JInvariantUnlikelyIntersections.G.toAffinePoint_26 (τ : ℂ →+* ℂ) (l : ℂ) (hF' (l : ℂ) l.2) (.some (ι x0) (ι y0Impl) hxy) := by
        rw [hOverSpecIdentity, e4]
        unfold JInvariantUnlikelyIntersections.G.toAffinePoint_26
        rw [e1, e2, e3Impl]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨k, hmi ?_⟩
      rw [map_zsmul, hMulLeT, hk, ← hMem_20]

end

end JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory

namespace JInvariantUnlikelyIntersections.G

theorem nonsingularInProof : JInvariantUnlikelyIntersections.G.idealMvPowerSeries_3 := JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.hstabAlgebraicClosure

end JInvariantUnlikelyIntersections.G
