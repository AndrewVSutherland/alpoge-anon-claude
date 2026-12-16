module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition3

@[expose] public section

namespace Corollaries

open WeierstrassCurve Polynomial

private def baseChangeToAffine_7 {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {W : WeierstrassCurve R} : (W.baseChange K).toAffine.Point → Set K
  | 0 => ∅
  | .some x y _ => {x, y}

private lemma exactsFiniteEmpty {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {W : WeierstrassCurve R} (T : (W.baseChange K).toAffine.Point) :
    (baseChangeToAffine_7 T).Finite := by
  cases T
  exacts [Set.finite_empty, (Set.finite_singleton _).insert _]

private lemma affinePoint_2 {R K L : Type} [CommRing R] [Field K] [Field L] [Algebra R K]
    [Algebra R L] [DecidableEq K] [DecidableEq L] {W : WeierstrassCurve R} (f : K →ₐ[R] L) (T : (W.baseChange K).toAffine.Point) :
    baseChangeToAffine_7 (Affine.Point.map (W' := W) f T) = f '' baseChangeToAffine_7 T := by
  cases T
  · exact (Set.image_empty _).symm
  · exact (Set.image_pair _ _ _).symm

private lemma affineMembership {F : Type} [Field F] [Algebra F ℂ]
    (ι : AlgebraicClosure F →ₐ[F] ℂ) {z : ℂ} (hz : IsAlgebraic F z) : z ∈ ι.range := by
  have h0 : minpoly F z ≠ 0 := minpoly.ne_zero hz.isIntegral
  obtain ⟨a, ha⟩ := (IsAlgClosed.splits ((minpoly F z).map (algebraMap F _))).mem_range_of_isRoot
    (map_ne_zero h0) (i := ι.toRingHom) (x := z) <| by
      rw [Polynomial.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, IsRoot, eval_map_algebraMap,
        minpoly.aeval]
  exact ⟨a, ha⟩

theorem baseChangeToAffine_4 : CorollariesCondition_421 := by
  intro matrixCondition_91 F _ _ ι W n hfin T hT
  let P := {T : (W.baseChange ℂ).toAffine.Point | n • T = 0}
  have hS : (⋃ T ∈ P, baseChangeToAffine_7 T).Finite :=
    hfin.biUnion fun T _ => exactsFiniteEmpty T
  have hstab (f : ℂ →ₐ[F] ℂ) : ∀ z ∈ ⋃ T ∈ P, baseChangeToAffine_7 T,
      f z ∈ ⋃ T ∈ P, baseChangeToAffine_7 T := by
    simp only [Set.mem_iUnion]
    rintro z ⟨T, hT, hz⟩
    refine ⟨Affine.Point.map (W' := W) f T, ?_, ?_⟩
    · change n • _ = 0
      rw [← map_nsmul]
      exact (congrArg _ hT).trans (map_zero _)
    · rw [affinePoint_2]
      exact Set.mem_image_of_mem f hz
  have halg := matrixCondition_91 F ℂ (⋃ T ∈ P, baseChangeToAffine_7 T) hS hstab
  have hmem {z : ℂ} (hz : z ∈ baseChangeToAffine_7 T) : z ∈ ι.range :=
    affineMembership ι <| halg z <| Set.mem_biUnion hT hz
  cases T with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    obtain ⟨a, rfl⟩ := hmem (z := x) (Set.mem_insert _ _)
    obtain ⟨b, rfl⟩ := hmem (z := y) (Set.mem_insert_of_mem _ rfl)
    exact ⟨.some a b ((W.toAffine.baseChange_nonsingular ι.injective a b).mp h), rfl⟩

end Corollaries
