import P.MilnorWoodMethod.LaurentPlaneModels.CountSizeCoeff
import P.MilnorWoodMethod.LaurentPlaneModels.RelIndexConditionMul

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : ComputableIrreducibleCondition k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}

private theorem surjectiveBound (H : CommGroupTopologicalSpaceOpenData φ f b u x) {T : ℂ} (hT : (u.F T).Separable) :
    ∃ z : Fin k → ℂ × ℂ, BijOn z univ (u.aevalEqAlgebraMap {T}) := by
  obtain ⟨w, hw, hr⟩ := injectiveEqPts H.pos (H.ptsEqCard hT)
  have hb := H.bijOnPts hT
  choose z hz hxz using fun i => hb.surjOn (hr ▸ mem_range_self i : w i ∈ pts φ T)
  refine ⟨z, fun i _ => hz i, fun i _ j _ hij => hw (by rw [← hxz, hij, hxz]), fun v hvImpl => ?_⟩
  obtain ⟨i, hi⟩ : x v ∈ range w := hr ▸ hb.mapsTo hvImpl
  exact ⟨i, mem_univ i, hb.injOn (hz i) hvImpl (by rw [hxz, hi])⟩

theorem CommGroupTopologicalSpaceOpenData.subringEqAlgebraMap (H : CommGroupTopologicalSpaceOpenData φ f b u x) (hM : TopologicalSpaceMvPolynomial) (hS : (zModGtAdd u Δ).MvPolynomialEvalCondition)
    (hL : MvPolynomialEvalCondition_19 u Δ) : ∃ G : ℂ[X], (∀ T, (u.F T).Separable → G.eval T ≠ 0) ∧
      ∀ h, RelIndexCondition u Δ h → ∃ y, ∀ z ∈ u.aevalEqAlgebraMap univ, G.eval z.1 * h z = x z y := by
  have hn : ∀ T, (u.F T).Separable → (u.aevalEqAlgebraMap {T}).ncard = k := fun T hT => by
    have hb := H.bijOnPts hT
    rw [← hb.injOn.ncard_image, hb.image_eq, H.ptsEqCard hT]
  have tr : ∀ h, RelIndexCondition u Δ h → ∃ p : Fin k → ℂ[X], ∀ T, (u.F T).Separable → ∀ z : Fin k → ℂ × ℂ,
      BijOn z univ (u.aevalEqAlgebraMap {T}) → ∀ a, (p a).eval T = ∑ i, x (z i) (b a) * h (z i) := fun h hh => by
    choose p hp using fun a => ((H.countSizeCoeff Δ (b a)).mul hM hS hh).cardEqValue hM hS hL H.pos hn
    refine ⟨p, fun T hT z hz a => ?_⟩
    rw [← hp a T hT, ← finsum_mem_eq_of_bijOn z hz fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype]
    rfl
  choose t ht using fun a' => tr _ (H.countSizeCoeff Δ (b a'))
  set M : Matrix (Fin k) (Fin k) ℂ[X] := Matrix.of fun a a' => t a' a with hMdefImpl
  have hV : ∀ T, (u.F T).Separable → ∀ z : Fin k → ℂ × ℂ, BijOn z univ (u.aevalEqAlgebraMap {T}) →
      (Matrix.of fun i a => x (z i) (b a)).det ≠ 0 := fun T hT z hz =>
    have hb := (H.bijOnPts hT).comp hz
    H.basis.matrixNeZero_4 (w := x ∘ z) (injOn_univ.1 hb.injOn) fun i => hb.mapsTo (mem_univ i)
  refine ⟨M.det, fun T hT => ?_, fun h hh => ?_⟩
  · obtain ⟨z, hz⟩ := surjectiveBound H hT
    have e : (evalRingHom T).mapMatrix M =
        (Matrix.of fun i a => x (z i) (b a)).transpose * Matrix.of fun i a => x (z i) (b a) := by
      ext a a'
      exact ht a' T hT z hz a
    rw [← coe_evalRingHom, RingHom.map_det, e, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (hV T hT z hz) (hV T hT z hz)
  · obtain ⟨p, hp⟩ := tr h hh
    refine ⟨∑ a, aeval φ (M.cramer p a) * b a, fun v hvImpl => ?_⟩
    obtain ⟨z, hz⟩ := surjectiveBound H hvImpl.2.1
    obtain ⟨j, -, rfl⟩ := hz.surjOn (⟨rfl, hvImpl.2⟩ : v ∈ u.aevalEqAlgebraMap {v.1})
    set T := (z j).1
    have key : (Matrix.of fun i a => x (z i) (b a)).transpose.mulVec
        (fun i => M.det.eval T * h (z i) - ∑ a, (M.cramer p a).eval T * x (z i) (b a)) = 0 := by
      funext a
      have e := congrArg (eval T) (congrFun (M.mulVec_cramer p) a)
      simp only [Matrix.mulVec, dotProduct, eval_finsetSum, eval_mul, Pi.smul_apply, smul_eq_mul, hMdefImpl,
        Matrix.of_apply, ht _ T hvImpl.2.1 z hz, hp T hvImpl.2.1 z hz, Finset.sum_mul] at e
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib,
        Pi.zero_apply, Finset.mul_sum, hMdefImpl]
      rw [Finset.sum_comm, Finset.mul_sum] at e
      rw [sub_eq_zero]
      refine (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _).trans (e.symm.trans ?_)
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => by ring
    rw [aevalEqEval_7 (T := T) (H.point _ hvImpl).1, ← sub_eq_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (by rw [Matrix.det_transpose]; exact hV T hvImpl.2.1 z hz) key) j

private theorem gDvdY {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {g y : R} (hg : g ≠ 0) (h : ∀ n, g ^ n ∣ g * y ^ n) : g ∣ y := by
  have hg' : algebraMap R (FractionRing R) g ≠ 0 := by rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  have hi : IsAlmostIntegral R (algebraMap R (FractionRing R) y / algebraMap R (FractionRing R) g) := by
    refine ⟨g, mem_nonZeroDivisors_of_ne_zero hg, fun n => ?_⟩
    obtain ⟨c, hc⟩ := h n
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero n hg'), ← map_pow, ← map_pow, ← map_mul,
      ← map_mul, hc, mul_comm]
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi.isIntegral
  rw [eq_div_iff hg', ← map_mul] at hs
  exact ⟨s, by rw [← FaithfulSMul.algebraMap_injective _ _ hs, mul_comm]⟩

theorem CommGroupTopologicalSpaceOpenData.submatrixIdentity_5 (H : CommGroupTopologicalSpaceOpenData φ f b u x) (hM : TopologicalSpaceMvPolynomial) (hS : (zModGtAdd u Δ).MvPolynomialEvalCondition)
    (hL : MvPolynomialEvalCondition_19 u Δ) (hB : IsIntegrallyClosed B) {h : ℂ × ℂ → ℂ} (hh : RelIndexCondition u Δ h) :
    ∃ y, ∀ z ∈ u.aevalEqAlgebraMap univ, h z = x z y := by
  obtain ⟨G, hG, hy⟩ := H.subringEqAlgebraMap hM hS hL
  choose y hy using fun n => hy _ (hh.pow hM hS n)
  have hvalImpl : ∀ z ∈ u.aevalEqAlgebraMap univ, x z (aeval φ G) = G.eval z.1 := fun z hz => by
    rw [← aeval_algHom_apply, coe_aeval_eq_eval, (H.point z hz).1]
  have hg : aeval φ G ≠ 0 := fun e => by
    obtain ⟨T, hT⟩ := H.cofinite.exists
    obtain ⟨z, hz⟩ := surjectiveBound H hT
    have hz₀ := hz.mapsTo (mem_univ ⟨0, H.pos⟩)
    exact hG _ hz₀.2.1 (by rw [← hvalImpl _ ⟨mem_univ _, hz₀.2⟩, e, map_zero])
  have hrel : ∀ n, aeval φ G * y 1 ^ n = aeval φ G ^ n * y n := fun n => sub_eq_zero.1 <| H.aEqZero fun z hz => by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, hvalImpl z hz, ← hy 1 z hz, ← hy n z hz, Pi.pow_apply, Pi.pow_apply]
    ring
  have := H.basis.isNoetherianRingInProof_2
  obtain ⟨s, hs⟩ := gDvdY hg fun n => ⟨y n, hrel n⟩
  refine ⟨s, fun z hz => mul_left_cancel₀ (hG _ hz.2.1) ?_⟩
  have e := hy 1 z hz
  rwa [pow_one, hs, map_mul, hvalImpl z hz] at e

end Arithmetic.MilnorWood.PointedCurveAlgebra
