import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight2
import P.PureShimuraVarieties.ProjectiveEmbeddings.ConstMulAtTopDiagPos

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding.LtRootMultiplicityIffIsRootIterateTheory
open Matrix Complex Set SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory PureShimura.mvPolynomialInProof_2
open PureShimura.AutomorphicForms (adjoinEqA)

theorem sumMemMap : LamCondition_15 := fun lv fr ho D => by
  obtain ⟨B, T, d, c, c0, analyticAtGtPolynomial, ⟨E, e⟩, h⟩ := fr D
  have zilberPinkConjectureEqToL : ∀ (F : Matrix (Fin D.n) (Fin (PureShimura.complexDimension D.L D.y₀)) ℂ) (u : FlipCondition (PureShimura.complexDimension D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  refine ⟨fun y => starIdentity_3 D B y, fun y u => (h y u).1, fun y F b => ?_, fun Γ le k => ⟨fun f a => ?_, fun f a l ⟨C, hC⟩ => ?_⟩⟩
  · obtain ⟨w, finsuppStrictBound, w1Impl, -⟩ := ((h y b.1).2.2.2.2.2 F b).2
    refine ⟨w.det⁻¹, inv_ne_zero finsuppStrictBound, fun Γ k f a => (congrArg f w1Impl).trans ?_⟩
    rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k finsuppStrictBound), mul_comm]
    exact a.wt _ _ (h y b.1).1 w finsuppStrictBound
  · obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((analyticAtGt_2 ξ).mul (SymplecticEmbeddingZilberPink.ToCConjOfRealTheory.subringInProof_2.const _)).productSubmodules.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩
    · have u' := arithmeticActionMembership lv (le v) u
      obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ := ((h _ u').2.2.2.2.2 _ (ofRealIdentity_11 (subgroupEquiv_2 lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w finsuppStrictBound).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (w2Impl.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f w1Impl.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
  · obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, IsFrame D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((analyticAtGtPolynomial F).2 (v y F b).2)).div ((analyticAtGtPolynomial F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (consSpace b u0)).1, (v y F b).1, zilberPinkConjectureEqToL, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, w1Impl, w2Impl⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (ofRealIdentity_11 (subgroupEquiv_2 lv (le t)) b)
      have a3 : d (idealIdentity ℂ γ * of F :) = D.castGt (adjoinEqA D γ) y * d F :=
        (congrArg d ((congrArg (idealIdentity ℂ γ * ·) w1Impl).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((zilberPinkConjectureEqToL _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) w2Impl.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 finsuppStrictBound
      have g : ‖((of F)ᴴ * isKillingDistinct D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * AutomorphicForms.cardEqT D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (PureShimura.complexDimension D.L D.y₀)) ℂ => ‖(Gᴴ * isKillingDistinct D.L ℂ * G).det‖) w1Impl).trans
          ((SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory.cardEqT (starIdentity_3 D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * isKillingDistinct D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, w2Impl, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ := ((h y u).2.2.2.2.2 _ (h y u).1).2
      have o := mul_left_cancel₀ (v y _ (h y u).1).2 (((zilberPinkConjectureEqToL _ w).symm.trans (congrArg d w1Impl.symm)).trans (mul_one _).symm)
      show φ (T (starIdentity_3 D B y)) / d (starIdentity_3 D B y) ^ k = _
      rw [(v y _ (h y u).1).1, w2Impl.trans o, one_pow, div_one]

end PureShimura.ProjectiveEmbedding.LtRootMultiplicityIffIsRootIterateTheory
