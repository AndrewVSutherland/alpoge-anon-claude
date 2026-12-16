import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCondition

namespace Arithmetic.TangentFormHeights.IsAlgClosedCharZeroCondition

open MvPolynomial Module

namespace MvPolynomialIsHomogeneousCondition_66

variable {F : Type} [Field F]

def linearMapProj_4 (g : Fin 3 → F) : (Fin 3 → F) →ₗ[F] F :=
  ∑ l, g l • LinearMap.proj l

theorem sumIdentity_577 (g v : Fin 3 → F) : linearMapProj_4 g v = ∑ l, g l * v l := by
  simp [linearMapProj_4, LinearMap.sum_apply]

theorem finrankBound_132 {g : Fin 3 → F} (hg : g ≠ 0) : finrank F (LinearMap.ker (linearMapProj_4 g)) ≤ 2 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (linearMapProj_4 g)
  rw [Module.finrank_fin_fun] at hsum
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hg
  have hNeInProof : LinearMap.range (linearMapProj_4 g) ≠ ⊥ := by
    intro h
    have hmem : linearMapProj_4 g (Pi.single c 1) ∈ LinearMap.range (linearMapProj_4 g) := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, sumIdentity_577] at hmem
    simp [Pi.single_apply] at hmem
    exact hc hmem
  have hpos : 0 < finrank F (LinearMap.range (linearMapProj_4 g)) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hNeInProof (Submodule.finrank_eq_zero.mp h0)
  omega

theorem evalNeZero_41 {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : AlgebraicClosureAevalCondition Λ G) (hz : z ≠ 0) (h0 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have key : ∀ p : MvPolynomial (Fin 3) F,
      aeval (algebraMap F (AlgebraicClosure F) ∘ z) p = algebraMap F (AlgebraicClosure F) (eval z p) := by
    intro p
    rw [aeval_def, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  have hP : algebraMap F (AlgebraicClosure F) ∘ z ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congrFun h i
    simpa using this
  obtain ⟨c, hc, -⟩ := hG _ hP (by rw [key, h0, map_zero])
  intro h
  apply hc
  rw [key, congrFun h c, Pi.zero_apply, map_zero]

end MvPolynomialIsHomogeneousCondition_66

open MvPolynomialIsHomogeneousCondition_66 in
theorem neZeroEval_2 : MvPolynomialIsHomogeneousCondition_66 := by
  intro N F _ Λ G z q y hhom hG h0 htan hli
  have hz : z ≠ 0 := by
    have := hli.ne_zero 0
    simpa using this
  set g : Fin 3 → F := fun i => eval z (pderiv i G) with hg
  have hgne : g ≠ 0 := evalNeZero_41 hG hz h0
  have hmem : ∀ i, (Fin.cons z y : Fin (q + 1) → Fin 3 → F) i ∈ LinearMap.ker (linearMapProj_4 g) := by
    intro i
    rw [LinearMap.mem_ker, sumIdentity_577]
    refine Fin.cases ?_ (fun j => ?_) i
    · have hAddEqC := congrArg (eval z) hhom.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, map_nsmul, h0, smul_zero] at hAddEqC
      simpa [hg, mul_comm] using hAddEqC
    · have := htan j ()
      simpa [hg, mul_comm, coe_aeval_eq_eval] using this
  let v : Fin (q + 1) → LinearMap.ker (linearMapProj_4 g) := fun i => ⟨_, hmem i⟩
  have hvImpl : LinearIndependent F v := by
    apply LinearIndependent.of_comp (LinearMap.ker (linearMapProj_4 g)).subtype
    exact hli
  have hcard := hvImpl.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have := finrankBound_132 hgne
  omega

end Arithmetic.TangentFormHeights.IsAlgClosedCharZeroCondition
