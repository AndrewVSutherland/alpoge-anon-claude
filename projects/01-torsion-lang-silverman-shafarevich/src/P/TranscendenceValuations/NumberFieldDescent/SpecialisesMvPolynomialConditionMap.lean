import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.NumberFieldDescent.RelativeInequalityAt
import P.TranscendenceValuations.DescentWindows.AevalRenameCardEqFintypeCard
set_option autoImplicit false

namespace SmallPointsDescent.M
end SmallPointsDescent.M
namespace SmallPointsDescentNumberField.M
open SmallPointsDescent SmallPointsDescent.M
variable [matrixInProof_40]
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm EffectiveElimination.B.Z
attribute [local irreducible] EffectiveElimination.iteratedTower

theorem submoduleInProof_26 (a b k : ℕ) : T a (T b k) ≤ T (a + b + 1) k := cMFieldProperties (a + 1) b (Le.T a (j := 0) (.subInProof_2 le_rfl))
theorem SpecialisesMvPolynomialCondition.map {ι K F K' F' : Type} [Field K] [Field F] [Field K'] [Field F'] {g : ℕ} {β : ι → K} {b : ι → F} (h : SpecialisesMvPolynomialCondition g β b)
    (φ : K →+* K') (ψ : F →+* F') : SpecialisesMvPolynomialCondition g (φ ∘ β) (ψ ∘ b) := by
  refine ⟨fun R => ?_, fun R r => ?_⟩ <;> rw [← polynomialIdentity_3, ← polynomialIdentity_3, map_eq_zero φ, map_eq_zero ψ]
  exacts [h.1 R, h.2 R r]
theorem pts_5 : SubmoduleCondition_51 := fun sc existsMvPolynomialIdeal hyqImpl mvPolynomialEqT hytImpl aMemIntermediateField pts M κ δ D k G ok hG U G₀ u1 lo finsuppAntidiagIffDegree g0Impl => by
  obtain ⟨σ, b, l, lb, prodEqZero⟩ := existsMvPolynomialIdeal M κ δ D k G ok hG U u1 lo
  obtain ⟨hy, hm, polynomialInProof⟩ := hyqImpl M κ δ D σ _ prodEqZero
  have id : ∀ x, x ≤ G₀ x := fun x => (xBound_2 60 x).trans (g0Impl x)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ T 30 k := l
  have t1 : 2 * T 30 k + 2 ≤ T 40 k := cMFieldProperties 2 30 (.add (.mul (j := 0) .ackBound (.subInProof_2 le_rfl)) .ackBound)
  obtain ⟨k', S, k1Impl, k2Impl, ne, al⟩ := sc G₀^[2] (finsuppAntidiagIffDegree.iterate 2) (fun x => (id x).trans (id _)) NumberFieldFinrankCarrier _ b (T 40 k) (by omega)
  have up : ∀ a ≤ 60, T a k' ≤ G₀ k' := fun a h => (unfoldContainsSpecialLinearLe h le_rfl).trans (g0Impl k')
  rw [Fintype.card_fin] at k2Impl
  obtain ⟨Ω, _, _, β, top, evalEqZero_3, ty⟩ := mvPolynomialEqT _ b S k' (T 20 k') (by rw [Fintype.card_fin]; omega) (unfoldContainsSpecialLinearLe (by omega) le_rfl) al
    fun h => ne (exceptionalInProof_2 h (((submoduleInProof_26 10 20 k').trans (up _ (by omega))).trans (id _)))
  have differentiableOnIdentity : σ.Ab β := fun L _ _ _ =>
    have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
    hytImpl M κ δ σ L AlgebraicClosureCarrier k' _ _ (l'.trans (by omega)) (ty.map _ (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier)) hy
  obtain ⟨I, i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12⟩ := aMemIntermediateField M κ δ σ Ω β differentiableOnIdentity
  let ε := S.equivFin.symm
  let S' : Fin S.card ↪ Fin σ.s := ε.toEmbedding.trans (.subtype _)
  have isHomogeneousIdentity : ∀ j, T 2 k' ≤ j → B.FamImpl j (β ∘ S') β := fun j h => ⟨evalEqZero_3.1.comp ε ε.injective, by
    have := evalEqZero_3.2.1
    rw [Fintype.card_coe] at this
    rw [Fintype.card_fin]; omega, fun i => evalInProof_2 (f := Option.map ε.symm) (Option.map_injective ε.symm.injective) (by
      refine Eq.mpr (congrArg (Exceptional _) (funext ?_)) (evalEqZero_3.2.2 i)
      rintro (_ | o)
      exacts [rfl, congrArg (fun t : S => β t) (ε.apply_symm_apply o)]) h⟩
  have k3 := xBound_2 2 k'
  refine ⟨T 30 k', k1Impl.trans (xBound_2 _ _), ?_, ⟨⟨σ.s, σ.t, _, by omega, b, lb, S', fun h => ne (evalInProof_2 (t := fun t : S => b t) ε.injective h
    (finsuppAntidiagIffDegree (up _ (by omega)))), Ω, β, top, isHomogeneousIdentity _ (unfoldContainsSpecialLinearLe (by omega) le_rfl), I, i1Impl.1, i2Impl, i3Impl, σ.f, σ.c, i4Impl, powBoundInProof_12, prodEqZero.sp, σ.e, prodEqZero.par.ind, _,
    ⟨prodEqZero.par.off, _, by omega, hm⟩, fun m => ?_⟩⟩⟩
  · refine ((up _ (by omega)).trans (finsuppAntidiagIffDegree (k2Impl.trans ((finsuppAntidiagIffDegree.iterate 2).iterate _ ((unfoldContainsSpecialLinearLe (by omega) le_rfl).trans (g0Impl k)))))).trans ?_
    rw [← Function.iterate_mul, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply' G₀]
    exact Function.monotone_iterate_of_id_le id (le_trans (by omega) (unfoldContainsSpecialLinearLe (j := 40) (by omega) le_rfl)) k
  obtain ⟨L, _, _, _, _, x, a1, a2, a3, a4Impl, ackBound_2⟩ := pts M κ δ σ Ω β differentiableOnIdentity I i1Impl _ S' (T 2 k') m (l'.trans (by omega)) (isHomogeneousIdentity _ le_rfl)
  exact ⟨L, _, ‹_›, ‹_›, _, x, a1, a2, a3, fun i l => exceptionalInProof_2 (a4Impl i l) ((submoduleInProof_26 25 2 k').trans (unfoldContainsSpecialLinearLe (by omega) le_rfl)), fun z h =>
    ackBound_2 _ z (ty.map (RingHom.id Ω) (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier)).1 fun i => polynomialInProof _ (h i).1 (h i).2.1 (h i).2.2⟩

end SmallPointsDescentNumberField.M
