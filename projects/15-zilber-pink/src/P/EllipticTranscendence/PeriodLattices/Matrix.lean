import Mathlib
import P.EllipticTranscendence.PeriodLattices.IsCMConditionCondition
import P.EllipticTranscendence.PeriodLattices.RangeStepCondition
import P.EllipticTranscendence.PeriodLattices.CoeMcastModularForm
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.C.NotCountableComplexCountableEmptyTheory

open Polynomial

noncomputable section

theorem isCMCountable : {x : ℂ | IsCMImpl x}.Countable := by
  have hsub : {x : ℂ | IsCMImpl x} ⊆ ⋃ v : ℤ × ℤ × ℤ,
      discriminantInProof '' {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} := by
    rintro x ⟨τ, a, b, c, ha, hq, rfl⟩
    exact Set.mem_iUnion.2 ⟨(a, b, c), τ, ⟨ha, hq⟩, rfl⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun v => ?_)
  refine Set.Countable.image ?_ _
  by_cases ha : v.1 = 0
  · have : {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} = ∅ := by
      ext τ; simp [ha]
    rw [this]; exact Set.countable_empty
  · set P : Polynomial ℂ := C (v.1 : ℂ) * X ^ 2 + C (v.2.1 : ℂ) * X + C (v.2.2 : ℂ) with hP
    have hdegImpl : P.natDegree = 2 := by
      rw [hP]; compute_degree!
    have hP0 : P ≠ 0 := by
      intro h; rw [h] at hdegImpl; simp at hdegImpl
    have hfin : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hP0
    refine Set.Countable.mono (s₂ := (fun τ : UpperHalfPlane => (τ : ℂ)) ⁻¹' {z : ℂ | P.IsRoot z}) ?_ ?_
    · rintro τ ⟨-, hq⟩
      show P.IsRoot (τ : ℂ)
      simp [hP, Polynomial.IsRoot, hq]
    · exact (hfin.preimage UpperHalfPlane.coe_injective.injOn).countable

theorem evalEqEvalEval_2 (Φ : Polynomial (Polynomial ℂ)) (x : ℂ) :
    (Φ.eval X).eval x = evalEval x x Φ := by
  have h1 : (Φ.eval X).eval x = eval₂ (evalRingHom x) x Φ := by
    rw [← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_X]
  have h2 : evalEval x x Φ = eval₂ (evalRingHom x) x Φ := by
    rw [Polynomial.evalEval, ← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_C]
  rw [h1, h2]

theorem polynomialEval_17 (extInProof_18 : JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition) (isCMCondition_4 : JInvariantUnlikelyIntersections.J.IsCMCondition_3) : MinpolyCondition_3 := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := extInProof_18 N (by omega)
  set ψ : Polynomial ℂ := Φ.eval X
  have hψ : ∀ x, ψ.eval x = 0 ↔ DiscriminantCondition N x x := fun x => by
    rw [evalEqEvalEval_2]; exact hΦ x x
  have finsuppSingle_54 : ψ ≠ 0 := by
    intro h0
    have huniv : (Set.univ : Set ℂ) ⊆ {x : ℂ | IsCMImpl x} := fun x _ =>
      (isCMCondition_4 x).2 ⟨N, hN, (hψ x).1 (by rw [h0]; simp)⟩
    have hc : (Set.univ : Set ℂ).Countable := Set.Countable.mono huniv isCMCountable
    exact not_countable_complex hc
  refine (Polynomial.finite_setOfPred_isRoot finsuppSingle_54).subset fun x hx => ?_
  exact (hψ x).2 hx

theorem transcendentalMemAlgebraicClosure (hfin : MinpolyCondition_3) (hcomapImpl : MvPolynomialAlgebraicNumbers) (hst : MinpolyCondition_2) : SubmoduleDerivativeCondition := by
  intro N hN x hx
  by_contra hq
  have htrImpl : Transcendental ℚ x := fun h => hq (mem_algebraicClosure_iff.2 h)
  have hmem : ∀ m : ℤ, x + (m : ℂ) ∈ {z : ℂ | DiscriminantCondition N z z} := by
    intro m
    obtain ⟨σ, hσ⟩ := hcomapImpl ℚ x htrImpl m
    have := hst N σ.toRingHom x hx
    simpa [hσ] using this
  have hinj : Function.Injective (fun m : ℤ => x + (m : ℂ)) := by
    intro a b h
    simpa using h
  exact Set.infinite_of_injective_forall_mem hinj hmem (hfin N hN)

theorem matrixInProof_821 (hfin : MinpolyCondition_3) (coeEvalRingHom : IntermediateFieldFiniteDimensional_2) : matrixInProof_20 := by
  intro A B hA hU m
  obtain ⟨κ, hκ, hrestImpl⟩ := coeEvalRingHom B
  obtain ⟨c, hc, hF⟩ := hrestImpl A hA hU
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => hfin N hN.1).subset ?_
  rintro x ⟨hcmImpl, hq, hdegImpl⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, hNle, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) hcmImpl
  rw [IntermediateField.adjoin.finrank hint] at hNle
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := hNle.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdegImpl)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

end

end JInvariantUnlikelyIntersections.C.NotCountableComplexCountableEmptyTheory

namespace JInvariantUnlikelyIntersections.C

theorem polynomialEval_7 : MinpolyCondition_3 := NotCountableComplexCountableEmptyTheory.polynomialEval_17 JInvariantUnlikelyIntersections.J.coeMcast JInvariantUnlikelyIntersections.J.hyNPos

theorem polynomialEval_14 (h : MinpolyCondition_2) : SubmoduleDerivativeCondition := NotCountableComplexCountableEmptyTheory.transcendentalMemAlgebraicClosure polynomialEval_7 finBasisUniv h

theorem polynomialEval_11 (h : JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5) : SubmoduleDerivativeCondition := polynomialEval_14 (minpolyCondition h)

theorem hcomapPolynomialEval : IsCMConditionCondition_4 := fun extInProof_18 isCMCondition_4 hG1Impl hcomapImpl =>
  ⟨NotCountableComplexCountableEmptyTheory.polynomialEval_17 extInProof_18 isCMCondition_4,
    NotCountableComplexCountableEmptyTheory.transcendentalMemAlgebraicClosure (NotCountableComplexCountableEmptyTheory.polynomialEval_17 extInProof_18 isCMCondition_4) hcomapImpl (minpolyCondition hG1Impl)⟩

theorem matrixInProof_452 (h : IntermediateFieldFiniteDimensional_2) : matrixInProof_20 := NotCountableComplexCountableEmptyTheory.matrixInProof_821 polynomialEval_7 h

theorem matrixInProof_852 : MatrixCondition_62 := fun hfin coeEvalRingHom => NotCountableComplexCountableEmptyTheory.matrixInProof_821 hfin coeEvalRingHom

end JInvariantUnlikelyIntersections.C
