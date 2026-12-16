import P.AbcPolynomialMethod.CurveEquationsModP.EvalNeZero
import P.AbcPolynomialMethod.CurveEquationsModP.ExistsMonicPrime
import P.AbcPolynomialMethod.CurveEquationsModP.IsWeightedHomogeneousEqDepth
import P.AbcPolynomialMethod.CurveEquationsModP.ExistsMvPolynomialArithmetic
import P.AbcPolynomialMethod.CurveEquationsModP.DepthIdentity
import P.AbcPolynomialMethod.CurveEquationsModP.MvPolynomialIdentity
import P.AbcPolynomialMethod.CurveEquationsModP.PMemSubmodule
import P.AbcPolynomialMethod.CurveEquationsModP.HdimLeCore

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem depBound {p : ℕ} {K : Type} [CommRing K] {ω : Fin 5 → ℝ} {x y : ℝ} (h : x ≤ y) :
    submoduleDep p explicitBoundsCurves_7 K ω x ≤ submoduleDep p explicitBoundsCurves_7 K ω y :=
  MvPolynomial.restrictSupport_mono K fun _ hu => le_trans hu h

private theorem addBound_734 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * explicitBoundsCurves_11 a N * (a * N * (N - 1)) + 3 * explicitBoundsCurves a N + 2 +
        (explicitBoundsCurves_11 a N * (a * N * (N - 1)) + explicitBoundsCurves a N) ≤
      explicitBoundsCurves_4 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [explicitBoundsCurves_4, explicitBoundsCurves, explicitBoundsCurves_11, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  nlinarith [Nat.mul_le_mul_left a (show M ≤ (M + 1) ^ 2 by nlinarith)]

private theorem depthEqMvPolynomial {K : Type} [CommRing K]
    (f : MvPolynomial (Fin 2) K) :
    mvPolynomialRename_5 K (depthInProof_2 K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval
        ![MvPolynomial.X (elimInr_32 0 0), MvPolynomial.X (elimInr_32 2 0)] f := by
  have h : (mvPolynomialRename_5 K).comp ((depthInProof_2 K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval
        ![MvPolynomial.X (elimInr_32 0 0), MvPolynomial.X (elimInr_32 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [mvPolynomialRename_5, depthInProof_2, explicitBoundsCurves_12]
  exact DFunLike.congr_fun h f

theorem lamOneLe (h : PrimeIsAlgClosedCondition_7) : PrimeMvPolynomialCondition_30 := by
  intro a N p _ hp G m0 ζ α β lam hG hD h01Impl hΔ hx hm hrel
  have ha : 1 ≤ a := hD.one_le
  have hN : 2 ≤ N := hD.two_le
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    simp only [explicitBoundsCurves_4, explicitBoundsCurves, explicitBoundsCurves_11]
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)),
      Nat.zero_le (a ^ 2 * N ^ 4)]
  set submoduleCompletion := G.map (MvPolynomial.map (wittVector_23 (p := p) (K := PrimeFieldClosure p)))
  set Δ := Arithmetic.D.finrankBound submoduleCompletion (derivative submoduleCompletion)
  set ξ := coeffInProof_23 ζ
  have hw := isWeightedHomogeneous_12 hG
  obtain ⟨C0, hC0Impl, hc0, hc1, hMvPolynomialIdentity_5⟩ := isWeightedHomogeneousEqDepth (p := p) (K := PrimeFieldClosure p) hw
  have hL : RedAlgebraMapTagRedData p (PrimeFieldClosure p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, h01Impl, hC0Impl, hc1, hMvPolynomialIdentity_5⟩
  obtain ⟨b, hA⟩ := existsMvPolynomialArithmetic hL
  have hMvPolynomialAlgebraMap : Δ.IsHomogeneous (a * N * (N - 1)) := by
    have := finrankBoundIsHomogeneous_2 hD.wittVector_56
      (derivativeCoeff_2 hD.wittVector_56)
      (fun _ hi => laurentSeriesEqZero hD.wittVector_56 hi)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at this
  have hW : mvPolynomialEval_16 p (PrimeFieldClosure p) G 0 = depthInProof_2 (PrimeFieldClosure p) (mvPolynomialInProof_161 submoduleCompletion) := by
    rw [mvPolynomialEval_16, hc0, mvPolynomialIdentity_95]
  have hPolynomialGtAlgebraMap : MvPolynomial.eval ξ (depthInProof_2 (PrimeFieldClosure p) (mvPolynomialInProof_161 submoduleCompletion)) = 0 := by
    rw [← hW]; exact mvPolynomialEqZero_48 G m0 ζ (hrel 0) 0 (by norm_num)
  have hW1Impl := mvPolynomialEqZero_48 G m0 ζ (hrel 0) 1 (by norm_num)
  have hx' : ξ (0, 0) ≠ 0 := hx
  have hValueNeZero_15 : MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] Δ ≠ 0 := hΔ
  obtain ⟨hSubfieldCoeff, hEvalEqZero, isWeightedHomogeneous_39, isWeightedHomogeneous_36, hptImpl⟩ := depthIdentity_3 hL hw hA hMvPolynomialAlgebraMap ξ
  obtain ⟨hat, hEvalDistinctEqDeg, hg⟩ := hptImpl hPolynomialGtAlgebraMap hx' hValueNeZero_15
  obtain ⟨q, qs, cardLeIntermediateField, R, R', hunitInProof_4, hValuationIdentity_2, hNeInProof⟩ := evalNeZero_37 hA h12 hat hEvalDistinctEqDeg
    (t1 := MvPolynomial.eval ξ (mvPolynomialInProof_363 p) / ξ (0, 0) ^ (2 * p))
  have hRangeEqSumNonneg_2 : ExplicitBoundsCurvesCondition p a N 0 R R' :=
    ⟨hValuationIdentity_2.1.mono (by omega), hValuationIdentity_2.2.mono (by omega)⟩
  obtain ⟨q', inlConditionSubmodule_2, inlConditionSubmodule, hHqSubfield_2, hq', hHqSubfield, hHqSubfield_3⟩ := existsMonicPrime hA h12 hunitInProof_4 hRangeEqSumNonneg_2
  obtain ⟨multinomialInProof_2, hQmem, hHQmemSubfield⟩ :=
    h p (PrimeFieldClosure p) a N G C0 b hL h12 hA q' inlConditionSubmodule_2 inlConditionSubmodule R R' hHqSubfield_2 hValuationIdentity_2 hq' hHqSubfield hHqSubfield_3
  have hQne := hHQmemSubfield ξ hPolynomialGtAlgebraMap hW1Impl hx' hValueNeZero_15 hNeInProof
  have hg0 : derivationMvPolynomial_3 p (PrimeFieldClosure p) (depthInProof_2 (PrimeFieldClosure p) (mvPolynomialInProof_161 submoduleCompletion)) ≠ 0 := by
    intro h0; apply hg; rw [h0, map_zero]
  obtain ⟨P, A, subalgebraInProof_4, E1Impl, houseInProof_7, hSubalgebraSubfield, hPeq, hMem_22, hSubalgebra_10, hSubalgebra_18⟩ :=
    mvPolynomialIdentity_317 ha (by omega) hg0 hSubfieldCoeff hEvalEqZero isWeightedHomogeneous_39 isWeightedHomogeneous_36 multinomialInProof_2 hMvPolynomialAlgebraMap hQmem
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hCastRingHomEqTotalDegree := submoduleDepMembership_18 ha houseInProof_7
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp0.ne'] at hCastRingHomEqTotalDegree
  have hValuedStrictBound : ∀ (e : ℕ) (E : mvPolynomialInProof_148 (PrimeFieldClosure p)), E.IsWeightedHomogeneous (explicitBoundsCurves_6 a p) e →
      e ≤ p * (explicitBoundsCurves_11 a N * (a * N * (N - 1)) + explicitBoundsCurves a N) →
      mvPolynomialRename_5 (PrimeFieldClosure p) E ∈ submoduleDep p explicitBoundsCurves_7 (PrimeFieldClosure p) 1
        ((explicitBoundsCurves_11 a N * (a * N * (N - 1)) + explicitBoundsCurves a N : ℕ) : ℝ) := by
    intro e E hE he
    refine depBound ?_ (submoduleDepMembership_18 ha hE).2
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have heq := congrArg (mvPolynomialRename_5 (PrimeFieldClosure p)) hPeq
  simp only [map_mul, map_pow, map_add] at heq
  rw [depthEqMvPolynomial, ← hW, wittVectorIdentity_116 G m0,
    wittVectorIdentity_116 G m0, pow_mul (mvPolynomialRename_5 (PrimeFieldClosure p) (MvPolynomial.X (0, 0))),
    ← grpOverEqMvPolynomial] at heq
  have hWittVector := pMemSubmodule_4 hm (wittVectorEqMvPolynomial_4 G m0) hMvPolynomialAlgebraMap h01Impl
    hCastRingHomEqTotalDegree.2 (hValuedStrictBound _ A hMem_22 (Nat.sub_le _ _)) (hValuedStrictBound _ subalgebraInProof_4 hSubalgebra_10 (Nat.sub_le _ _))
    (hValuedStrictBound _ E1Impl hSubalgebra_18 (Nat.sub_le _ _)) heq (k := explicitBoundsCurves_4 a N)
    (by unfold explicitBoundsCurves_4; omega) (addBound_734 ha hN)
  refine ⟨mvPolynomialRename_5 (PrimeFieldClosure p) P, depBound ?_ hCastRingHomEqTotalDegree.2, hCastRingHomEqTotalDegree.1, hWittVector, ?_⟩
  · exact_mod_cast (by unfold explicitBoundsCurves_4; omega : explicitBoundsCurves a N ≤ _)
  · rw [mvPolynomialIdentity_198, hSubalgebraSubfield _ hPolynomialGtAlgebraMap]
    exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hQne)

end ExplicitBounds.CurvesImpl
