import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights
import P.EllipticTranscendence.PeriodLattices.IdealCondition
import P.EllipticTranscendence.PeriodLattices.RangeStepCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory

noncomputable section

theorem powIdentity_169 (l : ℂ) :
    (IsogenyEstimates.weierstrassCurveSubmodule l).c₄ = 16 * (l ^ 2 - l + 1) ∧ (IsogenyEstimates.weierstrassCurveSubmodule l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  constructor
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, IsogenyEstimates.weierstrassCurveSubmodule, IsogenyEstimates.arrIdentity]
    ring
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, IsogenyEstimates.weierstrassCurveSubmodule, IsogenyEstimates.arrIdentity]
    ring

open Polynomial in
theorem algebraMapInProof_78 : JInvariantUnlikelyIntersections.G.IntermediateFieldFiniteDimensional_17 := by
  intro F hF x hx
  set algebraMapIdentity_13 : F := ⟨x, hx⟩ with hxF
  set P : F[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C algebraMapIdentity_13 * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hP
  set Q : ℂ[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C x * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hQ
  have hPQ : P.map (algebraMap F ℂ) = Q := by
    simp [hP, hQ, hxF]
    left
    rfl
  have hdegImpl : Q.natDegree = 6 := by rw [hQ]; compute_degree!
  have hAevalGtElim : Q ≠ 0 := by
    intro h; rw [h] at hdegImpl; simp at hdegImpl
  have hNatDegreeLeN_2 : Q.degree ≠ 0 := by
    rw [degree_eq_natDegree hAevalGtElim, hdegImpl]; decide
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root Q hNatDegreeLeN_2
  have hl' : 256 * (l ^ 2 - l + 1) ^ 3 - x * (l ^ 4 - 2 * l ^ 3 + l ^ 2) = 0 := by
    simpa [hQ, IsRoot] using hl
  have hAlgebraMapNeZero : l ≠ 0 := by
    rintro rfl; norm_num at hl'
  have hl1Impl : l ≠ 1 := by
    rintro rfl; norm_num at hl'
  have hP0 : P ≠ 0 := by
    intro h; apply hAevalGtElim; rw [← hPQ, h, Polynomial.map_zero]
  have hFilterGtMvPolynomial : aeval l P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hPQ]; exact hl
  have hint : IsIntegral F l := (IsAlgebraic.isIntegral ⟨P, hP0, hFilterGtMvPolynomial⟩)
  have hPdeg : P.natDegree ≤ 6 := by rw [hP]; compute_degree
  have hfr : Module.finrank F (IntermediateField.adjoin F {l}) ≤ 6 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F l hP0 hFilterGtMvPolynomial)).trans hPdeg
  have hfacInProof : 0 < Module.finrank F (IntermediateField.adjoin F {l}) := by
    have : FiniteDimensional F (IntermediateField.adjoin F {l}) :=
      IntermediateField.adjoin.finiteDimensional hint
    exact Module.finrank_pos
  have hF0 : 0 < Module.finrank ℚ F := Module.finrank_pos
  have htow : Module.finrank ℚ ((IntermediateField.adjoin F {l}).restrictScalars ℚ) =
      Module.finrank ℚ F * Module.finrank F (IntermediateField.adjoin F {l}) := by
    rw [Module.finrank_mul_finrank ℚ F (IntermediateField.adjoin F {l})]
    rfl
  refine ⟨l, hAlgebraMapNeZero, hl1Impl, ?_, (IntermediateField.adjoin F {l}).restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h4, hD⟩ := powIdentity_169 l
    rw [h4, hD]
    have hNeInProof : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
      have : l - 1 ≠ 0 := sub_ne_zero.2 hl1Impl
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hAlgebraMapNeZero)) (pow_ne_zero _ this)
    rw [div_eq_iff hNeInProof]
    linear_combination 16 * hl'
  · intro y hy
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {l}) (⟨y, hy⟩ : F)
  · rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self F l
  · exact Module.finite_of_finrank_pos (by rw [htow]; positivity)
  · rw [htow, mul_comm]
    exact Nat.mul_le_mul_right _ hfr


theorem analyticAtEqAlgebraMap {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (IsogenyEstimates.weierstrassCurveSubmodule l).map φ = IsogenyEstimates.weierstrassCurveSubmodule (φ l) := by
  simp only [IsogenyEstimates.weierstrassCurveSubmodule, IsogenyEstimates.arrIdentity, WeierstrassCurve.map, map_zero, map_neg, map_add, map_one]

theorem powIdentity_399 {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (IsogenyEstimates.weierstrassCurveSubmodule (φ l)).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule (φ l)).Δ = φ ((IsogenyEstimates.weierstrassCurveSubmodule l).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l).Δ) := by
  rw [← analyticAtEqAlgebraMap, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem powEqAlgebraMap_17 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (l' : AlgebraicClosure K) (hValueNeZero_21 : IsogenyEstimates.TranscendenceMethod.SubmonoidEndWeierstrassCurve W l') :
    (IsogenyEstimates.weierstrassCurveSubmodule l').c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l').Δ =
      algebraMap K (AlgebraicClosure K) (W.c₄ ^ 3 / W.Δ) := by
  obtain ⟨submonoidEnd_2, hcoverAdm⟩ := hValueNeZero_21
  have hu : (↑submonoidEnd_2.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  rw [← hcoverAdm, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀,
    map_pow]
  rcases eq_or_ne (algebraMap K (AlgebraicClosure K) W.Δ) 0 with h | h
  · rw [h]; simp
  · field_simp

theorem rangeCast_4 (complexInProof_24 : JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5) : JInvariantUnlikelyIntersections.G.IntermediateFieldFiniteDimensional_11 := by
  intro F hF l isCM_5 l' hValueNeZero_21 ι L hPolynomialIdentity_6 β hβ
  by_contra hNeInProof
  have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
    rintro ⟨n, rfl⟩; exact hNeInProof ⟨n, rfl⟩
  have hcmImpl : JInvariantUnlikelyIntersections.IsCMImpl (JInvariantUnlikelyIntersections.P.germInProof L) := (JInvariantUnlikelyIntersections.J.hyNPos_6 _).2 ⟨L, rfl, β, hβ', hβ⟩
  have hj : JInvariantUnlikelyIntersections.P.germInProof L = (ι.comp (algebraMap F (AlgebraicClosure F)))
      ((IsogenyEstimates.weierstrassCurveSubmodule l).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l).Δ) := by
    rw [JInvariantUnlikelyIntersections.J.periodPair_13.2.1 L (ι l') hPolynomialIdentity_6, powIdentity_399, powEqAlgebraMap_17 _ l' hValueNeZero_21]
    rfl
  have hx : ((IsogenyEstimates.weierstrassCurveSubmodule (l : ℂ)).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule (l : ℂ)).Δ) =
      algebraMap F ℂ ((IsogenyEstimates.weierstrassCurveSubmodule l).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l).Δ) := powIdentity_399 (algebraMap F ℂ) l
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  obtain ⟨σ, hσ⟩ := JInvariantUnlikelyIntersections.C.arootsInProof_2 ℚ F ((ι.comp (algebraMap F (AlgebraicClosure F))).toRatAlgHom)
    (IsScalarTower.toAlgHom ℚ F ℂ)
  have hOneLeAlgebraMap : σ (JInvariantUnlikelyIntersections.P.germInProof L) = (IsogenyEstimates.weierstrassCurveSubmodule (l : ℂ)).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule (l : ℂ)).Δ := by
    rw [hj, hx]
    exact congrArg (fun φ : F →ₐ[ℚ] ℂ => φ ((IsogenyEstimates.weierstrassCurveSubmodule l).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l).Δ)) hσ
  obtain ⟨N, hN2, hN⟩ := (JInvariantUnlikelyIntersections.J.hyNPos _).1 hcmImpl
  have h2 := complexInProof_24 σ.toRingHom N _ _ hN
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h2
  rw [hOneLeAlgebraMap] at h2
  exact isCM_5 ((JInvariantUnlikelyIntersections.J.hyNPos _).2 ⟨N, hN2, h2⟩)

end

end JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory

namespace JInvariantUnlikelyIntersections.G

theorem algebraMapInProof_24 : IntermediateFieldFiniteDimensional_17 := MaxSynthPendingDepthMapTheory.algebraMapInProof_78

theorem rangeCast_3 (h : CardMvPolynomialCondition_5) : IntermediateFieldFiniteDimensional_11 := MaxSynthPendingDepthMapTheory.rangeCast_4 h

end JInvariantUnlikelyIntersections.G
