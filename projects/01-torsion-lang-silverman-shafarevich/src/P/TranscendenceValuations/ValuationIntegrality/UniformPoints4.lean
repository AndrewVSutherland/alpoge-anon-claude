import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.ValuationIntegrality.Den2

set_option autoImplicit false
namespace UniformPoints.ExistsLeChevalleyThmTheory
open MvPolynomial Set
theorem uniformPoints_131 (eraseEquivFin : UniformPoints.CharZeroIsTranscendenceBasis_2) (contDiffAtInProof_2 : UniformPoints.SmoothAdjoinCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.MvPolynomialIrreducibleCondition_3 := by
  intro n P ir
  obtain ⟨K, _, _, z, h, t⟩ := gen ir.prime
  obtain ⟨s, hs⟩ := linearIndependentMemSubmodule ir.prime h t
  have fg : (⊤ : IntermediateField ℂ K).FG := t ▸ IntermediateField.fg_adjoin_of_finite (finite_range z)
  obtain ⟨M, x, sigInProof, t', hx⟩ := eraseEquivFin ℂ K n s hs fg
  obtain ⟨D, isHomogeneousIdentity, -⟩ := (vEqZero ℂ K fg (Fin n) s hs).1
  have tg := fun c => contDiffAtInProof_2 ℂ K fg (Fin n) s D isHomogeneousIdentity (Fin (M + 1)) _ (totalDegreeEqAeval sigInProof t' (hx c).1) (hx c).2
  obtain ⟨A, g, f, h1, h2⟩ := sMemEval ir.prime h t sigInProof t' fun c => (hx c).1
  obtain ⟨b0Impl, hb⟩ := mvPolynomialIdentity_6 fun c => ValuationHeightToolkit.colLeSpan ℂ fun i => x i / x c
  obtain ⟨b1Impl, d1⟩ := Finite.exists_le fun i => (A i).totalDegree
  obtain ⟨b2Impl, d2⟩ := Finite.exists_le fun o : Option (Fin (n + 1)) => (o.elim g f).totalDegree
  obtain ⟨F, natStarIdentityGt, hF⟩ := hb (M + b0Impl + b1Impl + b2Impl) (by omega)
  refine ⟨M + b0Impl + b1Impl + b2Impl, M, by omega, A, fun o => o.elim g f, F, fun i => (d1 i).trans (by omega), fun o => (d2 o).trans (by omega), natStarIdentityGt, h1,
    fun w q k => (h2 w 0 q k.1 k.2.1 k.2.2).1 rfl, fun w c q k l => (h2 w c q k.1 k.2.1 k.2.2).2 _ ((hF c).le (Ideal.subset_span ⟨l, rfl⟩)), fun c q k => ?_⟩
  obtain ⟨J, hJImpl⟩ := tg c q fun G hG => (evalEqZero_12 k G ((hF c).ge hG)).1
  exact ⟨J, fun w hw => hJImpl w fun G hG => (evalEqZero_12 k G ((hF c).ge hG)).2 w hw⟩
end UniformPoints.ExistsLeChevalleyThmTheory
