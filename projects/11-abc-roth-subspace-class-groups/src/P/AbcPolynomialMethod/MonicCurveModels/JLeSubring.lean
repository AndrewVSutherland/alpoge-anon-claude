import P.AbcPolynomialMethod.MonicCurveModels.PolynomialMvPolynomial
import P.AbcPolynomialMethod.MonicCurveModels.ChartSupport
import P.AbcPolynomialMethod.MonicCurveModels.ValueDistinct
import P.AbcPolynomialMethod.MonicCurveModels.IrreducibleLift
import P.AbcPolynomialMethod.MonicCurveModels.MvPolynomialEqFinrankBound
import P.AbcPolynomialMethod.MonicCurveModels.MvPolynomialIffValue
import P.AbcPolynomialMethod.MonicCurveModels.TotalDegreeEqZero
import P.AbcPolynomialMethod.MonicCurveModels.FinrankBoundNeZero
import P.AbcPolynomialMethod.MonicCurveModels.ValueNeZero

noncomputable section
namespace ExplicitBounds.CurveHeights.SmoothEtaleChart
open Arithmetic
open D Polynomial

variable {F : Type} [Field F]

theorem jLeSubring [CharZero F] {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) F} (hS : Smooth N G)
    {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ h : subringInProof_4 F, h ∣ finrankBound (existsMatrixFull G u v) (derivative (existsMatrixFull G u v)) →
      h ∣ finrankBound (existsMatrixFull G u v) (mvPolynomialLam (existsMatrixFull G u v) 1 j (MvPolynomial.C ((j : F) ^ 2))) →
        h.totalDegree + 2 * N < 1 * N * (N - 1) := by
  set G' := existsMatrixFull G u v
  have hF : SubfieldWittVectorCondition 1 N G' := chartSupport hS.1 hc
  have hΔ : finrankBound G' (derivative G') ≠ 0 := finrankBoundNeZero hF.monic (irreducibleLift hS hc)
  obtain ⟨j, hj, iooCarrier_5⟩ := valueNeZero_24 hF hΔ (fun x y z hp => valueDistinct hS hc hp)
  refine ⟨j, hj, fun h h1 h2 => ?_⟩
  have hdegImpl : (finrankBound G' (derivative G')).IsHomogeneous (N * (1 * (N - 1))) :=
      CurvesImpl.finrankBoundDerivative hF
  have h0 : h.totalDegree = 0 := by
    refine totalDegreeEqZero_4 hdegImpl hΔ (fun x z hxz hx => ?_) h1 h2
    intro hΦ
    rw [mvPolynomialEqFinrankBound _ hF.monic] at hΦ
    obtain ⟨y, hy1, hy2⟩ :=
      (mvPolynomialIffValue (hF.monic.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) _
          x z).1 hΦ
    exact iooCarrier_5 x y z hxz hx hy1 hy2
  rw [h0]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  rw [one_mul, show k + 4 - 1 = k + 3 by omega]
  nlinarith

end ExplicitBounds.CurveHeights.SmoothEtaleChart
