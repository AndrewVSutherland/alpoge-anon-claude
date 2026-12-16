module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.RationalPointApproximation.FamilyOperations.PointsHy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem rInProof_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] {k : ℕ}
    {ν : Fin k → ℤ} (hν : Function.Injective ν) (ha : e.SignIdentityWittVectorCondition a q) (wi : ℤ) (hk : 0 < k)
    (hptImpl : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) {t : ℝ≥0} {R' R'' : ℕ}
    {y y' : FamImpl w (Box q)} {o' d : ℝ} (ht : 0 < t) (hR : R' ≤ R'')
    (hy : ∀ v, CoeffCondition_3 (e.famBox_2 (ν v) y) (R' / t) o') (hy' : ∀ v, CoeffCondition_3 (e.famBox_2 (ν v) y') (R'' / t) o')
    (hd : CondSuccCondition y y' d) :
    CondSuccCondition (e.famBox_7 hν wi t R' ha y) (e.famBox_7 hν wi t R'' ha y') (d + 4 * o' + 10 / t) := by
  have hcp : GcdCondition ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v h => hptImpl v ?_⟩
    linear_combination h
  have h1 := pointsInProof_2 hν hcp hk ht hR (fun v => e.famBox_2 (ν v) y) hy
  have hlab : ∀ v, CondSuccCondition (e.famBox_2 (ν v) y) (e.famBox_2 (ν v) y') d := fun v =>
    (hd.comapSubmodule (e.submoduleCondition_3 (ν v))).distDistBound 1 (e.boxInProof_7 (ν v))
  have h2 := CondSuccCondition.aevalEqAlgebraMap hν hcp hk ht R'' hlab
  have h3 : CondSuccCondition (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.famBox_2 (ν v) y)
      (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => e.famBox_2 (ν v) y') (d + 4 * o' + 10 / t) := by
    intro X hX
    have ht0Impl : (0 : ℝ) ≤ 4 / (t : ℝ) := div_nonneg (by norm_num) t.2
    have := (dist_triangle _ _ _).trans (add_le_add (h1 X hX) (h2 X hX))
    have h10Impl : (10 : ℝ) / t = 4 / t + 2 / t + 4 / t := by ring
    linarith
  exact ((h3.comapSubmodule (e.bijectiveBijectiveIffInjectiveAnd ha wi)).distDistBound 1 (e.boxInProof_6 a wi)).toExtLeMatrix 1 e.boxInProof_4 e.mvPowerSeries_5

end ArtinLSeries.BoxShearEstimates
