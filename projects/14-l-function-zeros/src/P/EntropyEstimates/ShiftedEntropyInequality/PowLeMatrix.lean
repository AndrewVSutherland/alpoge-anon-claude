module

public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistGt2

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.LeMinLeSqrtOfSqLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem powLeMatrix_13 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {x x' : w.A.M.F} {R R' B B' e e' δ S K ε b : ℝ}
    (hx : w.IsHomogeneousSubalgebraCondition x R B e) (hx' : w.IsHomogeneousSubalgebraCondition x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S)
    (hS' : R' + 2 * δ ≤ S) (hK : 0 < K) (ω : TotalDegreeRegularCondition)
    (h : ω.EvalGtNcardCondition ε fun P => b ≤ conePairing (w.A.reduceFiltration P x) (w.A.reduceFiltration P x')) (hSubMemPow : ε < 1)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - ((radius x + radius x') * (2 * (e + e' + 4 * δ) + √(8 * S * K)) +
      (2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ conePairing x x' := by
  have he : 0 ≤ e := by obtain ⟨y, -, hy⟩ := hx; exact dist_nonneg.trans hy
  have heImpl : 0 ≤ e' := by obtain ⟨y, -, hy⟩ := hx'; exact dist_nonneg.trans hy
  have hn := valueNonneg x
  have hn' := valueNonneg x'
  set A := radius x ^ 2 + radius x' ^ 2 with hA
  obtain ⟨P, -, hP⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω h hSubMemPow
  have hMem_21 : 2 * b ≤ A := by
    have h1 := le_abs_self (conePairing (w.A.reduceFiltration P x) (w.A.reduceFiltration P x'))
    have h2 := matrixLeMul (w.A.reduceFiltration P x) (w.A.reduceFiltration P x')
    rw [ArithmeticGaussianGeometry.resIdentity_3, ArithmeticGaussianGeometry.resIdentity_3] at h2
    nlinarith [sq_nonneg (radius x - radius x')]
  set η := min (√(A - 2 * b)) (radius x + radius x') with hη
  have hValueNonneg_21 : 0 ≤ η := le_min (Real.sqrt_nonneg _) (by linarith)
  have hSqNonnegIdentity_2 : η ^ 2 ≤ A - 2 * b := by
    have h1 : η ≤ √(A - 2 * b) := min_le_left _ _
    have h2 := pow_le_pow_left₀ hValueNonneg_21 h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have hLe_71 : η ≤ radius x + radius x' := min_le_right _ _
  have hred : ω.EvalGtNcardCondition ε fun P => dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P x') ≤ η := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω h le_rfl ?_
    intro Q _ hQ
    refine le_min ?_ ?_
    · apply Real.le_sqrt_of_sq_le
      rw [integrableOnEqIoi, ArithmeticGaussianGeometry.resIdentity_3, ArithmeticGaussianGeometry.resIdentity_3]
      linarith
    · have := dist_triangle (w.A.reduceFiltration Q x) 0 (w.A.reduceFiltration Q x')
      have e1 : dist (w.A.reduceFiltration Q x) 0 = radius x := by
        rw [← ArithmeticGaussianGeometry.resIdentity_3 Q x]; rfl
      have e2 : dist 0 (w.A.reduceFiltration Q x') = radius x' := by
        rw [dist_comm, ← ArithmeticGaussianGeometry.resIdentity_3 Q x']; rfl
      linarith
  have hd := w.distLeSqrt hx hx' hδ hS hS' hK ω hred hε
  set subalgebraInProof_4 := 2 * (e + e' + 4 * δ) + √(8 * S * K) with hE0
  have hSqrtNonnegIdentity_2 : 0 ≤ subalgebraInProof_4 := by have := Real.sqrt_nonneg (8 * S * K); linarith
  have hd0Impl := dist_nonneg (x := x) (y := x')
  have hd' : dist x x' ≤ η + subalgebraInProof_4 := by rw [hE0]; linarith [hd]
  have hDistLeLam : dist x x' ^ 2 ≤ (η + subalgebraInProof_4) ^ 2 := pow_le_pow_left₀ hd0Impl hd' 2
  have hip : dist x x' ^ 2 = A - 2 * conePairing x x' := by rw [integrableOnEqIoi]
  have hPowIdentity_9 : η * subalgebraInProof_4 ≤ (radius x + radius x') * subalgebraInProof_4 := mul_le_mul_of_nonneg_right hLe_71 hSqrtNonnegIdentity_2
  nlinarith

end ArtinLSeries.BoxTileEstimates.LeMinLeSqrtOfSqLeTheory
