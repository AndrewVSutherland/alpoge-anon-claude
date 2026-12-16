import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymLastCases
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialEqDet
import P.SiegelModularVarieties.ThetaSeriesAnalysis.Const

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.C.TailGtPolynomialCondition
open SiegelModularVarieties Matrix Complex
open SiegelModularVarieties.SequenceOfBlowupsCondition (endInProof_6)
open SiegelOptimalBounds.P (expSym ez)
open OptimalSubvarieties (rankLeMinpoly zzImpl)
variable {g r : ℕ}

theorem term {T : Pt (g + r)} (h : T.IsSymm) {u a b : expSym (g + r)} {x y y' : expSym g} {m : expSym r}
    (hx : ∀ i, u (Fin.castAdd r i) = x i) (hm : ∀ j, u (Fin.natAdd g j) = m j) (ha : ∀ i, a (Fin.castAdd r i) = -y' i)
    (hb : ∀ i, b (Fin.castAdd r i) = y i) (h0 : ∀ j, b (Fin.natAdd g j) = 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (m ⬝ᵥ wbImpl T *ᵥ m / 2) *
      (ez ((2 * Real.pi * I) • zzImpl T *ᵥ m) x * ex (x ⬝ᵥ rankLeMinpoly T *ᵥ x / 2 + x ⬝ᵥ y + y' ⬝ᵥ y / 2)) := by
  have : ∑ j, m j * ∑ i, T (Fin.natAdd g j) (Fin.castAdd r i) * x i =
      ∑ i, x i * ∑ j, T (Fin.castAdd r i) (Fin.natAdd g j) * m j := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.apply]; ring
  simp only [ez, ex, ← exp_add, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, mulVec, Fin.sum_univ_add, hx, hm, ha, hb, h0, mul_add, Finset.sum_add_distrib, this, rankLeMinpoly, zzImpl, wbImpl,
    submatrix_apply, mul_zero, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib]
  ring

theorem coe : TailGtPolynomialCondition := by
  intro g r M T k h
  rw [SiegelOptimalBounds.P.M.inrGt_14, ← tsum_mul_left, SiegelOptimalBounds.P.symIdentity_2 (show (rankLeMinpoly T)ᵀ = rankLeMinpoly T from h.submatrix _), OptimalSubvarieties.co, OptimalSubvarieties.linearIndependentEqInl]
  refine tsum_congr fun n => ?_
  dsimp only [endInProof_6]
  refine term h (fun i => ?_) (fun j => ?_) (fun i => ?_) (fun i => ?_) fun j => ?_
  · simp [sub_eq_add_neg]
  · rcases k with ⟨_ | p, c⟩
    · simp [valuationStrictBound]
    · simp only [valuationStrictBound, Sum.elim_inr, Fin.addCases_right, Option.elim]
      split_ifs <;> simp
  all_goals simp

end MixedSiegelBounds.C.TailGtPolynomialCondition
