import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.CardIooChooseSuccSuccTheory

theorem rangeEqGenus (δ : ℕ) :
    ((Finset.range δ).sigma fun k => Finset.Ioo 0 k).card = genusImpl δ := by
  rw [Finset.card_sigma, genusImpl]
  simp only [Nat.card_Ioo]
  induction δ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel, Nat.sub_zero]
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.choose_succ_succ' (n + 1) 1]
      simp
      omega

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.CardIooChooseSuccSuccTheory
