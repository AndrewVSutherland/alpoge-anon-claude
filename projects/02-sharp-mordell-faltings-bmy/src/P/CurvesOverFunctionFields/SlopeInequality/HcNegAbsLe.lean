import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem hgInProof : CardCarrierCondition := by
  intro hP hM hN hS hG hL L Ω F _ _ _ _ _ _ t ht hg C hg' hV p hp hMulLeMulOfNonnegLeftIdentity_2
  obtain ⟨hka, hde, hDegreeIdentity_2, -⟩ := hN L Ω F t ht hg C
  obtain ⟨-, -, hdegImpl⟩ := hM L Ω F t ht hg C
  obtain ⟨-, θ, -, -, hs, -⟩ := hP Ω F C.X
  obtain ⟨j, hj, c, hc, hF⟩ := hS Ω F C.X (hs hV) (10 ^ 6) (by omega)
  suffices h : eNNRealLeBall p ≤ (1 + 1 / 1000) * C.isNonarchimedeanFactorial by linarith [div_nonneg hde (by norm_num : (0 : ℝ) ≤ 1000)]
  refine hL (eNNRealLeBall p) C.isNonarchimedeanFactorial C.la (4 * genusImpl Ω F ^ 2) j c hka hj fun ε hε => ?_
  obtain ⟨c', hc'⟩ := hDegreeIdentity_2 ε hε
  refine ⟨2 * |c'|, fun n => ?_⟩
  refine (hG L Ω F t ht hg C p hp hMulLeMulOfNonnegLeftIdentity_2 (12 * n + c) (12 * n + 24) (n * j) _ _ (by omega) (by omega) (hF n)
    (hc' _ (by push_cast; omega)) (hc' _ (by push_cast; omega))).trans (add_le_add (le_of_eq ?_) ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdegImpl _ (by push_cast; omega)]
    push_cast
    ring
  · push_cast
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (by positivity)
    · have : (0 : ℝ) ≤ ε * (24 * n + c + 24) := by positivity
      nlinarith [neg_abs_le c']
    · nlinarith [le_abs_self c']

end Arithmetic.FunctionFieldCurves.SlopeInequality
