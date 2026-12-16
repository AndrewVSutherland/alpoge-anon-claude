import P.ArithmeticHyperbolicity.HyperbolicCones.Matrix

noncomputable section

open Matrix

namespace Arithmetic.Hyperbolic.Log.SuccSuccAboveSuccVecConsTheory

open Arithmetic.Hyperbolic Arithmetic.Hyperbolic.LinearIndependentLeSpanPiEqSumUnivTheory

theorem consEqMatrix_2 {c P : ℕ} (G : Fin (c + 1) → Space P) (β : Fin (c + 1) → Fin P) (l : Fin P)
    (w : Space P) :
    (matrixInProof_350 G (Fin.cons l β) w).det = w l * (Matrix.of fun a b => G a (β b)).det +
      ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (matrixInProof_350 (fun a' => G (a.succAbove a')) β w).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : (matrixInProof_350 G (Fin.cons l β) w).submatrix (Fin.succAbove 0) Fin.succ =
      Matrix.of fun a b => G a (β b) := by
    ext x y
    simp [matrixInProof_350, Fin.succAbove_zero]
  have hs : ∀ a : Fin (c + 1), (matrixInProof_350 G (Fin.cons l β) w).submatrix a.succ.succAbove Fin.succ =
      matrixInProof_350 (fun a' => G (a.succAbove a')) β w := by
    intro a
    ext x y
    refine Fin.cases ?_ (fun x => ?_) x
    · simp [matrixInProof_350]
    · simp [matrixInProof_350, Fin.succ_succAbove_succ]
  simp only [h0, hs]
  simp [matrixInProof_350, Fin.val_succ]

theorem matrixEqSuccAbove {c P : ℕ} (G : Fin (c + 1) → Space P) (β : Fin (c + 1) → Fin P)
    (s : Fin (c + 1) → Space P) (w : Space P) (hG : ∀ a, G a ∈ Submodule.span ℂ (Set.range s))
    (hw : w ∈ Submodule.span ℂ (Set.range s)) :
    (Matrix.of fun a b => G a (β b)).det • w =
      ∑ a : Fin (c + 1), ((-1) ^ (a : ℕ) * (matrixInProof_350 (fun a' => G (a.succAbove a')) β w).det) • G a := by
  ext l
  have hz : (matrixInProof_350 G (Fin.cons l β) w).det = 0 := by
    have hB : matrixInProof_350 G (Fin.cons l β) w =
        Matrix.of fun a b => (vecCons w G a) ((Fin.cons l β : Fin (c + 2) → Fin P) b) := by
      refine Matrix.ext fun a b => ?_
      refine Fin.cases ?_ (fun a => ?_) a <;> simp [matrixInProof_350]
    rw [hB]
    refine matrixEqZero_89 _ s (fun a => ?_) _
    refine Fin.cases ?_ (fun a => ?_) a
    · simpa using hw
    · simpa using hG a
  rw [consEqMatrix_2] at hz
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have : ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (matrixInProof_350 (fun a' => G (a.succAbove a')) β w).det =
      -∑ a : Fin (c + 1), (-1) ^ (a : ℕ) * (matrixInProof_350 (fun a' => G (a.succAbove a')) β w).det * G a l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this] at hz
  linear_combination hz

end Arithmetic.Hyperbolic.Log.SuccSuccAboveSuccVecConsTheory
