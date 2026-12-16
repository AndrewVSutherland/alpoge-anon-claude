import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.ComputableDegreeBounds.DegBoundPrimrec
set_option autoImplicit false

namespace UniformPoints.ExistsLeChevalleyThmTheory.W
open UniformPoints.W ChevalleyThm.MvPolynomialC

theorem mvPolynomialPolynomial (K d : ℕ) (h : d + 1 ≤ K) (i : ℕ) : Bd 6 (4 * i) K (numBound K (fun _ => d + 1) i) ∧ Bd 6 (4 * i) K (degBound K (fun _ => d + 1) i) := by
  induction i with
  | zero =>
    rw [numBound_zero, degBound_zero]
    exact ⟨.subInProof_2, .subInProof_2⟩
  | succ i ih =>
    have a : Bd 6 (4 * i + 1 + 1) K (numBound K (fun _ => d + 1) (i + 1)) := by
      rw [numBound_succ]
      exact (ih.1.mul ih.2).mul (.subInProof_2 h)
    refine ⟨a.mono (by omega), ?_⟩
    rw [degBound_succ]
    exact ((a.pow a).mul (ih.2.mono (by omega))).mono (by omega)

theorem rel : UniformPoints.W.MvPolynomialCardCondition := by
  refine ⟨fun σ => (σ + 1) * degBound ((σ + 1) ^ σ + 1 + (σ + 1)) (fun _ => σ + 2) (σ + 1), fun σ => ?_,
    fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => UniformPoints.ChevalleyMvPolynomialMvPolynomialTheory.rangeEqIdeal hN X L ξ a b c h ha hb⟩
  have a : Bd (6 + 1) 4 σ ((σ + 1) ^ σ + 1 + (σ + 1)) := Bd.add (j := 3) (.succImpl (j := 2) (.pow (j := 1) (.succImpl (j := 0) .subInProof_2) .subInProof_2)) (.succImpl (j := 2) .subInProof_2)
  have b : Bd (6 + 1) 4 σ (4 * (σ + 1)) := Bd.mul (j := 3) (.ackBound (j := 2)) (.succImpl (j := 2) .subInProof_2)
  have c := Bd.isHomogeneousEqMatrix (mvPolynomialPolynomial ((σ + 1) ^ σ + 1 + (σ + 1)) (σ + 1) (Nat.add_comm 1 (σ + 1) ▸ Nat.add_le_add_right (Nat.le_add_left 1 _) (σ + 1)) (σ + 1)).2 a b
  exact (Bd.mul (j := 6) (.succImpl (j := 5) .subInProof_2) c).mono
end UniformPoints.ExistsLeChevalleyThmTheory.W
