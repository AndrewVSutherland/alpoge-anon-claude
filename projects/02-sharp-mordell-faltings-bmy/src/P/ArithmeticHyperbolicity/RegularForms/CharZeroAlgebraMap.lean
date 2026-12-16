import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

theorem charZeroAlgebraMap_5 : ArithmeticCondition_438 := by
  intro hVolumeBound hPolynomialGtAlgebraMap hx'UInProof_3 leadInProof_7 L K _ _ _ _ p m ω f hX hNeInProof differentiableOnEqExp hind
  have : CharZero L := (algebraMap L ℂ).charZero
  have rEqZero : f 0 ≠ 0 := by
    intro h
    apply hNeInProof
    simp [aevalNeIdeal, h]
  rcases m with _ | m
  · have h1 := hPolynomialGtAlgebraMap L K p ω (f (Fin.succ 0)) (differentiableOnEqExp _)
    have h0 := hPolynomialGtAlgebraMap L K p ω (f 0) (differentiableOnEqExp 0)
    have hq : IsAlgebraic L (f (Fin.succ 0) / f 0) := by
      rw [div_eq_mul_inv]
      exact h1.mul h0.inv
    exact hind.transcendental 0 hq
  · obtain ⟨t, c, y, rfl⟩ := (hVolumeBound L K p).1 ω
    have hs : ∀ i : Fin (p + 1),
        natDegreeIdentity L c (fun a => (Fin.cons (f i.succ / f 0) (y a) : Fin (p + 1) → K)) = 0 := by
      intro i
      refine hx'UInProof_3 L K p (m + 1) t c y (f 0) (f i.succ / f 0) hX rEqZero
        (fun O hO => ⟨differentiableOnEqExp 0 O hO, ?_⟩)
      rw [div_mul_cancel₀ _ rEqZero]
      exact differentiableOnEqExp i.succ O hO
    have hz := (leadInProof_7 L K p t c y hX).2 _ hind hs
    apply hNeInProof
    simp only [aevalNeIdeal, hz]
    rw [MultilinearMap.map_coord_zero _ (0 : Fin (m + 1)) rfl, smul_zero]

end Arithmetic.RegularForms
