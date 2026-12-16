import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

theorem baseInProof_8 : ArithmeticCondition_347 := by
  intro submonoidCondition_2 wedge decompose L K _ _ _ _ p m ω f hX hind differentiableOnEqExp
  have : CharZero L := (algebraMap L ℂ).charZero
  obtain ⟨hNeInProof, g, hg, hgi⟩ := hind
  have hT : (PiTensorProduct.tprod K fun _ : Fin m => ω : V.SchemeSetting.PluriForm L K p m) ≠ 0 ∧
      f 0 ≠ 0 := by
    have h0 := hNeInProof
    simp only [aevalNeIdeal] at h0
    exact ⟨right_ne_zero_of_smul h0, left_ne_zero_of_smul h0⟩
  have hgf : ∀ i, f i.succ = g i * f 0 := by
    intro i
    have h := hgi i
    simp only [aevalNeIdeal] at h
    rw [smul_smul] at h
    exact smul_left_injective K hT.1 h
  have hs : (fun i => f i.succ / f 0) = g := funext fun i => by
    rw [hgf, mul_div_cancel_right₀ (g i) hT.2]
  obtain ⟨t, c, y, rfl⟩ := (submonoidCondition_2 L K p).1 ω
  have hw : ∀ i, natDegreeIdentity L c (fun a => (Fin.cons (g i) (y a) : Fin (p + 1) → K)) = 0 := fun i =>
    wedge L K p m t c y (f 0) (g i) hX hT.2 fun O hO =>
      ⟨differentiableOnEqExp 0 O hO, by rw [← hgf]; exact differentiableOnEqExp i.succ O hO⟩
  obtain ⟨a, ha⟩ := (decompose L K p t c y hX).1 g hg hw
  exact ⟨a, by rw [hs]; exact ha⟩

end Arithmetic.RegularForms
