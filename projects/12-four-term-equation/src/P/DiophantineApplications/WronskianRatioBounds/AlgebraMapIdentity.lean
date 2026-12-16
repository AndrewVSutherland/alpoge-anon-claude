import P.DiophantineApplications.TwoAdicOcticApproximation.ChoiceOne

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem powIdentity_229 (a : Fin 4 → F) (h : a 3 ≠ 0) (i j : Fin 4) :
    coordinateWronskian D (fun k => a k / a 3) i j = coordinateWronskian D a i j / a 3 ^ 2 := by
  simp only [coordinateWronskian, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem divNeZeroDivPowGt {a : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D a) : FourTermEighthPowers.SubMatrixRelEqCases D (fun k => a k / a 3) := by
  have h3 := s.ne 3
  refine ⟨?_, fun i => div_ne_zero (s.ne i) h3, ?_, fun i j hij => ?_⟩
  · simp only [div_pow]
    rw [← add_div, ← add_div, s.eq]
  · obtain ⟨oneMemPow, powBoundInProof, oneBound⟩ := s.off
    refine ⟨?_, ?_, ?_⟩
    · simp only [div_pow]; intro e; exact oneMemPow (by field_simp at e; linear_combination e)
    · simp only [div_pow]; intro e; exact powBoundInProof (by field_simp at e; linear_combination e)
    · simp only [div_pow]; rw [← add_div]; exact div_ne_zero oneBound (pow_ne_zero _ h3)
  · rw [powIdentity_229 a h3]; exact div_ne_zero (s.atTopAlgebraMap i j hij) (pow_ne_zero _ h3)

theorem algebraMapIdentity_524 (a : Fin 4 → F) (z : K) (c : Fin 4 → K) (i j : Fin 4) :
    coordinateWronskian D (fun k => algebraMap K F (c k) * a k) i j = algebraMap K F (c i * c j) * coordinateWronskian D a i j := by
  simp only [coordinateWronskian, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, map_mul]
  ring

end
end Arithmetic.TwoAdicEighthPowers
