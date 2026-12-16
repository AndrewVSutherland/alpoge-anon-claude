import P.DiophantineApplications.WronskianRatioBounds.AlgebraMapIdentity

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem mulIdentity_1395 (a : Fin 4 → F) (ζ : F) (hc : D ζ = 0) (i j : Fin 4) :
    coordinateWronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] i j = ![1, ζ, 1, ζ] i * ![1, ζ, 1, ζ] j * coordinateWronskian D a (![0, 3, 2, 1] i) (![0, 3, 2, 1] j) := by
  fin_cases i <;> fin_cases j <;> simp [coordinateWronskian, Derivation.leibniz, hc] <;> ring

theorem powBoundOneBound_10 {a : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D a) : FourTermEighthPowers.SubMatrixRelEqCases D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨e, n, ⟨oneMemPow, powBoundInProof, oneBound⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨powBoundInProof, oneMemPow, ?_⟩, fun k l existsDenCast => ?_⟩
  · simp; linear_combination e
  · fin_cases k <;> simp [n]
  · simpa using oneBound
  · have : coordinateWronskian D ![a 0, a 2, a 1, a 3] k l = coordinateWronskian D a (![0, 2, 1, 3] k) (![0, 2, 1, 3] l) := by
      fin_cases k <;> fin_cases l <;> simp [coordinateWronskian]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem powBoundOneBound_13 {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : FourTermEighthPowers.SubMatrixRelEqCases D a) :
    FourTermEighthPowers.SubMatrixRelEqCases D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨e, n, ⟨oneMemPow, powBoundInProof, oneBound⟩, m⟩ := s
  have hz0Impl : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have e8 : ∀ x : F, (ζ * x) ^ 8 = -x ^ 8 := fun x => by rw [mul_pow, hz]; ring
  refine ⟨?_, fun k => ?_, ⟨?_, by simpa using powBoundInProof, ?_⟩, fun k l existsDenCast => ?_⟩
  · simp [e8]; linear_combination e
  · fin_cases k <;> simp [n, hz0Impl]
  · simp [e8]; intro h; exact oneBound (by linear_combination h)
  · simp [e8]; intro h; exact oneMemPow (by linear_combination h)
  · rw [mulIdentity_1395 a ζ hc]
    have hvImpl : ∀ k : Fin 4, ![1, ζ, 1, ζ] k ≠ 0 := fun k => by fin_cases k <;> simp [hz0Impl]
    refine mul_ne_zero (mul_ne_zero (hvImpl k) (hvImpl l)) (m _ _ ?_)
    fin_cases k <;> fin_cases l <;> simp_all

theorem finCasesInProof_4 {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : FourTermEighthPowers.SubMatrixRelEqCases D a) (i : Fin 3) :
    FourTermEighthPowers.SubMatrixRelEqCases D (FourTermEighthPowers.evalEqZero_3 ζ i a) := by
  fin_cases i
  · exact s
  · exact powBoundOneBound_10 s
  · exact powBoundOneBound_13 hz hc s

theorem powBoundOneBound_5 [CharZero K] {a : Fin 4 → F} (hf : PairSpaceCondition D) (w : FourTermEighthPowers.FrameGenusCondition) (s : FourTermEighthPowers.SubMatrixRelEqCases D a) :
    FourTermEighthPowers.PlaceMaxCondition K a := by
  obtain ⟨e, n, ⟨oneMemPow, powBoundInProof, oneBound⟩, m⟩ := s
  have h := w K F D ![1, -1, -1, 1] a hf (fun i => ⟨by fin_cases i <;> simp, n i⟩)
    (by simp [Fin.sum_univ_four]; linear_combination e)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      all_goals first
        | exact fun h => oneMemPow (by linear_combination h)
        | exact fun h => powBoundInProof (by linear_combination h)
        | exact fun h => oneBound (by linear_combination h)
        | exact fun h => oneMemPow (by linear_combination -h)
        | exact fun h => powBoundInProof (by linear_combination -h)
        | exact fun h => oneBound (by linear_combination -h)
        | exact fun h => oneMemPow (by linear_combination e + h)
        | exact fun h => powBoundInProof (by linear_combination e + h)
        | exact fun h => oneBound (by linear_combination e + h)
        | exact fun h => oneMemPow (by linear_combination h - e)
        | exact fun h => powBoundInProof (by linear_combination h - e)
        | exact fun h => oneBound (by linear_combination h - e)
        | exact fun h => oneMemPow (by linear_combination -h - e)
        | exact fun h => powBoundInProof (by linear_combination -h - e)
        | exact fun h => oneBound (by linear_combination -h - e)
        | exact fun h => oneMemPow (by linear_combination e - h)
        | exact fun h => powBoundInProof (by linear_combination e - h)
        | exact fun h => oneBound (by linear_combination e - h))
    ⟨0, 1, m 0 1 (by decide)⟩
  exact h.2.1

end
end Arithmetic.TwoAdicEighthPowers
