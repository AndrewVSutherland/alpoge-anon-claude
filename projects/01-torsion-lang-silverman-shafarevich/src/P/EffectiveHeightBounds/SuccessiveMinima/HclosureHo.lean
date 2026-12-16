import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.One (lead)

namespace ArithmeticFixedDegreeCondition_45
variable {F ι : Type} [Field F] {s : ℕ}

theorem matrixEqSubmatrix_2 [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * matrixInProof_306 V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [matrixInProof_306, Matrix.mul_apply]

theorem appEqRel (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem eqZeroOrPosExfalsoMap [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have hNeInProof : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact hNeInProof (hV (funext fun i => (hι ⟨i⟩).elim))

theorem castLEEqSum (j : Fin (s + 1)) (f : Fin s → ℝ) :
    ∑ k : Fin j, f (Fin.castLE j.is_le k) = ∑ k : Fin s with k.val < j.val, f k := by
  refine Finset.sum_nbij (fun k => Fin.castLE j.is_le k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.castLE, k.isLt]
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    exact ⟨⟨k.val, hk⟩, by simp, rfl⟩
  · intro k _
    rfl

end ArithmeticFixedDegreeCondition_45

open ArithmeticFixedDegreeCondition_45 in
theorem hclosureHo : ArithmeticFixedDegreeCondition_45 := by
  intro hclosureImpl submoduleFrame_2 F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨hHclosure, extInProof_24, heightLeFinrank⟩ := hclosureImpl F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := eqZeroOrPosExfalsoMap V hSt.1
  have key := submoduleFrame_2 F ι j (matrixInProof_306 V C j) Φ S hHclosure extInProof_24 T o o' ?_ ?_
  · rw [← castLEEqSum j (fun k => Real.log (infinitePlaceInProof_2 V (fun i => C i k)))]
    simpa only [heightLeFinrank] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := appEqRel τ₀ j τ
    have h := ho w hw τ'
    rw [matrixEqSubmatrix_2, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := appEqRel τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, matrixInProof_306, Matrix.submatrix_submatrix] using h

end Arithmetic.FixedDegree
