module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Arithmetic3

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open Arithmetic.V.MvPolynomialPolynomialRootClsData
open Fintype (card)

private theorem cardBound_270 (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem inlUnfoldEq (X : FieldCharZeroCharZeroContractionData) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (o : Option (B × Fin X.s)) (i : Fin X.s) :
    arithmeticInProof_165 X ξ π o i = X.T i ∨ ∃ b j, arithmeticInProof_165 X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · simp only [arithmeticInProof_165, arithmeticInProof_162, Function.comp_apply]
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem iteEqLeftSuccPosLt (X : FieldCharZeroCharZeroContractionData) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (hs : 0 < X.s) (o : Option (B × Fin X.s)) (hNeInProof : o ≠ none) :
    arithmeticInProof_174 (ltOfLeOfLtSubLe o) < arithmeticInProof_174 o ∧
      ∀ i ≠ arithmeticInProof_172 hs o, arithmeticInProof_165 X ξ π (ltOfLeOfLtSubLe o) i = arithmeticInProof_165 X ξ π o i := by
  rcases o with _ | ⟨b, k⟩
  · exact absurd rfl hNeInProof
  · by_cases hk : (k : ℕ) = 0
    · have hp : ltOfLeOfLtSubLe (some (b, k)) = none := ite_eq_left hk
      rw [hp]
      refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
      have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      have hlt : ¬ (i : ℕ) < (k : ℕ) + 1 := by omega
      show X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
      rw [ite_eq_right hlt]
    · have hp : ltOfLeOfLtSubLe (some (b, k)) =
          some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) := ite_eq_right hk
      rw [hp]
      refine ⟨?_, fun i hi => ?_⟩
      · show (k : ℕ) - 1 + 1 < (k : ℕ) + 1
        omega
      · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        have hiff : ((i : ℕ) < (k : ℕ) - 1 + 1 ↔ (i : ℕ) < (k : ℕ) + 1) := by omega
        show (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
          if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
        by_cases h : (i : ℕ) < (k : ℕ) + 1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

theorem liftCondition_12 : LiftCondition_74 := by
  intro matrixInProof_75 X hs B _ ξ hξ
  have hT : matrixDet_2 X.D X.T ≠ 0 := by
    intro h
    have h1 := prodEqOne_3 X
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  choose π hπ using fun b => matrixInProof_75 X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, matrixDet_2 X.D (arithmeticInProof_165 X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · show matrixDet_2 X.D (arithmeticInProof_162 X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [matrixIdentity_410]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, arithmeticInProof_165 X ξ π, none, ltOfLeOfLtSubLe, arithmeticInProof_174, arithmeticInProof_172 hs,
    cardBound_270 B X.s, inlUnfoldEq X ξ π, rfl, prodEqOne_3 X,
    fun o => ⟨hη o, valueNeZero_36 (hη o), ?_⟩, rfl, iteEqLeftSuccPosLt X ξ π hs, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt k.isLt
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    have hi : (i : ℕ) < X.s - 1 + 1 := by
      have := i.isLt
      omega
    show (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    rw [ite_eq_left hi]

end Arithmetic.V.EffectiveForm.Field
