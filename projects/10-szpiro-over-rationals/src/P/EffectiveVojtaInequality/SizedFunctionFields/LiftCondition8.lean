module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Arithmetic3

@[expose] public section

namespace Arithmetic.V.EffectiveForm.Field
open Arithmetic.V.MvPolynomialPolynomialRootClsData
open Fintype (card)

private theorem cardBound_272 (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem inlUnfoldEq (X : FieldCharZeroCharZeroContractionData) {B : Type} (ξ : B → Fin X.s → X.K)
    (π : B → Equiv.Perm (Fin X.s)) (o : Option (B × Fin X.s)) (i : Fin X.s) :
    arithmeticInProof_165 X ξ π o i = X.T i ∨ ∃ b j, arithmeticInProof_165 X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · change arithmeticInProof_162 X (ξ b ∘ π b) ((k : ℕ) + 1) i = X.T i ∨
      ∃ b' j, arithmeticInProof_162 X (ξ b ∘ π b) ((k : ℕ) + 1) i = ξ b' j
    unfold arithmeticInProof_162
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem iteEqLeftSuccPosLt (X : FieldCharZeroCharZeroContractionData) (hs : 0 < X.s) {B : Type}
    (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s)) (b : B) (k : Fin X.s) :
    arithmeticInProof_174 (ltOfLeOfLtSubLe (some (b, k))) < arithmeticInProof_174 (some (b, k)) ∧
      ∀ i ≠ arithmeticInProof_172 hs (some (b, k)),
        arithmeticInProof_165 X ξ π (ltOfLeOfLtSubLe (some (b, k))) i = arithmeticInProof_165 X ξ π (some (b, k)) i := by
  have hNeInProof : ∀ i : Fin X.s, i ≠ k → ((i : ℕ) < k + 1 ↔ (i : ℕ) < k) := fun i hi => by
    have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    omega
  by_cases hk : (k : ℕ) = 0
  · rw [ltOfLeOfLtSubLe, ite_eq_left hk]
    refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
    change X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    exact (ite_eq_right (by rw [hNeInProof i hi]; omega)).symm
  · rw [ltOfLeOfLtSubLe, ite_eq_right hk]
    refine ⟨by simp only [arithmeticInProof_174]; omega, fun i hi => ?_⟩
    change (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
      if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), hNeInProof i hi]

theorem liftCondition_12 : LiftCondition_74 := by
  intro matrixInProof_75 X hs B _ ξ hξ
  have hT : matrixDet_2 X.D X.T ≠ 0 := fun h => by
    simpa [h] using prodEqOne_3 X
  choose π hπ using fun b => matrixInProof_75 X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, matrixDet_2 X.D (arithmeticInProof_165 X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · change matrixDet_2 X.D (arithmeticInProof_162 X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [matrixIdentity_410]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, arithmeticInProof_165 X ξ π, none, ltOfLeOfLtSubLe, arithmeticInProof_174,
    arithmeticInProof_172 hs, cardBound_272 B X.s, inlUnfoldEq X ξ π, rfl, prodEqOne_3 X,
    fun o => ⟨hη o, valueNeZero_36 (hη o), ?_⟩, rfl, ?_, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact k.isLt
  · rintro (_ | ⟨b, k⟩) hNeInProof
    · exact absurd rfl hNeInProof
    · exact iteEqLeftSuccPosLt X hs ξ π b k
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    change (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    exact ite_eq_left (by omega)

end Arithmetic.V.EffectiveForm.Field
