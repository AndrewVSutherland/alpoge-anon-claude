module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArgConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData

theorem valueNeZero_36 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : matrixDet_2 d u ≠ 0) (i : ι) : u i ≠ 0 := by
  intro hi
  apply h
  unfold matrixDet_2
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro a
  simp [hi]

theorem valueNeZero_428 (X : FieldCharZeroCharZeroContractionData) (i : Fin X.s) : X.T i ≠ 0 := by
  intro h
  have hd := X.dual i i
  rw [h, map_zero] at hd
  simp at hd

theorem prodEqOne_3 (X : FieldCharZeroCharZeroContractionData) : matrixDet_2 X.D X.T * ∏ i, X.T i = 1 := by
  have hdiag : (Matrix.of fun a i => X.D a (X.T i) / X.T i) = Matrix.diagonal fun i => (X.T i)⁻¹ := by
    ext a i
    by_cases h : a = i
    · subst h
      simp [X.dual]
    · simp [X.dual, h]
  unfold matrixDet_2
  rw [hdiag, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (valueNeZero_428 X i)

def arithmeticInProof_162 (X : FieldCharZeroCharZeroContractionData) (u : Fin X.s → X.K) (k : ℕ) : Fin X.s → X.K :=
  fun i => if (i : ℕ) < k then u i else X.T i

theorem matrixIdentity_410 (X : FieldCharZeroCharZeroContractionData) (u : Fin X.s → X.K) (π : Equiv.Perm (Fin X.s)) (k : ℕ) :
    matrixDet_2 X.D (arithmeticInProof_162 X (u ∘ π) k) = (Matrix.of fun a i : Fin X.s => if (i : ℕ) < k then
      (Matrix.of fun a j => X.D a (u j) / u j) a (π i) else (Matrix.of fun a j => X.D a (X.T j) / X.T j) a i).det := by
  unfold matrixDet_2
  congr 1
  ext a i
  simp only [Matrix.of_apply, arithmeticInProof_162, Function.comp_apply]
  split_ifs <;> rfl

def arithmeticInProof_165 (X : FieldCharZeroCharZeroContractionData) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s)) :
    Option (B × Fin X.s) → Fin X.s → X.K
  | none => X.T
  | some (b, k) => arithmeticInProof_162 X (ξ b ∘ π b) ((k : ℕ) + 1)

def ltOfLeOfLtSubLe {B : Type} {s : ℕ} : Option (B × Fin s) → Option (B × Fin s)
  | none => none
  | some (b, k) => if (k : ℕ) = 0 then none else some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)

def arithmeticInProof_174 {B : Type} {s : ℕ} : Option (B × Fin s) → ℕ
  | none => 0
  | some (_, k) => (k : ℕ) + 1

def arithmeticInProof_172 {B : Type} {s : ℕ} (hs : 0 < s) : Option (B × Fin s) → Fin s
  | none => ⟨0, hs⟩
  | some (_, k) => k

theorem matrixZeroMul_2 : MonotoneConditionCondition_4 := by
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
  refine ⟨Option (B × Fin X.s), inferInstance, arithmeticInProof_165 X ξ π, none, ltOfLeOfLtSubLe, arithmeticInProof_174, arithmeticInProof_172 hs, rfl,
    prodEqOne_3 X, fun o => ⟨hη o, valueNeZero_36 (hη o), ?_⟩, rfl, ?_, ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt k.isLt
  · rintro (_ | ⟨b, k⟩) hNeInProof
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
  · intro b
    refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    have hi : (i : ℕ) < X.s - 1 + 1 := by
      have := i.isLt
      omega
    show (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    rw [ite_eq_left hi]

end Arithmetic.V.MvPolynomialPolynomialRootClsData
