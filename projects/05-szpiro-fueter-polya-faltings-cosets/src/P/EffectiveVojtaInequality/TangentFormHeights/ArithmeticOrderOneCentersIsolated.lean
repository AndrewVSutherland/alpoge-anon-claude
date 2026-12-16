import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated
open NumberField Height MvPolynomial Module

def arithmeticOrderOneCentersIsolated (r n : ℕ) : ℕ := ((r + 1) * n) ^ r

def natDegreeSupport (r n : ℕ) : ℕ := (r + 1) * n * arithmeticOrderOneCentersIsolated r n

def inlInr_15 (r n : ℕ) : ℕ := (natDegreeSupport r n + 1) ^ r

def arithmeticOrderOneCentersIsolated_2 (n : ℕ) : ℕ := n * (n + 1) ^ n

def inlInr_51 (r n : ℕ) : ℕ :=
  inlInr_15 r n ^ inlInr_15 r n * ((n + 1) ^ r * arithmeticOrderOneCentersIsolated_2 n) ^ (r * arithmeticOrderOneCentersIsolated r n * inlInr_15 r n)

def inlInr_57 (r n : ℕ) : ℕ := n * r * arithmeticOrderOneCentersIsolated r n * inlInr_15 r n

def matrixInProof_351 {F : Type} [Field F] {r : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (D M : ℕ) :
    Matrix (Fin r → Fin (M + 1)) ((Fin r → Fin (D + 1)) × Fin (D + 1)) F :=
  Matrix.of fun γ col => ((∏ i, f i ^ (col.1 i : ℕ)) * X j ^ (col.2 : ℕ)).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))

def mvPolynomialInProof_345 {κ τ F : Type} [Field F] [DecidableEq τ] {r : ℕ} (c : κ → F) (s : τ) (e : Fin r ≃ {t // t ≠ s})
    (R : κ ⊕ τ → MvPolynomial (κ ⊕ τ) ℤ) (i : Fin r) : MvPolynomial (Fin r) F :=
  aeval (Sum.elim (fun k => C (c k)) fun t => if h : t = s then 1 else X (e.symm ⟨t, h⟩)) (R (.inr (e i).1))

def NumberFieldIsLeftCondition_2 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (n : ℕ) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (s : τ),
  Fintype.card (κ ⊕ τ) ≤ n → z s = 1 → (c = 0 ∨ ∃ k, c k = 1) → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    logHeight z ≤ factorialMvPolynomial n * (logHeight c + finrank ℚ F)

def OrderOneCentersIsolatedCondition_2 : Prop := NumberFieldIsLeftCondition_2 → OrderOneCentersIsolated

def IsLeftElimCondition : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  z s = 1 → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    (∀ i, eval (fun i => z (e i).1) (mvPolynomialInProof_345 c s e S.R i) = 0) ∧
      (Matrix.of fun i j => eval (fun i => z (e i).1) (pderiv j (mvPolynomialInProof_345 c s e S.R i))).det ≠ 0

def IsLeftElimCondition_2 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i, (mvPolynomialInProof_345 c s e S.R i).totalDegree ≤ n

def IsLeftElimCondition_3 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s})
  (v : AbsoluteValue F ℝ), Fintype.card (κ ⊕ τ) ≤ n → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i γ,
    v ((mvPolynomialInProof_345 c s e S.R i).coeff γ) ≤ arithmeticOrderOneCentersIsolated_2 n * max 1 (⨆ k, v (c k)) ^ n ∧
      (IsNonarchimedean v → v ((mvPolynomialInProof_345 c s e S.R i).coeff γ) ≤ max 1 (⨆ k, v (c k)) ^ n)

def CardCondition_62 : Prop := ∀ r n : ℕ, 1 ≤ n →
  Fintype.card (Fin r → Fin (natDegreeSupport r n + 1)) < Fintype.card ((Fin r → Fin (arithmeticOrderOneCentersIsolated r n + 1)) × Fin (arithmeticOrderOneCentersIsolated r n + 1))

def CharZeroRelCondition_2 : Prop := ∀ (F : Type) [Field F] (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F) (a : Fin r → F)
  (j : Fin r), 1 ≤ n → (∀ i, (f i).totalDegree ≤ n) → (∀ i, eval a (f i) = 0) →
  (Matrix.of fun i k => eval a (pderiv k (f i))).det ≠ 0 →
    ∃ p : Polynomial F, p ≠ 0 ∧ p.eval (a j) = 0 ∧ ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (mvPolynomialIffEval : Fin m → Fin r → Fin (natDegreeSupport r n + 1))
        (detNeZero_2 : Fin m → (Fin r → Fin (arithmeticOrderOneCentersIsolated r n + 1)) × Fin (arithmeticOrderOneCentersIsolated r n + 1)), m ≤ inlInr_15 r n ∧
        (p.coeff k = ((matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n)).submatrix mvPolynomialIffEval detNeZero_2).det ∨
          p.coeff k = -((matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n)).submatrix mvPolynomialIffEval detNeZero_2).det)

def CardConditionCondition_34 : Prop := CardCondition_62 → ArithmeticVariantsCondition_6 → MvPolynomialPolynomialCondition_5 → CharZeroRelCondition_2

def AbsoluteValueMvPolynomialCondition_7 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (A : ℝ), 1 ≤ A → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ A) → ∀ γ col,
    v (matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n) γ col) ≤ ((n + 1) ^ r * A) ^ (r * arithmeticOrderOneCentersIsolated r n)

def AbsoluteValueMvPolynomialCondition_6 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ)
  (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (A : ℝ), IsNonarchimedean v → 1 ≤ A → (∀ i γ, v ((f i).coeff γ) ≤ A) →
    ∀ γ col, v (matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n) γ col) ≤ A ^ (r * arithmeticOrderOneCentersIsolated r n)

def AbsoluteValueMatrixCondition_11 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (m : ℕ) (M : Matrix (Fin m) (Fin m) F)
  (x : ℝ), IsNonarchimedean v → 1 ≤ x → (∀ i j, v (M i j) ≤ x) → v M.det ≤ x ^ m

def AbsoluteValueMvPolynomialCondition_8 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (B : ℝ), 1 ≤ n → 1 ≤ B → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ arithmeticOrderOneCentersIsolated_2 n * B ^ n) →
  ∀ (m : ℕ) (mvPolynomialIffEval : Fin m → Fin r → Fin (natDegreeSupport r n + 1))
    (detNeZero_2 : Fin m → (Fin r → Fin (arithmeticOrderOneCentersIsolated r n + 1)) × Fin (arithmeticOrderOneCentersIsolated r n + 1)), m ≤ inlInr_15 r n →
    v ((matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n)).submatrix mvPolynomialIffEval detNeZero_2).det ≤ inlInr_51 r n * B ^ inlInr_57 r n ∧
      (IsNonarchimedean v → (∀ i γ, v ((f i).coeff γ) ≤ B ^ n) →
        v ((matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n)).submatrix mvPolynomialIffEval detNeZero_2).det ≤ B ^ inlInr_57 r n)

def ArithmeticOrderOneCentersIsolated : Prop := AbsoluteValueMvPolynomialCondition_7 → AbsoluteValueMvPolynomialCondition_6 → AbsoluteValueMatrixCondition_11 → AbsoluteValueMvPolynomialCondition_8

def NumberFieldPolynomialCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (a : F), p ≠ 0 → p.eval a = 0 →
  logHeight ![a, 1] ≤ logHeight (fun k : Fin (p.natDegree + 1) => p.coeff k) + finrank ℚ F * Real.log 2

def NumberFieldAdmissibleAbsValues : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (u : ι → F)
  (b : κ → F) (A : ℝ) (E : ℕ), 1 ≤ A →
  (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), ∀ k, v (u k) ≤ A * max 1 (⨆ i, v (b i)) ^ E) →
  (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), ∀ k, v (u k) ≤ max 1 (⨆ i, v (b i)) ^ E) →
    logHeight u ≤ finrank ℚ F * Real.log A + E * logHeight (Sum.elim (fun _ : Unit => (1 : F)) b)

def NumberFieldLogHeightCondition_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (b : κ → F),
  (b = 0 ∨ ∃ k, b k = 1) → logHeight (Sum.elim (fun _ : Unit => (1 : F)) b) = logHeight b

def NumberFieldLogHeightCondition_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : Type) [Fintype τ] (z : τ → F) (s : τ), z s = 1 →
  logHeight z ≤ ∑ t, logHeight ![z t, 1]

def LogInlInrCondition : Prop := ∀ r n : ℕ, 1 ≤ n → r + 1 ≤ n →
  Real.log (inlInr_51 r n) ≤ (inlInr_15 r n * (r * (natDegreeSupport r n + 1)) + r * arithmeticOrderOneCentersIsolated r n * inlInr_15 r n * (2 * n * (n + 1)) : ℕ)

def InlInrCondition_7 : Prop := ∀ n r : ℕ, 1 ≤ n → r + 1 ≤ n →
  r * inlInr_57 r n ≤ factorialMvPolynomial n ∧
    r * (inlInr_15 r n * (r * (natDegreeSupport r n + 1)) + r * arithmeticOrderOneCentersIsolated r n * inlInr_15 r n * (2 * n * (n + 1)) + 1) ≤ factorialMvPolynomial n

def ArithmeticOrderOneCentersIsolated_2 : Prop := IsLeftElimCondition → IsLeftElimCondition_2 → IsLeftElimCondition_3 → CharZeroRelCondition_2 → AbsoluteValueMvPolynomialCondition_8 → NumberFieldPolynomialCondition →
  NumberFieldAdmissibleAbsValues → NumberFieldLogHeightCondition_18 → NumberFieldLogHeightCondition_17 → LogInlInrCondition → InlInrCondition_7 → NumberFieldIsLeftCondition_2

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
