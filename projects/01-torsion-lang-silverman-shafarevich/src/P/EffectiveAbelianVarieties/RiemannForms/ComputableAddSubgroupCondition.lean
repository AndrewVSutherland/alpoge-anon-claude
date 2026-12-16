import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableAddSubgroupCondition

namespace ExplicitAbelianVarieties

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

def subringMatrix (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure MatrixSquareAlternatingBlockData (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  hMulIdentity_2 : IsUnit E.det

noncomputable def traceInProof_2 (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def MatrixSubringMatrixCondition (j : Matrix κ κ ℝ) (N : ℕ) : Prop := ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, MatrixSquareAlternatingBlockData j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ subringMatrix j, Uᵀ * F a * U = F b

def SubringMatrixAddSubgroupCondition (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop := ∀ T ∈ subringMatrix j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ subringMatrix j ∧ traceInProof_2 E S ≤ t}

def MatrixPosSemidefCondition_2 (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop := ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def ComputableMatrixCondition_4 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
  Fintype.card κ ≤ N → MatrixSquareAlternatingBlockData j E → MatrixSubringMatrixCondition (blockDiagonal fun _ : Fin 4 => j) N → SubringMatrixAddSubgroupCondition j E (H N)

def ComputableMatrixCondition : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → MatrixSquareAlternatingBlockData j E → SubringMatrixAddSubgroupCondition j E t → ∀ e ∈ subringMatrix j, e * e = e →
    MatrixPosSemidefCondition_2 j e (H t).factorial

abbrev matrixInProof_84 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ := fromCols Ω 1

def BijectiveCondition (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i => (x i : ℂ)

def MatrixDetCondition_5 (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop := ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, ThetaCharacteristics.K.subringMvPolynomial Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ addSubgroupInProof_3 Ω) ∧ ∀ z ∈ addSubgroupInProof_3 Ω, k • N *ᵥ z ∈ Λ

open GaloisIsCommMonObjOfIsProperOfTheory NumberField in
def IntermediateFieldAlgebraicClosure_2 (n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ Pt A σ),
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n → (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), n < E.p → MvPolynomialSubtypeCondition A w) →
    OpensSurjSurjectiveData (U := U) t u → P u.ker

def MatrixAddSubgroupCondition {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop := ThetaCharacteristics.K.subringMvPolynomial Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ addSubgroupInProof_3 Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ addSubgroupInProof_3 Ω

def ComputableMatrixCondition_9 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, IntermediateFieldAlgebraicClosure_2 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, MatrixAddSubgroupCondition Λ Ω ∧
    ∀ j, BijectiveCondition (matrixInProof_84 Ω) j → MatrixSubringMatrixCondition (blockDiagonal fun _ : Fin 4 => j) (H n)

def ComputableFactorialCondition_5 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, IntermediateFieldAlgebraicClosure_2 n (MatrixDetCondition_5 · (H n).factorial)

def ComputableAddSubgroupCondition_3 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ IntermediateFieldAlgebraicClosure_2 n fun {g} Λ => ∃ Λ' ∈ S g, AddSubgroupCondition_2 Λ Λ'

end ExplicitAbelianVarieties
