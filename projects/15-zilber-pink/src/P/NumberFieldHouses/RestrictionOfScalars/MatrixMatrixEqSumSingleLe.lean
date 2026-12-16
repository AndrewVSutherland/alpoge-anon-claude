import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace NumberFieldPrimesPlaceDegData

private theorem opSupSupEqRightLe (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toSubmoduleSystem.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤ B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem matrixEqBot_4 (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toSubmoduleSystem.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrixInProof_101 ℓ (0 : Matrix κ ι ℤ) S
  rw [SubmoduleSystem.Sub.matrixEqBot] at h
  simpa [intMatrixCast] using h

private theorem sumLeSup (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toSubmoduleSystem.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixEqBot_4]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem matrixEqTranspose {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = intMatrixCast (𝓞 F) (matrixInProof_76 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * intMatrixCast (𝓞 F) (matrixInProof_76 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, matrixInProof_76, intMatrixCast, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem matrixMatrixEqSumSingleLe (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.MatrixCondition_4 ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrixEqTranspose, B.op_mul, B.op_mul, B.matrixInProof_101, B.matrixInProof_101]
  have mulLeAdd : (n.pt.1.pow ι).map (matrixInProof_76 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [SubmoduleSystem.Sub.nIdentity] using SubmoduleSystem.Sub.arithmeticActionSumMemLe (matrixInProof_76 ℤ fun _ : Unit => i) n.pt.1
  have hscImpl := (opSupSupEqRightLe B ℓ _ mulLeAdd).trans (hn (t k i))
  refine (SubmoduleSystem.Sub.monoIdentity _ hscImpl).trans ?_
  simpa [SubmoduleSystem.Sub.nIdentity] using SubmoduleSystem.Sub.arithmeticActionSumMemLe (matrixInProof_76 ℤ fun _ : Unit => k).transpose (n.pt.1.pow Unit)

end NumberFieldPrimesPlaceDegData

end Arithmetic.AllDegreesForm
