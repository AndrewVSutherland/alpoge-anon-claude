module
public import P.EllipticGaloisImages.ModularPolynomials.RangeIdentity
public import P.EllipticGaloisImages.ModularPolynomials.ExistsSummableAlgebraMap
public import P.EllipticGaloisImages.ModularPolynomials.SizeBound2

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem degreeOfEqMvPolynomial_2 (I : Ideal A) {N a b : ℕ} {c : ℕ → ℕ → A} {f : ℍ → ℍ → ℂ}
    (hN : 0 < N) (hτ : ∀ (γ : SL(2, ℤ)) τ σ, f (γ • τ) σ = f τ σ)
    (hσ : ∀ (γ : SL(2, ℤ)) τ σ, f τ (γ • σ) = f τ σ) (hc : ∀ m n, c m n ∈ I)
    (he : HasSumAlgebraMapCondition_2 N a b c f) :
    ∃ P : MvPolynomial (Fin 2) A, P.degreeOf 0 ≤ a / N ∧ P.degreeOf 1 ≤ b / N ∧
      (∀ s, P.coeff s ∈ I) ∧ ∀ τ σ, f τ σ = MvPolynomial.aeval ![discriminantInProof_2 τ, discriminantInProof_2 σ] P := by
  classical
  have he1 := he.sizeBound hN (fun τ σ ↦ hτ _ τ σ) (fun τ σ ↦ hσ _ τ σ)
  set c' : ℕ → ℕ → A := fun m n ↦ c (N * m + a % N) (N * n + b % N) with supportSum
  obtain ⟨C, hPowEqMulLeMul, hSubmatrixIdentity, hMatrixIdentity_37⟩ := he1.existsSummableAlgebraMap hσ
  obtain ⟨M, hM⟩ := rangeIdentity_78 (a / N)
  obtain ⟨M₂, hM₂⟩ := rangeIdentity_78 (b / N)
  have hG : ∀ m, HasSumAlgebraMapCondition 1 (b / N)
      (fun n ↦ ∑ k ∈ Finset.range (a / N + 1), (M m k : ℂ) * algebraMap A ℂ (c' k n))
      (fun σ ↦ ∑ k ∈ Finset.range (a / N + 1), (M m k : ℂ) * C k σ) := by
    intro m σ
    have := hasSum_sum fun k (_ : k ∈ Finset.range (a / N + 1)) ↦ (hSubmatrixIdentity k σ).mul_left (M m k : ℂ)
    convert this using 1
    · funext n
      simp [Finset.sum_mul, mul_assoc]
    · simp [Finset.mul_sum, mul_left_comm]
  have hGinv : ∀ m (γ : SL(2, ℤ)) σ, ∑ k ∈ Finset.range (a / N + 1), (M m k : ℂ) * C k (γ • σ) =
      ∑ k ∈ Finset.range (a / N + 1), (M m k : ℂ) * C k σ := by
    intro m γ σ
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hMatrixIdentity_37]
  set r : ℕ → ℕ → A := fun m l ↦ ∑ n ∈ Finset.range (b / N + 1), ∑ k ∈ Finset.range (a / N + 1),
    ((M₂ l n * M m k : ℤ) : A) * c' k n with aevalCoeff_6
  refine ⟨∑ m ∈ Finset.range (a / N + 1), ∑ l ∈ Finset.range (b / N + 1),
    MvPolynomial.monomial (Finsupp.single 0 m + Finsupp.single 1 l) (r m l), ?_, ?_, ?_, ?_⟩
  · rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    obtain ⟨m, hm, hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    obtain ⟨l, -, hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)]
    simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  · rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    obtain ⟨m, -, hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    obtain ⟨l, hl, hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)]
    simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  · intro s
    rw [MvPolynomial.coeff_sum]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    rw [MvPolynomial.coeff_sum]
    refine Ideal.sum_mem _ fun l _ ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact Ideal.sum_mem _ fun n _ ↦ Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (hc _ _)
    · exact I.zero_mem
  · intro τ σ
    rw [hM (fun τ ↦ f τ σ) (fun k ↦ C k σ) (fun γ τ ↦ hτ γ τ σ) (hPowEqMulLeMul σ) τ, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hM₂ _ _ (hGinv m) (hG m) σ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp only [aevalCoeff_6, map_sum, map_mul, map_intCast, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_mul]
    ring

end ModularForm
