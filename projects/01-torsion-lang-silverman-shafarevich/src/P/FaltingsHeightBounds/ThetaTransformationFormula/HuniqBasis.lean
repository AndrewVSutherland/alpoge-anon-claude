module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.FrameCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

section

variable {σ ι : Type} (b : Module.Basis ι (algebraicClosure ℚ ℂ) ℂ)

private def mvPolynomialInProof_793 (G : MvPolynomial σ ℂ) (i : ι) : MvPolynomial σ ℂ :=
  ∑ m ∈ G.support, monomial m ((b.repr (G.coeff m) i : algebraicClosure ℚ ℂ) : ℂ)

private theorem mvPolynomialEqRepr (G : MvPolynomial σ ℂ) (i : ι) (m : σ →₀ ℕ) :
    (mvPolynomialInProof_793 b G i).coeff m = ((b.repr (G.coeff m) i : algebraicClosure ℚ ℂ) : ℂ) := by
  classical
  simp only [mvPolynomialInProof_793, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp only [not_not] at h
    simp [h]

private theorem supportEqG_3 [DecidableEq ι] (G : MvPolynomial σ ℂ) :
    ∑ i ∈ G.support.biUnion (fun m => (b.repr (G.coeff m)).support),
      b i • mvPolynomialInProof_793 b G i = G := by
  classical
  ext m
  rw [coeff_sum]
  simp only [coeff_smul, mvPolynomialEqRepr, smul_eq_mul]
  have hsub : (b.repr (G.coeff m)).support ⊆
      G.support.biUnion (fun m => (b.repr (G.coeff m)).support) := by
    by_cases hm : m ∈ G.support
    · exact Finset.subset_biUnion_of_mem (fun m => (b.repr (G.coeff m)).support) hm
    · rw [notMem_support_iff.1 hm, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_rhs => rw [← b.linearCombination_repr (G.coeff m)]
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) (fun _ _ => zero_smul _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm]
  rfl

private theorem mvPolynomialEqZero_116 {τ : Type}
    (Φ : MvPolynomial σ ℂ →ₗ[ℂ] (τ → ℂ)) (hΦ : ∀ m T, IsAlgebraic ℚ (Φ (monomial m 1) T))
    (G : MvPolynomial σ ℂ) (hG : Φ G = 0) (i : ι) : Φ (mvPolynomialInProof_793 b G i) = 0 := by
  funext T
  have hmonImpl : ∀ m c, Φ (monomial m c) T = c * Φ (monomial m 1) T := by
    intro m c
    rw [show monomial m c = c • monomial m (1 : ℂ) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, Pi.smul_apply, smul_eq_mul]
  let α : (σ →₀ ℕ) → algebraicClosure ℚ ℂ :=
    fun m => ⟨Φ (monomial m 1) T, mem_algebraicClosure_iff.2 (hΦ m T)⟩
  have h0 : ∑ m ∈ G.support, α m • G.coeff m = 0 := by
    have h := congr_fun hG T
    rw [G.as_sum, map_sum, Finset.sum_apply,
      Finset.sum_congr rfl fun m _ => hmonImpl m (G.coeff m), Pi.zero_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  have h1 := congr_arg (b.coord i) h0
  rw [map_sum, map_zero] at h1
  simp only [map_smul, Module.Basis.coord_apply, smul_eq_mul] at h1
  have h2 := congr_arg (fun x : algebraicClosure ℚ ℂ => (x : ℂ)) h1
  push_cast at h2
  rw [mvPolynomialInProof_793, map_sum, Finset.sum_apply,
    Finset.sum_congr rfl fun m _ => hmonImpl m _, Pi.zero_apply]
  rw [← h2]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm]

end

theorem huniqBasis : FrameCondition_14 := by
  classical
  intro hF g M hM G hG
  obtain ⟨L, -, Φ, -, hsum, halg, huniq⟩ := hF g M hM
  let b := Module.Basis.ofVectorSpace (algebraicClosure ℚ ℂ) ℂ
  have hHuniqIdentity := huniq G hG
  rw [← supportEqG_3 b G]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
  · intro τ hτ
    have h := hsum (mvPolynomialInProof_793 b G i) τ hτ
    rw [mvPolynomialEqZero_116 b Φ halg G hHuniqIdentity i] at h
    simp only [Pi.zero_apply, zero_mul] at h
    exact h.unique hasSum_zero
  · intro m
    rw [mvPolynomialEqRepr]
    exact mem_algebraicClosure_iff.1 (SetLike.coe_mem _)

end Arithmetic.AbelianHeights
