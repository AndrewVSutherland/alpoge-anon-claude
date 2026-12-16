module
public import P.SzpiroConjecture.FixedLocusForms.Corollaries
public import P.SzpiroConjecture.FixedLocusForms.OfComplex2

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem rangeEqAdd_10 {Φ : ℍ → ℂ} {M N h : ℕ} (hh : 0 < h) (hMN : M ∣ N)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, corollariesInProof_166 Φ γ τ = corollariesInProof_166 Φ γ τ') {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (ρ : Equiv.Perm (Fin h)) (δ : Fin h → SL(2, ℤ))
    (hδ : ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (h : ℤ)]) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      ∑ i ∈ Finset.range h, Φ (ofComplexInProof_5 h i (γ • τ)) - ∑ i ∈ Finset.range h, Φ (ofComplexInProof_5 h i τ) =
        h * corollariesInProof_166 Φ γ τ + corollariesInProof_166 Φ g τ := by
  have hOneBound_42 : Gamma1 N ≤ Gamma1 M := gamma1MemH1Le hMN
  have hValueNonneg_44 : Gamma0 N ≤ Gamma0 M := gamma0MemZModLe hMN
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin h)), δ i * γ⁻¹ ∈ Gamma1 M := fun i _ => hOneBound_42 (hδ i).1
  obtain ⟨g, hGLeM, hLamBound_5⟩ :=
    sumIdentity_416 (Gamma1_in_Gamma0 M) hΦ Finset.univ (fun i => δ i * γ⁻¹) hg
  refine ⟨g, hGLeM, fun τ => ?_⟩
  have key : ∀ i : Fin h, Φ (ofComplexInProof_5 h i (γ • τ)) =
      Φ (ofComplexInProof_5 h (ρ i) τ) + corollariesInProof_166 Φ (δ i * γ⁻¹) τ + corollariesInProof_166 Φ γ τ := by
    intro i
    have hgi : δ i * γ⁻¹ ∈ Gamma0 M := Gamma1_in_Gamma0 M (hg i (Finset.mem_univ i))
    rw [ofComplexIdentity_7 hh (hδ i).2 τ]
    have h1 := mulEqAdd_27 hΦ hgi γ (ofComplexInProof_5 h (ρ i) τ)
    rw [inv_mul_cancel_right, hΦ _ hgi (ofComplexInProof_5 h (ρ i) τ) τ,
      hΦ _ (hValueNonneg_44 hγ) (ofComplexInProof_5 h (ρ i) τ) τ] at h1
    simp only [corollariesInProof_166] at h1 ⊢
    linear_combination h1
  have hsum : ∑ i ∈ Finset.range h, Φ (ofComplexInProof_5 h i (γ • τ)) =
      ∑ i : Fin h, Φ (ofComplexInProof_5 h i (γ • τ)) :=
    (Fin.sum_univ_eq_sum_range (fun i => Φ (ofComplexInProof_5 h i (γ • τ))) h).symm
  have hsum' : ∑ i ∈ Finset.range h, Φ (ofComplexInProof_5 h i τ) = ∑ i : Fin h, Φ (ofComplexInProof_5 h (ρ i) τ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Φ (ofComplexInProof_5 h i τ)) h]
    exact (Equiv.sum_comp ρ (fun i : Fin h => Φ (ofComplexInProof_5 h i τ))).symm
  rw [hsum, hsum', hLamBound_5 τ]
  simp only [key, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end Corollaries
