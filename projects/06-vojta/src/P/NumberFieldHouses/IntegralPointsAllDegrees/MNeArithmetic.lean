import P.NumberFieldHouses.IntegralPointsAllDegrees.LogBound

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Polynomial Arithmetic.D

variable {F : Type} [Field F] [NumberField F]

theorem mNeArithmetic (hb : NumberFieldAbcStatementCondition) (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) :
    ∃ m : 𝓞 F, m ≠ 0 ∧ Arithmetic.modularFormCard.varLocalHeight m ≤ abcStatementLam G α β lam + 2 * cfInProof_2 F ∧
      (∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧
        Arithmetic.modularFormCard.varLocalHeight y ≤ abcStatementLam G α β lam + 2 * cfInProof_2 F) ∧
      (∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ Arithmetic.modularFormCard.varLocalHeight y ≤ abcStatementLam G α β lam + 2 * cfInProof_2 F) ∧
      (∃ y : 𝓞 F, (y : F) = m * α ∧ Arithmetic.modularFormCard.varLocalHeight y ≤ abcStatementLam G α β lam + 2 * cfInProof_2 F) ∧
      (∃ y : 𝓞 F, (y : F) = m * β ∧ Arithmetic.modularFormCard.varLocalHeight y ≤ abcStatementLam G α β lam + 2 * cfInProof_2 F) := by
  classical
  set B := abcStatementLam G α β lam + 2 * cfInProof_2 F with hBdefImpl
  have hB0 : 0 ≤ B := by
    have := lamNonneg_2 G α β lam
    have := oneBound_11 (F := F)
    linarith
  let x : ((Σ _ : ℕ, Fin 2 →₀ ℕ) ⊕ ((Fin 2 →₀ ℕ) ⊕ Fin 2)) → F :=
    Sum.elim (fun p => (G.coeff p.1).coeff p.2) (Sum.elim lam.coeff ![α, β])
  let s := (G.support.sigma fun i => (G.coeff i).support).disjSum (lam.support.disjSum (Finset.univ : Finset (Fin 2)))
  have hsum : ∑ k ∈ s, AbcStatement.ht (x k) = abcStatementLam G α β lam := by
    simp only [s, x, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_sigma, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold abcStatementLam supportCoeff_3 hP
    ring
  obtain ⟨m, y, hm0, hml, hy⟩ := hb F _ s x
  rw [hsum] at hml hy
  have h0 : Arithmetic.modularFormCard.varLocalHeight (0 : 𝓞 F) = 0 := by
    simp [Arithmetic.modularFormCard.varLocalHeight, Arithmetic.D.PairFilterLogUpdateCommData.houseEqZero]
  have hzeroImpl : ∀ z : F, z = 0 → ∃ y : 𝓞 F, (y : F) = m * z ∧ Arithmetic.modularFormCard.varLocalHeight y ≤ B := fun z hz =>
    ⟨0, by rw [hz, mul_zero]; rfl, by rw [h0]; exact hB0⟩
  refine ⟨m, hm0, hml, fun i e => ?_, fun e => ?_, ?_, ?_⟩
  · by_cases hmem : (⟨i, e⟩ : Σ _ : ℕ, Fin 2 →₀ ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · exact ⟨y (Sum.inl ⟨i, e⟩), hy _ (Finset.inl_mem_disjSum.2 hmem)⟩
    · refine hzeroImpl _ ?_
      simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
        not_not] at hmem
      rcases hmem with h | h
      · rw [h]; rfl
      · exact h
  · by_cases hmem : e ∈ lam.support
    · exact ⟨y (Sum.inr (Sum.inl e)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 hmem))⟩
    · exact hzeroImpl _ (by rwa [MvPolynomial.mem_support_iff, not_not] at hmem)
  · exact ⟨y (Sum.inr (Sum.inr 0)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩
  · exact ⟨y (Sum.inr (Sum.inr 1)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩

end Arithmetic.AllDegreesForm
