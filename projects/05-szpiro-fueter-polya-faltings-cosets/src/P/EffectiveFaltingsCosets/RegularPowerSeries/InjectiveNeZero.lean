module
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.AevalNeZero

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem injectiveNeZero {F : Type} [Field F] {g n c d : ℕ} {T : Type} [Fintype T]
    (Φ : Fin g → T → F) (I₀ : Fin n → Fin g) (ν : Fin n ≃ T)
    (h₀ : (Matrix.of fun i j => Φ (I₀ i) (ν j)).det ≠ 0)
    (C : Fin c ⊕ Fin d ≃ Fin n) (u : Fin d → T → F)
    (hu : ∀ j j', u j (ν (C (.inr j'))) = if j = j' then 1 else 0) :
    ∃ P : Fin d → Fin g, (Matrix.of fun i j => ∑ t, u j t * Φ (P i) t).det ≠ 0 := by
  classical
  set A : Matrix (Fin g) (Fin d) F := Matrix.of fun a j => ∑ t, u j t * Φ a t with hA
  have hli : LinearIndependent F A.col := by
    rw [Fintype.linearIndependent_iff]
    intro l hl j'
    have mulLeAdd : ∀ a, ∑ j, l j * A a j = 0 := fun a => by
      simpa [Finset.sum_apply, Matrix.col] using congr_fun hl a
    set v : T → F := fun t => ∑ j, l j * u j t with hvImpl
    have hMvPolynomialEqSupport : ∀ a, ∑ t, v t * Φ a t = 0 := by
      intro a
      rw [← mulLeAdd a]
      simp only [hvImpl, hA, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
      ring
    have hzeroImpl : (fun j => v (ν j)) = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero h₀
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hMvPolynomialEqSupport (I₀ i), ← Equiv.sum_comp ν]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simpa [hvImpl, hu, mul_ite, Finset.sum_ite_eq'] using congr_fun hzeroImpl (C (.inr j'))
  have hspanImpl : Submodule.span F (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hli, Module.finrank_fin_fun, Fintype.card_fin]
  exact aevalNeZero_2 (fun a => A a) hspanImpl

end Corollaries.GeneratedCotangent
