module
public import P.BombieriLangHeights.AmpleCotangent.LogCondition

@[expose] public section

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial Module

variable {K : Type} [Field K] {q N : ℕ}

private theorem injectiveInProof_54 : Function.Injective (ArithmeticCarrier_6.finsuppEquivFunOnFinite_4 (q := q) (N := N)) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  simpa [ArithmeticCarrier_6.finsuppEquivFunOnFinite_4] using DFunLike.congr_fun h i

private theorem degreeEqD (μ : ArithmeticCarrier_6 q N) : μ.finsuppEquivFunOnFinite_4.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [ArithmeticCarrier_6.finsuppEquivFunOnFinite_4] using μ.2

private def mvPolynomialInProof_91 : MvPolynomial (Fin q) K →ₗ[K] (ArithmeticCarrier_6 q N → K) :=
  LinearMap.pi fun μ => lcoeff K μ.finsuppEquivFunOnFinite_4

private theorem mvPolynomialEqCoeff_18 (g : MvPolynomial (Fin q) K) (μ : ArithmeticCarrier_6 q N) :
    mvPolynomialInProof_91 g μ = g.coeff μ.finsuppEquivFunOnFinite_4 := rfl

private theorem isHomogeneousIffClosure (c : ArithmeticCarrier_6 q N → K) :
    ∃ g : MvPolynomial (Fin q) K, g.IsHomogeneous N ∧ mvPolynomialInProof_91 g = c := by
  classical
  refine ⟨∑ μ, monomial μ.finsuppEquivFunOnFinite_4 (c μ), ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun μ _ => isHomogeneous_monomial _ (degreeEqD μ)
  · funext ν
    simp only [mvPolynomialEqCoeff_18, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      rw [ite_eq_right_iff]
      exact fun h => absurd (injectiveInProof_54 h) hμ
    · simp

private theorem submoduleGtMvPolynomial {β : Type} (e : β → MvPolynomial (Fin q) K)
    (he : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) :
    Submodule.span K (Set.range fun b => mvPolynomialInProof_91 (N := N) (e b)) = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨g, hg, rfl⟩ := isHomogeneousIffClosure c
  have := Submodule.mem_map_of_mem (f := mvPolynomialInProof_91 (N := N)) (he g hg)
  rwa [Submodule.map_span, ← Set.range_comp] at this

theorem hspanExistsLinearIndependent_4 : MvPolynomialIsHomogeneousCondition_46 := by
  intro K _ q N β e _ he
  classical
  obtain ⟨s, hs, hspanImpl, hli⟩ := exists_linearIndependent K (Set.range fun b => mvPolynomialInProof_91 (N := N) (e b))
  have : Finite s := hli.finite
  let _ := Fintype.ofFinite s
  have hcard : Fintype.card (ArithmeticCarrier_6 q N) = Fintype.card s := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspanImpl, submoduleGtMvPolynomial e he, finrank_top, Module.finrank_fintype_fun_eq_card] at h
    exact h
  let σ := Fintype.equivOfCardEq hcard
  choose selImpl hInrIdentity using fun k => hs (σ k).2
  refine ⟨selImpl, ?_⟩
  have hcols : LinearIndependent K (matrixInProof_217 (e ∘ selImpl)).col := by
    have hcol : (matrixInProof_217 (e ∘ selImpl)).col = Subtype.val ∘ σ := by
      funext k μ
      rw [Function.comp_apply, ← hInrIdentity k]
      rfl
    rw [hcol]
    exact hli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
