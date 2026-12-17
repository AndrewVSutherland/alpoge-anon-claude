import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc8
import P.ShafarevichVarieties.HormanderL2Estimates.Frame
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties

theorem qualitativeNaturalAbcSmooth : ExplicitBoundsAndL2Inputs → SmoothHypersurfaces.CharZeroIsAlgebraicCondition → CharZeroIntermediateFieldCondition_4 := by
  intro lm uniformPointsSucc k E _ _ _ _ p τ T fg tb t
  obtain ⟨M, x, x0, bddSigmaLe, mulIdentity_50, sqrtInProof_3⟩ := aLeCard.first fg t
  obtain ⟨δ, hδ⟩ := (uniformPointsSucc k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm.logInProof_20 k E ⟨M, x, x0, bddSigmaLe, mulIdentity_50⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (bddSigmaLe 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.chartImpl b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, aeval x (X 0 : MvPolynomial (Fin (M + 1)) k) / x (b₀ b) ^ 1 = x 0 / x (b₀ b) := fun b => by rw [aeval_X, pow_one]
  choose S s comapIffValuation using fun b => aLeCard.mvPolynomialLeFinrank (A := Y.chartImpl b) (P := fun σ => OneNotMemDivAddDivTheory.frameInProof p (Y.chartImpl b) (x 0 / x (b₀ b)) σ) fun q u => by
    obtain ⟨z, a, l, z1Impl, z2Impl, -, powMemAddSubmonoid, finCasesExacts⟩ := h b q u
    rw [← w]
    exact OneNotMemDivAddDivTheory.detLog rfl (aLeCard.aevalElim Y.adjoin_x Y.x_zero (Y.x_ne b)) hδ q ((w b).trans_ne (div_ne_zero (bddSigmaLe _) (bddSigmaLe _))) (fun i => ⟨(z1Impl i).1, (z1Impl i).2.1⟩) z2Impl powMemAddSubmonoid (finCasesExacts 0)
  choose D z d using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  refine ⟨q, fun ν => Y.chartImpl (e.symm ν).1, fun ν => x 0 / x (b₀ (e.symm ν).1), fun ν => D (e.symm ν), fun ν => z (e.symm ν), fun ν =>
    ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩, m _ 0, div_ne_zero (bddSigmaLe _) (bddSigmaLe _), fun a u => ?_, (d _).1⟩, fun O o => ?_⟩
  · rcases eq_or_ne a 0 with rfl | n
    · rw [mul_zero]
      exact zero_mem _
    · obtain ⟨i, rfl⟩ := sqrtInProof_3 a u n
      show x 0 / x (b₀ (e.symm ν).1) * x i ∈ Y.chartImpl (e.symm ν).1
      rw [x0, one_div, ← div_eq_inv_mul]
      exact m _ i
  · obtain ⟨b, c⟩ := aLeCard.valuationLtOne_21 Y.x_ne O o
    obtain ⟨σ, u, v⟩ := comapIffValuation b O c
    refine e.symm.surjective.exists (p := fun ν => (∀ a ∈ Y.chartImpl ν.1, a ∈ O) ∧ (∀ b i, D ν b (z ν i) / z ν i ∈ O) ∧
      O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1) |>.1 ⟨⟨b, σ, u⟩, c, fun j i => ?_, ?_⟩
    · rw [(d ⟨b, σ, u⟩).2]
      split_ifs
      exacts [c _ σ.2, zero_mem _]
    · have dg : (Matrix.of fun j i => D ⟨b, σ, u⟩ j (z ⟨b, σ, u⟩ i) / z ⟨b, σ, u⟩ i) = Matrix.diagonal fun _ => (σ : E) := Matrix.ext fun j i => (d ⟨b, σ, u⟩).2 j i
      rw [dg, Matrix.det_diagonal, map_prod]
      exact Finset.prod_eq_one fun _ _ => v

end ProjectiveVarieties
