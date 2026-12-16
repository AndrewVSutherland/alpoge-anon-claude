module
public import P.BombieriLangHeights.AmpleCotangent.LogCondition
public import P.BombieriLangHeights.AmpleCotangent.Matrix

@[expose] public section

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open Function Matrix AmpleCotangent AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory.MatrixMvPolynomialCondition_2

namespace AbsoluteValueLinearIndependent

variable {K : Type} [Field K] {κ : Type} {q : ℕ}

theorem matrixConsNeZero [Fintype κ] (z : κ → K) (y : Fin q → κ → K)
    (hli : LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K)) : ∃ I, matrixCons_2 z y I ≠ 0 := by
  classical
  set M : Matrix (Fin (q + 1)) κ K := Matrix.of (Fin.cons z y : Fin (q + 1) → κ → K)
  have hrank : M.rank = q + 1 := by
    have hrows : LinearIndependent K M.row := hli
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrows, Fintype.card_fin]
  have htop : Submodule.span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨ι, a, -, hspanImpl, hind⟩ := exists_linearIndependent' K M.col
  rw [htop] at hspanImpl
  have : Finite ι := hind.finite
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = q + 1 := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hind hspanImpl.ge)
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin (q + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent K (matrixInProof_534 z y (a ∘ e)).col := hind.comp e e.injective
  rw [← matrixEqMatrixCons, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_cols_iff_isUnit.mp hcols

theorem matrixConsIdentity_3 (z : κ → K) (y : Fin q → κ → K) (μ : κ → K) (I : Fin (q + 1) → κ) :
    matrixCons_2 (fun l => z l / μ l) (fun k l => y k l / μ l) I = matrixCons_2 z y I / ∏ t, μ (I t) := by
  have hM : (Matrix.of fun j i =>
      (Fin.cons (fun l => z l / μ l) (fun k l => y k l / μ l) : Fin (q + 1) → κ → K) j (I i)) =
      (Matrix.of fun j i => (Fin.cons z y : Fin (q + 1) → κ → K) j (I i)) *
        Matrix.diagonal fun i => (μ (I i))⁻¹ := by
    ext j i
    rw [Matrix.mul_diagonal]
    cases j using Fin.cases <;> simp [div_eq_mul_inv]
  rw [matrixCons_2, hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  rfl

theorem sumLeDet [Fintype κ] (v : AbsoluteValue K ℝ) (z : κ → K) (y : Fin q → κ → K) (b : κ)
    (hp : matrixCons_2 z y ≠ 0) (hb : z b ≠ 0) :
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (matrixCons_2 z y I) := by
  classical
  obtain ⟨I₁, hUpdateRow, hI₁⟩ := matrixConsIdentity z y b hp hb
  have : Nonempty {J : Fin (q + 1) → κ // J 0 = b} := ⟨⟨I₁, hUpdateRow⟩⟩
  obtain ⟨⟨I, hIntegrableGt_2⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (q + 1) → κ // J 0 = b} => v (matrixCons_2 z y J)
  have hpos : 0 < v (matrixCons_2 z y I) := (v.pos hI₁).trans_le (hmax ⟨I₁, hUpdateRow⟩)
  have hI : matrixCons_2 z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (matrixInProof_534 z y I)⁻¹ j.succ k.succ, fun j => (matrixInProof_534 z y I)⁻¹ j.succ 0,
    fun j l => ?_, ?_⟩
  · have mulLeAdd : ∑ k, (Matrix.of fun j k : Fin q => (matrixInProof_534 z y I)⁻¹ j.succ k.succ) j k * y k l +
        (matrixInProof_534 z y I)⁻¹ j.succ 0 * z l =
        ((matrixInProof_534 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (q + 1) → κ → K) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [mulLeAdd, matrixConsIdentity_2 z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, hIntegrableGt_2]⟩
  · have hdetImpl := matrixIdentity_794 (matrixInProof_534 z y I) (by rwa [matrixEqMatrixCons])
    have hEvalLeSingle : matrixInProof_534 z y I 0 0 = z b := by simp [matrixInProof_534, hIntegrableGt_2]
    rw [matrixEqMatrixCons, hEvalLeSingle] at hdetImpl
    rw [← hdetImpl, map_mul]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range fun J => v (matrixCons_2 z y J)).bddAbove I) (v.nonneg _)

end AbsoluteValueLinearIndependent

open AbsoluteValueLinearIndependent

theorem matrixConsNeIff : AbsoluteValueLinearIndependent := by
  intro K _ v κ _ q z y μ b hli hμ hb
  have hp : matrixCons_2 (fun l => z l / μ l) (fun k l => y k l / μ l) ≠ 0 := by
    obtain ⟨I, hI⟩ := matrixConsNeZero z y hli
    refine Function.ne_iff.mpr ⟨I, ?_⟩
    rw [Pi.zero_apply, matrixConsIdentity_3]
    exact div_ne_zero hI (Finset.prod_ne_zero_iff.mpr fun t _ => hμ (I t))
  have hzb : z b / μ b = 1 := by rw [← hb, div_self (hμ b)]
  obtain ⟨G, c, hle, hdetImpl⟩ := sumLeDet v _ _ b hp (by rw [hzb]; exact one_ne_zero)
  refine ⟨G, c, fun j l => ?_, ?_⟩
  · have heq : ∑ k, G j k * y k l + c j * z l = μ l * (∑ k, G j k * (y k l / μ l) + c j * (z l / μ l)) := by
      rw [mul_add, Finset.mul_sum]
      field_simp [hμ l]
    rw [heq, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (hle j l)
  · rw [hzb, map_one] at hdetImpl
    simpa only [matrixConsIdentity_3, map_div₀, map_prod] using hdetImpl

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
