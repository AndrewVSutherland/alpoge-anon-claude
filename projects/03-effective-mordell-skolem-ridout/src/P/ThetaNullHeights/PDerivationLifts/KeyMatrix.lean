module

public import P.ThetaNullHeights.PDerivationLifts.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open Matrix

variable {g n n' r : ℕ} {ι B S R K J L A : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] {𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K}
  (μ : 𝒟.FuncFormFormsOnFunData J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)

private theorem matrixEqUpdateCol (u : Fin g → L → A) (a : Fin g) (v : L → A) :
    μ.matrixInProof_156 y β γ (Function.update u a v) =
      (updateCol (Matrix.of fun i j : Fin g ⊕ Fin r =>
        Sum.elim u (fun b => μ.finrankEqLogHeight y (𝒟.formsInProof (μ.func (β b)))) j (γ i))
        (Sum.inl a) fun i => v (γ i)).det := by
  rw [BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.matrixInProof_156]
  congr 1
  ext i (b | b)
  · by_cases h : b = a
    · subst h
      rw [updateCol_self, of_apply, Sum.elim_inl, Function.update_self]
    · rw [updateCol_ne (Sum.inl_injective.ne h), of_apply, of_apply, Sum.elim_inl, Sum.elim_inl,
        Function.update_of_ne h]
  · rw [updateCol_ne Sum.inr_ne_inl, of_apply, of_apply, Sum.elim_inr, Sum.elim_inr]

private theorem matrixEqZero_154 (hvan : MatrixSubmatrixCondition) (hr : μ.IsAlgClosedPrimeCondition r)
    (u : Fin g → L → A) (a : Fin g) (z : 𝒟.specialisesLeLogHeight n) :
    μ.matrixInProof_156 y β γ (Function.update u a (μ.finrankEqLogHeight y (𝒟.formsInProof z))) = 0 := by
  let e : Fin (r + 1) ↪ Fin g ⊕ Fin r :=
    ⟨Fin.cons (Sum.inl a) Sum.inr, Fin.cons_injective_iff.2 ⟨by simp, Sum.inr_injective⟩⟩
  rw [BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.matrixInProof_156]
  refine hvan A _ _ e _ fun ρ => ?_
  have h : ((Matrix.of fun i j : Fin g ⊕ Fin r =>
      Sum.elim (Function.update u a (μ.finrankEqLogHeight y (𝒟.formsInProof z)))
        (fun b => μ.finrankEqLogHeight y (𝒟.formsInProof (μ.func (β b)))) j (γ i)).submatrix ρ e) =
      y.mapMatrix (Matrix.of fun i k => μ.form (γ (ρ i))
        (𝒟.formsInProof ((Fin.cons z fun b => μ.func (β b) : Fin (r + 1) → 𝒟.specialisesLeLogHeight n) k))) := by
    ext i k
    cases k using Fin.cases <;>
      simp only [e, submatrix_apply, of_apply, RingHom.mapMatrix_apply, map_apply,
        Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ, Sum.elim_inl, Sum.elim_inr,
        Function.update_self, BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.finrankEqLogHeight]
  rw [h, ← RingHom.map_det, hr, map_zero]

private theorem matrixEqZero_153 (hvan : MatrixSubmatrixCondition) (hr : μ.IsAlgClosedPrimeCondition r)
    (u : Fin g → L → A) (a : Fin g) {v : L → A}
    (hvImpl : v ∈ Submodule.span A (Set.range fun z => μ.finrankEqLogHeight y (𝒟.formsInProof z))) :
    μ.matrixInProof_156 y β γ (Function.update u a v) = 0 := by
  induction hvImpl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    exact matrixEqZero_154 μ y β γ hvan hr u a z
  | zero =>
    rw [matrixEqUpdateCol]
    exact det_eq_zero_of_column_eq_zero (Sum.inl a) fun i => by simp
  | add x x' _ _ hx hx' =>
    rw [matrixEqUpdateCol] at hx hx' ⊢
    rw [show (fun i => (x + x') (γ i)) = (fun i => x (γ i)) + fun i => x' (γ i) from rfl,
      det_updateCol_add, hx, hx', add_zero]
  | smul c x _ hx =>
    rw [matrixEqUpdateCol] at hx ⊢
    rw [show (fun i => (c • x) (γ i)) = c • fun i => x (γ i) from rfl, det_updateCol_smul, hx,
      mul_zero]

private theorem matrixIdentity_1197 (hvan : MatrixSubmatrixCondition) (hr : μ.IsAlgClosedPrimeCondition r)
    (u : Fin g → L → A) (a : Fin g) {v : L → A}
    (hvImpl : v - u a ∈ Submodule.span A (Set.range fun z => μ.finrankEqLogHeight y (𝒟.formsInProof z))) :
    μ.matrixInProof_156 y β γ (Function.update u a v) = μ.matrixInProof_156 y β γ u := by
  have h := matrixEqZero_153 μ y β γ hvan hr u a hvImpl
  conv_rhs => rw [← Function.update_eq_self a u]
  simp only [matrixEqUpdateCol] at h ⊢
  rw [show (fun i => v (γ i)) = (fun i => u a (γ i)) + fun i => (v - u a) (γ i) by ext; simp,
    det_updateCol_add, h, add_zero]

theorem keyMatrix_5 : ArithmeticAbelianHeightsCondition_357 := by
  intro hvan g n n' r ι B S R K J L A _ _ _ _ _ _ _ 𝒟 μ y β γ u u' hr hu
  have key : ∀ s : Finset (Fin g),
      μ.matrixInProof_156 y β γ (fun a => if a ∈ s then u' a else u a) = μ.matrixInProof_156 y β γ u := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h : (fun a => if a ∈ insert i s then u' a else u a) =
          Function.update (fun a => if a ∈ s then u' a else u a) i (u' i) := by
        ext b : 1
        by_cases hb : b = i
        · subst hb; simp
        · simp [hb]
      rw [h, matrixIdentity_1197 μ y β γ hvan hr _ i, ih]
      simpa [hi] using Submodule.neg_mem _ (hu i)
  simpa using (key Finset.univ).symm

end Arithmetic.AbelianHeights.PDerivationLifts
