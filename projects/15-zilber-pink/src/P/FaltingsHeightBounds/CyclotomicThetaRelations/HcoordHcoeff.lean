module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.RangeConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma evalIdentity_149 {L : Type} [CommSemiring L] (s : L →+* ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) L) {d : ℕ}
    (hP : P.IsWeightedHomogeneous (elimInProof_45 g M) d) (κ : ℂ)
    (u v : CharZeroDerivationRankGermData g M → ℂ) :
    eval₂ s (Sum.elim (κ • u) v) P = κ ^ d * eval₂ s (Sum.elim u v) P := by
  classical
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← hP (mem_support_iff.mp hn)]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fintype.sum_sum_type, elimInProof_45]
  ring

private lemma evalIdentity_496 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (y : CharZeroDerivationRankGermData g M → L)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε (mvPolynomialInProof_322 y P) z =
      eval₂ s (Sum.elim (s ∘ y) fun c => ε c * expInProof_2 M τ z (σ c)) P := by
  unfold mvPolynomialEval_3 mvPolynomialInProof_322
  rw [aeval_def, ← coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · ext a; simp [MvPolynomial.algebraMap_eq]
  · ext (c | c) <;> simp

private lemma differentiableAtGtMul_4 (hAn : MatrixSiegelCondition)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (a : ℂ) (c : CharZeroDerivationRankGermData g M)
    (z : Fin g → ℂ) : DifferentiableAt ℂ (fun w => a * expInProof_2 M τ w c) z :=
  ((hAn g M τ hτ c z (Set.mem_univ _)).differentiableAt).const_mul a

private lemma matrixEqProd_5 (hAn : MatrixSiegelCondition) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (z : Fin g → ℂ) :
    (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * expInProof_2 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * expInProof_2 M τ w (σ (I s))) z (Pi.single k 1)).det =
      (∏ t, ε (I t)) * matrixElim M τ z (σ ∘ I) := by
  have hmat : (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * expInProof_2 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * expInProof_2 M τ w (σ (I s))) z (Pi.single k 1)) =
      Matrix.diagonal (fun s => ε (I s)) * Matrix.of fun s t : Option (Fin g) =>
        t.elim (expInProof_2 M τ z ((σ ∘ I) s)) fun k =>
          fderiv ℂ (fun w => expInProof_2 M τ w ((σ ∘ I) s)) z (Pi.single k 1) := by
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none => simp
    | some k =>
      simp only [Matrix.of_apply, Option.elim_some, Function.comp_apply]
      rw [fderiv_const_mul ((hAn g M τ hτ _ z (Set.mem_univ _)).differentiableAt)]
      simp
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem hcoordHcoeff_2 : ArithmeticAbelianHeightsCondition_263 := by
  intro hR hWr hAn g M hM L _ y F _ _ ρ m I b A B d e s τ' σ ε κ hA hB hyb hκ hMem_27 hMvPowerSeries_4 hcoord
    hcoeff hτ hε hkerImpl hconst hidImpl
  have hHBIdentity_3 : ∀ z, elimInProof_58 M τ' σ ε z =
      Sum.elim (κ • (s ∘ y)) fun c => ε c * expInProof_2 M τ' z (σ c) := by
    intro z
    unfold elimInProof_58
    rw [← hconst]
  have hvalImpl : ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) L,
      P.IsWeightedHomogeneous (elimInProof_45 g M) d → ∀ z,
      eval (elimInProof_58 M τ' σ ε z) (P.map s) =
        κ ^ d * mvPolynomialEval_3 s τ' σ ε (mvPolynomialInProof_322 y P) z := by
    intro P hP z
    rw [eval_map, hHBIdentity_3, evalIdentity_149 s P hP, evalIdentity_496]
  have hb : ε b * expInProof M τ' (σ b) = κ * s (y b) := by
    simpa using congrFun hconst b
  have hPadicIntEqMul : ρ (mvPolynomialInProof_322 y A * C (y b ^ 2)) =
      ρ (mvPolynomialInProof_322 y A) * algebraMap L F (y b ^ 2) := by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hMvPolynomialDistinct_21 : ρ (mvPolynomialInProof_322 y A * C (y b ^ 2)) ≠ 0 := by
    rw [hPadicIntEqMul]
    exact mul_ne_zero hMem_27 ((map_ne_zero _).mpr (pow_ne_zero 2 hyb))
  obtain ⟨hQne, hMvPolynomial_48, -⟩ := hR g M L F ρ s τ' σ ε hτ hε hkerImpl (mvPolynomialInProof_322 y B)
    (mvPolynomialInProof_322 y A * C (y b ^ 2)) hMvPolynomialDistinct_21
  obtain ⟨hChartMonicDistinct, -, -⟩ := hR g M L F ρ s τ' σ ε hτ hε hkerImpl (X (I none)) (X (I none)) hMvPowerSeries_4
  have hderImpl : ∀ᵐ z, ∀ j : Fin g,
      fderiv ℂ (mvPolynomialInProof_34 s τ' σ ε ρ (ρ (X (I (some j))) / ρ (X (I none)))) z =
        fderiv ℂ (fun w => mvPolynomialEval_3 s τ' σ ε (X (I (some j))) w /
          mvPolynomialEval_3 s τ' σ ε (X (I none)) w) z :=
    ae_all_iff.mpr fun j => (hR g M L F ρ s τ' σ ε hτ hε hkerImpl _ _ hMvPowerSeries_4).2.2
  filter_upwards [hQne, hMvPolynomial_48, hChartMonicDistinct, hderImpl] with z hQz hreImpl filterUpwardsInProof_6 hDistStrictBound
  have hQExpansionIdentity_2 : ((m.coeff : intermediateFieldInProof_4 hM ρ) : F) =
      ρ (mvPolynomialInProof_322 y B) / ρ (mvPolynomialInProof_322 y A * C (y b ^ 2)) := by
    rw [hcoeff, hPadicIntEqMul]
  rw [mvPolynomialEval_3, eval₂_X] at filterUpwardsInProof_6
  have hW := hWr g (fun t w => ε (I t) * expInProof_2 M τ' w (σ (I t))) z
    (fun t => differentiableAtGtMul_4 hAn hτ _ _ z) filterUpwardsInProof_6
  rw [matrixEqProd_5 hAn hτ σ ε I z] at hW
  have hD : (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvPolynomialInProof_34 s τ' σ ε ρ ((m.coord j : intermediateFieldInProof_4 hM ρ) : F)) z
        (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g => fderiv ℂ (fun w =>
        ε (I (some j)) * expInProof_2 M τ' w (σ (I (some j))) /
          (ε (I none) * expInProof_2 M τ' w (σ (I none)))) z (Pi.single k 1)).det := by
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [hcoord j, hDistStrictBound j]
    simp [mvPolynomialEval_3]
  have comapAlgebraMap_11 : mvPolynomialEval_3 s τ' σ ε (mvPolynomialInProof_322 y A * C (y b ^ 2)) z =
      mvPolynomialEval_3 s τ' σ ε (mvPolynomialInProof_322 y A) z * s (y b) ^ 2 := by
    simp [mvPolynomialEval_3, eval₂_mul]
  have hI := hidImpl z
  rw [hvalImpl B hB.1 z, hvalImpl A hA.1 z, hb] at hI
  unfold mvPolynomialCoeff
  rw [hQExpansionIdentity_2, hreImpl, hD, comapAlgebraMap_11]
  rw [comapAlgebraMap_11] at hQz
  rw [div_mul_eq_mul_div, div_eq_iff hQz]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hκ) (pow_ne_zero (g + 1) filterUpwardsInProof_6))
  linear_combination (κ ^ d * mvPolynomialEval_3 s τ' σ ε (mvPolynomialInProof_322 y B) z) * hW + hI

end Arithmetic.AbelianHeights
