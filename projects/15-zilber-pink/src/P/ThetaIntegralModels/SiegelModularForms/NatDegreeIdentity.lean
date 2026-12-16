module
public import P.ThetaIntegralModels.SiegelModularForms.ExistsUnfoldTrdeg
public import P.ThetaIntegralModels.SiegelModularForms.MvPolynomialEqZero
public import P.EffectiveFunctionFields.DivisorialForms.AlgebraicIndependent
public import P.ThetaIntegralModels.ThetaConstants.MatrixPos
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

def subalgebraInProof_40 (g M : ℕ) : Subalgebra ℂ (subalgebraOpens g) := Algebra.adjoin ℂ (subalgebraSubalgebraOpens g M : Set (subalgebraOpens g))

structure CoeffAlgebraicIndependentExpIhzData (g M : ℕ) where
  coeff : arithmeticAbelianHeights_4 g → CharZeroDerivationRankGermData g M → ℚ
  algebraicIndependent_3 : AlgebraicIndependent ℂ fun i => ∑ a, (coeff i a : ℂ) • expInProof_5 (g := g) M a
  integral : ∀ a, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (arithmeticAbelianHeights_4 g) ℂ), 0 < m ∧ (∀ i, (Q i).IsHomogeneous i) ∧
    expInProof_5 M a ^ m + ∑ i ∈ Finset.range m,
      MvPolynomial.aeval (fun i => ∑ b, (coeff i b : ℂ) • expInProof_5 (g := g) M b) (Q (m - i)) * expInProof_5 M a ^ i = 0

def CoeffAlgebraicIndependentExpIhzData.natDegreeIdentity {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (i : arithmeticAbelianHeights_4 g) : subalgebraOpens g :=
  ∑ a, (N.coeff i a : ℂ) • expInProof_5 M a

private theorem mvPolynomialAeval_23 {σ : Type*} (y : σ → subalgebraOpens g) (hy : ∀ i, MatrixOpensCondition 1 (y i))
    {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) : MatrixOpensCondition k (MvPolynomial.aeval y P) := by
  classical
  have hpowImpl : ∀ i (e : ℕ), MatrixOpensCondition e (y i ^ e) := by
    intro i e
    induction e with
    | zero => simpa using algebraMapSubalgebraOpens_2 (g := g) 1
    | succ e ih => rw [pow_succ]; exact ih.mul (hy i)
  have hprodImpl : ∀ (m : σ →₀ ℕ) (s : Finset σ), MatrixOpensCondition (∑ i ∈ s, m i) (∏ i ∈ s, y i ^ m i) := by
    intro m s
    induction s using Finset.induction_on with
    | empty => simpa using algebraMapSubalgebraOpens_2 (g := g) 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (hpowImpl a (m a)).mul ih
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (MatrixOpensCondition k) (fun _ _ ha hb => ha.add hb) (subalgebraOpens_10 k) ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have h := (algebraMapSubalgebraOpens_2 (g := g) (P.coeff m)).mul (hprodImpl m m.support)
  rwa [zero_add, ← hP.degree_eq_sum_deg_support hm] at h

private theorem mvPolynomialAeval_56 (M : ℕ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ)
    (hP : MvPolynomial.aeval (expInProof_5 (g := g) M) P = 0) (k : ℕ) :
    MvPolynomial.aeval (expInProof_5 (g := g) M) (MvPolynomial.homogeneousComponent k P) = 0 := by
  have hG : ∀ d, MatrixOpensCondition d (MvPolynomial.aeval (expInProof_5 (g := g) M)
      (MvPolynomial.homogeneousComponent d P)) := fun d =>
    mvPolynomialAeval_23 _ (expInProof_23 M) (MvPolynomial.homogeneousComponent_isHomogeneous d P)
  have hs : ∑ d ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval (expInProof_5 (g := g) M) (MvPolynomial.homogeneousComponent d P) = 0 := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  rcases lt_or_ge k (P.totalDegree + 1) with hk | hk
  · exact valueEqZero_168 hG hs k hk
  · rw [MvPolynomial.homogeneousComponent_eq_zero k P (by omega), map_zero]

private theorem cardLeR_4 {A J ι : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Fintype ι]
    (y : J → A) {r : ℕ} (w : Fin r → A) (hw : ∀ i, w i ∈ Algebra.adjoin ℂ (Set.range y))
    (hint : ∀ j, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Fin r) ℂ),
      y j ^ m + ∑ i ∈ Finset.range m, MvPolynomial.aeval w (Q (m - i)) * y j ^ i = 0)
    (f : ι → J) (hf : AlgebraicIndependent ℂ fun s => y (f s)) : Fintype.card ι ≤ r := by
  classical
  set T := Algebra.adjoin ℂ (Set.range y)
  let y' : J → T := fun j => ⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let w' : Fin r → T := fun i => ⟨w i, hw i⟩
  let R := Algebra.adjoin ℂ (Set.range w')
  have hvalImpl : ∀ P, ((MvPolynomial.aeval w' P : T) : A) = MvPolynomial.aeval w P := fun P =>
    MvPolynomial.comp_aeval_apply (f := w') T.val P
  have hmem : ∀ P : MvPolynomial (Fin r) ℂ, MvPolynomial.aeval w' P ∈ R := fun P => by
    show _ ∈ Algebra.adjoin ℂ (Set.range w')
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have hIsIntegralIdentity_2 : ∀ j, IsIntegral R (y' j) := by
    intro j
    obtain ⟨m, Q, hQ⟩ := hint j
    refine ⟨Polynomial.X ^ m + ∑ i : Fin m,
      Polynomial.C (⟨MvPolynomial.aeval w' (Q (m - i)), hmem _⟩ : R) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    apply Subtype.val_injective
    rw [show ((0 : T) : A) = 0 from rfl, ← hQ, ← Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.aeval w (Q (m - i)) * y j ^ i)]
    simp [Polynomial.eval₂_finsetSum, y', hvalImpl]
  have hallImpl : Algebra.IsIntegral R T := by
    constructor
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hIsIntegralIdentity_2 j
    | algebraMap c =>
      show IsIntegral R (algebraMap ℂ T c)
      rw [IsScalarTower.algebraMap_apply ℂ R T]
      exact isIntegral_algebraMap
    | add x z hx hz ihx ihz => exact ihx.add ihz
    | mul x z hx hz ihx ihz => exact ihx.mul ihz
  have : Algebra.IsAlgebraic R T := Algebra.IsIntegral.isAlgebraic
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w')
  have h2 : Cardinal.mk (Set.range w') ≤ Cardinal.mk (Fin r) := Cardinal.mk_range_le
  have h3 := (AlgebraicIndependent.of_comp T.val (x := fun s => y' (f s)) hf).cardinalMk_le_trdeg
  have h4 := h3.trans (h1.trans h2)
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h4
  exact_mod_cast h4

private theorem algebraicIndependentGtExp {M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    ∃ f : Frame g M, AlgebraicIndependent ℂ fun s => expInProof_5 (g := g) M (f s) := by
  obtain ⟨K, -, hlowImpl⟩ := matrixPos_4 g hL.matrixPosDef_2
  obtain ⟨C, hC, hPowEqMulLeMul⟩ := hlowImpl M hL.aIdentity hL.factorialCondition
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.infInProof_2 le_rfl _ ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (hPowEqMulLeMul _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, genFinsuppMembership M (Γ.act (matrixInProof_117 t)) f ≠ 0 := by
    by_contra! H
    have h0 : genFinsuppMembership M (Γ.act (matrixInProof_117 t)) = 0 := funext H
    rw [h0, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := matrixIdentity_48 hΓ.1 1
  have hform : subalgebraOpens_3 M f ≠ 0 := by
    intro h0
    have h := subalgebraOpensEqMatrix M f x
    rw [h0, hx, hx1, one_pow, one_mul] at h
    exact hf (h.symm.trans rfl)
  have hjacImpl : subalgebraInProof_12.matrixDependent (fun s => expInProof_5 (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hform
    rw [subalgebraOpens_3, subalgebraOpens_5, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (opensInProof g : Set (arithmeticAbelianHeights_4 g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convexMatrix hx hy ha hb hab
  exact ⟨f, subalgebraInProof_12.algebraicIndependent_7 hconv.isPreconnected hjacImpl⟩

theorem expCard_3 {M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    Nonempty (CoeffAlgebraicIndependentExpIhzData g M) := by
  classical
  have htrImpl := unfoldTrdeg hL
  obtain ⟨f, hf⟩ := algebraicIndependentGtExp hL
  obtain ⟨r, l, hind, hint⟩ :=
    mvPolynomialEqZero_32 (expInProof_5 (g := g) M) (mvPolynomialAeval_56 M)
  have hle : r ≤ Fintype.card (arithmeticAbelianHeights_4 g) := by
    have hmem : ∀ i, ∑ a, (l i a : ℂ) • expInProof_5 (g := g) M a ∈ subalgebraSubalgebraOpens g M := fun i =>
      Subalgebra.sum_mem _ fun a _ => by
        rw [Rat.cast_smul_eq_qsmul ℂ]
        exact Subalgebra.smul_mem _ (expMembership_3 M a) _
    let v : Fin r → subalgebraSubalgebraOpens g M := fun i => ⟨_, hmem i⟩
    have hq : AlgebraicIndependent ℚ v :=
      AlgebraicIndependent.of_comp (subalgebraSubalgebraOpens g M).val
        (hind.restrictScalars (K := ℂ) (algebraMap ℚ ℂ).injective)
    have h1 := hq.cardinalMk_le_trdeg.trans htrImpl
    rw [Cardinal.mk_fintype, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hgeImpl : Fintype.card (arithmeticAbelianHeights_4 g) ≤ r := by
    refine cardLeR_4 (expInProof_5 (g := g) M) (fun i => ∑ j, (l i j : ℂ) • expInProof_5 (g := g) M j)
      (fun i => ?_) (fun j => ?_) f hf
    · exact Subalgebra.sum_mem _ fun a _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _
    · obtain ⟨m, Q, -, -, hQ⟩ := hint j
      exact ⟨m, Q, hQ⟩
  have hr : Fintype.card (arithmeticAbelianHeights_4 g) = Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    omega
  let e : arithmeticAbelianHeights_4 g ≃ Fin r := Fintype.equivOfCardEq hr
  refine ⟨⟨fun i a => l (e i) a, hind.comp e e.injective, fun a => ?_⟩⟩
  obtain ⟨m, Q, hm, hQ, hQe⟩ := hint a
  refine ⟨m, fun i => MvPolynomial.rename e.symm (Q i), hm, fun i => (hQ i).rename_isHomogeneous, ?_⟩
  rw [← hQe]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_rename, Function.comp_def, Equiv.apply_symm_apply]

theorem existsExpCard (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Nonempty (CoeffAlgebraicIndependentExpIhzData g M) := by
  obtain ⟨c, M₀, hOneBound_23⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM hM0Impl h4 => expCard_3 (hOneBound_23 M hM hM0Impl h4)⟩

end Arithmetic.AbelianHeights
