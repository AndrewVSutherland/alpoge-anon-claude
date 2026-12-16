module
public import P.ThetaIntegralModels.SiegelModularForms.StrictMonoMemSubalgebra
public import P.ThetaIntegralModels.SiegelModularForms.DifferentiableOnEqMetric
public import P.ThetaIntegralModels.SiegelModularForms.MvPolynomialDistinct
public import P.ThetaIntegralModels.SiegelModularForms.ArithmeticAbelianHeights2
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

def CoeffAlgebraicIndependentExpIhzData.opensInProof_5 {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (y : subalgebraOpens g) (w₀ : arithmeticAbelianHeights_4 g → ℂ) :
    Set ℂ :=
  {v | ∃ x : opensInProof g, (∀ i, (N.natDegreeIdentity i).1 x = w₀ i) ∧ y.1 x = v}

open Classical in
def CoeffAlgebraicIndependentExpIhzData.opensToFinset {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (y : subalgebraOpens g) (j : ℕ)
    (w₀ : arithmeticAbelianHeights_4 g → ℂ) : ℂ :=
  if hf : (N.opensInProof_5 y w₀).Finite then hf.toFinset.val.esymm j else 0

private theorem subalgebraMembership_37 {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (i : arithmeticAbelianHeights_4 g) :
    N.natDegreeIdentity i ∈ subalgebraInProof_40 g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (expMembership_3 M a)) _

private theorem mvPolynomialMemSubalgebra_5 {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (p : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) :
    MvPolynomial.aeval N.natDegreeIdentity p ∈ subalgebraInProof_40 g M :=
  Algebra.adjoin_le (Set.range_subset_iff.2 (subalgebraMembership_37 N))
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

private theorem eval₂_mem {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (P : Polynomial (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ))
    {F : subalgebraOpens g} (hF : F ∈ subalgebraInProof_40 g M) :
    P.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom F ∈ subalgebraInProof_40 g M := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (mvPolynomialMemSubalgebra_5 N _) (Subalgebra.pow_mem _ hF n)

private theorem mvPolynomialIdentity_640 {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (p : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ)
    (x : opensInProof g) : (MvPolynomial.aeval N.natDegreeIdentity p).1 x = MvPolynomial.eval (fun i => (N.natDegreeIdentity i).1 x) p := by
  change subalgebraInProof_12.valueImpl x (MvPolynomial.aeval N.natDegreeIdentity p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem evalEqMvPolynomial_20 {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (P : Polynomial (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ))
    (F : subalgebraOpens g) (x : opensInProof g) :
    (P.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom F).1 x =
      (P.map (MvPolynomial.eval fun i => (N.natDegreeIdentity i).1 x)).eval (F.1 x) := by
  have h : (subalgebraInProof_12.valueImpl x).toRingHom.comp (MvPolynomial.aeval N.natDegreeIdentity).toRingHom =
      MvPolynomial.eval fun i => (N.natDegreeIdentity i).1 x := RingHom.ext fun p => mvPolynomialIdentity_640 N p x
  change (subalgebraInProof_12.valueImpl x).toRingHom _ = _
  rw [Polynomial.hom_eval₂, h, Polynomial.eval_map]
  rfl

private theorem exists_eval₂_eq_zero {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) {F : subalgebraOpens g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.natDegreeIdentity)) F) :
    ∃ P : Polynomial (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom F = 0 := by
  obtain ⟨p, hp, hpF⟩ := hF
  have hind : AlgebraicIndependent ℂ N.natDegreeIdentity := N.algebraicIndependent_3
  let e := hind.aevalEquiv
  refine ⟨p.map e.symm.toAlgHom.toRingHom, fun h => hp (Polynomial.map_injective _ e.symm.injective
    (h.trans (Polynomial.map_zero _).symm)), ?_⟩
  have he : (MvPolynomial.aeval N.natDegreeIdentity).toRingHom.comp e.symm.toAlgHom.toRingHom =
      algebraMap (Algebra.adjoin ℂ (Set.range N.natDegreeIdentity)) (subalgebraOpens g) := by
    refine RingHom.ext fun a => ?_
    have := hind.algebraMap_aevalEquiv (e.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rw [Polynomial.eval₂_map, he, ← Polynomial.aeval_def, hpF]

private theorem valueNeZero_285 {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) {F : subalgebraOpens g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.natDegreeIdentity)) F) (hF0 : F ≠ 0) :
    ∃ q : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ, q ≠ 0 ∧
      ∀ x : opensInProof g, MvPolynomial.eval (fun i => (N.natDegreeIdentity i).1 x) q ≠ 0 → F.1 x ≠ 0 := by
  obtain ⟨P, hP, overInProof_24⟩ := exists_eval₂_eq_zero N hF
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  rw [map_zero, sub_zero] at hPQ hQ
  have hQF : Q.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom F = 0 := by
    rw [hPQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at overInProof_24
    exact (mul_eq_zero.1 overInProof_24).resolve_left (pow_ne_zero _ hF0)
  refine ⟨Q.coeff 0, fun h => hQ (Polynomial.X_dvd_iff.2 h), fun x hx hstalk => hx ?_⟩
  have h := evalEqMvPolynomial_20 N Q F x
  rw [hQF, hstalk, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h.symm

private theorem pNeEval_7 {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) {F : subalgebraOpens g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.natDegreeIdentity)) F) :
    ∃ P : Polynomial (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom F = 0 ∧
      P.derivative.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom F ≠ 0 := by
  classical
  have hex : ∃ n, ∃ P : Polynomial (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom F = 0 ∧ P.natDegree = n := by
    obtain ⟨P, hP, overInProof_24⟩ := exists_eval₂_eq_zero N hF
    exact ⟨_, P, hP, overInProof_24, rfl⟩
  obtain ⟨P, hP, overInProof_24, hSumMemRange⟩ := Nat.find_spec hex
  refine ⟨P, hP, overInProof_24, fun hD => ?_⟩
  by_cases hd : P.natDegree = 0
  · have hinj : Function.Injective (MvPolynomial.aeval N.natDegreeIdentity) := N.algebraicIndependent_3
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at overInProof_24
    have h0 : P.coeff 0 = 0 := hinj (overInProof_24.trans (map_zero _).symm)
    exact hP (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])
  · have h1 := Nat.find_min' hex ⟨P.derivative, Polynomial.derivative_ne_zero.2 hd, hD, rfl⟩
    have h2 := Polynomial.natDegree_derivative_lt hd
    omega

private theorem mvPolynomialIdentity_9 (D : Derivation ℂ (subalgebraOpens g) (subalgebraOpens g)) (f : arithmeticAbelianHeights_4 g → subalgebraOpens g)
    (P : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem evalEqDerivative_7 {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (D : Derivation ℂ (subalgebraOpens g) (subalgebraOpens g))
    (P : Polynomial (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ)) (z : subalgebraOpens g) :
    D (P.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom z) =
      P.derivative.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom z * D z +
        ∑ i, (P.sum fun n a => z ^ n * MvPolynomial.aeval N.natDegreeIdentity (MvPolynomial.pderiv i a)) * D (N.natDegreeIdentity i) := by
  have hderImpl : P.derivative.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom z =
      P.sum fun n a => MvPolynomial.aeval N.natDegreeIdentity a * n * z ^ (n - 1) := by
    rw [Polynomial.derivative_apply, Polynomial.eval₂_sum]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  rw [hderImpl, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.leibniz,
    Derivation.leibniz_pow, mvPolynomialIdentity_9, smul_eq_mul, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem subalgebraNeZero_3 {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M)
    (halg : ∀ F ∈ subalgebraInProof_40 g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.natDegreeIdentity)) F) (f : Frame g M)
    (hf : subalgebraOpens_3 M f ≠ 0) : ∃ q : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ, q ≠ 0 ∧
      ∀ x : opensInProof g, MvPolynomial.eval (fun i => (N.natDegreeIdentity i).1 x) q ≠ 0 → (subalgebraInProof_12.matrixDependent N.natDegreeIdentity).1 x ≠ 0 := by
  have hθ : ∀ s, expInProof_5 M (f s) ∈ subalgebraInProof_40 g M := fun s => Algebra.subset_adjoin (expMembership_3 M _)
  choose P _ hPz hNatDegreeLeN using fun s => pNeEval_7 N (halg _ (hθ s))
  choose q hq0Impl hq using fun s => valueNeZero_285 N (halg _ (eval₂_mem N (P s).derivative (hθ s))) (hNatDegreeLeN s)
  obtain ⟨q₀, hBotDistinct, hq₀⟩ := valueNeZero_285 N (halg _ (Algebra.subset_adjoin (subalgebraOpensMembership M f))) hf
  refine ⟨q₀ * ∏ s, q s, mul_ne_zero hBotDistinct (Finset.prod_ne_zero_iff.2 fun s _ => hq0Impl s), fun x hx hJImpl => ?_⟩
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  let e : arithmeticAbelianHeights_4 g → subalgebraOpens g := fun s => (P s).derivative.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom (expInProof_5 M (f s))
  let c : Matrix (arithmeticAbelianHeights_4 g) (arithmeticAbelianHeights_4 g) (subalgebraOpens g) := Matrix.of fun s i =>
    -((P s).sum fun n a => expInProof_5 M (f s) ^ n * MvPolynomial.aeval N.natDegreeIdentity (MvPolynomial.pderiv i a))
  have hmat : Matrix.diagonal e * Matrix.of (fun s t => subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M (f s))) =
      c * Matrix.of (fun i t => subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (N.natDegreeIdentity i)) := by
    refine Matrix.ext fun s t => ?_
    have h := evalEqDerivative_7 N (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1)) (P s) (expInProof_5 M (f s))
    rw [hPz s, map_zero] at h
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.of_apply, c, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h.symm
  have hvImpl := congrArg (subalgebraInProof_12.valueImpl x) (congrArg Matrix.det hmat)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul, map_prod] at hvImpl
  change _ * (subalgebraInProof_12.matrixDependent fun s => expInProof_5 M (f s)).1 x = _ * (subalgebraInProof_12.matrixDependent N.natDegreeIdentity).1 x at hvImpl
  rw [hJImpl, mul_zero, mul_eq_zero, Finset.prod_eq_zero_iff] at hvImpl
  rcases hvImpl with ⟨s, -, hs⟩ | hAevalIdentity_30
  · exact hq s x (hx.2 s (Finset.mem_univ s)) hs
  · apply hq₀ x hx.1
    change subalgebraInProof_12.valueImpl x (subalgebraOpens_5 fun s => expInProof_5 M (f s)) = 0
    rw [subalgebraOpens_5, map_smul, map_mul]
    change _ • (_ * (subalgebraInProof_12.matrixDependent fun s => expInProof_5 M (f s)).1 x) = 0
    rw [hAevalIdentity_30, mul_zero, smul_zero]

private theorem subalgebraOpensNeZero_3 {M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    ∃ f : Frame g M, subalgebraOpens_3 M f ≠ 0 := by
  obtain ⟨K, -, hK⟩ := matrixPos_4 g hL.matrixPosDef_2
  obtain ⟨C, hC, hMulEqMulLeMulOfNonnegRight⟩ := hK M hL.aIdentity hL.factorialCondition
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.infInProof_2 le_rfl (matrixInProof_117 t) ht
  have hpos := lt_of_lt_of_le (mul_pos hC (Real.exp_pos _)) (hMulEqMulLeMulOfNonnegRight _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, genFinsuppMembership M (Γ.act (matrixInProof_117 t)) f ≠ 0 := by
    by_contra! H
    rw [show genFinsuppMembership M (Γ.act (matrixInProof_117 t)) = 0 from funext H, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hκ⟩ := matrixIdentity_48 hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h1 := subalgebraOpensEqMatrix M f x
  rw [h0, hκ, hx, one_pow, one_mul] at h1
  exact h1.symm

private theorem valueNeZero_178 (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∃ f : Frame g M, subalgebraOpens_3 M f ≠ 0 := by
  obtain ⟨c, M₀, hL⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM hM0Impl h4 => subalgebraOpensNeZero_3 (hL M hM hM0Impl h4)⟩

theorem CoeffAlgebraicIndependentExpIhzData.toFinsetEqDifferentiableOn {M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    ∀ (N : CoeffAlgebraicIndependentExpIhzData g M) (y : subalgebraOpens g), y ∈ subalgebraInProof_40 g M →
      ∃ (δ : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.opensInProof_5 y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.opensToFinset y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.opensToFinset y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  intro N y hy
  have halg : ∀ F ∈ subalgebraInProof_40 g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.natDegreeIdentity)) F :=
    fun F hF => CoeffAlgebraicIndependentExpIhzData.fMemSubalgebra hL N F hF
  obtain ⟨δ₀, hδ₀, hprop⟩ := CoeffAlgebraicIndependentExpIhzData.strictMonoMemSubalgebra_2 hL N
  obtain ⟨C, D, hCD⟩ := CoeffAlgebraicIndependentExpIhzData.opensLeNorm_2 hL N y hy
  obtain ⟨f, hf⟩ := subalgebraOpensNeZero_3 hL
  obtain ⟨idealSpanIdentity_8, hExistsEval, realInProof_60⟩ := subalgebraNeZero_3 N halg f hf
  obtain ⟨P, hP0, hAlgebraicNumbersDivisibility, hNatDegreeLeN⟩ := pNeEval_7 N (halg y hy)
  obtain ⟨fderivGt, hqd0, hNatDegreeStrictBound⟩ := valueNeZero_285 N (halg _ (eval₂_mem N P.derivative hy)) hNatDegreeLeN
  have hδ : δ₀ * P.leadingCoeff * fderivGt * idealSpanIdentity_8 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hδ₀ (Polynomial.leadingCoeff_ne_zero.2 hP0)) hqd0) hExistsEval
  have hUf : ∀ w₀ : arithmeticAbelianHeights_4 g → ℂ, MvPolynomial.eval w₀ (δ₀ * P.leadingCoeff * fderivGt * idealSpanIdentity_8) ≠ 0 →
      MvPolynomial.eval w₀ δ₀ ≠ 0 ∧ MvPolynomial.eval w₀ P.leadingCoeff ≠ 0 ∧
        MvPolynomial.eval w₀ fderivGt ≠ 0 ∧ MvPolynomial.eval w₀ idealSpanIdentity_8 ≠ 0 := by
    intro w₀ hw₀
    simp only [map_mul, mul_ne_zero_iff] at hw₀
    exact ⟨hw₀.1.1.1, hw₀.1.1.2, hw₀.1.2, hw₀.2⟩
  have hadmissible : ∀ w₀, N.opensInProof_5 y w₀ = arithmeticAbelianHeights_193 (fun x i => (N.natDegreeIdentity i).1 x) y.1 w₀ := fun w₀ =>
    Set.ext fun v => by simp only [CoeffAlgebraicIndependentExpIhzData.opensInProof_5, arithmeticAbelianHeights_193, Set.mem_ofPred_eq, funext_iff]
  have hU := mvPolynomialDistinct_13 hδ
  obtain ⟨K, hK, hdiff⟩ := existsToFinsetCard (fun x i => (N.natDegreeIdentity i).1 x) y.1
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) hU.isPreconnected hU.nonempty P
    (fun x => by rw [← evalEqMvPolynomial_20 N P y x, hAlgebraicNumbersDivisibility]; rfl)
    (fun w₀ hw₀ h0 => (hUf w₀ hw₀).2.1 (by simpa [Polynomial.coeff_map] using congrArg (·.coeff P.natDegree) h0))
    (fun x hx => by rw [Polynomial.derivative_map, ← evalEqMvPolynomial_20 N P.derivative y x]; exact hNatDegreeStrictBound x (hUf _ hx).2.2.1)
    (fun x hx => by
      obtain ⟨r, ψ, hr, differentiableOnInProof_13, finsuppSingle_54, hψ⟩ := subalgebraInProof_12.differentiableOnEqMetric N.natDegreeIdentity x (realInProof_60 x (hUf _ hx).2.2.2)
      refine ⟨r, hr, fun v => subalgebraInProof_12.castSuccEqLast y (ψ v), fun v hvImpl =>
        (subalgebraInProof_12.differentiableAtSubalgebra y (hψ v hvImpl).1).comp_differentiableWithinAt v (differentiableOnInProof_13 v hvImpl), ?_, ?_⟩
      · change subalgebraInProof_12.castSuccEqLast y (ψ fun i => (N.natDegreeIdentity i).1 x) = y.1 x
        rw [finsuppSingle_54]
        exact subalgebraInProof_12.subalgebraIdentity y x
      · intro u hu
        obtain ⟨hu', hIsUnitEqMatrix⟩ := hψ u hu
        exact ⟨⟨ψ u, hu'⟩, funext hIsUnitEqMatrix, (subalgebraInProof_12.subalgebraIdentity y ⟨ψ u, hu'⟩).symm⟩)
    (fun w₀ hw₀ s hs => by
      obtain ⟨x₀, φ, hφ, hF⟩ := hprop w₀ (hUf w₀ hw₀).1 s hs
      exact ⟨x₀, funext fun i => tendsto_nhds_unique (hF _ (subalgebraMembership_37 N i))
        ((tendsto_pi_nhds.1 hs i).comp hφ.tendsto_atTop), φ, hφ, hF y hy⟩)
  have hfin : ∀ w₀, (arithmeticAbelianHeights_193 (fun x i => (N.natDegreeIdentity i).1 x) y.1 w₀).Finite → (N.opensInProof_5 y w₀).Finite :=
    fun w₀ hf => by rw [hadmissible]; exact hf
  have htf : ∀ w₀ (h1 : (N.opensInProof_5 y w₀).Finite) (hf : (arithmeticAbelianHeights_193 (fun x i => (N.natDegreeIdentity i).1 x) y.1 w₀).Finite),
      h1.toFinset = hf.toFinset := fun w₀ h1 hf => Finset.ext fun v => by
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, hadmissible]
  refine ⟨_, K, hδ, fun w₀ hw₀ => ?_, fun j => hdiff j _ fun w₁ _ hf => ?_, fun j => ?_⟩
  · obtain ⟨hf, hc⟩ := hK w₀ hw₀
    exact ⟨hfin w₀ hf, by rw [htf _ _ hf, hc]⟩
  · rw [CoeffAlgebraicIndependentExpIhzData.opensToFinset, dite_eq_left (hfin w₁ hf), htf _ _ hf]
  · refine ⟨K.choose j * max C 0 ^ j, D * j, fun w₀ hw₀ => ?_⟩
    obtain ⟨hf, hc⟩ := hK w₀ hw₀
    rw [CoeffAlgebraicIndependentExpIhzData.opensToFinset, dite_eq_left (hfin w₀ hf), htf _ _ hf]
    have hb : ∀ v ∈ hf.toFinset, ‖v‖ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
      intro v hvImpl
      rw [Set.Finite.mem_toFinset] at hvImpl
      obtain ⟨x, hx, rfl⟩ := hvImpl
      calc ‖y.1 x‖ ≤ C * (1 + ‖fun i => (N.natDegreeIdentity i).1 x‖) ^ D := hCD x
        _ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
          rw [show (fun i => (N.natDegreeIdentity i).1 x) = w₀ from hx]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc _ ≤ (hf.toFinset.card.choose j : ℝ) * (max C 0 * (1 + ‖w₀‖) ^ D) ^ j := univLeCard_2 _ j hb
      _ = _ := by rw [hc, mul_pow, ← pow_mul, mul_assoc]

theorem CoeffAlgebraicIndependentExpIhzData.toFinsetEqDifferentiableOn_2 (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : CoeffAlgebraicIndependentExpIhzData g M) (y : subalgebraOpens g), y ∈ subalgebraInProof_40 g M →
      ∃ (δ : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.opensInProof_5 y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.opensToFinset y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.opensToFinset y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  obtain ⟨c, M₀, hL⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM hM0Impl h4 => CoeffAlgebraicIndependentExpIhzData.toFinsetEqDifferentiableOn (hL M hM hM0Impl h4)⟩

end Arithmetic.AbelianHeights
