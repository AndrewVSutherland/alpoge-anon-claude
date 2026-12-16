module
public import P.ThetaIntegralModels.SiegelModularForms.IsAlgebraicIntermediateField
public import P.ThetaIntegralModels.SiegelModularForms.NormLeOfComplex
public import P.ThetaIntegralModels.SiegelModularForms.EquivPerm
public import P.ThetaIntegralModels.SiegelModularForms.Subfield
import P.ThetaIntegralModels.ThetaConstants.NormLeExp
import P.ThetaIntegralModels.ThetaConstants.ValueNeZero
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

open Filter Topology

private theorem aevalModularForm {σ : Type} (v : σ → subalgebraOpens g) (P : MvPolynomial σ ℂ) (x : opensInProof g) :
    (MvPolynomial.aeval v P).1 x = MvPolynomial.eval (fun i => (v i).1 x) P := by
  change subalgebraInProof_12.valueImpl x (MvPolynomial.aeval v P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem prodIdentity_113 {ι : Type} (s : Finset ι) (F : ι → subalgebraOpens g) (x : opensInProof g) :
    (∏ i ∈ s, F i).1 x = ∏ i ∈ s, (F i).1 x :=
  map_prod (subalgebraInProof_12.valueImpl x) F s

private theorem unfoldSubalgebra_2 {M : ℕ} (hM : 0 < M) {F : subalgebraOpens g}
    (hF : F ∈ subalgebraInProof_40 g M) : LeRflOpensCondition ⊤ M F := by
  unfold subalgebraInProof_40 at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact (subfieldInProof_55 hM (sInfLeSubsetAdjoinLe g M hF)).mono le_top
  | algebraMap r => exact algebraMapSubalgebraOpens_4 M (Subfield.mem_top r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

private theorem LeRflOpensCondition.powNeZeroCastNeZeroEq {L : Subfield ℂ} {M : ℕ} (hM : M ≠ 0) {F : subalgebraOpens g}
    (hF : LeRflOpensCondition L M F) {x y : opensInProof g} (h0 : y.1 none = x.1 none)
    (hs : ∀ p, ∃ n : ℤ, y.1 (some p) = x.1 (some p) + n * (M : ℂ) ^ 2) : F.1 y = F.1 x := by
  obtain ⟨ι, d, m, a, -, -, -, hF⟩ := hF
  choose n hn using hs
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have ht : ∀ i, expInProof_22 M (d i) (m i) y.1 = expInProof_22 M (d i) (m i) x.1 := by
    intro i
    have hsum : ∑ p, (m i p : ℂ) * y.1 (some p) / (M : ℂ) ^ 2 =
        ∑ p, (m i p : ℂ) * x.1 (some p) / (M : ℂ) ^ 2 + ((∑ p, m i p * n p : ℤ) : ℂ) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hn p]
      field_simp
    rw [expInProof_22, expInProof_22, h0, hsum, mul_add, exp_add,
      mul_comm (2 * (Real.pi : ℂ) * I) ((∑ p, m i p * n p : ℤ) : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have h1 := (hF y).1
  simp only [ht] at h1
  exact h1.unique (hF x).1

private theorem ContDiffOnContDiffOnOpensPermData.preimageEqF_3 {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) {F : subalgebraOpens g}
    (hF : F ∈ subalgebraInProof_40 g M) : ∃ G ∈ subalgebraInProof_40 g M, Γ.preimageImpl G = F := by
  unfold subalgebraInProof_40 at hF ⊢
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨S, hS, modMonomialInProof⟩ := preimageEqF hF
    obtain ⟨G, hG, errInProof_15⟩ := modMonomialInProof Γ
    exact ⟨G, Algebra.subset_adjoin (hS G hG), errInProof_15⟩
  | algebraMap r => exact ⟨algebraMap ℂ (subalgebraOpens g) r, Subalgebra.algebraMap_mem _ r, Γ.preimageImpl.commutes r⟩
  | add F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' + G', add_mem hF' hG', map_add _ _ _⟩
  | mul F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' * G', mul_mem hF' hG', map_mul _ _ _⟩

private theorem ContDiffOnContDiffOnOpensPermData.preimageIdentity_8 {M : ℕ} (hM : 0 < M) {Γ Γ' : ContDiffOnContDiffOnOpensPermData g M}
    (h : Γ.equivPerm_13 = Γ'.equivPerm_13) {F : subalgebraOpens g} (hF : F ∈ subalgebraInProof_40 g M) :
    Γ.preimageImpl F = Γ'.preimageImpl F := by
  have hle : subalgebraInProof_40 g M ≤ Γ.preimageImpl.equalizer Γ'.preimageImpl :=
    Algebra.adjoin_le fun G hG => (AlgHom.mem_equalizer _ _ _).2 (Γ.preimageIdentity hM h hG)
  exact (AlgHom.mem_equalizer _ _ _).1 (hle hF)

private theorem normEqOne_19 (M : ℕ) : ‖expInProof_7 M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [expInProof_7, h, norm_exp_ofReal_mul_I]

private theorem expEqAct {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) (x : opensInProof g) (a : CharZeroDerivationRankGermData g M) :
    ‖(expInProof_5 M a).1 x‖ = ‖Γ.map x.1 none‖ * ‖expInProof M (Γ.act (matrixInProof_68 x.1)) (Γ.perm a)‖ := by
  have h := congrArg (fun H : subalgebraOpens g => H.1 x) (Γ.expEqExponent a)
  change (expInProof_5 M a).1 x = expInProof_7 M ^ Γ.exponent a * (expInProof_5 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
    at h
  rw [h, expEqMatrix, norm_mul, norm_mul, norm_pow, normEqOne_19, one_pow, one_mul]
  change ‖Γ.map x.1 none‖ * ‖expInProof M (matrixInProof_68 (Γ.map x.1)) (Γ.perm a)‖ = _
  rw [Γ.hMatrixEqAct x]

private theorem matrixIdentity_1004 {x y : arithmeticAbelianHeights_4 g → ℂ} (h : ∀ p, (y (some p)).im = (x (some p)).im) :
    (matrixInProof_68 y).map Complex.im = (matrixInProof_68 x).map Complex.im := by
  ext i j
  simp only [Matrix.map_apply, matrixInProof_68, matrixEqAdd_10]
  split_ifs <;> simp [h]

private theorem matrixDiteEqLeft (v : arithmeticAbelianHeights_4 g → ℂ) (p : arithmeticAbelianHeights g) :
    |(v (some p)).im| ≤ |(matrixInProof_68 v p.1.1 p.1.2).im| := by
  rw [matrixInProof_68, matrixEqAdd_10, dite_eq_left p.2]
  split_ifs with h
  · have hp : (⟨(p.1.2, p.1.1), h⟩ : arithmeticAbelianHeights g) = p :=
      Subtype.ext (Prod.ext (le_antisymm h p.2) (le_antisymm h p.2).symm)
    rw [hp, Complex.add_im, ← two_mul, abs_mul, abs_two]
    linarith [abs_nonneg (v (some p)).im]
  · simp

private theorem matrixBound_274 {c : ℝ} (hc : 0 < c) {v : arithmeticAbelianHeights_4 g → ℂ} (hvImpl : SiegelCondition c (matrixInProof_68 v))
    (p : arithmeticAbelianHeights g) : |(v (some p)).im| ≤ hermiteInProof (matrixInProof_68 v) / c := by
  rw [le_div_iff₀ hc]
  calc |(v (some p)).im| * c ≤ |(matrixInProof_68 v p.1.1 p.1.2).im| * c :=
        mul_le_mul_of_nonneg_right (matrixDiteEqLeft v p) hc.le
    _ = c * |(matrixInProof_68 v p.1.1 p.1.2).im| := mul_comm _ _
    _ ≤ (matrixInProof_68 v p.1.1 p.1.1).im := hvImpl.2.2.2 _ _
    _ ≤ hermiteInProof (matrixInProof_68 v) := Finset.single_le_sum (f := fun j => (matrixInProof_68 v j j).im)
        (fun j _ => hc.le.trans (hvImpl.2.2.1 j)) (Finset.mem_univ _)

private def matrixInProof_728 (c : ℝ) : Set (arithmeticAbelianHeights_4 g → ℂ) :=
  {y | (∀ v : Fin g → ℝ, c * ∑ j, (matrixInProof_68 y).map Complex.im j j * v j ^ 2 ≤
      v ⬝ᵥ (matrixInProof_68 y).map Complex.im *ᵥ v) ∧ ∀ j, c ≤ (matrixInProof_68 y).map Complex.im j j}

private theorem matrixGt_70 (i j : Fin g) :
    Continuous fun y : arithmeticAbelianHeights_4 g → ℂ => matrixInProof_68 y i j := by
  simp only [matrixInProof_68, matrixInProof_117, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem isClosedMatrix_3 (c : ℝ) : IsClosed (matrixInProof_728 (g := g) c) := by
  simp only [matrixInProof_728, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_le ?_ ?_).inter
    (isClosed_iInter fun j => isClosed_le continuous_const ?_)
  · simp only [Matrix.map_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_im.comp (matrixGt_70 j j)).mul continuous_const)
  · have he : (fun y : arithmeticAbelianHeights_4 g → ℂ => v ⬝ᵥ (matrixInProof_68 y).map Complex.im *ᵥ v) =
        fun y => ∑ p, (y (some p)).im * (2 * (v p.1.1 * v p.1.2)) :=
      funext fun y => matrixEqSum_14 _ v
    rw [he]
    fun_prop
  · exact Complex.continuous_im.comp (matrixGt_70 j j)

private theorem siegelMatrix_8 {c : ℝ} (hc : 0 < c) {y : arithmeticAbelianHeights_4 g → ℂ} (hy : y ∈ matrixInProof_728 c) :
    SiegelImpl (matrixInProof_68 y) := by
  refine (sumPos _).2 fun v hvImpl => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hvImpl
  have hpos : 0 < ∑ i, v i ^ 2 := lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))) (Finset.single_le_sum
    (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have h1 : c * ∑ i, v i ^ 2 ≤ ∑ i, (matrixInProof_68 y).map Complex.im i i * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy.2 i) (sq_nonneg _)
  have h2 : 0 < v ⬝ᵥ (matrixInProof_68 y).map Complex.im *ᵥ v :=
    (mul_pos hc (mul_pos hc hpos)).trans_le ((mul_le_mul_of_nonneg_left h1 hc.le).trans (hy.1 v))
  exact h2.trans_eq (matrixEqSum_14 _ v)

private def elimInProof_165 (M : ℕ) (v : arithmeticAbelianHeights_4 g → ℂ) : arithmeticAbelianHeights_4 g → ℂ :=
  fun o => o.elim (v none) fun p => v (some p) - ((⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 : ℝ) : ℂ)

private theorem elimIdentity_105 (M : ℕ) (v : arithmeticAbelianHeights_4 g → ℂ) (p : arithmeticAbelianHeights g) :
    (elimInProof_165 M v (some p)).im = (v (some p)).im := by
  simp only [elimInProof_165, Option.elim_some, Complex.sub_im, Complex.ofReal_im, sub_zero]

private theorem elimEqPow (M : ℕ) (v : arithmeticAbelianHeights_4 g → ℂ) (p : arithmeticAbelianHeights g) :
    ∃ n : ℤ, elimInProof_165 M v (some p) = v (some p) + n * (M : ℂ) ^ 2 :=
  ⟨-⌊(v (some p)).re / (M : ℝ) ^ 2⌋, by simp only [elimInProof_165, Option.elim_some]; push_cast; ring⟩

private theorem elimMulLeMulOfNonnegRight {M : ℕ} (hM : 0 < M) (v : arithmeticAbelianHeights_4 g → ℂ) (p : arithmeticAbelianHeights g) :
    |(elimInProof_165 M v (some p)).re| ≤ (M : ℝ) ^ 2 := by
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((v (some p)).re / (M : ℝ) ^ 2)) hP.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((v (some p)).re / (M : ℝ) ^ 2)) hP
  have e : (v (some p)).re / (M : ℝ) ^ 2 * (M : ℝ) ^ 2 = (v (some p)).re := div_mul_cancel₀ _ hP.ne'
  have hreImpl : (elimInProof_165 M v (some p)).re =
      (v (some p)).re - ⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 := by
    simp only [elimInProof_165, Option.elim_some, Complex.sub_re, Complex.ofReal_re]
  rw [hreImpl, abs_le]
  constructor <;> nlinarith

private theorem elimMemOpens (M : ℕ) {v : arithmeticAbelianHeights_4 g → ℂ} (hvImpl : v ∈ opensInProof g) :
    elimInProof_165 M v ∈ opensInProof g := by
  have hv' : SiegelImpl (matrixInProof_68 v) := hvImpl
  change SiegelImpl (matrixInProof_68 (elimInProof_165 M v))
  exact ⟨matrixIsSymm_4 _, by rw [matrixIdentity_1004 (elimIdentity_105 M v)]; exact hv'.2⟩

private theorem atTopPos_3 {e : ℕ → ℕ → ℂ} {u : ℕ → ℂ} {E : ℕ → ℂ} {d : ℕ}
    (hrel : ∀ n, ∑ j ∈ Finset.range (d + 1), e n j * u n ^ j = 0)
    (he : ∀ j, Tendsto (fun n => e n j) atTop (𝓝 (E j))) (hE : E 0 ≠ 0) {R : ℝ}
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ R) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L ≤ ‖u n‖ := by
  set R' := max R 0
  set K := ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j + 1
  have hR' : 0 ≤ R' := le_max_right _ _
  have hK0 : 0 < K := by positivity
  have hE0 : 0 < ‖E 0‖ := norm_pos_iff.2 hE
  refine ⟨‖E 0‖ / 2 / K, by positivity, ?_⟩
  have hb : ∀ᶠ n in atTop, ∀ j ∈ Finset.range d, ‖e n (j + 1)‖ ≤ ‖E (j + 1)‖ + 1 :=
    (eventually_all_finset _).2 fun j _ =>
      ((he (j + 1)).norm.eventually_lt_const (lt_add_one _)).mono fun n h => h.le
  have h0 : ∀ᶠ n in atTop, ‖E 0‖ / 2 < ‖e n 0‖ := (he 0).norm.eventually_const_lt (by linarith)
  filter_upwards [hu, hb, h0] with n hunImpl hbnImpl swapApplyDef
  have hsplit := hrel n
  rw [Finset.sum_range_succ', pow_zero, mul_one] at hsplit
  have heq : e n 0 = -(u n * ∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j) := by
    rw [Finset.mul_sum, eq_neg_iff_add_eq_zero, add_comm, ← hsplit]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ ≤ K := by
    calc _ ≤ ∑ j ∈ Finset.range d, ‖e n (j + 1)‖ * ‖u n‖ ^ j :=
          (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul, norm_pow]))
      _ ≤ ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j :=
          Finset.sum_le_sum fun j hj => mul_le_mul (hbnImpl j hj)
            (pow_le_pow_left₀ (norm_nonneg _) (hunImpl.trans (le_max_left _ _)) j) (by positivity) (by positivity)
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  rw [div_le_iff₀ hK0]
  calc ‖E 0‖ / 2 ≤ ‖e n 0‖ := swapApplyDef.le
    _ = ‖u n‖ * ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ := by rw [heq, norm_neg, norm_mul]
    _ ≤ ‖u n‖ * K := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)


theorem CoeffAlgebraicIndependentExpIhzData.strictMonoMemSubalgebra_2 {M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    ∀ N : CoeffAlgebraicIndependentExpIhzData g M, ∃ δ₀ : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : arithmeticAbelianHeights_4 g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → opensInProof g,
        Filter.Tendsto (fun k i => (N.natDegreeIdentity i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : opensInProof g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ subalgebraInProof_40 g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  have hc := hL.matrixPosDef_2
  have hM0Impl := hL.aIdentity
  have h4 := hL.mDivisibility
  have hred : MatrixSiegelCondition_53 g M c := hL.infInProof_2 le_rfl
  have hdom := normBoundInProof_28 hM0Impl hL.factorialCondition
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 / 2 := ⟨_, rfl⟩
  have hPowerSeriesDistinct_2 : 0 < c₀ := by rw [hc₀]; norm_num
  have halg := CoeffAlgebraicIndependentExpIhzData.fMemSubalgebra hL
  obtain ⟨MvPolynomialTotalDegreeCondition, c', hc', htrImpl⟩ := normLeExp_13 g hc
  intro N
  obtain ⟨t₀, ht₀⟩ := siegelMatrix (g := g)
  obtain ⟨σ₀, hValuationGt, hPerm_4⟩ := valueNeZero_158 hM0Impl h4 ht₀
  obtain ⟨χ, hχ⟩ : ∃ χ : subalgebraOpens g, χ = ∏ s, expInProof_5 M (σ₀ s) := ⟨_, rfl⟩
  have hValueEqZero_20 : χ ≠ 0 := by
    obtain ⟨x₁, hx₁, hκ⟩ := matrixIdentity_48 ht₀ 1
    intro h0
    have h1 : χ.1 x₁ = expInProof_27 M (matrixInProof_117 t₀) σ₀ := by
      rw [hχ, prodIdentity_113, expInProof_27]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [expEqMatrix, hκ, hx₁, one_mul]
    rw [h0] at h1
    exact hPerm_4 h1.symm
  have hDerivationEqAlgebraMap : χ ∈ subalgebraInProof_40 g M :=
    hχ ▸ prod_mem fun s _ => Algebra.subset_adjoin (expMembership_3 M (σ₀ s))
  obtain ⟨q, hq0Impl, hq⟩ := (halg N χ hDerivationEqAlgebraMap).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hValueEqZero_20)
  have hP : ∀ j, ∃ P : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ, MvPolynomial.aeval N.natDegreeIdentity P = (q.coeff j : subalgebraOpens g) := by
    intro j
    exact (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval ℂ N.natDegreeIdentity).le (q.coeff j).2)
  choose P hP using hP
  refine ⟨P 0, fun h0 => hq0Impl (Subtype.ext ?_), fun w₀ hw₀ x hx => ?_⟩
  · rw [← hP 0, h0, map_zero]
    rfl
  have hrel : ∀ n, ∑ j ∈ Finset.range (q.natDegree + 1),
      MvPolynomial.eval (fun i => (N.natDegreeIdentity i).1 (x n)) (P j) * χ.1 (x n) ^ j = 0 := by
    intro n
    have h1 : subalgebraInProof_12.valueImpl (x n) (Polynomial.aeval χ q) = 0 := by rw [hq, map_zero]
    rw [Polynomial.aeval_eq_sum_range, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow, ← hP j]
    change _ = (MvPolynomial.aeval N.natDegreeIdentity (P j)).1 (x n) * χ.1 (x n) ^ j
    rw [aevalModularForm]
  have he : ∀ j, Tendsto (fun n => MvPolynomial.eval (fun i => (N.natDegreeIdentity i).1 (x n)) (P j)) atTop
      (𝓝 (MvPolynomial.eval w₀ (P j))) := fun j => ((MvPolynomial.continuous_eval (P j)).tendsto w₀).comp hx
  obtain ⟨naturalInProof_72, dvdMulLeft⟩ := N.opensGtExp
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max naturalInProof_72 0 * (‖w₀‖ + 1) := ⟨_, rfl⟩
  have hA0Impl : 0 ≤ A := hA ▸ mul_nonneg (le_max_right _ _) (by positivity)
  have hθ : ∀ᶠ n in atTop, ‖fun a => (expInProof_5 M a).1 (x n)‖ ≤ A :=
    (hx.norm.eventually_lt_const (lt_add_one _)).mono fun n hn => hA ▸
      (dvdMulLeft (x n)).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hn.le (le_max_right _ _)))
  have hOpens : ∀ y : opensInProof g,
      ‖χ.1 y‖ ≤ ‖fun a => (expInProof_5 M a).1 y‖ ^ Fintype.card (CharZeroDerivationRankGermData g 2) := by
    intro y
    rw [hχ, prodIdentity_113, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ =>
      norm_le_pi_norm (fun a => (expInProof_5 M a).1 y) (σ₀ s)
  obtain ⟨L, hL, hOneLeLog_2⟩ := atTopPos_3 (e := fun n j => MvPolynomial.eval (fun i => (N.natDegreeIdentity i).1 (x n)) (P j))
    (u := fun n => χ.1 (x n)) (E := fun j => MvPolynomial.eval w₀ (P j)) hrel he hw₀
    (hθ.mono fun n hn => (hOpens (x n)).trans (pow_le_pow_left₀ (norm_nonneg _) hn _))
  choose imageUniv_3 hMulEqLog_3 using fun n => hred _ (x n).2
  have hSn : ∀ n, SiegelCondition c (matrixInProof_68 ((imageUniv_3 n).map (x n).1)) := fun n => by
    rw [(imageUniv_3 n).hMatrixEqAct (x n)]
    exact hMulEqLog_3 n
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (A / c₀) ^ Fintype.card (CharZeroDerivationRankGermData g 2) * MvPolynomialTotalDegreeCondition := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = -Real.log (L / K) / c' := ⟨_, rfl⟩
  have hgood : ∀ n, ‖fun a => (expInProof_5 M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      ‖(imageUniv_3 n).map (x n).1 none‖ ≤ A / c₀ ∧ hermiteInProof (matrixInProof_68 ((imageUniv_3 n).map (x n).1)) ≤ T₀ := by
    intro n hAn hOneLeLog_2
    obtain ⟨a, ha⟩ := hdom _ (hSn n)
    rw [← hc₀] at ha
    have hκ : ‖(imageUniv_3 n).map (x n).1 none‖ ≤ A / c₀ := by
      rw [le_div_iff₀ hPowerSeriesDistinct_2]
      have h1 := expEqAct (imageUniv_3 n) (x n) ((imageUniv_3 n).perm.symm a)
      rw [Equiv.apply_symm_apply, ← (imageUniv_3 n).hMatrixEqAct (x n)] at h1
      calc ‖(imageUniv_3 n).map (x n).1 none‖ * c₀ ≤
            ‖(imageUniv_3 n).map (x n).1 none‖ * ‖expInProof M (matrixInProof_68 ((imageUniv_3 n).map (x n).1)) a‖ :=
            mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = ‖(expInProof_5 M ((imageUniv_3 n).perm.symm a)).1 (x n)‖ := h1.symm
        _ ≤ ‖fun a => (expInProof_5 M a).1 (x n)‖ := norm_le_pi_norm (fun a => (expInProof_5 M a).1 (x n)) _
        _ ≤ A := hAn
    refine ⟨hκ, ?_⟩
    obtain ⟨σ', hσ'⟩ : ∃ σ' : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M,
        σ' = fun s => (imageUniv_3 n).perm (σ₀ ((imageUniv_3 n).equivPerm_10.symm s)) := ⟨_, rfl⟩
    have hPerm_3 : ArithmeticAbelianHeightsCondition_36 σ' := fun s => by
      have h1 := (imageUniv_3 n).permEquivPerm _ _ (hValuationGt ((imageUniv_3 n).equivPerm_10.symm s))
      rw [Equiv.apply_symm_apply] at h1
      rw [hσ']
      exact h1
    have hNormEqCard : ‖χ.1 (x n)‖ = ‖(imageUniv_3 n).map (x n).1 none‖ ^ Fintype.card (CharZeroDerivationRankGermData g 2) *
        ‖expInProof_27 M (matrixInProof_68 ((imageUniv_3 n).map (x n).1)) σ'‖ := by
      rw [hχ, prodIdentity_113, norm_prod, expInProof_27, norm_prod, (imageUniv_3 n).hMatrixEqAct (x n), hσ']
      simp only [expEqAct (imageUniv_3 n) (x n)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1
      exact (Equiv.prod_comp (imageUniv_3 n).equivPerm_10.symm fun s =>
        ‖expInProof M ((imageUniv_3 n).act (matrixInProof_68 (x n).1)) ((imageUniv_3 n).perm (σ₀ s))‖).symm
    have hLK : L ≤ K * Real.exp (-c' * hermiteInProof (matrixInProof_68 ((imageUniv_3 n).map (x n).1))) := by
      calc L ≤ ‖χ.1 (x n)‖ := hOneLeLog_2
        _ = _ := hNormEqCard
        _ ≤ (A / c₀) ^ Fintype.card (CharZeroDerivationRankGermData g 2) *
              (MvPolynomialTotalDegreeCondition * Real.exp (-c' * hermiteInProof (matrixInProof_68 ((imageUniv_3 n).map (x n).1)))) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hκ _) (htrImpl M hM0Impl h4 _ (hSn n) σ' hPerm_3) (norm_nonneg _)
              (pow_nonneg (div_nonneg hA0Impl hPowerSeriesDistinct_2.le) _)
        _ = _ := by rw [hK, mul_assoc]
    have hK0 : 0 < K := by
      by_contra hK0
      replace hK0 := not_lt.1 hK0
      nlinarith [Real.exp_pos (-c' * hermiteInProof (matrixInProof_68 ((imageUniv_3 n).map (x n).1)))]
    have differentiableOnEqExp : Real.log (L / K) ≤ -c' * hermiteInProof (matrixInProof_68 ((imageUniv_3 n).map (x n).1)) := by
      rw [Real.log_le_iff_le_exp (div_pos hL hK0), div_le_iff₀ hK0, mul_comm]
      exact hLK
    rw [hT₀, le_div_iff₀ hc']
    calc hermiteInProof (matrixInProof_68 ((imageUniv_3 n).map (x n).1)) * c' =
          -(-c' * hermiteInProof (matrixInProof_68 ((imageUniv_3 n).map (x n).1))) := by ring
      _ ≤ -Real.log (L / K) := neg_le_neg differentiableOnEqExp
  obtain ⟨y, hy⟩ : ∃ y : ℕ → arithmeticAbelianHeights_4 g → ℂ, ∀ n, y n = elimInProof_165 M ((imageUniv_3 n).map (x n).1) :=
    ⟨_, fun _ => rfl⟩
  have hymemImpl : ∀ n, y n ∈ opensInProof g := fun n => by
    rw [hy n]
    exact elimMemOpens M ((imageUniv_3 n).mapsTo (x n).2)
  obtain ⟨ToMultisetCondition, hunitInProof_6⟩ : ∃ ToMultisetCondition : ℝ, ToMultisetCondition = A / c₀ + (M : ℝ) ^ 2 + |T₀| / c := ⟨_, rfl⟩
  have hasCompactSupportInProof_5 : 0 ≤ A / c₀ := div_nonneg hA0Impl hPowerSeriesDistinct_2.le
  have isPreconnectedInProof_12 : 0 ≤ |T₀| / c := div_nonneg (abs_nonneg _) hc.le
  have hyb : ∀ n, ‖fun a => (expInProof_5 M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      y n ∈ Metric.closedBall 0 ToMultisetCondition := by
    intro n hAn hOneLeLog_2
    obtain ⟨hκ, hT⟩ := hgood n hAn hOneLeLog_2
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by rw [hunitInProof_6]; positivity)]
    intro o
    cases o with
    | none =>
      rw [hy n]
      calc ‖elimInProof_165 M ((imageUniv_3 n).map (x n).1) none‖ = ‖(imageUniv_3 n).map (x n).1 none‖ := rfl
        _ ≤ A / c₀ := hκ
        _ ≤ ToMultisetCondition := by
          rw [hunitInProof_6, add_assoc]
          exact le_add_of_nonneg_right (by positivity)
    | some p =>
      rw [hy n]
      calc ‖elimInProof_165 M ((imageUniv_3 n).map (x n).1) (some p)‖ ≤
            |(elimInProof_165 M ((imageUniv_3 n).map (x n).1) (some p)).re| +
              |(elimInProof_165 M ((imageUniv_3 n).map (x n).1) (some p)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (M : ℝ) ^ 2 + |T₀| / c := by
          refine add_le_add (elimMulLeMulOfNonnegRight hM0Impl _ p) ?_
          rw [elimIdentity_105]
          exact (matrixBound_274 hc (hSn n) p).trans
            (div_le_div_of_nonneg_right (hT.trans (le_abs_self _)) hc.le)
        _ ≤ ToMultisetCondition := by
          rw [hunitInProof_6, add_assoc]
          exact le_add_of_nonneg_left hasCompactSupportInProof_5
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨key, hkeyImpl⟩ := Finite.exists_infinite_fiber fun n => (imageUniv_3 n).equivPerm_13
  have hinf : {n | (imageUniv_3 n).equivPerm_13 = key}.Infinite := Set.infinite_coe_iff.1 hkeyImpl
  obtain ⟨φ₁, hφ₁, hExtractionOfFrequentlyAtTop⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hinf)
  have hValuationIff : ∀ k, (imageUniv_3 (φ₁ k)).equivPerm_13 = (imageUniv_3 (φ₁ 0)).equivPerm_13 := fun k => (hExtractionOfFrequentlyAtTop k).trans (hExtractionOfFrequentlyAtTop 0).symm
  have logHeightLeFinrank : ∀ᶠ n in atTop, y n ∈ Metric.closedBall 0 ToMultisetCondition := (hθ.and hOneLeLog_2).mono fun n hn => hyb n hn.1 hn.2
  obtain ⟨y₀, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_frequently_bounded (x := fun k => y (φ₁ k))
    Metric.isBounded_closedBall (hφ₁.tendsto_atTop.eventually logHeightLeFinrank).frequently
  have hyS : ∀ n, y n ∈ matrixInProof_728 c := by
    intro n
    have hS := hSn n
    have himImpl : (matrixInProof_68 (y n)).map Complex.im = (matrixInProof_68 ((imageUniv_3 n).map (x n).1)).map Complex.im :=
      matrixIdentity_1004 fun p => by rw [hy n, elimIdentity_105]
    refine ⟨fun v => ?_, fun j => ?_⟩ <;> rw [himImpl]
    · exact hS.2.1 v
    · exact hS.2.2.1 j
  have hy₀ : y₀ ∈ opensInProof g := siegelMatrix_8 hc
    ((isClosedMatrix_3 c).mem_of_tendsto hlim (Eventually.of_forall fun k => hyS _))
  obtain ⟨x₀, hx₀, hmapImpl⟩ := (imageUniv_3 (φ₁ 0)).surjOn hy₀
  refine ⟨⟨x₀, hx₀⟩, φ₁ ∘ ψ, hφ₁.comp hψ, fun F hF => ?_⟩
  obtain ⟨F', hHFInProof_11, hF'⟩ := (imageUniv_3 (φ₁ 0)).preimageEqF_3 hF
  have hUnfoldSubalgebraIdentity := unfoldSubalgebra_2 hM0Impl hHFInProof_11
  have hvalImpl : ∀ k, F.1 (x ((φ₁ ∘ ψ) k)) = F'.1 ⟨y (φ₁ (ψ k)), hymemImpl _⟩ := by
    intro k
    rw [← hF', ContDiffOnContDiffOnOpensPermData.preimageIdentity_8 hM0Impl (hValuationIff (ψ k)).symm hHFInProof_11]
    change F'.1 ⟨(imageUniv_3 (φ₁ (ψ k))).map (x (φ₁ (ψ k))).1, (imageUniv_3 (φ₁ (ψ k))).mapsTo (x (φ₁ (ψ k))).2⟩ = _
    refine (hUnfoldSubalgebraIdentity.powNeZeroCastNeZeroEq hM0Impl.ne' ?_ fun p => ?_).symm
    · change y (φ₁ (ψ k)) none = _
      rw [hy]
      rfl
    · change ∃ n : ℤ, y (φ₁ (ψ k)) (some p) = _
      rw [hy]
      exact elimEqPow M _ p
  have hPolynomialIdentity_23 : F.1 ⟨x₀, hx₀⟩ = F'.1 ⟨y₀, hy₀⟩ := by
    rw [← hF']
    change F'.1 ⟨(imageUniv_3 (φ₁ 0)).map x₀, (imageUniv_3 (φ₁ 0)).mapsTo hx₀⟩ = _
    exact congrArg F'.1 (Subtype.ext hmapImpl)
  rw [hPolynomialIdentity_23]
  refine (tendsto_congr hvalImpl).2 ?_
  exact ((subalgebraInProof_12.continuousInProof F').tendsto _).comp
    ((tendsto_subtype_rng (f := fun k => (⟨y (φ₁ (ψ k)), hymemImpl _⟩ : opensInProof g)) (x := ⟨y₀, hy₀⟩)).2 hlim)


theorem CoeffAlgebraicIndependentExpIhzData.strictMonoMemSubalgebra (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ N : CoeffAlgebraicIndependentExpIhzData g M, ∃ δ₀ : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : arithmeticAbelianHeights_4 g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → opensInProof g,
        Filter.Tendsto (fun k i => (N.natDegreeIdentity i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : opensInProof g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ subalgebraInProof_40 g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  obtain ⟨c, M₀, hOneBound_23⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM hM0Impl h4 =>
    CoeffAlgebraicIndependentExpIhzData.strictMonoMemSubalgebra_2 (hOneBound_23 M hM hM0Impl h4)⟩

end Arithmetic.AbelianHeights
