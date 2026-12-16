module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition12
public import P.ThetaIntegralModels.ThetaConstants.ProdGt

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def arithmeticAbelianHeights_274 (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : Fin g → ℚ :=
  fun j => (n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M

private def expInProof_94 (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ j, arithmeticAbelianHeights_274 c n j * ((c.2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

private def elimExp_2 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (x : ArithmeticAbelianHeightsCarrier_2 g M)
    (n : Fin g → ℤ) : ℂ :=
  ((Sum.elim (fun _ => (1 : ℚ))
      (fun p : CharZeroDerivationRankGermData g M × Fin g => arithmeticAbelianHeights_274 (elimInProof_68 x) n p.2) x : ℚ) :
      ℂ) *
    expInProof_94 (elimInProof_68 x) n *
    expInProof_31 (Matrix.of fun j k =>
        arithmeticAbelianHeights_274 (elimInProof_68 x) n j * arithmeticAbelianHeights_274 (elimInProof_68 x) n k)
      (if elimInProof_76 x then arithmeticAbelianHeights_274 (elimInProof_68 x) n else 0) τ z

private theorem prodEqSum_38 {ι : Type} (t : Finset ι)
    (A : ι → Matrix (Fin g) (Fin g) ℚ) (v : ι → Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    ∏ s ∈ t, expInProof_31 (A s) (v s) τ z =
      expInProof_31 (∑ s ∈ t, A s) (∑ s ∈ t, v s) τ z := by
  simp only [expInProof_31, ← Complex.exp_sum]
  congr 1
  simp only [Matrix.sum_apply, Finset.sum_apply, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

private theorem elimExpEqMul (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) :
    ∏ s, elimExp_2 τ z s.1 (n s) =
      (elimInProof_92 n : ℂ) * expElim_2 n *
        expInProof_31 (matrixInProof_396 n) (elimInProof_65 n) τ z := by
  simp only [elimExp_2, Finset.prod_mul_distrib]
  rw [prodEqSum_38]
  congr 2
  · rw [elimInProof_92, Rat.cast_prod]
    rfl
  · simp only [expElim_2, expInProof_94, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    push_cast
    rfl

private theorem evalEqProd_7 (x : ArithmeticAbelianHeightsCarrier_2 g M → ℂ) (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) :
    eval x (monomial m 1) = ∏ s : ArithmeticAbelianHeightsCarrier_3 m, x s.1 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
  simp [Finset.prod_const]

private theorem prodGt_14 {X : Type} (k : ℕ) :
    ∀ (f : Fin k → X → ℂ) (a : Fin k → ℂ), (∀ i, Summable fun x => ‖f i x‖) →
      (∀ i, HasSum (f i) (a i)) →
      Summable (fun n : Fin k → X => ‖∏ i, f i (n i)‖) ∧
        HasSum (fun n : Fin k → X => ∏ i, f i (n i)) (∏ i, a i) := by
  induction k with
  | zero =>
    intro f a _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
    exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    intro f a hs ha
    obtain ⟨hs', ha'⟩ := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i => hs i.succ) (fun i => ha i.succ)
    set G : (Fin k → X) → ℂ := fun n => ∏ i, f i.succ (n i) with hG
    have he : ∀ p : X × (Fin k → X),
        ∏ i, f i (Fin.consEquiv (fun _ => X) p i) = f 0 p.1 * G p.2 := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    have hsn : Summable fun p : X × (Fin k → X) => ‖f 0 p.1 * G p.2‖ := (hs 0).mul_norm hs'
    have hm : HasSum (fun p : X × (Fin k → X) => f 0 p.1 * G p.2)
        (a 0 * ∏ i : Fin k, a i.succ) := by
      rw [← (ha 0).tsum_eq, ← ha'.tsum_eq, tsum_mul_tsum_of_summable_norm (hs 0) hs']
      exact hsn.of_norm.hasSum
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv fun _ => X).summable_iff]
      exact hsn.congr fun p => by simp only [Function.comp_apply, he]
    · rw [← (Fin.consEquiv fun _ => X).hasSum_iff, Fin.prod_univ_succ]
      exact hm.congr_fun fun p => by simp only [Function.comp_apply, he]

private theorem prodGt_40 {ι X : Type} [Fintype ι] (f : ι → X → ℂ) (a : ι → ℂ)
    (hs : ∀ i, Summable fun x => ‖f i x‖) (ha : ∀ i, HasSum (f i) (a i)) :
    Summable (fun n : ι → X => ‖∏ i, f i (n i)‖) ∧
      HasSum (fun n : ι → X => ∏ i, f i (n i)) (∏ i, a i) := by
  let e := Fintype.equivFin ι
  obtain ⟨hs', ha'⟩ := prodGt_14 (Fintype.card ι) (fun j => f (e.symm j))
    (fun j => a (e.symm j)) (fun j => hs _) (fun j => ha _)
  let φ : (Fin (Fintype.card ι) → X) ≃ (ι → X) := (e.arrowCongr (Equiv.refl X)).symm
  have hφ : ∀ p, ∏ i, f i (φ p i) = ∏ j, f (e.symm j) (p j) := by
    intro p
    exact Fintype.prod_equiv e _ _ fun i => by simp [φ, Equiv.arrowCongr]
  refine ⟨?_, ?_⟩
  · rw [← φ.summable_iff]
    exact hs'.congr fun p => by simp only [Function.comp_apply, hφ]
  · rw [← φ.hasSum_iff, ← Fintype.prod_equiv e.symm (fun j => a (e.symm j)) a fun _ => rfl]
    exact ha'.congr_fun fun p => by simp only [Function.comp_apply, hφ]

private theorem summableGtHasSum_2 {X Y : Type} (F c : X → ℂ) (E : Y → ℂ) (fr : X → Y)
    (hF : ∀ x, F x = c x * E (fr x)) (hs : Summable fun x => ‖F x‖) {a : ℂ} (ha : HasSum F a) :
    Summable (fun y => ‖(∑' x : {x // fr x = y}, c x) * E y‖) ∧
      HasSum (fun y => (∑' x : {x // fr x = y}, c x) * E y) a := by
  let e := Equiv.sigmaFiberEquiv fr
  have hSLeUniv : ∀ y, (∑' x : {x // fr x = y}, c x) * E y = ∑' x : {x // fr x = y}, F x := by
    intro y
    rw [← tsum_mul_right]
    exact tsum_congr fun x => by rw [hF, x.2]
  have hsF : Summable fun p => F (e p) := e.summable_iff.mpr hs.of_norm
  have hsN : Summable fun p => ‖F (e p)‖ := e.summable_iff.mpr hs
  refine ⟨?_, ?_⟩
  · have hN := (e.hasSum_iff.mpr hs.hasSum).sigma fun y => (hsN.sigma_factor y).hasSum
    refine hN.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
    rw [hSLeUniv]
    exact norm_tsum_le_tsum_norm (hsN.sigma_factor y)
  · have hA := (e.hasSum_iff.mpr ha).sigma fun y => (hsF.sigma_factor y).hasSum
    refine hA.congr_fun fun y => ?_
    rw [hSLeUniv]
    rfl

private def arithmeticAbelianHeights_123 (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private def expDotProduct (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M)
    (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  Complex.exp (Real.pi * Complex.I * dotProduct u (Matrix.mulVec τ u) +
    2 * Real.pi * Complex.I * dotProduct u fun j => w j + ((c.2 j : ℕ) : ℂ) / M)

private theorem matrixEqCexp (q : Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) :
    expInProof_31 (Matrix.of fun j k => q j * q k) q τ w =
      cexpInProof τ w (fun j => (q j : ℝ)) := by
  simp only [expInProof_31, cexpInProof, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Complex.ofReal_ratCast, Rat.cast_mul]
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem expIdentity_197 (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    expInProof_31 A 0 τ z = expInProof_31 A v τ 0 := by
  simp [expInProof_31]

private theorem expIdentity_305 (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    expInProof_94 c n * expInProof_31 (Matrix.of fun j k => arithmeticAbelianHeights_274 c n j * arithmeticAbelianHeights_274 c n k)
      (arithmeticAbelianHeights_274 c n) τ w = expDotProduct τ w c n := by
  simp only [expInProof_94, expInProof_31, expDotProduct, ← Complex.exp_add, dotProduct,
    Matrix.mulVec, Matrix.of_apply]
  congr 1
  push_cast [arithmeticAbelianHeights_274]
  have h1 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) *
      ∑ y, τ x y * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) =
      ∑ x, ∑ y, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) *
        τ x y :=
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * (w x + ((c.2 x : ℕ) : ℂ) / M) =
      ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((c.2 x : ℕ) : ℂ) / M +
        ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * w x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]
  ring

private theorem expEqOne_6 (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : ‖expInProof_94 c n‖ = 1 := by
  rw [expInProof_94, Complex.norm_exp]
  simp

private theorem normEqCexp (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) :
    ‖expDotProduct τ w c n‖ = ‖cexpInProof τ w (arithmeticAbelianHeights_123 c n)‖ := by
  rw [← expIdentity_305, norm_mul, expEqOne_6, one_mul, matrixEqCexp]
  congr 3
  funext j
  simp [arithmeticAbelianHeights_274, arithmeticAbelianHeights_123]

private theorem summableGtNorm_6 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (s : Multiset (Fin g)) (w : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) :
    Summable fun n => ‖prodInProof s (arithmeticAbelianHeights_123 c n) * expDotProduct τ w c n‖ := by
  refine (prodGt_4 s hτ (fun j => ((c.1 j : ℕ) : ℝ) / M) w).congr fun n => ?_
  rw [norm_mul, norm_mul, normEqCexp]
  rfl

section

open Matrix Real

private def continuousLinearMapProj_4 (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma dotProductEq_2 (u v : Fin g → ℂ) : continuousLinearMapProj_4 u v = u ⬝ᵥ v := by
  simp [continuousLinearMapProj_4, dotProduct]

private lemma normLeSum (u : Fin g → ℂ) : ‖continuousLinearMapProj_4 u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [dotProductEq_2, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def cexpInProof_5 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  Complex.exp (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma addEqSum (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma cexpLeExp (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖cexpInProof_5 τ u b z‖ ≤
      Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) := by
  rw [cexpInProof_5, Complex.norm_exp, addEqSum]
  refine Real.exp_le_exp.mpr ?_
  have htermImpl : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => htermImpl j
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  nlinarith [pi_pos]

private lemma hasFDerivAtGt (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (cexpInProof_5 τ u b)
      (cexpInProof_5 τ u b z • ((2 * π * Complex.I) • continuousLinearMapProj_4 fun j => (u j : ℂ))) z := by
  have he : cexpInProof_5 τ u b = fun x => Complex.exp ((π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
        fun j => (b j : ℂ))) + ((2 * π * Complex.I) • continuousLinearMapProj_4 fun j => (u j : ℂ)) x) := by
    funext x
    simp only [cexpInProof_5, _root_.smul_apply, dotProductEq_2, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * Complex.I) • continuousLinearMapProj_4 fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma expBound_186 (u : Fin g → ℝ) (j : Fin g) : |u j| ≤ Real.exp (∑ k, |u k|) := by
  have := Finset.single_le_sum (f := fun k => |u k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [Real.add_one_le_exp (∑ k, |u k|)]

private lemma cexpLeExp_2 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖cexpInProof_5 τ u b z • ((2 * π * Complex.I) • continuousLinearMapProj_4 fun j => (u j : ℂ))‖ ≤
      2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
  have hT := cexpLeExp τ hq u b z hz
  have hL : ‖continuousLinearMapProj_4 fun j => (u j : ℂ)‖ ≤ Real.exp (∑ j, |u j|) := by
    refine (normLeSum _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖cexpInProof_5 τ u b z‖ * (2 * π * ‖continuousLinearMapProj_4 fun j => (u j : ℂ)‖)
      ≤ Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) *
          (2 * π * Real.exp (∑ j, |u j|)) := by
        gcongr
    _ = 2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

private theorem expGt_39 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) (j : Fin g) :
    Summable (fun n : Fin g → ℤ => ‖((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M))‖) ∧
      HasSum (fun n : Fin g → ℤ => ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M)))
        (fderivSingle M τ z c j) := by
  obtain ⟨lam, hlam, hq⟩ := SiegelImpl.sumBound_27 hτ
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have htermImpl : ∀ n w, Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => w j + ((c.2 j : ℕ) : ℂ) / M)) = cexpInProof_5 τ (idx n) shift w := by
    intro n w
    simp only [cexpInProof_5, idx, shift]
    push_cast
    rfl
  have finrankInProof_23 : ∀ n : Fin g → ℤ, ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (idx n j : ℂ) := by
    intro n
    simp only [idx]
    push_cast
    rfl
  simp only [htermImpl, finrankInProof_23]
  have hθ : (fun w => expInProof_2 M τ w c) =
      fun w => ∑' n, cexpInProof_5 τ (idx n) shift w := by
    funext w
    rw [expInProof_2]
    exact tsum_congr fun n => htermImpl n w
  obtain ⟨R, hSubmoduleConditionEqMaxSubmodule⟩ : ∃ R : ℝ, R = ‖z‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [hSubmoduleConditionEqMaxSubmodule]; positivity
  have hprodImpl : Summable fun n : Fin g → ℤ =>
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    refine (prodGt_8 0 (mul_pos pi_pos hlam) one_ne_zero (2 * π * R + 1)
      fun j => ((c.1 j : ℕ) : ℝ) / M).congr fun n => ?_
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, idx]
    congr 3 <;> exact Finset.sum_congr rfl fun j _ => by ring_nf
  have hball : ∀ x ∈ Metric.ball z 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := Complex.abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z‖ + ‖x - z‖ := norm_le_norm_add_norm_sub' x z
      _ ≤ R := by rw [hSubmoduleConditionEqMaxSubmodule]; linarith
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  have hnorm : ∀ n, ‖cexpInProof_5 τ (idx n) shift z‖ ≤
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    intro n
    refine (cexpLeExp τ hq (idx n) shift z (hball z hz)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ ∑ j, |idx n j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    nlinarith
  have rEqZero : Summable fun n => cexpInProof_5 τ (idx n) shift z :=
    (hprodImpl.of_nonneg_of_le (fun n => norm_nonneg _) hnorm).of_norm
  have hD := hasFDerivAt_tsum_of_isPreconnected (hprodImpl.mul_left (2 * π)) Metric.isOpen_ball
    (convex_ball z 1).isPreconnected
    (fun n x _ => hasFDerivAtGt τ (idx n) shift x)
    (fun n x hx => cexpLeExp_2 τ hq _ _ x (hball x hx)) hz rEqZero hz
  have boundedDegree_140 : Summable fun n =>
      cexpInProof_5 τ (idx n) shift z •
        ((2 * π * Complex.I) • continuousLinearMapProj_4 fun j => (idx n j : ℂ)) :=
    Summable.of_norm_bounded (hprodImpl.mul_left (2 * π))
      fun n => cexpLeExp_2 τ hq _ _ z (hball z hz)
  have hA := (boundedDegree_140.hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1))).div_const
    (2 * π * Complex.I)
  have hMulNePiNeZero_2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero]
  refine ⟨?_, ?_⟩
  · refine (hprodImpl.mul_left 1).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc |idx n j| * ‖cexpInProof_5 τ (idx n) shift z‖
        ≤ Real.exp (∑ k, |idx n k|) *
          Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + 2 * π * R * ∑ j, |idx n j|) :=
          mul_le_mul (expBound_186 _ j) (cexpLeExp τ hq _ _ z (hball z hz))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
          rw [← Real.exp_add]
          ring_nf
  · rw [fderivSingle, hθ, hD.fderiv]
    refine hA.congr_fun fun n => ?_
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul,
      dotProductEq_2, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp

end

private theorem summableGtElimExp {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (z : Fin g → ℂ)
    (x : ArithmeticAbelianHeightsCarrier_2 g M) :
    Summable (fun n => ‖elimExp_2 τ z x n‖) ∧ HasSum (elimExp_2 τ z x) (elimFderivSingle M τ z x) := by
  rcases x with (c | c) | ⟨c, j⟩
  · have ht : ∀ n, elimExp_2 τ z (Sum.inl (Sum.inl c)) n = expDotProduct τ 0 c n := by
      intro n
      simp only [elimExp_2, elimInProof_76, elimInProof_68, Sum.elim_inl, id_eq,
        Rat.cast_one, one_mul, Bool.false_eq_true, ite_false]
      rw [expIdentity_197 _ (arithmeticAbelianHeights_274 c n), expIdentity_305]
    have hs : Summable fun n => ‖expDotProduct τ 0 c n‖ := by
      simpa [prodInProof] using summableGtNorm_6 hτ 0 0 c
    have hvImpl : elimFderivSingle M τ z (Sum.inl (Sum.inl c)) = ∑' n, expDotProduct τ 0 c n := rfl
    rw [hvImpl, show elimExp_2 τ z (Sum.inl (Sum.inl c)) = expDotProduct τ 0 c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, elimExp_2 τ z (Sum.inl (Sum.inr c)) n = expDotProduct τ z c n := by
      intro n
      simp only [elimExp_2, elimInProof_76, elimInProof_68, Sum.elim_inl, Sum.elim_inr,
        id_eq, Rat.cast_one, one_mul, ite_true]
      rw [expIdentity_305]
    have hs : Summable fun n => ‖expDotProduct τ z c n‖ := by
      simpa [prodInProof] using summableGtNorm_6 hτ 0 z c
    have hvImpl : elimFderivSingle M τ z (Sum.inl (Sum.inr c)) = ∑' n, expDotProduct τ z c n := rfl
    rw [hvImpl, show elimExp_2 τ z (Sum.inl (Sum.inr c)) = expDotProduct τ z c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, elimExp_2 τ z (Sum.inr (c, j)) n =
        ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) * expDotProduct τ z c n := by
      intro n
      simp only [elimExp_2, elimInProof_76, elimInProof_68, Sum.elim_inr, ite_true]
      rw [mul_assoc, expIdentity_305]
      congr 1
      push_cast [arithmeticAbelianHeights_274]
      rfl
    obtain ⟨h1, h2⟩ := expGt_39 hτ z c j
    show _ ∧ HasSum _ (fderivSingle M τ z c j)
    refine ⟨h1.congr fun n => ?_, h2.congr_fun fun n => ?_⟩
    · rw [ht]
      rfl
    · rw [ht]
      rfl

private theorem evalGt_34 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (z : Fin g → ℂ)
    (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) :
    Summable (fun n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ =>
        ‖(elimInProof_92 n : ℂ) * expElim_2 n *
          expInProof_31 (matrixInProof_396 n) (elimInProof_65 n) τ z‖) ∧
      HasSum (fun n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ =>
          (elimInProof_92 n : ℂ) * expElim_2 n *
            expInProof_31 (matrixInProof_396 n) (elimInProof_65 n) τ z)
        (eval (elimFderivSingle M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := prodGt_40 (fun s : ArithmeticAbelianHeightsCarrier_3 m => elimExp_2 τ z s.1)
    (fun s => elimFderivSingle M τ z s.1) (fun s => (summableGtElimExp hτ z s.1).1)
    (fun s => (summableGtElimExp hτ z s.1).2)
  rw [evalEqProd_7]
  simp only [elimExpEqMul] at hs ha
  exact ⟨hs, ha⟩

private theorem evalGt_30 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (z : Fin g → ℂ)
    (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ) :
    Summable (fun AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖matrixElim_6 m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z‖) ∧
      HasSum (fun AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          matrixElim_6 m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z)
        (eval (elimFderivSingle M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := evalGt_34 hτ z m
  have hc : ∀ AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ), matrixElim_6 m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 =
      ∑' n : {n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ // (matrixInProof_396 n, elimInProof_65 n) = AlgebraicNumbersAddMonoidEndData},
        (elimInProof_92 n.1 : ℂ) * expElim_2 n.1 := by
    intro AlgebraicNumbersAddMonoidEndData
    rw [matrixElim_6]
    exact (Equiv.tsum_eq (Equiv.subtypeEquivRight fun n => by
      rw [Prod.ext_iff]) (fun n => (elimInProof_92 n.1 : ℂ) * expElim_2 n.1)).symm
  have key := summableGtHasSum_2
    (fun n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ => (elimInProof_92 n : ℂ) * expElim_2 n *
      expInProof_31 (matrixInProof_396 n) (elimInProof_65 n) τ z)
    (fun n => (elimInProof_92 n : ℂ) * expElim_2 n)
    (fun AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) => expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z)
    (fun n => (matrixInProof_396 n, elimInProof_65 n)) (fun _ => rfl) hs ha
  simp only [hc]
  exact key

theorem matrixSupport : MvPolynomialMatrixCondition_3 g M := by
  intro _ Q τ z hτ
  have hQ : ∀ AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      supportCoeff_10 Q AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z =
        ∑ m ∈ Q.support, Q.coeff m *
          (matrixElim_6 m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z) := by
    intro AlgebraicNumbersAddMonoidEndData
    simp only [supportCoeff_10, Finset.sum_mul, mul_assoc]
  have hvImpl : eval (elimFderivSingle M τ z) Q =
      ∑ m ∈ Q.support, Q.coeff m * eval (elimFderivSingle M τ z) (monomial m 1) := by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum, eval_monomial, one_mul]
  simp only [hQ, hvImpl]
  refine ⟨?_, hasSum_sum fun m _ => (evalGt_30 hτ z m).2.mul_left _⟩
  refine (summable_sum (s := Q.support)
    fun m _ => ((evalGt_30 hτ z m).1.mul_left ‖Q.coeff m‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun AlgebraicNumbersAddMonoidEndData => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end Arithmetic.AbelianHeights
