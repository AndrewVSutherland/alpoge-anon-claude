import P.PureShimuraVarieties.AdelicGaloisAction.StarMemSInf
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2
import P.PureShimuraVarieties.GeneralPosition.DecSmulEqZeroOfRight

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex Filter Topology
open NormedSpace (exp)
variable {n r : ℕ} {L : LieLattice n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

open scoped Matrix.Norms.Operator in
theorem normedSpaceEqExp {M : FlipCondition n ℝ} {v : MatrixMvPolynomialCondition n ℝ} {a : ℝ} (h : M *ᵥ v = a • v) : exp M *ᵥ v = Real.exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Real.exp_eq_exp_ℝ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

theorem integralBoundEqMin {y u k w : MatrixMvPolynomialCondition n ℝ} {c μ : ℝ} (h : y ∈ pts L) (a1 : ad L ℝ y *ᵥ k = 0) (a2 : ad L ℝ u *ᵥ k = w)
    (a3 : ad L ℝ u *ᵥ w = (4 * c) • k) (a4Impl : ad L ℝ u *ᵥ y = μ • w) (ackBound_2 : ad L ℝ y *ᵥ ad L ℝ y *ᵥ w = -w) (mvPolynomialInProof : k ≠ 0)
    (c0 : c ≠ 0) : 0 < c ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * c * q ^ 2 = 1 → y + μ • ((p - 1) • k + q • w) ∈ hermitianDomain L y := by
  have c1 : 0 < c := by
    have b1Impl := (matrixPosDef h).dotProduct_mulVec_pos mvPolynomialInProof
    have b2Impl := (matrixPosDef h).posSemidef.dotProduct_mulVec_nonneg w
    have b3Impl := vecMulTransposeDotProductMulVecEq (L := L) u k w
    rw [star_trivial, PureShimura.L.matrixInProof_17, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at b1Impl b2Impl
    rw [show matrixInProof_21 L y *ᵥ w = -w from iffMatrixAddMulVec.2 ackBound_2, mulVec_neg, dotProduct_neg, neg_neg] at b2Impl
    rw [matrixInProof_21, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, one_mulVec] at b1Impl
    rw [a2, a3, mulVec_smul, dotProduct_smul, smul_eq_mul] at b3Impl
    exact c0.symm.lt_of_le (by_contra fun z => by nlinarith [not_le.1 z])
  refine ⟨c1, fun p q p0 e => ?_⟩
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, a ≠ 0 ∧ 4 * c = a * a :=
    ⟨_, (Real.sqrt_pos.2 (by positivity)).ne', (Real.mul_self_sqrt (by positivity)).symm⟩
  rw [ha] at a3 e
  have ρ : 0 < p + a * q := by_contra fun z => by nlinarith [not_lt.1 z]
  have d := expMembership ((Real.log (p + a * q) / a) • u) (mem_connectedComponentIn h : y ∈ hermitianDomain L y)
  have f : ∀ (b : ℝ) v, ad L ℝ u *ᵥ v = (b * a) • v →
      exp (ad L ℝ ((Real.log (p + a * q) / a) • u)) *ᵥ v = Real.exp (b * Real.log (p + a * q)) • v := fun b v s =>
    normedSpaceEqExp (by rw [matrixMapSmulEq, smul_mulVec, s, smul_smul]; congr 1; field_simp)
  have pairIdentity := f 0 (y - μ • k) (by rw [mulVec_sub, mulVec_smul, a2, a4Impl]; simp)
  have f1 := f 1 (a • k + w) (by rw [mulVec_add, mulVec_smul, a2, a3]; module)
  have f2 := f (-1) (a • k - w) (by rw [mulVec_sub, mulVec_smul, a2, a3]; module)
  rw [zero_mul, Real.exp_zero, mulVec_sub, mulVec_smul] at pairIdentity
  rw [one_mul, Real.exp_log ρ, mulVec_add, mulVec_smul] at f1
  rw [neg_one_mul, Real.exp_neg, Real.exp_log ρ, mulVec_sub, mulVec_smul,
    inv_eq_of_mul_eq_one_right (show (p + a * q) * (p - a * q) = 1 by linear_combination e)] at f2
  convert d using 1
  refine smul_right_injective _ a0 ?_
  beta_reduce
  linear_combination (norm := module) -(a • pairIdentity) - (μ / 2) • f1 - (μ / 2) • f2

theorem comapIdentityIdentity_14 (x y : MatrixMvPolynomialCondition n ℝ) : comapIdentity (x + y) = comapIdentity x + comapIdentity y := funext fun _ => ofReal_add _ _
theorem comapIdentityIdentity_11 (x : MatrixMvPolynomialCondition n ℝ) : comapIdentity (-x) = -comapIdentity x := funext fun _ => ofReal_neg _
theorem comapIdentityIdentity_23 (a : ℝ) (x : MatrixMvPolynomialCondition n ℝ) : comapIdentity (a • x) = (a : ℂ) • comapIdentity x := funext fun _ => ofReal_mul _ _
theorem step1Impl {y : MatrixMvPolynomialCondition n ℝ} {e f h : MatrixMvPolynomialCondition n ℂ} {c : ℝ} {μ : ℤ} (hy : y ∈ pts L) (efImpl : B L e f = h) (he : B L h e = (2 : ℂ) • e)
    (hf : B L h f = -(2 : ℂ) • f) (starIdentity_2 : S cjImpl e = (c : ℂ) • f) (sh : S cjImpl h = -h) (ye : B L (comapIdentity y) e = (I * μ) • e)
    (depGtSubring : B L (comapIdentity y) f = -(I * μ) • f) (h0 : h ≠ 0) (c0 : c ≠ 0) (m0 : μ ≠ 0) : (μ : ℂ) ^ 2 = 1 ∧ 0 < c ∧ ∀ p q : ℝ, 0 < p →
      p ^ 2 - 4 * c * q ^ 2 = 1 → ∃ y' ∈ hermitianDomain L y, comapIdentity y' = comapIdentity y + (μ * I / 2) • ((p - 1 : ℂ) • h - (2 * q : ℂ) • (e - (c : ℂ) • f)) := by
  have sf : S cjImpl ((c : ℂ) • f) = e := by rw [← starIdentity_2, xIdentity_31]
  have m1 : (μ : ℂ) ^ 2 = 1 := by
    have := congrArg (· *ᵥ e) (comapIdentityIdentity hy)
    simp only [pow_three, ← mulVec_mulVec, neg_mulVec, ← fderivIdentityEvalEq, ye, map_smul, smul_smul, ← neg_smul] at this
    have := smul_left_injective ℂ (fun z : e = 0 => h0 (by rw [← efImpl, z]; simp)) this
    exact mul_left_cancel₀ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0)) (by linear_combination -this + I * μ ^ 3 * I_sq)
  obtain ⟨u, hu⟩ := isNonarchimedeanIff (x := e + (c : ℂ) • f) (by rw [map_add, starIdentity_2, sf, add_comm])
  obtain ⟨k, hk⟩ := isNonarchimedeanIff (x := I • h) (by rw [mapMulMulVecEq, sh, polynomialMemIdeal]; simp)
  obtain ⟨w, hw⟩ := isNonarchimedeanIff (x := (-2 * I) • (e - (c : ℂ) • f)) (by rw [mapMulMulVecEq, map_sub, starIdentity_2, sf, polynomialMemIdeal]; simp; module)
  have ringHomEqMatrix : B L f e = -h := by rw [evalEqCoeff_2, efImpl]
  have submoduleGt_4 := (evalEqCoeff_2 e h).trans (congrArg _ he)
  have baseSuppIdentity := (evalEqCoeff_2 f h).trans (congrArg _ hf)
  have eyImpl := (evalEqCoeff_2 e _).trans (congrArg _ ye)
  have xEqZero := (evalEqCoeff_2 f _).trans (congrArg _ depGtSubring)
  have yh : B L (comapIdentity y) h = 0 := by rw [← efImpl, evalInProof, ye, depGtSubring]; simp
  have := integralBoundEqMin (u := u) (k := k) (w := w) (c := c) (μ := μ / 2) hy (injectiveComapIdentity ?_) (injectiveComapIdentity ?_) (injectiveComapIdentity ?_) (injectiveComapIdentity ?_) (injectiveComapIdentity ?_)
    (fun z => smul_ne_zero I_ne_zero h0 (by rw [← hk, z]; rfl)) c0
  · refine ⟨m1, this.1, fun p q a b => ⟨_, this.2 p q a b, ?_⟩⟩
    simp only [comapIdentityIdentity_14, comapIdentityIdentity_23, hk, hw]
    push_cast; module
  all_goals simp only [comapIdentityIdentity_3, comapIdentityIdentity_23, comapIdentityIdentity_11, hu, hk, hw, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, efImpl, ringHomEqMatrix,
    submoduleGt_4, baseSuppIdentity, eyImpl, xEqZero, ye, depGtSubring, yh, fderivIdentity_5]
  · rw [smul_zero]; rfl
  · module
  · push_cast; module
  · push_cast; module
  · have : (I * μ) ^ 2 = -1 := by rw [mul_pow, m1, I_sq, mul_one]
    linear_combination (norm := module) this • ((-2 * I) • (e - (c : ℂ) • f))

variable (L) in
def X (w : MatrixMvPolynomialCondition n ℂ) : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ := LinearMap.id + B L w + (2 : ℂ)⁻¹ • B L w ∘ₗ B L w
variable (L) in
def idealInProof_8 (w : MatrixMvPolynomialCondition n ℂ) : Prop := ∀ v, B L w (B L w (B L w v)) = 0
section
variable {w z v : MatrixMvPolynomialCondition n ℂ}
theorem smoothHypersurfacesIdentity (w v : MatrixMvPolynomialCondition n ℂ) : X L w v = v + B L w v + (2 : ℂ)⁻¹ • B L w (B L w v) := rfl
theorem evalUnfoldEq (N : idealInProof_8 L w) (u v : MatrixMvPolynomialCondition n ℂ) : X L w (B L u v) = B L (X L w u) (X L w v) := by
  have d := evalInProof (L := L) w
  simp only [smoothHypersurfacesIdentity]
  unfold idealInProof_8 at N
  generalize B L w = D at *
  have a := N (B L u v)
  simp only [d, map_add] at a
  simp only [N, map_zero, LinearMap.zero_apply] at a
  have b := congrArg D a
  simp only [d, map_add, N, map_zero, LinearMap.zero_apply] at b
  simp only [d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  linear_combination (norm := module) -((6 : ℂ)⁻¹ • a) - (24 : ℂ)⁻¹ • b
theorem vIdentity_16 (N : idealInProof_8 L w) (v : MatrixMvPolynomialCondition n ℂ) : X L w (X L (-w) v) = v := by
  simp only [smoothHypersurfacesIdentity, map_add, map_neg, map_smul, LinearMap.neg_apply, N v, N (B L w v), map_zero]
  module
theorem mulIdentityEqMul (σ : valuationSubringArithmeticAction) (w v : MatrixMvPolynomialCondition n ℂ) : S σ (X L w v) = X L (S σ w) (S σ v) := by
  simp only [smoothHypersurfacesIdentity, map_add, mapMulMulVecEq, mulVecDotProductEq_2, map_inv₀, map_ofNat]
theorem evalMapAddEq (h : B L z w = 0) (v : MatrixMvPolynomialCondition n ℂ) : B L z (X L w v) = X L w (B L z v) := by
  have : ∀ v, B L z (B L w v) = B L w (B L z v) := fun v => by rw [evalInProof, h]; simp
  simp only [smoothHypersurfacesIdentity, map_add, map_smul, this]
theorem idealMembership_3 {W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (s : Lie.Sub L W) (a : w ∈ W) (b : v ∈ W) : X L w v ∈ W :=
  add_mem (add_mem b (s _ a _ b)) (W.smul_mem _ (s _ a _ (s _ a _ b)))
theorem subalgebraInProof_111 (a : subalgebraInProof E w) (b : subalgebraInProof E v) : subalgebraInProof E (X L w v) :=
  (b.add (a.colIdentity b)).add ((a.colIdentity (a.colIdentity b)).smul (inv_mem (ofNat_mem E 2)))
theorem idealInProof_8.smul (N : idealInProof_8 L w) (c : ℂ) : idealInProof_8 L (c • w) := fun v => by simp only [map_smul, LinearMap.smul_apply, N v, smul_zero]
theorem idealInProof_8.cjImpl (N : idealInProof_8 L w) (σ : valuationSubringArithmeticAction) : idealInProof_8 L (S σ w) := fun v => by rw [← xIdentity_8 σ v, ← mulVecDotProductEq_2, ← mulVecDotProductEq_2, ← mulVecDotProductEq_2, N, map_zero]
theorem powEqZero_7 {y : MatrixMvPolynomialCondition n ℝ} (h : y ∈ pts L) (e : B L (comapIdentity y) w = -I • w) : idealInProof_8 L w := fun v => by
  have k := mulIdentity_152 (L := L) (comapIdentity y) w
  rw [show homogeneousComponentEqBind L (comapIdentity y) *ᵥ w = w by rw [homogeneousComponentEqBind, smul_mulVec, ← fderivIdentityEvalEq, e, smul_smul]; simp] at k
  have c := comapIdentity_5 h
  unfold MvPolynomialValuationCondition at c
  have := (finitePlaceLeInfinitePlace (H := -homogeneousComponentEqBind L (comapIdentity y)) (W := ad L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  rw [fderivIdentityEvalEq, fderivIdentityEvalEq, fderivIdentityEvalEq, mulVec_mulVec, mulVec_mulVec, ← pow_three', this, zero_mulVec]
end

section
variable {e f h v : MatrixMvPolynomialCondition n ℂ} {c x l : ℂ} (efImpl : B L e f = h) (hf : B L h f = -(2 : ℂ) • f) (hl : l * (1 - c * x ^ 2) = 1)
include efImpl hf hl
theorem key1Impl (N : idealInProof_8 L f) {m : ℂ} (ev : B L e v = 0) (hvImpl : B L h v = m • v) :
    ∃ t : ℂ, X L (x • e) (X L ((x * l * c) • f) v) = t • X L ((c * x) • f) (X L ((x * l) • e) v) := by
  have w : ∀ (a : ℂ) u, B L h u = a • u → B L h (B L f u) = (a - 2) • B L f u := fun a u k => by
    rw [evalInProof, hf, k, map_smul, map_smul, LinearMap.smul_apply]; module
  have s1 : B L e (B L f v) = m • v := by rw [evalInProof, efImpl, hvImpl, ev, map_zero, add_zero]
  have s2 : B L e (B L f (B L f v)) = (2 * m - 2) • B L f v := by rw [evalInProof, efImpl, w _ _ hvImpl, s1, map_smul]; module
  have s3Impl : (3 * (m - 2)) • B L f (B L f v) = 0 := by
    rw [← map_zero (B L e), ← N v, evalInProof e, efImpl, w _ _ (w _ _ hvImpl), s2, map_smul]; module
  simp only [smoothHypersurfacesIdentity, map_add, map_smul, LinearMap.smul_apply, ev, s1, s2, map_zero, smul_zero, add_zero]
  by_cases a : m = 2
  · exact ⟨l ^ 2, by subst a; match_scalars <;> grind⟩
  have z2Impl := (smul_eq_zero.1 s3Impl).resolve_left (mul_ne_zero three_ne_zero (sub_ne_zero.2 a))
  rw [z2Impl, map_zero] at s2
  by_cases b : m = 1
  · exact ⟨l, by subst b; rw [z2Impl]; match_scalars <;> grind⟩
  have z1Impl := (smul_eq_zero.1 s2.symm).resolve_left fun k => b (by linear_combination k / 2)
  rw [z1Impl, map_zero] at s1
  exact ⟨1, by simp only [z1Impl, ← s1, map_zero, smul_zero, add_zero, one_smul]⟩
theorem key2Impl (he : B L h e = (2 : ℂ) • e) :
    X L (x • e) (X L ((x * l * c) • f) f) = (1 - c * x ^ 2) ^ 2 • X L ((c * x) • f) (X L ((x * l) • e) f) ∧
    X L ((c * x) • f) (X L ((x * l) • e) h) = (2 * l - 1) • h - (2 * (x * l)) • (e - c • f) := by
  have ringHomEqMatrix : B L f e = -h := by rw [evalEqCoeff_2, efImpl]
  have submoduleGt_4 := (evalEqCoeff_2 e h).trans (congrArg _ he)
  have baseSuppIdentity := (evalEqCoeff_2 f h).trans (congrArg _ hf)
  simp only [smoothHypersurfacesIdentity, map_add, map_neg, map_smul, LinearMap.smul_apply, efImpl, ringHomEqMatrix, submoduleGt_4, baseSuppIdentity, fderivIdentity_5, map_zero, smul_zero, add_zero, neg_zero]
  constructor <;> match_scalars <;> grind
end

theorem preAlgebraicNumbers {t : ℝ} {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 t, p x) : ∃ q : ℚ, (q : ℝ) ≠ t ∧ p q := by
  obtain ⟨a, b, ⟨c, d⟩, e⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  obtain ⟨q, q1Impl, q2Impl⟩ := exists_rat_btwn d
  exact ⟨q, q1Impl.ne', e ⟨c.trans q1Impl, q2Impl⟩⟩
theorem degreeEqPow {ι : Type} (T : Finset ι) (t κ : ι → ℝ) {t₀ infinitePlaceInProof : ℝ} (k : 0 < infinitePlaceInProof) : ∃ s q : ℚ, 1 < infinitePlaceInProof * (s / (t₀ - q)) ^ 2 ∧
    ∀ σ ∈ T, t σ ≠ t₀ → |κ σ * (s / (t σ - q)) ^ 2| < 1 := by
  obtain ⟨s, s0, hs⟩ := preAlgebraicNumbers (t := 0) (p := fun s => ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - t₀) ^ 2)
    ((eventually_all_finset T).2 fun σ _ => eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt (by fun_prop)
      continuousAt_const (by simpa using sq_pos_of_ne_zero (sub_ne_zero.2 d)))
  have a : ∀ᶠ q in 𝓝 t₀, (t₀ - q) ^ 2 < infinitePlaceInProof * s ^ 2 := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
    (by simpa using mul_pos k (sq_pos_of_ne_zero s0))
  have b : ∀ᶠ q in 𝓝 t₀, ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - q) ^ 2 := (eventually_all_finset T).2 fun σ m =>
    eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (hs σ m d)
  obtain ⟨q, q0, h1, h2⟩ := preAlgebraicNumbers (a.and b)
  refine ⟨s, q, ?_, fun σ m d => ?_⟩
  · rwa [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero (sub_ne_zero.2 q0.symm))]
  · rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) (h2 σ m d))).2 (h2 σ m d)

end PureShimura.LT.A
