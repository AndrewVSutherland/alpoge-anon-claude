import P.ExplicitAbelianVarieties.ThetaConstants.PhaseTerm
import P.ExplicitAbelianVarieties.ThetaConstants.NeIffEvenTwo

namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights Matrix

variable {g : ℕ}

noncomputable def transvectionInProof_4 (Z : Matrix (Fin g) (Fin g) ℂ) (p : arithmeticAbelianHeights g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def matrixInProof_571 (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (arithmeticAbelianHeights g) (arithmeticAbelianHeights g) ℂ :=
  of fun q p => transvectionInProof_4 (A * matrixInProof_67 p * Aᵀ) q

private theorem isSymmInProof_17 (p : arithmeticAbelianHeights g) : (matrixInProof_67 p).IsSymm := by
  simp [matrixInProof_67, Matrix.IsSymm, add_comm]

private theorem matrixAddApplyEq (p q : arithmeticAbelianHeights g) :
    transvectionInProof_4 (matrixInProof_67 p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [transvectionInProof_4, matrixInProof_67, Matrix.add_apply, single_apply, Subtype.mk.injEq,
    Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

private theorem sumEqZ_2 {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, transvectionInProof_4 Z p • matrixInProof_67 p = Z := by
  have key : ∀ q : arithmeticAbelianHeights g,
    (∑ p, transvectionInProof_4 Z p • matrixInProof_67 p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, transvectionInProof_4 Z p * transvectionInProof_4 (matrixInProof_67 p) q = transvectionInProof_4 Z
        q
      simp [matrixAddApplyEq]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ =>
      congrArg (transvectionInProof_4 Z p * ·) ((isSymmInProof_17 p).apply j i)

private theorem matrixEqMul_54 (A : Matrix (Fin g) (Fin g) ℂ) (p : arithmeticAbelianHeights g) :
    ∑ q, matrixInProof_571 A q p • matrixInProof_67 q = A * matrixInProof_67 p * Aᵀ :=
  sumEqZ_2 (by simp [Matrix.IsSymm, (isSymmInProof_17 p).eq, Matrix.mul_assoc])

private theorem matrixIdentity_759 (A B : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_571 (A * B) = matrixInProof_571 A * matrixInProof_571 B := by
  ext q p
  have : A * B * matrixInProof_67 p * (A * B)ᵀ = A * (B * matrixInProof_67 p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [matrixInProof_571, of_apply, this, ← matrixEqMul_54, Matrix.mul_sum, Matrix.sum_mul,
    transvectionInProof_4,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

private theorem matrixEqDiagonal_4 (d : Fin g → ℂ) :
    matrixInProof_571 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : matrixInProof_571 (diagonal d) q p = d q.1.1 * d q.1.2 * transvectionInProof_4
    (matrixInProof_67 p) q := by
    simp only [matrixInProof_571, of_apply, transvectionInProof_4, diagonal_transpose, mul_diagonal,
      diagonal_mul]
    ring
  simp [this, matrixAddApplyEq, diagonal_apply, eq_comm]

private theorem prodIdentity_22 (d : Fin g → ℂ) :
    ∏ p : arithmeticAbelianHeights g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) :
    ∏ p : arithmeticAbelianHeights g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib,
      ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) :
    ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem matrixEqDet_25 (A : Matrix (Fin g) (Fin g) ℂ) :
    (matrixInProof_571 A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (matrixInProof_571 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [matrixEqDiagonal_4, det_diagonal, det_diagonal, prodIdentity_22]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (matrixInProof_571 (A * B)).det = (matrixInProof_571 A).det * (matrixInProof_571 B).det := by
    rw [matrixIdentity_759, det_mul]
  refine diagonal_transvection_induction (fun A => (matrixInProof_571 A).det = A.det ^ (g + 1)) A
    (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply,
      single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one,
    hd] at h₁
  have h₂ : (matrixInProof_571 (transvection i j c)).det ≠ 0 :=
    left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (matrixInProof_571 (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (matrixInProof_571 A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem cardEqAdd_2 (g : ℕ) : Fintype.card (arithmeticAbelianHeights g) = g * (g + 1) / 2 := by
  have h := prodIdentity_22 (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (arithmeticAbelianHeights g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

private theorem mulIdentity_380 (u : Fin g → ℂ) (p : arithmeticAbelianHeights g) :
    u ⬝ᵥ matrixInProof_67 p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [matrixInProof_67, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem mulEqSum_2 (A : Matrix (Fin g) (Fin g) ℂ) :
    ∃ B : Matrix (arithmeticAbelianHeights g) (arithmeticAbelianHeights g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : arithmeticAbelianHeights g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : arithmeticAbelianHeights g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, matrixEqDet_25 A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← mulIdentity_380, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec,
    ← matrixEqMul_54, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, mulIdentity_380, smul_eq_mul]
  ring

end ExplicitAbelianVarieties

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : SymMapSymSymMapData ν} {κ : ℂ}
    {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem symEqTerm (h : Ω.IsSymm) (c a : FinInProof ν) (l : ν → ℤ) :
    expInProof_3 (explicitBounds c a) * term Ω (a + c) l =
    expInProof_3 (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a) *
      (expInProof_3 (2 * (mvPolynomialPolynomial_4 c l ⬝ᵥ explicitBounds_3 Ω a)) * term Ω c l) := by
  have e₁ : mvPolynomialPolynomial_4 (a + c) l = explicitBounds_5 a.1 + mvPolynomialPolynomial_4 c l :=
    funext fun i => by simp [mvPolynomialPolynomial_4, explicitBounds_5]; ring
  have e₂ : ∀ b : FinInProof ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • mvPolynomialPolynomial_4 b l - explicitBounds_5 b.1 := fun b =>
    funext fun i => by simp [mvPolynomialPolynomial_4, explicitBounds_5]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← expIdentity_4, explicitBounds, explicitBounds_3, ofReal_sub, ← dotProductEq_4,
    Prod.fst_add, Prod.snd_add, explicitBoundsIdentity_6, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct,
      dotProductMulVecDotProductCommEq h (explicitBounds_5 a.1) (mvPolynomialPolynomial_4 c l),
    dotProduct_comm (explicitBounds_5 c.2)]
  congr 1
  ring

theorem hasDerivAtGtTerm_2 (h : (Ω.map im).PosDef) (c : FinInProof ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l,
      expInProof_3 (s * (2 * (mvPolynomialPolynomial_4 c l ⬝ᵥ z))) * (mvPolynomialPolynomial_4 c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (mvPolynomialPolynomial_4 c l ⬝ᵥ z) * (mvPolynomialPolynomial_4 c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := expBound_24 h c (Real.pi * (2 * ‖z‖) + 1)
  refine hasDerivAtGtSum_4 one_pos ((expGt_3.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
    simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖mvPolynomialPolynomial_4 c l i‖ ≤ |c.1 i| + |(l i : ℝ)| :=
    (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖mvPolynomialPolynomial_4 c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by
    positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, expIdentity_25, ← mul_add,
    ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem hasDerivAtGtSym (h : IsSymmPosDefCondition Ω) (c a : FinInProof ν) (j : ν) :
    HasDerivAt (fun t : ℝ => expInProof_3 (explicitBounds c (t • a)) * elimInProof_18 Ω (t • a + c) (some j))
      (a.1 j * expInProof_6 Ω c + Real.pi * I * ∑' l,
        2 * (mvPolynomialPolynomial_4 c l ⬝ᵥ explicitBounds_3 Ω a) * (mvPolynomialPolynomial_4 c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => expInProof_3 (s * s * (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a))) 0
    0 := by
    simpa [expInProof_3] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul
    (hasDerivAtGtElim h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (hasDerivAtGtTerm_2 h.2 c (explicitBounds_3 Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((summableGtElim_2 h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((summableGtElim_2 h.2 (t • a + c) none).of_norm.hasSum.mul_left
        ((t * a.1 j : ℝ) : ℂ))).mul_left
        (expInProof_3 (explicitBounds c (t • a)))
    rw [← elimIdentity_8, ← elimIdentity_8, elimIdentity_6 h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, expDifferentiable, ofReal_one, one_mul,
      mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := symEqTerm h.1 c (t • a) l
    simp only [smulFstSmulSndEq_2, Prod.smul_fst, explicitBoundsIdentity_4, smul_dotProduct, dotProduct_smul,
      smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, mvPolynomialPolynomial_4, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [expInProof_3, expDifferentiable, explicitBounds]

theorem SymMapSymSymMapData.MatrixDetCondition_2.elimEqExp (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω)
    (hW : IsSymmPosDefCondition W)
    (hA : ∀ a, explicitBounds_3 W (T.map a) = A *ᵥ explicitBounds_3 Ω a) (c : FinInProof ν) (j : ν) :
      elimInProof_18 Ω c (some j) =
      κ * expInProof_3 (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map c)) * ∑ i,
        elimInProof_18 W (T.map c + nNeValuation 2 T.mulMemOfReal) (some i) * A i j := by
  obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.existsToFunMapAdd
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := hasDerivAtGtElim mvPowerSeriesPderiv c a
  simp only [h.addIdentity_469 c, map_smul] at h1
  have h2 := h1.unique ((hasDerivAtGtElim hW (T.map c + nNeValuation 2 T.mulMemOfReal)
    (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem SymMapSymSymMapData.MatrixDetCondition_2.termIdentity (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω)
    (hW : IsSymmPosDefCondition W)
    (hA : ∀ a, explicitBounds_3 W (T.map a) = A *ᵥ explicitBounds_3 Ω a) (j k : ν) :
      ∃ δ, ∀ c d, d = T.map c + nNeValuation 2 T.mulMemOfReal →
      ∑' l, mvPolynomialPolynomial_4 c l j * mvPolynomialPolynomial_4 c l k * term Ω c l = κ * expInProof_3
        (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map c)) *
        (expInProof_6 W d * δ + ∑' l, (mvPolynomialPolynomial_4 d l ᵥ* A) j * (mvPolynomialPolynomial_4 d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.existsToFunMapAdd
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAtGtSym hW d (T.map a) i).mul_const (A i j)).const_mul
      (κ * expInProof_3 (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map c)))
  have h2 := (hasDerivAtGtSym mvPowerSeriesPderiv c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.elimEqExp mvPowerSeriesPderiv hW hA, hd, map_add, map_smul, ← T.sym_map c,
      explicitBoundsIdentity_3, explicitBoundsIdentity_5,
      ofReal_add, expIdentity_4, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (mvPolynomialPolynomial_4 d l ᵥ* A) k * (mvPolynomialPolynomial_4 d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ =>
      (((summableGtProd hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (mvPolynomialPolynomial_4 d l ᵥ* A) j * (mvPolynomialPolynomial_4 d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (mvPolynomialPolynomial_4 d l ᵥ* A) k * (mvPolynomialPolynomial_4 d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, mvPolynomialPolynomial_4 c l j * mvPolynomialPolynomial_4 c l k * term Ω c l = ∑' l,
    mvPolynomialPolynomial_4 c l k * (mvPolynomialPolynomial_4 c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have h6Impl : ∑ i, (T.map a).1 i * (expInProof_6 W d * A i j) = expInProof_6 W d * ∑ i,
    (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left,
    add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, expDifferentiable, ofReal_one, one_mul, ← hd,
      h6Impl] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : SymMapSymSymMapData (Fin g)} {κ : ℂ}

theorem SymMapSymSymMapData.MatrixDetCondition_2.detEqMvPolynomial (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω)
    (hW : IsSymmPosDefCondition W) :
    ∃ B : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℂ,
      B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      mvPolynomialInProof_140 Ω c = (κ * expInProof_3 (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map c))) • mvPolynomialInProof_140 W
        (T.map c + nNeValuation 2 T.mulMemOfReal) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨B, hB, hq⟩ := mulEqSum_2 A
  choose δ hδ using h.termIdentity mvPowerSeriesPderiv hW hper
  refine ⟨of fun q p => q.elim (p.elim 1 fun p => δ p.1.1 p.1.2) fun q => p.elim 0 (B q), ?_,
    fun c => funext fun p => ?_⟩
  · rw [pow_mul, ← hA, pow_right_comm, ← hB, ← det_reindex_self (Equiv.optionEquivSumPUnit.{0} _)]
    congr 1
    convert det_fromBlocks_zero₁₂ B (of fun (_ : PUnit.{1}) p => δ p.1.1 p.1.2) 1 using 2
    · ext (i | i) (j | j) <;> simp
    · simp
  cases p with
  | none =>
    simp [vecMul, dotProduct, Fintype.sum_option, elimIdentityEq mvPowerSeriesPderiv.1, elimIdentityEq hW.1, h.2.2 c,
      expDifferentiable, mul_assoc]
  | some p =>
    rw [elimIdentity_11, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, elimIdentityEq hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [elimIdentity_11, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (summableGtProd hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem SymMapSymSymMapData.phaseEqSym (T : SymMapSymSymMapData (Fin g)) : ∃ γ : PhaseMapZeroEvenPhaseData (Fin g),
    (∀ a, γ.map a = T.map a + nNeValuation 2 T.mulMemOfReal) ∧ ∀ a,
      γ.phase a = expInProof_3 (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (nNeValuation n l) = nNeValuation n l' := fun n l =>
    (T.hEqInProof_10 l).imp fun l' e => by rw [nNeValuation, nNeValuation, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (nNeValuation 2 T.mulMemOfReal)),
    fun a => expInProof_3 (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map a)), fun n a a' => ?_, ⟨T.mulMemOfReal, by
      simp⟩,
    fun a => normEqOne_3 _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [ArithmeticActionToGrpCondition, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.hEqInProof_8 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, nNeValuation, nNeValuation, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, nNeValuation, nNeValuation, explicitBoundsIdentity, explicitBoundsIdentity_2,
      subIdentity_5, expInProof_3, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.mulMemOfReal.1 ⬝ᵥ l'.2 - T.mulMemOfReal.2 ⬝ᵥ l'.1)]
    generalize T.mulMemOfReal.1 ⬝ᵥ l'.2 - T.mulMemOfReal.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem bIdentity_19 {b b' : FactorialCarrier (Fin g) M}
    (h : ArithmeticActionToGrpCondition 1 (explicitBounds_4 b) (explicitBounds_4 b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by
    simpa [explicitBounds_4, nNeValuation, explicitBounds_2] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by
      simpa [explicitBounds_4, nNeValuation, explicitBounds_2] using congrFun (congrArg Prod.snd hl) i))

theorem symEqOne (hM : M ≠ 0) (b : FactorialCarrier (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    expInProof_3 ((l.1 ⬝ᵥ l.2 : ℤ) + explicitBounds (explicitBounds_4 b) (explicitBounds_2 l)) ^ (2 * M) =
      1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [valuationIntegerIdentity, explicitBoundsIdentity,
    subIdentity_5]
  generalize (valuationInteger b).1 ⬝ᵥ l.2 - (valuationInteger b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [expInProof_3, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem SymMapSymSymMapData.existsNullCondition_2 (T : SymMapSymSymMapData (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : PhaseSurjectiveSurjectivePhaseData g M, ∀ Ω W κ, IsSymmPosDefCondition Ω → IsSymmPosDefCondition W → T.MatrixDetCondition_2 Ω W κ →
      s.NullCondition Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.phaseEqSym
  have h₁ (b : FactorialCarrier (Fin g) M) :
    ∃ (b' : FactorialCarrier (Fin g) M) (l : _),
    γ.map (explicitBounds_4 b) = explicitBounds_4 b' + explicitBounds_2 l := by
    obtain ⟨b', l, e⟩ :=
      (((γ.hIff M _ _).2 (actionInProof_8 hM dvd_rfl b)).trans
      (γ.map_zero.mvPolynomialCastNeZero h₂ hM)).existsAddIdentitySubSub hM
    exact ⟨b', l, by simpa [nNeValuation, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : ArithmeticActionToGrpCondition 1 (γ.map (explicitBounds_4 b)) (explicitBounds_4 (σ b)) :=
    ⟨l b, by simp [hσ, nNeValuation]⟩
  have h₄ (b : FactorialCarrier (Fin g) M) : phaseInProof_2 b ≠ 0 := expNeZero _
  refine ⟨⟨σ, fun b => phaseInProof_2 b * γ.phase (explicitBounds_4 b) * expInProof_3
    (((l b).1 ⬝ᵥ (l b).2 : ℤ) + explicitBounds (explicitBounds_4 (σ b)) (explicitBounds_2 (l b))) /
    phaseInProof_2 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ mvPowerSeriesPderiv hW h => ?_⟩
  · obtain ⟨b', e⟩ :=
      γ.existsEquivApplySymmApply_2 hM h₂ (actionInProof_8 hM dvd_rfl b)
    exact ⟨b', bIdentity_19 ((h₃ b').symm.trans e)⟩
  · have k (b : FactorialCarrier (Fin g) M) : phaseInProof_2 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, powEqOne_2, one_pow]
    have k' : γ.phase (explicitBounds_4 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by
        ring, pow_mul, valuationIntegerIdentity, ← nNeValuation, γ.powEqOne M _ h₂,
          one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, symEqOne hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ :=
      hχ q ((γ.hIff 4 _ _).1 (hq.trans (γ.map_zero.mvPolynomialCastNeZero (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.actionInProof two_ne_zero (one_dvd 2)).trans ((γ.hIff 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.detEqMvPolynomial mvPowerSeriesPderiv hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 mvPowerSeriesPderiv.1,
      mulIdentity_20 hW.1,
      h.2.2, expDifferentiable, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← elimIdentityEq hW.1,
        mvPolynomialEqExp, elimIdentityEq hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => mvPolynomialInProof_140 Ω (explicitBounds_4 (f i)) j) = of (fun i j =>
      (κ * (γ.phase (explicitBounds_4 (f i)) *
        expInProof_3 (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + explicitBounds (explicitBounds_4 (σ (f i)))
          (explicitBounds_2 (l (f i)))))) *
          ((of fun i j => mvPolynomialInProof_140 W (explicitBounds_4 (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply,
        mvPolynomialEqExp,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, phaseInProof_2 (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, PhaseSurjectiveSurjectivePhaseData.natDegreeIdentity, exponentIdentity mvPowerSeriesPderiv, exponentIdentity hW, mvPolynomialDet, e,
      det_mul_column,
      det_mul, mvPolynomialDet, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, cardEqAdd_2, Function.comp_apply, arithmeticAbelianHeights_2]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem PhaseSurjectiveSurjectivePhaseData.nullEqPow :
    ∃ s : PhaseSurjectiveSurjectivePhaseData g M, s.NullConditionCondition ∧ ∀ Ω, s.null Ω = expInProof M Ω ∧
    s.natDegreeIdentity Ω = fun f => genFinsuppMembership M Ω f ^ 4 := by
  let s : PhaseSurjectiveSurjectivePhaseData g M :=
    ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = expInProof M Ω ∧ s.natDegreeIdentity Ω = fun f => genFinsuppMembership M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [PhaseSurjectiveSurjectivePhaseData.natDegreeIdentity, s]⟩
  have k (Ω) : s.NullCondition Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω mvPowerSeriesPderiv => ⟨Ω, mvPowerSeriesPderiv, k Ω⟩, fun Ω mvPowerSeriesPderiv => ⟨Ω, mvPowerSeriesPderiv, k Ω⟩⟩, h⟩

theorem PhaseSurjectiveSurjectivePhaseData.existsNullCondition (r s : PhaseSurjectiveSurjectivePhaseData g M) :
    ∃ u : PhaseSurjectiveSurjectivePhaseData g M, ∀ Ω W Z, r.NullCondition Ω W → s.NullCondition W Z → u.NullCondition Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.powEqOne, s.powEqOne,
      one_mul], fun χ h => s.relBound_6 _ (r.relBound_6 χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, PhaseSurjectiveSurjectivePhaseData.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, PhaseSurjectiveSurjectivePhaseData.natDegreeIdentity, smul_eq_mul, Function.comp_apply, mul_pow,
      Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem MatrixTranslateIsSymmPhaseCases.existsMatrix_7 {W : Matrix (Fin g) (Fin g) ℂ} (s : MatrixTranslateIsSymmPhaseCases Ω W) :
    ∃ (T : SymMapSymSymMapData (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, IsSymmPosDefCondition Z → IsSymmPosDefCondition (f Z) ∧ (∃ Y, IsSymmPosDefCondition Y ∧ f Y = Z) ∧ ∃ κ,
        T.MatrixDetCondition_2 Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := existsMatrix_3 hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨symMap k hS, addIdentity_148 k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := existsMatrix_2 hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨isSymmTransposeMul k hU, mulIdentity_178 k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, matrixInProof_116 i, rfl, fun Z k =>
      ⟨siegel k i, matrixEqW k i, _, oneDivNeZeroPowMul k i⟩⟩

theorem existsNullCondition_2 (hM : M ≠ 0) (h₂ : Even M) (h : IsSymmPosDefCondition Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases Ω W) : ∃ s : PhaseSurjectiveSurjectivePhaseData g M, s.NullConditionCondition ∧ s.NullCondition Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := PhaseSurjectiveSurjectivePhaseData.nullEqPow (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.existsMatrix_7
    obtain ⟨s, hs⟩ := T.existsNullCondition_2 hM h₂
    have k (Z) (hZImpl : IsSymmPosDefCondition Z) : s.NullCondition Z (f Z) :=
      (hf Z hZImpl).2.2.elim fun κ => hs _ _ κ hZImpl (hf Z hZImpl).1
    obtain ⟨u, hu⟩ := r.existsNullCondition s
    refine ⟨u, ⟨fun X hX => ?_, fun Z hZImpl => ?_⟩, hu _ _ _ r₂ (k _ (reflTail_2 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z hZImpl).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end ExplicitAbelianVarieties

end
