import P.ExplicitAbelianVarieties.ThetaFunctions.ExpValuationInteger
import P.ExplicitAbelianVarieties.ThetaConstants.MatrixDetCondition
import P.ExplicitAbelianVarieties.ThetaConstants.Shift

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def matrixInProof_399 (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
private theorem updateEqSingle {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem updateIdentity_35 (i : ν) (a b : FinInProof ν) :
    explicitBounds (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = explicitBounds a b := by
  simp only [explicitBounds, updateEqSingle, add_dotProduct, dotProduct_add,
    single_dotProduct, dotProduct_single,
    Pi.add_apply, Pi.single_eq_same]
  ring

def toFunUpdate (i : ν) : SymMapSymSymMapData ν where
  map :=
    { toFun a := (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      invFun a := (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, add_comm]
      map_smul' := fun c a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      left_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      right_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h] }
  mulMemOfReal := 0
  hEqInProof_10 l := ⟨(Function.update l.1 i (-l.2 i), Function.update l.2 i (l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, explicitBounds_2]⟩
  hEqInProof_8 l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, explicitBounds_2]⟩
  sym_map := updateIdentity_35 i

omit [Fintype ν] [DecidableEq ν] in
theorem valuePos_46 (h : IsSymmPosDefCondition W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem valueNeZero_105 (h : IsSymmPosDefCondition W) (i : ν) : W i i ≠ 0 := fun h0 => by
  simpa [h0] using valuePos_46 h i

theorem matrixIdentity_364 (i : ν) (W : Matrix ν ν ℂ) : (matrixInProof_399 i W).det = 1 / W i i := by
  rw [matrixInProof_399, ← cramer_apply, cramer_one]
  simp

theorem matrixEqMul_30 (i : ν) (W : Matrix ν ν ℂ) (z : ν → ℂ) (j : ν) :
    (matrixInProof_399 i W *ᵥ z) j = if j = i then z i / W i i else z j - W j i * z i / W i i := by
  have : (matrixInProof_399 i W *ᵥ z) j =
      Function.update ((1 : Matrix ν ν ℂ) j) i ((if j = i then 1 else -W j i) / W i i) ⬝ᵥ z := rfl
  rw [this, updateEqSingle, add_dotProduct, single_dotProduct]
  have h1 : (1 : Matrix ν ν ℂ) j ⬝ᵥ z = z j := congrFun (one_mulVec z) j
  rw [h1]
  by_cases h : j = i
  · subst h; simp; ring
  · simp [h]; ring

theorem matrixEqUpdate (W : Matrix ν ν ℂ) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    matrixInProof_116 i W *ᵥ Function.update x i s =
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i
        (((W *ᵥ x) i - s) / W i i) := by
  rw [updateEqSingle x, mulVec_add, hx, sub_zero]
  funext j
  by_cases hj : j = i
  · subst hj
    have : (matrixInProof_116 j W *ᵥ x) j = (W *ᵥ x) j / W j j := by
      simp only [mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · simp [hk, hx]
      · simp [matrixInProof_116, hk]; ring
    rw [Pi.add_apply, this]
    simp [matrixInProof_116]; ring
  · have : (matrixInProof_116 i W *ᵥ x) j = (W *ᵥ x) j - W j i * (W *ᵥ x) i / W i i := by
      simp only [mulVec, dotProduct, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · simp [hk, hx]
      · simp [matrixInProof_116, hk, hj]; ring
    rw [Pi.add_apply, this]
    simp [matrixInProof_116, hj]; ring

theorem matrixIdentity_1157 (h : IsSymmPosDefCondition W) (i : ν) (a : FinInProof ν) :
    explicitBounds_3 (matrixInProof_116 i W) ((toFunUpdate i).map a) = matrixInProof_399 i W *ᵥ explicitBounds_3 W
      a := by
  have hτ := valueNeZero_105 h i
  have hx : Function.update (explicitBounds_5 a.1) i 0 i = 0 := Function.update_self ..
  have e1 : explicitBounds_5 ((toFunUpdate i).map a).1 = Function.update
    (Function.update (explicitBounds_5 a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, explicitBounds_5, toFunUpdate]
  have e2 : explicitBounds_5 ((toFunUpdate i).map a).2 = Function.update (explicitBounds_5 a.2) i
    (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, explicitBounds_5, toFunUpdate]
  have e3Impl (j : ν) :
    (W *ᵥ Function.update (explicitBounds_5 a.1) i 0) j = (W *ᵥ explicitBounds_5 a.1) j - W j i * a.1
    i := by
    rw [updateEqSingle, mulVec_add]
    simp [explicitBounds_5]; ring
  funext j
  rw [matrixEqMul_30, explicitBounds_3, e1, e2, matrixEqUpdate W hx]
  by_cases hj : j = i
  · subst hj
    simp only [explicitBounds_3, Pi.add_apply, Function.update_self, e3Impl, ite_true, explicitBounds_5]
    field_simp; ring
  · simp only [explicitBounds_3, Pi.add_apply, Function.update_of_ne hj, e3Impl, hj, ite_false,
      explicitBounds_5]
    field_simp; ring

omit [Fintype ν] in
private theorem matrixIsSymm_5 (h : W.IsSymm) (i : ν) : (matrixInProof_116 i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk :
    k = i <;> simp [matrixInProof_116, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem updateEqPow (h : IsSymmPosDefCondition W) {i : ν} {x : ν →
    ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ matrixInProof_116 i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [matrixEqUpdate W hx, updateEqSingle x, add_dotProduct, single_dotProduct,
    Function.update_self,
    updateEqSingle, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem siegel (h : IsSymmPosDefCondition W) (i : ν) :
    IsSymmPosDefCondition (matrixInProof_116 i W) := by
  have hs := matrixIsSymm_5 h.1 i
  have hτ := valueNeZero_105 h i
  have hp := valuePos_46 h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) :
    star y ⬝ᵥ Ω.map im *ᵥ y = (explicitBounds_5 y ⬝ᵥ Ω *ᵥ explicitBounds_5 y).im := by
    rw [dotProductGt, mulVecDotProductGt, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : explicitBounds_5 x' i = 0 := by simp [explicitBounds_5, hx']
  have e1 : explicitBounds_5 x = Function.update (explicitBounds_5 x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, explicitBounds_5, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ explicitBounds_5 x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ explicitBounds_5 x') i) / W i i, by field_simp; ring⟩
  have e2 : explicitBounds_5 (x' + Pi.single i s.re) = explicitBounds_5 x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, explicitBounds_5]
  have e3Impl : explicitBounds_5 x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ explicitBounds_5 x') i := by
    rw [dotProductMulVecDotProductCommEq h.1, single_dotProduct]
  have e4 : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (matrixInProof_116 i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 *
        (W i i).im := by
    rw [form, form, e1, updateEqPow h hx, e2, mulVec_add, add_dotProduct,
      dotProduct_add, e3Impl,
      single_dotProduct, Pi.add_apply, e4, hs',
      show ((x i : ℂ) - s * W i i - x i) ^ 2 / W i i = s * s * W i i by field_simp; ring]
    simp
    ring
  rw [key]
  by_cases hy : x' + Pi.single i s.re = 0
  · have hreImpl : s.re = 0 := by simpa [hx'] using congrFun hy i
    have h0 : x' = 0 := by simpa   [hreImpl] using hy
    have himImpl : s.im ≠ 0 := fun himImpl => hx0 <| funext fun j => by
      have hs0 : s = 0 := Complex.ext hreImpl himImpl
      by_cases hj : j = i
      · have : explicitBounds_5 (0          : ν → ℝ) = 0 := by funext k; simp [explicitBounds_5]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem matrixEqMul_52 {i : ν} (hτ : W i i ≠ 0) :
    matrixInProof_116 i (matrixInProof_116 i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrixInProof_116, hj, hk] <;> field_simp
  ring

theorem matrixEqW (h : IsSymmPosDefCondition W) (i : ν) :
    ∃ Z, IsSymmPosDefCondition Z ∧ matrixInProof_116 i Z = W := by
  have h2 := siegel (siegel h i) i
  refine ⟨_, siegel h2 i, ?_⟩
  rw [matrixEqMul_52 (valueNeZero_105 h2 i), matrixEqMul_52 (valueNeZero_105 h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def toFunUpdate_2 (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem singleEqPow_4 (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add,
    dotProductMulVecDotProductCommEq h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem addIdentity_618 (h : IsSymmPosDefCondition W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ matrixInProof_399 i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := valueNeZero_105 h i
  have e : matrixInProof_399 i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [matrixEqMul_30]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProductMulVecDotProductCommEq h.1,
    single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem jacobiThetaIdentity (h : IsSymmPosDefCondition W) (i : ν) (z : ν → ℂ) : expInProof_21 W z = ∑' m :
    {m : ν → ℤ // m i = 0},
    expInProof_3 ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := sumBound_14 h.2
  have hs : Summable fun l : ν → ℤ =>
    expInProof_3 ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (expGt_3.mul_left _) fun l =>
      normLeExp_2 (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by
        simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [expInProof_21, ← (toFunUpdate_2 i).tsum_eq]
  refine ((toFunUpdate_2 i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((toFunUpdate_2 i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i
    (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [toFunUpdate_2, m.2]
    · simp [toFunUpdate_2, hj]
  simp only [Function.comp_apply, e]
  rw [singleEqPow_4 h.1, expIdentity_4, jacobiTheta₂_term]
  simp only [expInProof_3]
  congr 2
  ring

private theorem powIdentity_418 (h : IsSymmPosDefCondition W) (i : ν) (z : ν → ℂ) :
    expInProof_21 W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * expInProof_3 (-(z i ^ 2 / W i i)) * expInProof_21
      (matrixInProof_116 i W) (matrixInProof_399 i W *ᵥ z) := by
  have h0 := valueNeZero_105 h i
  rw [jacobiThetaIdentity h i, jacobiThetaIdentity (siegel h i) i,
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : matrixInProof_116 i W *ᵥ x = matrixInProof_399 i W *ᵥ W *ᵥ x := by
    have e := matrixEqUpdate W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, matrixEqMul_30]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : matrixInProof_116 i W i i = -1 / W i i := by simp [matrixInProof_116]
  have e3Impl : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = expInProof_3
    (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [expInProof_3]
    congr 1
    ring
  have e4 : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ matrixInProof_399 i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [addIdentity_618 h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, e3Impl, ← mulVec_smul, ← mulVec_add, matrixEqMul_30,
    matrixEqMul_30,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have e5 := congrArg expInProof_3 e4
  rw [expIdentity_4, expIdentity_4] at e5
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i)
    (-1 / W i i)) * e5

theorem oneDivNeZeroPowMul (h : IsSymmPosDefCondition W) (i : ν) :
    (toFunUpdate i).MatrixDetCondition_2 W (matrixInProof_116 i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := valueNeZero_105 h i
  refine ⟨one_div_ne_zero ?_, ⟨matrixInProof_399 i W, ?_, matrixIdentity_1157 h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [matrixIdentity_364, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ),
      cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : nNeValuation 2 (toFunUpdate i).mulMemOfReal = 0 := by
      rw [show (toFunUpdate i).mulMemOfReal = 0 from rfl]
      ext j <;> simp [nNeValuation, explicitBounds_2]
    have e1 : explicitBounds_5 ((toFunUpdate i).map a).1 = explicitBounds_5 a.1 + Pi.single i
      (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((toFunUpdate i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [explicitBounds_5]
      · simp [explicitBounds_5, hj]
    have e2 : explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 W a + -(explicitBounds_3 W a i ^ 2 / W i i) =
        explicitBounds_5 ((toFunUpdate i).map a).1 ⬝ᵥ matrixInProof_399 i W *ᵥ explicitBounds_3 W a := by
      have e3Impl : explicitBounds_3 W a i = (W *ᵥ explicitBounds_5 a.1) i + a.2 i := rfl
      rw [addIdentity_618 h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, e3Impl, explicitBounds_5,
        MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, expDifferentiable, add_zero, expInProof_6, expInProof_6, matrixIdentity_1157 h,
      powIdentity_418 h i, ← e2, expIdentity_4]
    simp only [explicitBounds, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero,
      mul_zero, expEqOne]
    ring

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem ArithmeticActionToGrpCondition.reflImpl (n : ℕ) (a : FinInProof ν) : ArithmeticActionToGrpCondition n a a :=
  ⟨0, by rw [nNeValuation, valueEqZero_64, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem ArithmeticActionToGrpCondition.trans {n : ℕ} {a b c : FinInProof ν} (h : ArithmeticActionToGrpCondition n a b)
    (h' : ArithmeticActionToGrpCondition n b c) :
    ArithmeticActionToGrpCondition n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by
    rw [← sub_add_sub_cancel a b c, hl, hl', nNeValuation, nNeValuation, nNeValuation, addIdentity_14,
      smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem ArithmeticActionToGrpCondition.mvPolynomialCastNeZero {n : ℕ} {a b : FinInProof ν} (hn : Even n) (h0 : n ≠ 0)
    (h : ArithmeticActionToGrpCondition 2 a b) :
    ArithmeticActionToGrpCondition n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have mvPolynomialInProof : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, nNeValuation, nNeValuation, explicitBoundsEq, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem PhaseMapZeroEvenPhaseData.existsSubZeroMapZero (γ : PhaseMapZeroEvenPhaseData ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (nNeValuation M l) = nNeValuation M l' := by
  obtain ⟨l', hl⟩ :=
    ((γ.hIff M (nNeValuation M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.mvPolynomialCastNeZero hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem PhaseMapZeroEvenPhaseData.nullEqPow : ∃ γ : PhaseMapZeroEvenPhaseData ν, ∀ Ω, γ.NullCondition Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, ArithmeticActionToGrpCondition.reflImpl _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem PhaseMapZeroEvenPhaseData.existsNullCondition (γ δ : PhaseMapZeroEvenPhaseData ν) :
    ∃ ε : PhaseMapZeroEvenPhaseData ν, ∀ Ω W Z, γ.NullCondition Ω W → δ.NullCondition W Z → ε.NullCondition Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.hIff n _ _).trans (γ.hIff n a a'),
    ((δ.hIff 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.phaseEqOne, δ.phaseEqOne, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.existsSubZeroMapZero hM h0 l
      rw [mul_pow, hl, γ.powEqOne M l hM, δ.powEqOne M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end ExplicitAbelianVarieties

end
