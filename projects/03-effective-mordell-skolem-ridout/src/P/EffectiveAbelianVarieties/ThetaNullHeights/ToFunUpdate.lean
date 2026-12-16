import P.EffectiveAbelianVarieties.ThetaNullHeights.MatrixDetCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.NormLeExp

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def matrixInProof_399 (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
theorem updateEqSingle {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem symIdentity_44 (i : ν) (a b : V ν) :
    sym (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = sym a b := by
  simp only [sym, updateEqSingle, add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single,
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
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, weierstrassPIdentity]⟩
  hEqInProof_8 l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, weierstrassPIdentity]⟩
  sym_map := symIdentity_44 i

omit [Fintype ν] [DecidableEq ν] in
theorem valuePos_46 (h : subringMvPolynomial W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem valueNeZero_105 (h : subringMvPolynomial W) (i : ν) : W i i ≠ 0 := fun h0 => by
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
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i (((W *ᵥ x) i - s) / W i i) := by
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

theorem matrixIdentity_780 (h : subringMvPolynomial W) (i : ν) (a : V ν) :
    mapsToIdentity (matrixInProof_116 i W) ((toFunUpdate i).map a) = matrixInProof_399 i W *ᵥ mapsToIdentity W a := by
  have hτ := valueNeZero_105 h i
  have hx : Function.update (ofRealIdentity a.1) i 0 i = 0 := Function.update_self ..
  have e1 : ofRealIdentity ((toFunUpdate i).map a).1 = Function.update (Function.update (ofRealIdentity a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, ofRealIdentity, toFunUpdate]
  have e2 : ofRealIdentity ((toFunUpdate i).map a).2 = Function.update (ofRealIdentity a.2) i (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, ofRealIdentity, toFunUpdate]
  have e3Impl (j : ν) : (W *ᵥ Function.update (ofRealIdentity a.1) i 0) j = (W *ᵥ ofRealIdentity a.1) j - W j i * a.1 i := by
    rw [updateEqSingle, mulVec_add]
    simp [ofRealIdentity]; ring
  funext j
  rw [matrixEqMul_30, mapsToIdentity, e1, e2, matrixEqUpdate W hx]
  by_cases hj : j = i
  · subst hj
    simp only [mapsToIdentity, Pi.add_apply, Function.update_self, e3Impl, ite_true, ofRealIdentity]
    field_simp; ring
  · simp only [mapsToIdentity, Pi.add_apply, Function.update_of_ne hj, e3Impl, hj, ite_false, ofRealIdentity]
    field_simp; ring

omit [Fintype ν] in
theorem matrixIsSymm_5 (h : W.IsSymm) (i : ν) : (matrixInProof_116 i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrixInProof_116, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem updateEqPow (h : subringMvPolynomial W) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ matrixInProof_116 i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [matrixEqUpdate W hx, updateEqSingle x, add_dotProduct, single_dotProduct, Function.update_self,
    updateEqSingle, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem siegel (h : subringMvPolynomial W) (i : ν) : subringMvPolynomial (matrixInProof_116 i W) := by
  have hs := matrixIsSymm_5 h.1 i
  have hτ := valueNeZero_105 h i
  have hp := valuePos_46 h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) : star y ⬝ᵥ Ω.map im *ᵥ y = (ofRealIdentity y ⬝ᵥ Ω *ᵥ ofRealIdentity y).im := by
    rw [dotProductGt_2, mulVecDotProductGt_2, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : ofRealIdentity x' i = 0 := by simp [ofRealIdentity, hx']
  have e1 : ofRealIdentity x = Function.update (ofRealIdentity x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, ofRealIdentity, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ ofRealIdentity x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ ofRealIdentity x') i) / W i i, by field_simp; ring⟩
  have e2 : ofRealIdentity (x' + Pi.single i s.re) = ofRealIdentity x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, ofRealIdentity]
  have e3Impl : ofRealIdentity x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ ofRealIdentity x') i := by
    rw [dotProductMulVecMulVecTransposeEq h.1, single_dotProduct]
  have e4 : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (matrixInProof_116 i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 * (W i i).im := by
    rw [form, form, e1, updateEqPow h hx, e2, mulVec_add, add_dotProduct, dotProduct_add, e3Impl,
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
      · have : ofRealIdentity (0 : ν → ℝ) = 0 := by funext k; simp [ofRealIdentity]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem matrixEqMul_52 {i : ν} (hτ : W i i ≠ 0) : matrixInProof_116 i (matrixInProof_116 i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrixInProof_116, hj, hk] <;> field_simp
  ring

theorem matrixEqW (h : subringMvPolynomial W) (i : ν) : ∃ Z, subringMvPolynomial Z ∧ matrixInProof_116 i Z = W := by
  have h2 := siegel (siegel h i) i
  refine ⟨_, siegel h2 i, ?_⟩
  rw [matrixEqMul_52 (valueNeZero_105 h2 i), matrixEqMul_52 (valueNeZero_105 h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end ExplicitAbelianVarieties
