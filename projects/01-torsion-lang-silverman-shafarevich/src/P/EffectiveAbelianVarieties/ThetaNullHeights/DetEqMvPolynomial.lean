import P.EffectiveAbelianVarieties.ThetaNullHeights.ExponentIdentity
import P.EffectiveAbelianVarieties.HermiteReduction.Matrix
import P.EffectiveAbelianVarieties.ThetaNullHeights.SpaceNeMvPolynomial

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : SymMapSymSymMapData ν} {κ : ℂ} {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem symEqTerm (h : Ω.IsSymm) (c a : V ν) (l : ν → ℤ) : ex (sym c a) * term Ω (a + c) l =
    ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a) * (ex (2 * (mvPolynomialPolynomial_4 c l ⬝ᵥ mapsToIdentity Ω a)) * term Ω c l) := by
  have e₁ : mvPolynomialPolynomial_4 (a + c) l = ofRealIdentity a.1 + mvPolynomialPolynomial_4 c l := funext fun i => by simp [mvPolynomialPolynomial_4, ofRealIdentity]; ring
  have e₂ : ∀ b : V ν, (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • mvPolynomialPolynomial_4 b l - ofRealIdentity b.1 := fun b =>
    funext fun i => by simp [mvPolynomialPolynomial_4, ofRealIdentity]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← addEqMul_2, sym, mapsToIdentity, ofReal_sub, ← dotProductEq, Prod.fst_add, Prod.snd_add, addIdentity_68, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct, dotProductMulVecMulVecTransposeEq h (ofRealIdentity a.1) (mvPolynomialPolynomial_4 c l),
    dotProduct_comm (ofRealIdentity c.2)]
  congr 1
  ring

theorem hasDerivAtGtTerm_2 (h : (Ω.map im).PosDef) (c : V ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l, ex (s * (2 * (mvPolynomialPolynomial_4 c l ⬝ᵥ z))) * (mvPolynomialPolynomial_4 c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (mvPolynomialPolynomial_4 c l ⬝ᵥ z) * (mvPolynomialPolynomial_4 c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := expBound_24 h c (Real.pi * (2 * ‖z‖) + 1)
  refine hasDerivAtGtSum_2 one_pos ((expGt.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖mvPolynomialPolynomial_4 c l i‖ ≤ |c.1 i| + |(l i : ℝ)| := (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖mvPolynomialPolynomial_4 c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, normEqExp_2, ← mul_add, ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem hasDerivAtGtSym (h : subringMvPolynomial Ω) (c a : V ν) (j : ν) :
    HasDerivAt (fun t : ℝ => ex (sym c (t • a)) * supportMemIdeal Ω (t • a + c) (some j))
      (a.1 j * intermediateFieldInProof Ω c + Real.pi * I * ∑' l, 2 * (mvPolynomialPolynomial_4 c l ⬝ᵥ mapsToIdentity Ω a) * (mvPolynomialPolynomial_4 c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => ex (s * s * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a))) 0 0 := by
    simpa [ex] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul (hasDerivAtGtIntermediateField h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (hasDerivAtGtTerm_2 h.2 c (mapsToIdentity Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((summableGtElim h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((summableGtElim h.2 (t • a + c) none).of_norm.hasSum.mul_left ((t * a.1 j : ℝ) : ℂ))).mul_left
        (ex (sym c (t • a)))
    rw [← elimIdentity_2, ← elimIdentity_2, intermediateFieldIdentity_3 h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, algebraicIndependentEqZero, ofReal_one, one_mul, mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := symEqTerm h.1 c (t • a) l
    simp only [smulFstSmulSndEq, Prod.smul_fst, symEq_2, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, mvPolynomialPolynomial_4, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [ex, algebraicIndependentEqZero, sym]

theorem SymMapSymSymMapData.MatrixDetCondition_2.symIdentity_33 (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W)
    (hA : ∀ a, mapsToIdentity W (T.map a) = A *ᵥ mapsToIdentity Ω a) (c : V ν) (j : ν) : supportMemIdeal Ω c (some j) =
      κ * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map c)) * ∑ i, supportMemIdeal W (T.map c + nNeValuation 2 T.mulMemOfReal) (some i) * A i j := by
  obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := hasDerivAtGtIntermediateField mvPowerSeriesPderiv c a
  simp only [h.trdegIdentity c, map_smul] at h1
  have h2 := h1.unique ((hasDerivAtGtIntermediateField hW (T.map c + nNeValuation 2 T.mulMemOfReal) (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem SymMapSymSymMapData.MatrixDetCondition_2.termIdentity (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W)
    (hA : ∀ a, mapsToIdentity W (T.map a) = A *ᵥ mapsToIdentity Ω a) (j k : ν) : ∃ δ, ∀ c d, d = T.map c + nNeValuation 2 T.mulMemOfReal →
      ∑' l, mvPolynomialPolynomial_4 c l j * mvPolynomialPolynomial_4 c l k * term Ω c l = κ * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map c)) *
        (intermediateFieldInProof W d * δ + ∑' l, (mvPolynomialPolynomial_4 d l ᵥ* A) j * (mvPolynomialPolynomial_4 d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAtGtSym hW d (T.map a) i).mul_const (A i j)).const_mul (κ * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map c)))
  have h2 := (hasDerivAtGtSym mvPowerSeriesPderiv c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.symIdentity_33 mvPowerSeriesPderiv hW hA, hd, map_add, map_smul, ← T.sym_map c, SpanBoundArithmeticActionCondition.symIdentity_8, SpanBoundArithmeticActionCondition.symIdentity_7,
      ofReal_add, SpanBoundArithmeticActionCondition.addEqMul, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (mvPolynomialPolynomial_4 d l ᵥ* A) k * (mvPolynomialPolynomial_4 d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ => (((summableGtProd hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (mvPolynomialPolynomial_4 d l ᵥ* A) j * (mvPolynomialPolynomial_4 d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (mvPolynomialPolynomial_4 d l ᵥ* A) k * (mvPolynomialPolynomial_4 d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, mvPolynomialPolynomial_4 c l j * mvPolynomialPolynomial_4 c l k * term Ω c l = ∑' l, mvPolynomialPolynomial_4 c l k * (mvPolynomialPolynomial_4 c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have h6Impl : ∑ i, (T.map a).1 i * (intermediateFieldInProof W d * A i j) = intermediateFieldInProof W d * ∑ i, (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, algebraicIndependentEqZero, ofReal_one, one_mul, ← hd, h6Impl] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : SymMapSymSymMapData (Fin g)} {κ : ℂ}

theorem SymMapSymSymMapData.MatrixDetCondition_2.detEqMvPolynomial (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) :
    ∃ B : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℂ, B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      mvPolynomialInProof_140 Ω c = (κ * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map c))) • mvPolynomialInProof_140 W (T.map c + nNeValuation 2 T.mulMemOfReal) ᵥ* B := by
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
  | none => simp [vecMul, dotProduct, Fintype.sum_option, elimIdentityEq mvPowerSeriesPderiv.1, elimIdentityEq hW.1, h.2.2 c, algebraicIndependentEqZero, mul_assoc]
  | some p =>
    rw [elimIdentity_11, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, elimIdentityEq hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [elimIdentity_11, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (summableGtProd hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end ExplicitAbelianVarieties
