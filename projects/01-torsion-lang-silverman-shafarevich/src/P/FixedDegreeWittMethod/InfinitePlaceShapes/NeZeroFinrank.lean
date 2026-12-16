import P.FixedDegreeWittMethod.InfinitePlaceShapes.NumberFieldFactorialCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht)

namespace FinrankCondition_3
variable {F : Type} [Field F]

theorem valueNeZero_117 (hD : MatrixLeadCondition) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (mulEqFactorial M τ).2 i i ≠ 0 := by
  unfold mulEqFactorial
  split_ifs with h
  · obtain ⟨Y, B, hSubmoduleDepMembership⟩ := hD F ι n M τ h
    have hF : ComputableMatrixCondition M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => ComputableMatrixCondition M τ p.1 p.2)
      ⟨(Y, B), hSubmoduleDepMembership⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem logIdentity_116 (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (hvImpl : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos hvImpl).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem hasSumGtSum_2 {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem logEqZero_10 [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem addBound_270 {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem mulIdentity_649 {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end FinrankCondition_3

open FinrankCondition_3 in
theorem neZeroFinrank : FinrankCondition_3 := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, isIntegralInProof_181, -, hFinrankIdentity, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, valuationWithZero_4⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := isIntegralInProof_181.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.matrixInProof_155 ch f j).2 i i ≠ 0 := fun f i =>
    valueNeZero_117 hD _ _ i
  have hBNotMemRoots : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixInProof_155 ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have evalEqNatDegree : (0 : ℕ) < d.evalIff := Nat.ceil_pos.2 (Real.exp_pos _)
  have hvImpl : ∀ a, d.factorialInProof_19 a ≠ 0 := by
    intro a
    cases a
    · simp [NumberFieldMatrixInfinitePlaceData.factorialInProof_19]
    · simp [NumberFieldMatrixInfinitePlaceData.factorialInProof_19, evalEqNatDegree.ne']
  have differentiableOnEqExp : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.finrankEqLogHeight ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixInProof_155 ch f j).2 i i)) -
        ((ch.shape f).valuationEqOne_2 d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.existsSubalgebraAlgebraicIndependent j * Real.log (w (d.factorialInProof_19 (ch.shape f).real))) := by
    intro w f
    have h1 := logIdentity_116 w hX (hBNotMemRoots f) (hu (ch.shape f).real).1 (hvImpl (ch.shape f).real) d.D
      (d.T - 2 * d.polynomialMvPolynomial_2 j - 1) ((ch.shape f).valuationEqOne_2 d.D d.W) (d.existsSubalgebraAlgebraicIndependent j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixInProof_155 ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixInProof_155 ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have hShapeEqInfinitePlace : ∀ v, ch.shape (d.clsInfinitePlace ch v) = d.infinitePlaceInProof v := fun v =>
    (hC.2.1 (d.infinitePlaceInProof v) (hinf v).1 _).1
  have hShapeIdentity_3 : ∀ w, ch.shape (d.clsMatrix ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have hLogIdentity_143 : ∀ v : InfinitePlace F,
      Real.log (v ((d.finrankEqLogHeight ch e).β (some j) (d.clsInfinitePlace ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.matrixInProof_155 ch (d.clsInfinitePlace ch v) j).2 i i)) -
          ((d.infinitePlaceInProof v).valuationEqOne_2 d.D d.W * Real.log (v (d.u true)) + d.existsSubalgebraAlgebraicIndependent j * -d.logEvalIff) := by
    intro v
    have h1 := differentiableOnEqExp v.1 (d.clsInfinitePlace ch v)
    have h2 : v.1 (d.factorialInProof_19 true) = ((d.evalIff : ℕ) : ℝ)⁻¹ := by
      simp only [NumberFieldMatrixInfinitePlaceData.factorialInProof_19, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.evalIff)
    rw [hShapeEqInfinitePlace v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have hLogIdentity_83 : ∀ w : FinitePlace F,
      Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)) -
          (d.κ₁ w).valuationEqOne_2 d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := differentiableOnEqExp w.1 (d.clsMatrix ch w)
    have h2 : w.1 (d.factorialInProof_19 false) = 1 := by simp [NumberFieldMatrixInfinitePlaceData.factorialInProof_19]
    rw [hShapeIdentity_3 w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have hFDivisibility : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.matrixInProof_155 ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ hFDivisibility.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have isometryInProof_8 : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (hFDivisibility.mem_toFinset.2 hw)))
  have hEqInProof_35 : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.matrixInProof_155 ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have hShape_3 : ∀ w ∉ S, (((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [DepTauCardDepData.valuationEqOne_2, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => logEqZero_10 (hEqInProof_35 _ i) hw
  have hLogIdentity_21 : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))) =
      ∑ w ∈ T, Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun hwTImpl => hw ?_
    beta_reduce
    rw [hLogIdentity_83 w, logEqZero_10 isometryInProof_8 hwTImpl, hGf w hwTImpl,
      hShape_3 w fun h => hwTImpl (hST h)]
    ring
  have hFinitePlaceBound_2 : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun hwTImpl => hw (hGf w hwTImpl)
  have E1Impl := hasSumGtSum_2 Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.finrankEqLogHeight ch e).β (some j) (d.clsInfinitePlace ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.matrixInProof_155 ch (d.clsInfinitePlace ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.infinitePlaceInProof v).valuationEqOne_2 d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) (d.existsSubalgebraAlgebraicIndependent j * d.logEvalIff)
    (fun v _ => by rw [hLogIdentity_143 v]; ring)
  have E2 := hasSumGtSum_2 T
    (fun w : FinitePlace F => Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [hLogIdentity_83 w]; ring)
  have submoduleZMod_23 : ∑ w ∈ T, ((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ hwS => by rw [hShape_3 w hwS, zero_mul]).symm
  have E3 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ isometryInProof_8, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have SubPairwiseCondition : d.mvPolynomialInProof_4 ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.matrixInProof_155 ch (d.clsInfinitePlace ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i))) := by
    rw [NumberFieldMatrixInfinitePlaceData.mvPolynomialInProof_4, hFinitePlaceBound_2]
  have FullCondition : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hR0Impl : 0 ≤ isLocalRingMaximalIdeal d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : isLocalRingMaximalIdeal d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : isLocalRingMaximalIdeal d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.infinitePlaceInProof d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left hFinrankIdentity (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have hSphereMembership := addBound_270 hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have hCastNonnegIdentity := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (isLocalRingMaximalIdeal d S / finrank ℚ F)
    (d.mvPolynomialInProof_4 ch j / finrank ℚ F) hR0Impl hR1 (by linarith [hSphereMembership])
  have hMulLeMulOfNonnegLeftIdentity_26 := mul_le_mul_of_nonneg_left hCastNonnegIdentity hd.le
  rw [mulIdentity_649 hd.ne'] at hMulLeMulOfNonnegLeftIdentity_26
  have frameInProof_9 := congrArg (fun z : ℝ => (d.D : ℝ) * z) E3
  have extInProof_11 := congrArg (fun z : ℝ => ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) * z) SubPairwiseCondition
  simp only [mul_add, mul_zero, mul_neg] at frameInProof_9 extInProof_11
  rw [infinitePlaceMult_2, hLogIdentity_21, E1Impl, E2, submoduleZMod_23, FullCondition]
  unfold isLocalRingMaximalIdeal at hMulLeMulOfNonnegLeftIdentity_26
  linarith

end Arithmetic.FixedDegree
