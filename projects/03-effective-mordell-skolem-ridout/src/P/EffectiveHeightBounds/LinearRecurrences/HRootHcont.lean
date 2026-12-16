module
public import P.EffectiveHeightBounds.LinearRecurrences.ComputableCondition

@[expose] public section

namespace Arithmetic.Roth.Subspace
open NumberField Polynomial

private lemma unfoldAbsSumLeSumAbs {s : ℕ} (D : ℕ) {x : Fin s → ℂ} (hx : ArithmeticRothCondition_2 x) :
    |arithmeticRoth_43 D x| ≤ 2 * s := by
  unfold arithmeticRoth_43
  calc |∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
      ≤ ∑ j, |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin s, (2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
            ≤ ‖x j ^ (D : ℤ) + x j ^ (-(D : ℤ))‖ := Complex.abs_re_le_norm _
          _ ≤ ‖x j ^ (D : ℤ)‖ + ‖x j ^ (-(D : ℤ))‖ := norm_add_le _ _
          _ = 2 := by rw [norm_zpow, norm_zpow, hx j]; norm_num
    _ = 2 * s := by simp [mul_comm]

private lemma continuousAtGt_9 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0) :
    ContinuousAt (fun y => (arithmeticRoth_16 c e y).re) x := by
  unfold arithmeticRoth_16 arithmeticRoth_11
  refine Complex.continuous_re.continuousAt.comp ?_
  refine tendsto_finsetSum _ fun i _ => ?_
  refine continuousAt_const.mul ?_
  refine tendsto_finsetProd _ fun j _ => ?_
  exact (continuous_apply j).continuousAt.zpow₀ _ (Or.inl (hx j))

private lemma isCompactInProof_2 (s : ℕ) : IsCompact {x : Fin s → ℂ | ArithmeticRothCondition_2 x} := by
  have h : {x : Fin s → ℂ | ArithmeticRothCondition_2 x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [ArithmeticRothCondition_2]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere 0 1

private lemma evalRingHomEqMatrix {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ[X])
    (y u : ℂ) : ((polynomialInProof_14 A).map (evalRingHom y)).eval u =
      (Matrix.of fun a b => (if a = b then y else 0) - (A a b).eval u).det := by
  have hC : (evalRingHom y).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := RingHom.ext fun z => by simp
  have h := RingHom.map_det ((evalRingHom u).comp (mapRingHom (evalRingHom y)))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : ℂ →+* ℂ[X]))
  unfold polynomialInProof_14
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom] at h
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
    Function.comp_apply, coe_evalRingHom, coe_mapRingHom]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma polynomialEqMapRingHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R[X]) :
    polynomialInProof_14 (A.map (Polynomial.map f)) = (polynomialInProof_14 A).map (mapRingHom f) := by
  have hC : (mapRingHom f).comp (C : R →+* R[X]) = (C : S →+* S[X]).comp f :=
    RingHom.ext fun z => by simp
  have h := RingHom.map_det (mapRingHom (mapRingHom f))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : R →+* R[X]))
  rw [coe_mapRingHom] at h
  unfold polynomialInProof_14
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma valueNeZero_239 {R : Type} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R[X]) : polynomialInProof_14 A ≠ 0 := by
  have h1 : (polynomialInProof_14 A).coeff 0 = (Matrix.of fun a b => (A a b).coeff 0).charpoly := by
    unfold polynomialInProof_14
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
    unfold Matrix.charpoly
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [eval_map, eval₂_at_zero]
  intro h0
  have h2 := (Matrix.charpoly_monic (Matrix.of fun a b => (A a b).coeff 0)).ne_zero
  rw [← h1, h0, coeff_zero] at h2
  exact h2 rfl

private lemma evalRingHomEqZero {s D : ℕ} (hD : 0 < D)
    (A : Matrix (Fin s → Fin (2 * D)) (Fin s → Fin (2 * D)) ℂ[X]) (u y : ℂ) (x : Fin s → ℂ)
    (hrel : ∀ a, ∑ b, (A a b).eval u * arithmeticRoth_11 x (finsuppEquivFunOnFinite D b) =
      y * arithmeticRoth_11 x (finsuppEquivFunOnFinite D a)) :
    ((polynomialInProof_14 A).map (evalRingHom y)).eval u = 0 := by
  rw [evalRingHomEqMatrix]
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun b => arithmeticRoth_11 x (finsuppEquivFunOnFinite D b), fun hvImpl => ?_, ?_⟩
  · have h := congrFun hvImpl (fun _ => ⟨D, by omega⟩)
    simp [finsuppEquivFunOnFinite, arithmeticRoth_11] at h
  · ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, hrel a,
      sub_self]

theorem hRootHcont : ArithmeticRothCondition_34 := by
  intro hRootInProof_11 shiftInProof_6 hi'0InProof skelInProof_2 hRoot _ K _ _ σ s m D₀ h c e he hc hRealEqTrue
  have hNeInProof : ({x : Fin s → ℂ | ArithmeticRothCondition_2 x}).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  have hcont : ContinuousOn (fun x => (arithmeticRoth_16 (fun i => σ (c i)) e x).re)
      {x | ArithmeticRothCondition_2 x} :=
    continuousOn_of_forall_continuousAt fun x hx =>
      continuousAtGt_9 _ e fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
  obtain ⟨xs, hxs, hminImpl⟩ := (isCompactInProof_2 s).exists_isMinOn hNeInProof hcont
  rw [isMinOn_iff] at hminImpl
  by_cases hpos : 0 ≤ (arithmeticRoth_16 (fun i => σ (c i)) e xs).re
  · exact Or.inl fun x hx => hpos.trans (hminImpl x hx)
  right
  push Not at hpos
  refine ⟨xs, hxs, ?_⟩
  obtain ⟨A, hAevalEqMulLeMulRight, hByIdentity_48, hCoeMapRingHom⟩ := shiftInProof_6 K σ s m D₀ h c e he hc
  have hNNRealIdentity : 0 < arithmeticRoth_8 s D₀ := by simp [arithmeticRoth_8]
  have key : ∀ t : ℝ, 0 < t → ∃ x : Fin s → ℂ,
      (arithmeticRoth_16 (fun i => σ (c i)) e xs).re ≤ (arithmeticRoth_16 (fun i => σ (c i)) e x).re ∧
      (arithmeticRoth_16 (fun i => σ (c i)) e x).re ≤
        (arithmeticRoth_16 (fun i => σ (c i)) e xs).re + 4 * s * t ∧
      (arithmeticRoth_16 (fun i => σ (c i)) e x).im = 0 ∧
      ((polynomialInProof_14 (A.map (Polynomial.map σ))).map
        (evalRingHom (arithmeticRoth_16 (fun i => σ (c i)) e x))).eval
          (1 / ((t : ℂ) * (arithmeticRoth_8 s D₀ : ℂ))) = 0 := by
    intro t ht
    obtain ⟨x, hx, hCardConditionEqBy, hxrel⟩ := hRootInProof_11 s m (fun i => σ (c i)) e hRealEqTrue (arithmeticRoth_8 s D₀) t ht
    refine ⟨x, hminImpl x hx, ?_, hRealEqTrue x hx, ?_⟩
    · have h1 := hCardConditionEqBy xs hxs
      have h2 := abs_le.mp (unfoldAbsSumLeSumAbs (arithmeticRoth_8 s D₀) hx)
      have h3 := abs_le.mp (unfoldAbsSumLeSumAbs (arithmeticRoth_8 s D₀) hxs)
      have h4 : arithmeticRoth_43 (arithmeticRoth_8 s D₀) xs - arithmeticRoth_43 (arithmeticRoth_8 s D₀) x ≤ 4 * s := by
        linarith [h2.1, h3.2]
      nlinarith [mul_le_mul_of_nonneg_left h4 ht.le]
    · refine evalRingHomEqZero hNNRealIdentity _ _ _ x fun a => ?_
      have hx0 : ∀ j, x j ≠ 0 := fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      exact hCoeMapRingHom _ x hx0 (fun j => hxrel j) a
  have subfieldInProof_129 := hi'0InProof (Fin s → Fin (2 * arithmeticRoth_8 s D₀)) (A.map (Polynomial.map σ))
    ((arithmeticRoth_16 (fun i => σ (c i)) e xs).re : ℂ) fun ε hε U => by
      obtain ⟨V, hV⟩ : ∃ V : ℝ, V = |U| + 4 * s / ε + 1 := ⟨_, rfl⟩
      have hENNRealIdentity_2 : 0 < V := by rw [hV]; positivity
      have hDr : (1 : ℝ) ≤ (arithmeticRoth_8 s D₀ : ℝ) := by exact_mod_cast hNNRealIdentity
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((arithmeticRoth_8 s D₀ : ℝ) * V) := ⟨_, rfl⟩
      have htposImpl : 0 < t := by rw [ht]; positivity
      have hMulIdentity_128 : t * ((arithmeticRoth_8 s D₀ : ℝ) * V) = 1 := by
        rw [ht]
        field_simp
      obtain ⟨x, h1, h2, h3, h4⟩ := key t htposImpl
      refine ⟨1 / ((t : ℂ) * (arithmeticRoth_8 s D₀ : ℂ)), arithmeticRoth_16 (fun i => σ (c i)) e x, ?_, ?_,
        h4⟩
      · have hu : 1 / ((t : ℂ) * (arithmeticRoth_8 s D₀ : ℂ)) = ((V : ℝ) : ℂ) := by
          have hV' : V = 1 / (t * (arithmeticRoth_8 s D₀ : ℝ)) := by
            field_simp
            linarith
          rw [hV']
          push_cast
          rfl
        rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hENNRealIdentity_2, hV]
        have : 0 ≤ 4 * (s : ℝ) / ε := by positivity
        linarith [le_abs_self U]
      · have hfx : arithmeticRoth_16 (fun i => σ (c i)) e x =
            ((arithmeticRoth_16 (fun i => σ (c i)) e x).re : ℂ) := by
          apply Complex.ext <;> simp [h3]
        rw [hfx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        have hPowStrictBound_2 : ε * (4 * s / ε) = 4 * s := by field_simp
        have hValuationLeOneIffIdentity_3 : 4 * (s : ℝ) < ε * V := by
          rw [hV]
          nlinarith [abs_nonneg U, mul_nonneg hε.le (abs_nonneg U)]
        have htV : t * V ≤ 1 := by
          nlinarith [mul_le_mul_of_nonneg_left hDr (mul_pos htposImpl hENNRealIdentity_2).le]
        nlinarith [mul_lt_mul_of_pos_right hValuationLeOneIffIdentity_3 htposImpl, mul_le_mul_of_nonneg_left htV hε.le]
  rw [polynomialEqMapRingHom σ A, leadingCoeff_map_of_injective (map_injective σ σ.injective),
    coe_mapRingHom] at subfieldInProof_129
  obtain ⟨hH, hdegImpl⟩ := skelInProof_2 K (Fin s → Fin (2 * arithmeticRoth_8 s D₀)) (arithmeticRoth_14 s D₀)
    (arithmeticRoth_17 s m D₀ h) A hAevalEqMulLeMulRight hByIdentity_48
  have hcard : Fintype.card (Fin s → Fin (2 * arithmeticRoth_8 s D₀)) = (2 * arithmeticRoth_8 s D₀) ^ s := by simp
  rw [hcard] at hH hdegImpl
  have hp : (polynomialInProof_14 A).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (valueNeZero_239 A)
  have hysImpl : ((arithmeticRoth_16 (fun i => σ (c i)) e xs).re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne
  have hR := hRoot K σ (polynomialInProof_14 A).leadingCoeff _ hp (fun l => hH _ l) _ hysImpl subfieldInProof_129
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hpos] at hR
  have hG : ((polynomialInProof_14 A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      factorialInProof_32 ((2 * arithmeticRoth_8 s D₀) ^ s) (arithmeticRoth_14 s D₀) (arithmeticRoth_17 s m D₀ h)) ≤
      (factorialInProof_36 (Module.finrank ℚ K) s m D₀ h : ℝ) := by
    unfold factorialInProof_36
    push_cast
    gcongr
    exact_mod_cast hdegImpl _
  have inlInProof_58 : 0 < ((polynomialInProof_14 A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      factorialInProof_32 ((2 * arithmeticRoth_8 s D₀) ^ s) (arithmeticRoth_14 s D₀) (arithmeticRoth_17 s m D₀ h)) := by
    positivity
  have h1 := one_div_le_one_div_of_le inlInProof_58 hG
  rw [neg_div]
  linarith

end Arithmetic.Roth.Subspace
