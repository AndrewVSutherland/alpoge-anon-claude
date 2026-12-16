import P.EffectiveHeightBounds.LinearRecurrences.Matrix
import P.EffectiveHeightBounds.LinearRecurrences.ValueNonneg
import P.EffectiveHeightBounds.LinearRecurrences.IsCompactExistsIsMinOn
import P.EffectiveHeightBounds.LinearRecurrences.PolynomialHcont

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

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


theorem matrixEqZero_167 {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (σ : R →+* ℂ)
    (hRealEqTrue : ∀ x, ArithmeticRothCondition_2 x → (arithmeticRoth_16 (fun i => σ (c i)) e x).im = 0)
    {xs : Fin s → ℂ} (hxs : ArithmeticRothCondition_2 xs)
    (hminImpl : ∀ x, ArithmeticRothCondition_2 x → (arithmeticRoth_16 (fun i => σ (c i)) e xs).re ≤
      (arithmeticRoth_16 (fun i => σ (c i)) e x).re) :
    (polynomialInProof_14 ((matrixInProof_309 D₀ c e).map (Polynomial.map σ))).leadingCoeff.eval
      ((arithmeticRoth_16 (fun i => σ (c i)) e xs).re : ℂ) = 0 := by
  set A := matrixInProof_309 D₀ c e with hA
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
    obtain ⟨x, hx, hCardConditionEqBy, hxrel⟩ :=
      isCompactExistsIsMinOn s m (fun i => σ (c i)) e hRealEqTrue (arithmeticRoth_8 s D₀) t ht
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
      simpa only [Matrix.map_apply, eval_map] using
        matrixEqMul_47 D₀ c e he σ _ x hx0 (fun j => hxrel j) a
  exact polynomialHcont (Fin s → Fin (2 * arithmeticRoth_8 s D₀)) (A.map (Polynomial.map σ))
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

def matrixLeadingCoeff {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) : S[X] :=
  (polynomialInProof_14 (matrixInProof_309 D₀ c e)).leadingCoeff.trailingCoeff

theorem valueNeZero_302 {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) : matrixLeadingCoeff D₀ c e ≠ 0 :=
  trailingCoeff_nonzero_iff_nonzero.2 (leadingCoeff_ne_zero.2 (valueNeZero_239 _))

private lemma evalGt_35 {S : Type} [CommRing S] {s m : ℕ} (σ : S →+* ℂ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) :
    Continuous fun q : ℝ × {z : Fin s → ℂ // ArithmeticRothCondition_2 z} =>
      (arithmeticRoth_16 (fun i => (c i).eval₂ σ (q.1 : ℂ)) e q.2.1).re := by
  have hNeInProof : ∀ (z : {z : Fin s → ℂ // ArithmeticRothCondition_2 z}) (j : Fin s), z.1 j ≠ 0 := fun z j h0 => by
    have h1 := z.2 j
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  unfold arithmeticRoth_16 arithmeticRoth_11
  refine Complex.continuous_re.comp (continuous_finset_sum _ fun i _ => ?_)
  refine Continuous.mul ?_ (continuous_finset_prod _ fun j _ => ?_)
  · have h : (fun q : ℝ × {z : Fin s → ℂ // ArithmeticRothCondition_2 z} => (c i).eval₂ σ (q.1 : ℂ)) =
        fun q => ((c i).map σ).eval (q.1 : ℂ) := by
      funext q
      rw [eval_map]
    rw [h]
    exact ((c i).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)
  · exact Continuous.zpow₀ ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
      _ fun q => Or.inl (hNeInProof q.2 j)

theorem evalNonnegInProof_3 {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ}
    (D₀ : ℕ) (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (σ : S →+* ℂ) {X₀ : ℝ}
    (hRealEqTrue : ∀ (x : ℝ) (z : Fin s → ℂ), ArithmeticRothCondition_2 z →
      (arithmeticRoth_16 (fun i => (c i).eval₂ σ (x : ℂ)) e z).im = 0)
    (hX : ∀ x : ℝ, X₀ < x → (matrixLeadingCoeff D₀ c e).eval₂ σ (x : ℂ) ≠ 0)
    (logHeightLeFinrank : ∀ᶠ x : ℝ in Filter.atTop, ∀ z : Fin s → ℂ, ArithmeticRothCondition_2 z →
      0 ≤ (arithmeticRoth_16 (fun i => (c i).eval₂ σ (x : ℂ)) e z).re)
    {x : ℝ} (hx : X₀ < x) {z : Fin s → ℂ} (hz : ArithmeticRothCondition_2 z) :
    0 ≤ (arithmeticRoth_16 (fun i => (c i).eval₂ σ (x : ℂ)) e z).re := by
  classical
  set F : ℝ → {z : Fin s → ℂ // ArithmeticRothCondition_2 z} → ℝ :=
    fun x z => (arithmeticRoth_16 (fun i => (c i).eval₂ σ (x : ℂ)) e z.1).re with hF
  have hFc : Continuous (Function.uncurry F) := evalGt_35 σ c e
  haveI : CompactSpace {z : Fin s → ℂ // ArithmeticRothCondition_2 z} :=
    isCompact_iff_compactSpace.1 (isCompactInProof_2 s)
  have hNeInProof : (Set.univ : Set {z : Fin s → ℂ // ArithmeticRothCondition_2 z}).Nonempty :=
    ⟨⟨fun _ => 1, fun _ => by simp⟩, trivial⟩
  set μ : ℝ → ℝ := fun x => sInf (F x '' Set.univ) with hμ
  have hNormBound_3 : Continuous μ := isCompact_univ.continuous_sInf hFc
  have hminImpl : ∀ x, ∃ z₀ : {z : Fin s → ℂ // ArithmeticRothCondition_2 z}, F x z₀ = μ x ∧ ∀ z, μ x ≤ F x z := by
    intro x
    have hK : IsCompact (F x '' Set.univ) :=
      isCompact_univ.image (hFc.comp (Continuous.prodMk_right x))
    obtain ⟨z₀, -, hz₀⟩ := hK.sInf_mem (hNeInProof.image _)
    exact ⟨z₀, hz₀, fun z => csInf_le hK.bddBelow ⟨z, trivial, rfl⟩⟩
  set p := (polynomialInProof_14 (matrixInProof_309 D₀ c e)).leadingCoeff with hp
  obtain ⟨p₁, hp₁⟩ : X ^ p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have hValueNonneg_113 : p₁.coeff 0 = matrixLeadingCoeff D₀ c e := by
    have h := congrArg (fun q => q.coeff p.natTrailingDegree) hp₁
    simp only [coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at h
    rw [← h]
    rfl
  set P : ℝ → ℝ → ℂ := fun x y => (p₁.map (eval₂RingHom σ (x : ℂ))).eval (y : ℂ) with hPdef
  have hPc : Continuous (Function.uncurry P) := by
    have hPe : Function.uncurry P = fun q : ℝ × ℝ => ∑ k ∈ Finset.range (p₁.natDegree + 1),
        ((p₁.coeff k).map σ).eval (q.1 : ℂ) * (q.2 : ℂ) ^ k := by
      funext q
      simp only [Function.uncurry, hPdef]
      rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
      simp [coeff_map, eval_map]
    rw [hPe]
    exact continuous_finset_sum _ fun k _ =>
      (((p₁.coeff k).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)).mul
        ((Complex.continuous_ofReal.comp continuous_snd).pow k)
  have hP0 : ∀ x, X₀ < x → P x 0 ≠ 0 := by
    intro x hx
    simp only [hPdef, Complex.ofReal_zero, ← coeff_zero_eq_eval_zero, coeff_map, hValueNonneg_113,
      coe_eval₂RingHom]
    exact hX x hx
  have oneLeExpExp : ∀ x, X₀ < x → μ x = 0 ∨ P x (μ x) = 0 := by
    intro x hx
    obtain ⟨z₀, hz₀, hNatTrailingDegree⟩ := hminImpl x
    have h := matrixEqZero_167 D₀ c e he (eval₂RingHom σ (x : ℂ))
      (fun z hz => hRealEqTrue x z hz) z₀.2 (fun z hz => by
        have h1 := hNatTrailingDegree ⟨z, hz⟩
        rw [← hz₀] at h1
        exact h1)
    have hmapImpl : p.map (eval₂RingHom σ (x : ℂ)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff p.natTrailingDegree) h0
      simp only [coeff_map, coeff_zero] at h1
      exact hX x hx h1
    rw [polynomialEqMapRingHom, leadingCoeff_map_of_leadingCoeff_ne_zero _ (by
      rw [coe_mapRingHom]
      exact hmapImpl)] at h
    rw [coe_mapRingHom, ← hp, hp₁, Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul,
      eval_pow, eval_X] at h
    have hF0 : (arithmeticRoth_16 (fun i => (eval₂RingHom σ (x : ℂ)) (c i)) e z₀.1).re = μ x := hz₀
    rw [hF0] at h
    rcases mul_eq_zero.1 h with h2 | h2
    · exact Or.inl (by exact_mod_cast pow_eq_zero_iff'.1 h2 |>.1)
    · exact Or.inr h2
  have hMvPolynomialIdentity_3 : ∀ᶠ x in Filter.atTop, 0 ≤ μ x := by
    filter_upwards [logHeightLeFinrank] with x hx'
    obtain ⟨z₀, hz₀, -⟩ := hminImpl x
    rw [← hz₀]
    exact hx' _ z₀.2
  have h := valueNonneg_255 hNormBound_3.continuousOn
    (fun x _ => hPc.continuousAt) hP0 oneLeExpExp hMvPolynomialIdentity_3 hx
  obtain ⟨-, -, hMinpolyIdentity_15⟩ := hminImpl x
  exact h.trans (hMinpolyIdentity_15 ⟨z, hz⟩)

theorem evalEqMatrix_6 {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) (j : S) :
    (matrixLeadingCoeff D₀ c e).eval j =
      ((polynomialInProof_14 (matrixInProof_309 D₀ (fun i => (c i).eval j) e)).coeff
        (polynomialInProof_14 (matrixInProof_309 D₀ c e)).natDegree).coeff
          (polynomialInProof_14 (matrixInProof_309 D₀ c e)).leadingCoeff.natTrailingDegree := by
  have h := matrixIdentity_469 (evalRingHom j) D₀ c e
  simp only [coe_evalRingHom] at h
  rw [← h, polynomialEqMapRingHom, coeff_map, coe_mapRingHom, coeff_map, coe_evalRingHom]
  rfl

end Arithmetic.Roth.Positivity
