import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

noncomputable section

open Set Metric

namespace Arithmetic.MilnorWood.Cone
open CoversAndRothBounds
open Hyperbolic (Space detIdentity DominatesImpl)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private lemma pointEq (φ : MvPolynomialAevalCondition R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [MvPolynomialAevalCondition.val, h]

private lemma algebraMapInProof_2 (φ : MvPolynomialAevalCondition R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [pointEq φ hs, pointEq φ ht, pointEq φ (mul_mem hs ht), ← map_mul]
  rfl

private lemma valuationEqOne (φ : MvPolynomialAevalCondition R) : φ.val (1 : K) = 1 := by
  rw [pointEq φ (one_mem R), ← map_one (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma valueEqZero_2 (φ : MvPolynomialAevalCondition R) : φ.val (0 : K) = 0 := by
  rw [pointEq φ (zero_mem R), ← map_zero (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma valuationEqUnder (φ : MvPolynomialAevalCondition R) {s : K} (hs : s ∈ R) (e : ℕ) : φ.val (s ^ e) = φ.val s ^ e := by
  induction e with
  | zero => simp [valuationEqOne]
  | succ e ih => rw [pow_succ, algebraMapInProof_2 φ (pow_mem hs e) hs, ih, pow_succ]

private lemma prodIdentity_4 (φ : MvPolynomialAevalCondition R) {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, f i ∈ R) :
    φ.val (∏ i ∈ t, f i) = ∏ i ∈ t, φ.val (f i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp [valuationEqOne]
  · intro j t hj ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, algebraMapInProof_2 φ (h j) (prod_mem fun i _ => h i), ih]

private lemma mulEqOne_123 (φ : MvPolynomialAevalCondition R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) :
    φ.val s * φ.val s⁻¹ = 1 := by
  rw [← algebraMapInProof_2 φ hs hs', mul_inv_cancel₀ h0, valuationEqOne]

private lemma valuationNeZero (φ : MvPolynomialAevalCondition R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (mulEqOne_123 φ hs hs' h0)

private lemma eqOrNeInvZeroEq (φ : MvPolynomialAevalCondition R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) : φ.val s⁻¹ = (φ.val s)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [valueEqZero_2]
  · exact (inv_eq_of_mul_eq_one_right (mulEqOne_123 φ hs hs' h0)).symm

private lemma continuousGt_2 (s : K) : Continuous fun φ : MvPolynomialAevalCondition R => φ.val s :=
  show Continuous ((fun f : K → ℂ => f s) ∘ fun φ : MvPolynomialAevalCondition R => fun s => φ.val s) from
    (continuous_apply s).comp continuous_induced_dom

private lemma valueNonneg_9 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma continuousGtDetIdentity {ι : Type} [Fintype ι] (w : ι → K) :
    Continuous fun φ : MvPolynomialAevalCondition R => detIdentity (φ.inlIdentity w) :=
  continuous_finsetSum _ fun i _ => ((continuousGt_2 (w i)).norm.pow 2)

private lemma detIdentityPos_2 (φ : MvPolynomialAevalCondition R) {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : 0 < detIdentity (φ.inlIdentity w) := by
  obtain ⟨j, h1, h2, h3⟩ := hw
  have hj : 0 < ‖φ.val (w j)‖ ^ 2 := pow_pos (norm_pos_iff.2 (valuationNeZero φ h1 h2 h3)) 2
  exact hj.trans_le (Finset.single_le_sum (f := fun i => ‖φ.val (w i)‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private lemma continuousGtLog {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : Continuous fun φ : MvPolynomialAevalCondition R => Real.log (detIdentity (φ.inlIdentity w)) :=
  (continuousGtDetIdentity w).log fun φ => (detIdentityPos_2 φ hw).ne'

private lemma logGt_19 {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n} (hmodImpl : ∀ s ∈ R, U.MvPolynomialEvalCondition_3 (MvPolynomialAevalCondition.val s)) {r : ℕ}
    {w : Fin r → K} (hw : ∀ j, w j ∈ R) (h : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) :
    U.LinearIndependentCondition fun φ => Real.log (detIdentity (φ.inlIdentity w)) :=
  ⟨r, fun j => MvPolynomialAevalCondition.val (w j), fun j => hmodImpl _ (hw j), fun x _ => ⟨detIdentityPos_2 x h, rfl⟩⟩

omit [Algebra k ℂ] in
private lemma prodMemR {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, (f i)⁻¹ ∈ R) :
    (∏ i ∈ t, f i)⁻¹ ∈ R := by
  rw [← Finset.prod_inv_distrib]
  exact prod_mem fun i _ => h i

section Disc
variable {X : Type} {n : ℕ}

private lemma isomorphicInProof_7 {T : ValuationAlgebraMapNatTraceDualData X n} {φ : X → ℝ} {l l' : Space n → ℂ} (h : T.IsomorphicImpl_2 φ l)
    (h' : ∃ C, ∀ ζ ∈ T.mvPolynomialEqAdjoin, l' ζ ≠ 0 ∧ |Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2)| ≤ C) : T.IsomorphicImpl_2 φ l' := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun ζ hζ => ⟨(hC' ζ hζ).1, ?_⟩⟩
  have h1 := (hC ζ hζ).2
  have h2 := (hC' ζ hζ).2
  calc |φ (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + (Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ C + C' := (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma isomorphicInProof_5 {T : ValuationAlgebraMapNatTraceDualData X n} {φ : X → ℝ} {l l' : Space n → ℂ} (h : T.IsomorphicImpl_2 φ l)
    (h' : EqOn l l' T.mvPolynomialEqAdjoin) : T.IsomorphicImpl_2 φ l' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun ζ hζ => by rw [← h' hζ]; exact hC ζ hζ⟩

private lemma actSmul [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℝ} (h : U.Le f g) {t : ℝ} (ht : 0 ≤ t) :
    U.Le (t • f) (t • g) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨t * C, fun x hx => by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hC x hx]⟩

end Disc

section Atlas
variable {n d : ℕ} {y : Fin d → K} (A : GenIndexLocRedData k y n)

omit [Algebra k ℂ] in
private lemma chartMemMem_2 (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b := ((A.chartImpl b).2.mem i).1

omit [Algebra k ℂ] in
private lemma valueNeZero_370 (b : Fin A.N) (i : Fin n) : A.z b i ≠ 0 := ((A.chartImpl b).2.mem i).2

omit [Algebra k ℂ] in
private lemma genLeDetLog (hA : A.SignIdentityWittVectorCondition R) (b : Fin A.N) : A.ring b ≤ R := by
  show Algebra.adjoin k _ ≤ R
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, div_eq_mul_inv]
  exact mul_mem (hA.1 i) (hA.2.2 b).1

omit [Algebra k ℂ] in
private lemma lamMembership (hA : A.SignIdentityWittVectorCondition R) (b : Fin A.N) (i : Fin n) : A.z b i ∈ R := genLeDetLog A hA b (chartMemMem_2 A b i)

omit [Algebra k ℂ] in
private lemma rMembership_18 (hA : A.SignIdentityWittVectorCondition R) (b : Fin A.N) (i : Fin n) : (A.z b i)⁻¹ ∈ R := (hA.2.2 b).2.2.2 i

variable {U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n} {b : Fin A.N} {T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n}

private lemma arithmeticConeEq_2 (hT : A.DifferentiableOnBallCondition b T) (hdiscInProof_2 : T.MonoMonotoneFiniteSetoidData U) {ζ : Space n} (hζ : ζ ∈ T.mvPolynomialEqAdjoin) (i : Fin n) :
    (T.ι ζ).val (A.z b i) = ζ i := by
  have h1 := hdiscInProof_2.2.2.2.2 ζ hζ
  have h2 := (hT.1 _ h1.1).1
  rw [h1.2] at h2
  exact (congrFun h2 i).symm

private lemma unfoldProdIdentityEq (hA : A.SignIdentityWittVectorCondition R) (hT : A.DifferentiableOnBallCondition b T) (hdiscInProof_2 : T.MonoMonotoneFiniteSetoidData U) {ζ : Space n} (hζ : ζ ∈ T.mvPolynomialEqAdjoin)
    (e : Fin n → ℕ) : (T.ι ζ).val (divNatInProof e (A.z b)) = divNatInProof e ζ := by
  unfold divNatInProof
  rw [prodIdentity_4 _ _ _ (lamMembership A hA b)]
  exact Finset.prod_congr rfl fun i _ => arithmeticConeEq_2 A hT hdiscInProof_2 hζ i

private lemma aevalAevalEqAeval_4 (hA : A.SignIdentityWittVectorCondition R) (hT : A.DifferentiableOnBallCondition b T) (hdiscInProof_2 : T.MonoMonotoneFiniteSetoidData U) {ζ : Space n} (hζ : ζ ∈ T.mvPolynomialEqAdjoin)
    (e : Fin n → ℕ) : (T.ι ζ).val (∏ i, A.z b i ^ e i) = ∏ i, ζ i ^ e i := by
  rw [prodIdentity_4 _ _ _ fun i => pow_mem (lamMembership A hA b i) _]
  exact Finset.prod_congr rfl fun i _ => by rw [valuationEqUnder _ (lamMembership A hA b i), arithmeticConeEq_2 A hT hdiscInProof_2 hζ i]

private lemma totalDegreeLeIsWeightedHomogeneous (hT : A.DifferentiableOnBallCondition b T) {u u' : K} (hu : u ∈ A.ring b) (hu' : u' ∈ A.ring b)
    (h : u * u' = 1) : ∃ C, ∀ ζ ∈ T.mvPolynomialEqAdjoin, (T.ι ζ).val u' ≠ 0 ∧ |Real.log (‖(T.ι ζ).val u'‖ ^ 2)| ≤ C := by
  obtain ⟨Φ, hΦ, -, hι⟩ := hT.2
  have hK : IsCompact (closedBall T.c (2 * T.r)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((continuousGt_2 u').comp_continuousOn hΦ)
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn ((continuousGt_2 u).comp_continuousOn hΦ)
  refine ⟨2 * (|Real.log M| + |Real.log M'|), fun ζ hζ => ?_⟩
  have hb : ζ ∈ closedBall T.c (2 * T.r) := ball_subset_closedBall hζ.1
  have hprodImpl : (Φ ζ).val u * (Φ ζ).val u' = 1 := by
    rw [← algebraMapInProof_2 (Φ ζ) hu hu', h, valuationEqOne]
  rw [hι ζ hζ u' hu']
  have hx : (Φ ζ).val u' ≠ 0 := right_ne_zero_of_mul_eq_one hprodImpl
  have hy : (Φ ζ).val u ≠ 0 := left_ne_zero_of_mul_eq_one hprodImpl
  refine ⟨hx, ?_⟩
  have hAevalEqRange : ‖(Φ ζ).val u'‖ ≤ M := hM ζ hb
  have toExtInProof_19 : ‖(Φ ζ).val u‖ ≤ M' := hM' ζ hb
  have hxy : ‖(Φ ζ).val u‖ * ‖(Φ ζ).val u'‖ = 1 := by rw [← norm_mul, hprodImpl, norm_one]
  have hx0 : 0 < ‖(Φ ζ).val u'‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖(Φ ζ).val u‖ := norm_pos_iff.2 hy
  have h1 : Real.log ‖(Φ ζ).val u'‖ ≤ |Real.log M| := (Real.log_le_log hx0 hAevalEqRange).trans (le_abs_self _)
  have hs : Real.log ‖(Φ ζ).val u‖ + Real.log ‖(Φ ζ).val u'‖ = 0 := by
    rw [← Real.log_mul hy0.ne' hx0.ne', hxy, Real.log_one]
  have h2 : Real.log ‖(Φ ζ).val u‖ ≤ |Real.log M'| := (Real.log_le_log hy0 toExtInProof_19).trans (le_abs_self _)
  rw [Real.log_pow, abs_le]
  push_cast
  constructor <;> linarith [abs_nonneg (Real.log M), abs_nonneg (Real.log M')]

end Atlas


theorem hglueHlead : SubalgebraConditionCondition_2 := by
  intro G MonoSubringValuationSubringData hPowEqLeMulOfPosLeft k K _ _ _ _ n c P A a l R U elimSym_2 hglue differentiableOnEqExp hlead hElimIdentity_2 hR hRealEqTrue hm
  have hy : Function.Injective (![0, 1] : Fin (0 + 2) → K) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨N, b, T, hcov, hdisc⟩ := G.baseIdealMembership k K n 0 c ![0, 1] A R U hy rfl (by simp) hglue hElimIdentity_2 hRealEqTrue
  obtain ⟨elimInProof_171, hByIdentity_32⟩ := G.cocyclesInProof_2 k K n 0 c ![0, 1] A R U hy rfl (by simp) hglue hElimIdentity_2 hRealEqTrue
  have hat := hByIdentity_32 N b T hcov hdisc
  obtain ⟨hIdealIdentity_4, hDistBound_9⟩ := hPowEqLeMulOfPosLeft k K n c A R U hglue hElimIdentity_2 hRealEqTrue
  have hw : ∀ i j, P.w i j ∈ R := fun i j => (hR i j).1
  have hwi : ∀ i j, (P.w i j)⁻¹ ∈ R := fun i j => (hR i j).2
  obtain ⟨b₀, -⟩ := hglue.1 ⊤ fun _ => ValuationSubring.mem_top _
  have hNeInProof : ∀ i, ∃ j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R ∧ P.w i j ≠ 0 :=
    fun i => ⟨l b₀ i, hw _ _, hwi _ _, ((elimSym_2 b₀).1 i).1⟩
  have transcendentalAlgebraMap_9 : ∀ i, U.LinearIndependentCondition (P.vEqAlgebraicIndependent i) := fun i => logGt_19 hRealEqTrue.detIdentityZeroLeOne (hw i) (hNeInProof i)
  have hcons : ∀ j, (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K) j ∈ R := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simpa using hw 4 j
  have hFactorialBound_2 : (P.factorialBound : MvPolynomialAevalCondition R → ℝ) =
      fun φ => Real.log (detIdentity (φ.inlIdentity (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K))) := by
    funext φ
    simp only [FilterCondition_2.factorialBound, detIdentity, MvPolynomialAevalCondition.inlIdentity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, valuationEqOne, norm_one,
      one_pow]
  have hFactorialBoundEqBy : U.LinearIndependentCondition P.factorialBound := by
    rw [hFactorialBound_2]
    exact logGt_19 hRealEqTrue.detIdentityZeroLeOne hcons ⟨0, by simp, by simp, by simp⟩
  set ω : Fin A.N → K := fun b => P.w 0 (l b 0) / P.w 1 (l b 1) with hω
  have hMem_38 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R := fun b =>
    ⟨by simpa only [hω, div_eq_mul_inv] using mul_mem (hw 0 (l b 0)) (hwi 1 (l b 1)),
      by
        show (P.w 0 (l b 0) / P.w 1 (l b 1))⁻¹ ∈ R
        rw [inv_div, div_eq_mul_inv]
        exact mul_mem (hw 1 (l b 1)) (hwi 0 (l b 0))⟩
  have hConeIdentity_18 : ∀ b, Cone.integralIdentity_3 A a b ∈ R ∧ (Cone.integralIdentity_3 A a b)⁻¹ ∈ R := fun b => by
    have hvImpl := (hElimIdentity_2.2.2 b).2.1
    have hviImpl := (hElimIdentity_2.2.2 b).2.2.1
    have hwl : divNatInProof (a b) (A.z b) ∈ R := by
      unfold divNatInProof
      exact prod_mem fun i _ => lamMembership A hElimIdentity_2 b i
    have hDivNatEqBy : (divNatInProof (a b) (A.z b))⁻¹ ∈ R := by
      unfold divNatInProof
      exact prodMemR _ _ fun i => rMembership_18 A hElimIdentity_2 b i
    simp only [Cone.integralIdentity_3, div_eq_mul_inv, mul_inv, inv_inv]
    exact ⟨mul_mem hvImpl hDivNatEqBy, mul_mem hviImpl hwl⟩
  obtain ⟨hHlead_4, hDimIdentityIdentity⟩ := hIdealIdentity_4 ω hlead hMem_38
  obtain ⟨hHdisc_3, hExpIdentity_64⟩ := hIdealIdentity_4 _ differentiableOnEqExp hConeIdentity_18
  have hdiscInProof_2 : ∀ γ, (T γ).MonoMonotoneFiniteSetoidData U := hcov.1
  have hdiff : ∀ γ, ∀ s ∈ R, DifferentiableOn ℂ (MvPolynomialAevalCondition.val s ∘ (T γ).ι) (T γ).mvPolynomialEqAdjoin :=
    fun γ => (hDistBound_9 (b γ) (T γ) (hdisc γ) (hdiscInProof_2 γ)).1
  have hfam : ∀ γ (i : Fin 5), (T γ).IsomorphicImpl_2 (P.vEqAlgebraicIndependent i) (MvPolynomialAevalCondition.val (P.w i (l (b γ) i)) ∘ (T γ).ι) := fun γ i =>
    (hDistBound_9 (b γ) (T γ) (hdisc γ) (hdiscInProof_2 γ)).2 _ (P.w i) _ ((elimSym_2 (b γ)).1 i).1 (hw _ _) (hwi _ _)
      ((elimSym_2 (b γ)).1 i).2
      ⟨l (b γ) i, by rw [div_self ((elimSym_2 (b γ)).1 i).1]; exact one_mem _, ((elimSym_2 (b γ)).1 i).1⟩
  have hIsInvertible : ∀ γ, (T γ).IsomorphicImpl_2 (P.vEqAlgebraicIndependent 0 - P.vEqAlgebraicIndependent 1) (MvPolynomialAevalCondition.val (ω (b γ)) ∘ (T γ).ι) := fun γ => by
    have h01Impl := (MonoSubringValuationSubringData n (MvPolynomialAevalCondition R) U (P.vEqAlgebraicIndependent 0) (P.vEqAlgebraicIndependent 1)).1 (T γ) _ _ (-1) (hfam γ 0) (hfam γ 1)
    have he : (P.vEqAlgebraicIndependent 0 - P.vEqAlgebraicIndependent 1 : MvPolynomialAevalCondition R → ℝ) = P.vEqAlgebraicIndependent 0 + ((-1 : ℤ) : ℝ) • P.vEqAlgebraicIndependent 1 := by
      funext φ
      simp [sub_eq_add_neg]
    rw [he]
    refine isomorphicInProof_5 h01Impl fun ζ _ => ?_
    simp only [Function.comp_apply, zpow_neg_one, hω]
    rw [div_eq_mul_inv, algebraMapInProof_2 _ (hw _ _) (hwi _ _), eqOrNeInvZeroEq _ (hw _ _) (hwi _ _)]
  have hκ : ∀ γ, (T γ).IsomorphicImpl_2 (fieldEquivMatrixCondition A U c (Cone.integralIdentity_3 A a))
      fun ζ => (T γ).J ((T γ).ι ζ) / divNatInProof (a (b γ)) ζ := fun γ => by
    refine isomorphicInProof_5 (hExpIdentity_64 (b γ) (T γ) (hdisc γ) (hdiscInProof_2 γ)) fun ζ hζ => ?_
    have circleMapInProof_4 := (hdiscInProof_2 γ).2.2.2.2 ζ hζ
    have hvImpl := (hElimIdentity_2.2.2 (b γ)).2.1
    have hwl : divNatInProof (a (b γ)) (A.z (b γ)) ∈ R := by
      unfold divNatInProof
      exact prod_mem fun i _ => lamMembership A hElimIdentity_2 (b γ) i
    have hDivNatEqBy : (divNatInProof (a (b γ)) (A.z (b γ)))⁻¹ ∈ R := by
      unfold divNatInProof
      exact prodMemR _ _ fun i => rMembership_18 A hElimIdentity_2 (b γ) i
    simp only [Function.comp_apply, Cone.integralIdentity_3]
    rw [((hdisc γ).1 _ circleMapInProof_4.1).2, div_eq_mul_inv, algebraMapInProof_2 _ hvImpl hDivNatEqBy, eqOrNeInvZeroEq _ hwl hDivNatEqBy,
      unfoldProdIdentityEq A hElimIdentity_2 (hdisc γ) (hdiscInProof_2 γ) hζ, div_eq_mul_inv]
  have hθ : ∀ γ, (T γ).IsomorphicImpl_2 P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹ := fun γ => by
    have F := elimSym_2 (b γ)
    have h23 := (MonoSubringValuationSubringData n (MvPolynomialAevalCondition R) U (P.vEqAlgebraicIndependent 2) (P.vEqAlgebraicIndependent 3)).1 (T γ) _ _ (-1) (hfam γ 2) (hfam γ 3)
    have he : (P.θ : MvPolynomialAevalCondition R → ℝ) = P.vEqAlgebraicIndependent 2 + ((-1 : ℤ) : ℝ) • P.vEqAlgebraicIndependent 3 := by
      funext φ
      simp [FilterCondition_2.θ, sub_eq_add_neg]
    rw [he]
    refine isomorphicInProof_7 h23 ?_
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp0 : ∏ i, A.z (b γ) i ^ a (b γ) i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (valueNeZero_370 A (b γ) i)
    have hq0Impl : P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2) ≠ 0 := div_ne_zero hx3 hx2
    obtain ⟨C, hC⟩ := totalDegreeLeIsWeightedHomogeneous A (hdisc γ) F.2.2.1 F.2.2.2 (by
      rw [div_mul_div_comm, mul_comm (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2)), div_self (mul_ne_zero hp0 hq0Impl)])
    refine ⟨C, fun ζ hζ => ?_⟩
    obtain ⟨hne', hHne_3⟩ := hC ζ hζ
    have hValueEqZero_17 : ∏ i, A.z (b γ) i ^ a (b γ) i ∈ R := prod_mem fun i _ => pow_mem (lamMembership A hElimIdentity_2 (b γ) i) _
    have hmono := aevalAevalEqAeval_4 A hElimIdentity_2 (hdisc γ) (hdiscInProof_2 γ) hζ (a (b γ))
    have hpz : ∏ i, ζ i ^ a (b γ) i ≠ 0 := by
      rw [← hmono]
      refine valuationNeZero _ hValueEqZero_17 ?_ hp0
      rw [← Finset.prod_inv_distrib]
      exact prod_mem fun i _ => by rw [← inv_pow]; exact pow_mem (rMembership_18 A hElimIdentity_2 (b γ) i) _
    have hvalImpl : ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) /
        (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) = (∏ i, ζ i ^ a (b γ) i) *
          (((T γ).ι ζ).val (P.w 2 (l (b γ) 2)) * (((T γ).ι ζ).val (P.w 3 (l (b γ) 3)))⁻¹) := by
      rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, algebraMapInProof_2 _ hValueEqZero_17 (mul_mem (hw _ _) (hwi _ _)),
        algebraMapInProof_2 _ (hw _ _) (hwi _ _), eqOrNeInvZeroEq _ (hw _ _) (hwi _ _), hmono]
    have hl : (MvPolynomialAevalCondition.val (P.w 2 (l (b γ) 2)) ∘ (T γ).ι) ζ * (MvPolynomialAevalCondition.val (P.w 3 (l (b γ) 3)) ∘ (T γ).ι) ζ ^ (-1 : ℤ) =
        ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) / (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) *
          (∏ i, ζ i ^ a (b γ) i)⁻¹ := by
      rw [hvalImpl, zpow_neg_one]
      simp only [Function.comp_apply]
      field_simp
    refine ⟨inv_ne_zero hpz, ?_⟩
    rw [hl, norm_mul, mul_pow, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hne'))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero hpz))), add_sub_cancel_right]
    exact hHne_3
  have hα : Continuous U.α := by
    have he : (U.α : MvPolynomialAevalCondition R → ℝ) = fun φ => Real.log (1 + detIdentity (φ.inlIdentity A.submonoidEndRes)) := by
      funext φ
      simp only [SpaceMvPolynomialIsCoveringMapOnData.α, hRealEqTrue.proj]
    rw [he]
    exact (continuous_const.add (continuousGtDetIdentity _)).log fun φ =>
      (add_pos_of_pos_of_nonneg one_pos (valueNonneg_9 _)).ne'
  have hContinuousEqBy_5 : Continuous (fieldEquivMatrixCondition A U c ω) := by
    have hs : ∃ β, A.σ β ^ c * ω β ∈ R ∧ (A.σ β ^ c * ω β)⁻¹ ∈ R ∧ A.σ β ^ c * ω β ≠ 0 :=
      ⟨b₀, mul_mem (pow_mem (hElimIdentity_2.1 _) c) (hMem_38 b₀).1,
        by rw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem (hElimIdentity_2.2.2 b₀).1 c) (hMem_38 b₀).2,
        mul_ne_zero (pow_ne_zero _ (A.ne b₀)) (hlead b₀).1⟩
    exact (continuousGtLog hs).sub (continuous_const.mul hα)
  have hContinuous : Continuous (P.vEqAlgebraicIndependent 0 - P.vEqAlgebraicIndependent 1 : MvPolynomialAevalCondition R → ℝ) :=
    (continuousGtLog (hNeInProof 0)).sub (continuousGtLog (hNeInProof 1))
  have hle1 : U.Le (fieldEquivMatrixCondition A U c ω) (P.vEqAlgebraicIndependent 0 - P.vEqAlgebraicIndependent 1) :=
    (MonoSubringValuationSubringData n (MvPolynomialAevalCondition R) U _ _).2.2.1 N T hRealEqTrue.dimKer hcov hContinuousEqBy_5.continuousOn hContinuous.continuousOn
      fun γ => ⟨_, hDimIdentityIdentity (b γ) (T γ) (hdisc γ) (hdiscInProof_2 γ), hIsInvertible γ⟩
  have hle2 : U.Le (P.vEqAlgebraicIndependent 0 - P.vEqAlgebraicIndependent 1) (fieldEquivMatrixCondition A U c ω) :=
    (MonoSubringValuationSubringData n (MvPolynomialAevalCondition R) U _ _).2.2.1 N T hRealEqTrue.dimKer hcov hContinuous.continuousOn hContinuousEqBy_5.continuousOn
      fun γ => ⟨_, hIsInvertible γ, hDimIdentityIdentity (b γ) (T γ) (hdisc γ) (hdiscInProof_2 γ)⟩
  have hHdisc : (P.m : ℝ) • ((P.m : ℝ)⁻¹ • fieldEquivMatrixCondition A U c ω) = fieldEquivMatrixCondition A U c ω := by
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]
  have hdom : ∀ j, DominatesImpl k (P.w 2) (P.w 3 j) := fun j O hO => by
    obtain ⟨β, hβ⟩ := hglue.1 O hO
    have F := elimSym_2 β
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp : ∏ i, A.z β i ^ a β i ∈ A.ring β := prod_mem fun i _ => pow_mem (chartMemMem_2 A β i) _
    have hp0 : ∏ i, A.z β i ^ a β i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (valueNeZero_370 A β i)
    have hq : P.w 3 (l β 3) / P.w 2 (l β 2) ∈ A.ring β := by
      have h := mul_mem F.2.2.1 hp
      rwa [div_mul_cancel₀ _ hp0] at h
    have hj : P.w 3 j / P.w 2 (l β 2) ∈ O := by
      apply hβ
      have h := mul_mem ((F.1 3).2 j) hq
      have he : P.w 3 j / P.w 3 (l β 3) * (P.w 3 (l β 3) / P.w 2 (l β 2)) = P.w 3 j / P.w 2 (l β 2) := by
        field_simp
      rwa [he] at h
    refine ⟨l β 2, ?_⟩
    calc O.valuation (P.w 3 j) = O.valuation (P.w 3 j / P.w 2 (l β 2)) * O.valuation (P.w 2 (l β 2)) := by
          rw [← map_mul, div_mul_cancel₀ _ hx2]
      _ ≤ 1 * O.valuation (P.w 2 (l β 2)) := mul_le_mul_left ((O.valuation_le_one_iff _).2 hj) _
      _ = O.valuation (P.w 2 (l β 2)) := one_mul _
  have hValuePos_26 : U.Le 0 P.θ := by
    choose B hB using fun j => hRealEqTrue.normLeEval (Fin P.len) (P.w 2) (P.w 3 j) (hw 2) (hw 3 j) (hdom j)
    refine ⟨|Real.log (∑ j, B j)|, fun φ _ => ?_⟩
    have h2 := detIdentityPos_2 φ (hNeInProof 2)
    have h3 := detIdentityPos_2 φ (hNeInProof 3)
    have hle : detIdentity (φ.inlIdentity (P.w 3)) ≤ (∑ j, B j) * detIdentity (φ.inlIdentity (P.w 2)) :=
      calc detIdentity (φ.inlIdentity (P.w 3)) = ∑ j, ‖φ.val (P.w 3 j)‖ ^ 2 := rfl
        _ ≤ ∑ j, B j * detIdentity (φ.inlIdentity (P.w 2)) := Finset.sum_le_sum fun j _ => hB j φ
        _ = (∑ j, B j) * detIdentity (φ.inlIdentity (P.w 2)) := (Finset.sum_mul _ _ _).symm
    have hS : 0 < ∑ j, B j := by
      by_contra hS
      nlinarith [not_lt.1 hS]
    have differentiableOnEqExp : Real.log (detIdentity (φ.inlIdentity (P.w 3))) ≤ Real.log (∑ j, B j) + Real.log (detIdentity (φ.inlIdentity (P.w 2))) := by
      rw [← Real.log_mul hS.ne' h2.ne']
      exact Real.log_le_log h3 hle
    simp only [Pi.zero_apply, FilterCondition_2.θ, Pi.sub_apply, FilterCondition_2.vEqAlgebraicIndependent]
    linarith [le_abs_self (Real.log (∑ j, B j))]
  have hFactorialBoundIdentity_2 : ∀ γ, (T γ).CharZeroSchemeCondition P.factorialBound := fun γ => by
    rw [hFactorialBound_2]
    have hx := (elimSym_2 (b γ)).1 4
    have hd := (hDistBound_9 (b γ) (T γ) (hdisc γ) (hdiscInProof_2 γ)).2 (P.len + 1) (Fin.cons 1 (P.w 4))
    rcases (elimSym_2 (b γ)).2.1 with h | h
    · refine ⟨_, hdiff γ 1 (one_mem R), hd 1 one_ne_zero (one_mem R) (by simp) ?_ ⟨0, by simp, by simp⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp only [Fin.cons_succ, div_one]
        have h' := mul_mem (hx.2 j) h
        rwa [div_mul_cancel₀ _ hx.1] at h'
    · refine ⟨_, hdiff γ _ (hw 4 (l (b γ) 4)), hd _ hx.1 (hw _ _) (hwi _ _) ?_
        ⟨(l (b γ) 4).succ, by simp [div_self hx.1], by simpa using hx.1⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa [one_div] using h
      · simpa using hx.2 j
  refine ⟨transcendentalAlgebraMap_9, hFactorialBoundEqBy, N, b, T, A.expBound U c, (P.m : ℝ)⁻¹ • fieldEquivMatrixCondition A U c ω, fun γ => MvPolynomialAevalCondition.val (A.σ (b γ)),
    A.a ∘ b, elimInProof_171, hat, actSmul hle1 (by positivity), actSmul hle2 (by positivity), hValuePos_26, by rw [hHdisc]; exact hHlead_4,
    hHdisc_3, fun γ => ⟨hθ γ, hκ γ, ⟨_, hdiff γ _ (hElimIdentity_2.1 _), hat.eqnCoord γ⟩, ?_,
      ⟨_, hdiff γ _ (hConeIdentity_18 _).1, hExpIdentity_64 (b γ) (T γ) (hdisc γ) (hdiscInProof_2 γ)⟩, hFactorialBoundIdentity_2 γ,
      fun i => ⟨_, hdiff γ _ (hw _ _), hfam γ i⟩⟩⟩
  rw [hHdisc]
  exact ⟨_, hdiff γ _ (hMem_38 _).1, hDimIdentityIdentity (b γ) (T γ) (hdisc γ) (hdiscInProof_2 γ)⟩

end Arithmetic.MilnorWood.Cone
