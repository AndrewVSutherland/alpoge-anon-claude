import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology Complex

namespace Arithmetic.MilnorWood.Order

variable {ι : Type}

private lemma normEqSum_3 (x : lp (fun _ : ι => ℝ) 1) : ‖x‖ = ∑' i, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal) x]
  simp [Real.norm_eq_abs]

private lemma summableGt_7 (x : lp (fun _ : ι => ℝ) 1) : Summable fun i => |x i| := by
  have := (memℓp_gen_iff (by norm_num : 0 < (1 : ENNReal).toReal)).1 (lp.memℓp x)
  simpa [Real.norm_eq_abs] using this

private lemma summableGtMul_3 {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M)
    (x : lp (fun _ : ι => ℝ) 1) : Summable fun i => κ i * x i := by
  refine Summable.of_norm_bounded ((summableGt_7 x).mul_left M) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hκ i) (abs_nonneg _)

private lemma tsumMulLeftNormEqAbs {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) (x : lp (fun _ : ι => ℝ) 1) :
    |∑' i, κ i * x i| ≤ M * ‖x‖ := by
  have hs := summableGtMul_3 hκ x
  rw [normEqSum_3, ← tsum_mul_left]
  calc |∑' i, κ i * x i| ≤ ∑' i, |κ i * x i| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' i, M * |x i| := by
        refine Summable.tsum_le_tsum (fun i => ?_) hs.abs ((summableGt_7 x).mul_left M)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hκ i) (abs_nonneg _)

private def conjIdentity (κ : ι → ℝ) (M : ℝ) (hκ : ∀ i, |κ i| ≤ M) : lp (fun _ : ι => ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, κ i * x i
      map_add' := fun x y => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summableGtMul_3 hκ x).tsum_add (summableGtMul_3 hκ y)
      map_smul' := fun c x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c,
          tsum_mul_left] }
    M fun x => by simpa [Real.norm_eq_abs] using tsumMulLeftNormEqAbs hκ x

private lemma conjIdentityEqSum {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) (x : lp (fun _ : ι => ℝ) 1) :
    conjIdentity κ M hκ x = ∑' i, κ i * x i :=
  rfl

private lemma summableGtElim_3 {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) (a : ℝ)
    (y : lp (fun _ : ι => ℝ) 1) (i : ι) : Summable fun j => o i j * a * y j :=
  summableGtMul_3 (M := K * |a|) (fun j => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ho i j) (abs_nonneg _)) y

private lemma summableGtSum {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (x y : lp (fun _ : ι => ℝ) 1) : Summable fun i => ∑' j, o i j * x i * y j := by
  refine Summable.of_norm_bounded ((summableGt_7 x).mul_left (K * ‖y‖)) fun i => ?_
  rw [Real.norm_eq_abs]
  calc |∑' j, o i j * x i * y j| ≤ K * |x i| * ‖y‖ := tsumMulLeftNormEqAbs (κ := fun j => o i j * x i)
        (fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ho i j) (abs_nonneg _)) y
    _ = K * ‖y‖ * |x i| := by ring

private lemma sumLeNorm_9 {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (y : lp (fun _ : ι => ℝ) 1) (i : ι) : |∑' j, o i j * y j| ≤ K * ‖y‖ :=
  tsumMulLeftNormEqAbs (ho i) y

private def linearMapMkContinuous (o : ι → ι → ℝ) (K : ℝ) (ho : ∀ i j, |o i j| ≤ K) :
    lp (fun _ : ι => ℝ) 1 →L[ℝ] lp (fun _ : ι => ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => ∑' i, (∑' j, o i j * y j) * x i)
      (fun x x' y => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summableGtMul_3 (sumLeNorm_9 ho y) x).tsum_add
          (summableGtMul_3 (sumLeNorm_9 ho y) x'))
      (fun c x y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, tsum_mul_left])
      (fun x y y' => by
        have hr : ∀ i, ∑' j, o i j * (y + y') j = ∑' j, o i j * y j + ∑' j, o i j * y' j := fun i => by
          simp only [lp.coeFn_add, Pi.add_apply, mul_add]
          exact (summableGtMul_3 (ho i) y).tsum_add (summableGtMul_3 (ho i) y')
        simp only [hr, add_mul]
        exact (summableGtMul_3 (sumLeNorm_9 ho y) x).tsum_add
          (summableGtMul_3 (sumLeNorm_9 ho y') x))
      (fun c x y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, tsum_mul_left,
          mul_assoc]))
    K fun x y => by
      simp only [LinearMap.mk₂_apply, Real.norm_eq_abs]
      calc |∑' i, (∑' j, o i j * y j) * x i| ≤ K * ‖y‖ * ‖x‖ :=
            tsumMulLeftNormEqAbs (sumLeNorm_9 ho y) x
        _ = K * ‖x‖ * ‖y‖ := by ring

private lemma sumIdentity_668 {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (x y : lp (fun _ : ι => ℝ) 1) : linearMapMkContinuous o K ho x y = ∑' i, ∑' j, o i j * x i * y j := by
  change ∑' i, (∑' j, o i j * y j) * x i = _
  refine tsum_congr fun i => ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun j => by ring

private lemma normLeK_2 {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) (hK : 0 ≤ K) :
    ‖linearMapMkContinuous o K ho‖ ≤ K :=
  LinearMap.mkContinuous₂_norm_le _ hK _

private lemma hprodSummableEq {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (hanti : ∀ i j, o i j = -o j i) (x y : lp (fun _ : ι => ℝ) 1) :
    linearMapMkContinuous o K ho y x = -linearMapMkContinuous o K ho x y := by
  have hprodImpl : Summable fun q : ι × ι => o q.1 q.2 * x q.1 * y q.2 := by
    have h := summable_mul_of_summable_norm (f := fun i => |x i|) (g := fun j => |y j|)
      (by simpa using summableGt_7 x) (by simpa using summableGt_7 y)
    refine Summable.of_norm_bounded (h.mul_left K) fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (ho q.1 q.2) (by positivity)
  rw [sumIdentity_668, sumIdentity_668, ← Summable.tsum_comm (f := fun b c => o b c * x b * y c) hprodImpl,
    ← tsum_neg]
  refine tsum_congr fun i => ?_
  rw [← tsum_neg]
  exact tsum_congr fun j => by rw [hanti]; ring

private lemma hoEqConjIdentity {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) {κ : ι → ℝ} {M : ℝ}
    (hκ : ∀ i, |κ i| ≤ M) (ho' : ∀ i j, |o i j + κ j - κ i| ≤ K + 2 * M)
    (h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1) (x y : lp (fun _ : ι => ℝ) 1) :
    linearMapMkContinuous (fun i j => o i j + κ j - κ i) (K + 2 * M) ho' x y =
      linearMapMkContinuous o K ho x y + conjIdentity 1 1 h1 x * conjIdentity κ M hκ y - conjIdentity κ M hκ x * conjIdentity 1 1 h1 y := by
  have hx : Summable fun i => x i := (summableGt_7 x).of_abs
  have hy : Summable fun j => y j := (summableGt_7 y).of_abs
  simp only [sumIdentity_668, conjIdentityEqSum, Pi.one_apply, one_mul]
  have mulLeAdd : ∀ i, ∑' j, (o i j + κ j - κ i) * x i * y j =
      ∑' j, o i j * x i * y j + x i * ∑' j, κ j * y j - κ i * x i * ∑' j, y j := fun i => by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (summableGtElim_3 ho (x i) y i).tsum_add ((summableGtMul_3 hκ y).mul_left (x i)),
      ← ((summableGtElim_3 ho (x i) y i).add ((summableGtMul_3 hκ y).mul_left (x i))).tsum_sub
        (hy.mul_left (κ i * x i))]
    exact tsum_congr fun j => by ring
  rw [tsum_congr mulLeAdd,
    ((summableGtSum ho x y).add (hx.mul_right _)).tsum_sub
      ((summableGtMul_3 hκ x).mul_right _),
    (summableGtSum ho x y).tsum_add (hx.mul_right _), tsum_mul_right, tsum_mul_right]

section Map

variable {O : Set ℂ} {P : ℂ → lp (fun _ : ι => ℝ) 1} {p : ℂ → ι → ℝ}

private lemma conjIdentityIdentity_18 (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {κ : ι → ℝ} {M : ℝ}
    (hκ : ∀ i, |κ i| ≤ M) {s : ℂ} (hs : s ∈ O) : eNNRealLeBall κ p s = conjIdentity κ M hκ (P s) := by
  simp only [eNNRealLeBall, conjIdentityEqSum, hPp s hs]

private lemma fderivIdentity_131 (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O) (hPp : ∀ s ∈ O, ∀ i, P s i = p s i)
    {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) {t : ℂ} (ht : t ∈ O) :
    mulEqPosDef o p t = (linearMapMkContinuous o K ho (P t)).comp (fderiv ℝ P t) := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have logHeightLeFinrank : (fun w => ∑' i, ∑' j, o i j * p t i * p w j) =ᶠ[𝓝 t]
      fun w => linearMapMkContinuous o K ho (P t) (P w) := by
    filter_upwards [hO.mem_nhds ht] with w hw
    simp only [sumIdentity_668, hPp t ht, hPp w hw]
  unfold mulEqPosDef
  rw [logHeightLeFinrank.fderiv_eq]
  exact ((linearMapMkContinuous o K ho (P t)).hasFDerivAt.comp t hd.hasFDerivAt).fderiv

private lemma fderivEqConjIdentity (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) {t : ℂ}
    (ht : t ∈ O) : fderiv ℝ (eNNRealLeBall κ p) t = (conjIdentity κ M hκ).comp (fderiv ℝ P t) := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have logHeightLeFinrank : eNNRealLeBall κ p =ᶠ[𝓝 t] fun s => conjIdentity κ M hκ (P s) := by
    filter_upwards [hO.mem_nhds ht] with s hs using conjIdentityIdentity_18 hPp hκ hs
  rw [logHeightLeFinrank.fderiv_eq]
  exact ((conjIdentity κ M hκ).hasFDerivAt.comp t hd.hasFDerivAt).fderiv

private lemma conjIdentityEqZero_5 (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) (hsum : ∀ s ∈ O, HasSum (p s) 1)
    (h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1) {t : ℂ} (ht : t ∈ O) (u : ℂ) :
    conjIdentity 1 1 h1 (fderiv ℝ P t u) = 0 := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have logHeightLeFinrank : (fun s => conjIdentity 1 1 h1 (P s)) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [hO.mem_nhds ht] with s hs
    rw [conjIdentityEqSum]
    simpa [hPp s hs] using (hsum s hs).tsum_eq
  have h : fderiv ℝ (fun s => conjIdentity 1 1 h1 (P s)) t = (conjIdentity 1 1 h1).comp (fderiv ℝ P t) :=
    ((conjIdentity 1 1 h1).hasFDerivAt.comp t hd.hasFDerivAt).fderiv
  rw [logHeightLeFinrank.fderiv_eq, fderiv_const_apply] at h
  simpa using (congrArg (fun L : ℂ →L[ℝ] ℝ => L u) h).symm

private lemma contDiffOnInProof_10 (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) :
    ContDiffOn ℝ 1 (mulEqPosDef o p) O := by
  exact (ContDiffOn.clm_comp ((linearMapMkContinuous o K ho).contDiff.comp_contDiffOn (hP.of_le (by norm_num)))
    (hP.fderiv_of_isOpen hO (by norm_num))).congr fun s hs => fderivIdentity_131 hO hP hPp ho hs

private lemma fderivIdentity_77 (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (hanti : ∀ i j, o i j = -o j i) {t : ℂ} (ht : t ∈ O) :
    fderivInProof_7 (mulEqPosDef o p) t = 2 * linearMapMkContinuous o K ho (fderiv ℝ P t 1) (fderiv ℝ P t I) := by
  have hEvalGtElim : ContDiffAt ℝ 2 P t := hP.contDiffAt (hO.mem_nhds ht)
  have hD : HasFDerivAt P (fderiv ℝ P t) t := (hEvalGtElim.differentiableAt (by norm_num)).hasFDerivAt
  have hDD : HasFDerivAt (fderiv ℝ P) (fderiv ℝ (fderiv ℝ P) t) t :=
    ((hEvalGtElim.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hB : HasFDerivAt (fun s => linearMapMkContinuous o K ho (P s)) ((linearMapMkContinuous o K ho).comp (fderiv ℝ P t)) t :=
    (linearMapMkContinuous o K ho).hasFDerivAt.comp t hD
  have heq : mulEqPosDef o p =ᶠ[𝓝 t] fun s => (linearMapMkContinuous o K ho (P s)).comp (fderiv ℝ P s) :=
    Filter.eventually_of_mem (hO.mem_nhds ht) fun s hs => fderivIdentity_131 hO hP hPp ho hs
  have hsymm : fderiv ℝ (fderiv ℝ P) t 1 I = fderiv ℝ (fderiv ℝ P) t I 1 :=
    hEvalGtElim.isSymmSndFDerivAt (by simp) 1 I
  unfold fderivInProof_7
  rw [heq.fderiv_eq, (hB.clm_comp hDD).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [hsymm, hprodSummableEq ho hanti (fderiv ℝ P t 1) (fderiv ℝ P t I)]
  ring

private lemma starRingEndMulRe (v : ℂ) (x y : ℝ) :
    |v.re * x + v.im * y| ≤ ‖(⟨x, y⟩ : ℂ)‖ * ‖v‖ := by
  have h : v.re * x + v.im * y = (starRingEnd ℂ v * ⟨x, y⟩).re := by simp [Complex.mul_re]
  rw [h]
  calc _ ≤ ‖starRingEnd ℂ v * ⟨x, y⟩‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [norm_mul, Complex.norm_conj, mul_comm]

private lemma normLeC_30 (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) (hsum : ∀ s ∈ O, HasSum (p s) 1)
    (hnn : ∀ s ∈ O, ∀ i, 0 ≤ p s i) {o : ι → ι → ℝ} (ho : ∀ i j, |o i j| ≤ 1) {t : ℂ} (ht : t ∈ O)
    {c : ℝ} (hc : ∀ A : Finset ι, ∑ i ∈ A, ‖(⟨fderiv ℝ P t 1 i, fderiv ℝ P t I i⟩ : ℂ)‖ ≤ c) :
    ‖mulEqPosDef o p t‖ ≤ c := by
  rw [fderivIdentity_131 hO hP hPp ho ht]
  have hc0 : 0 ≤ c := by simpa using hc ∅
  have hXs : Summable fun j => ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ :=
    summable_of_sum_le (fun j => norm_nonneg _) hc
  have hXc : ∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ ≤ c := hXs.tsum_le_of_sum_le hc
  have hSumMemRange : ‖P t‖ = 1 := by
    rw [normEqSum_3]
    simp_rw [hPp t ht, abs_of_nonneg (hnn t ht _)]
    exact (hsum t ht).tsum_eq
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  have hvImpl : fderiv ℝ P t v = v.re • fderiv ℝ P t 1 + v.im • fderiv ℝ P t I := by
    conv_lhs => rw [← Complex.re_add_im v]
    rw [show (v.re : ℂ) + v.im * I = v.re • (1 : ℂ) + v.im • I by simp [Complex.real_smul],
      map_add, map_smul, map_smul]
  have hDv : ‖fderiv ℝ P t v‖ ≤ c * ‖v‖ := by
    rw [normEqSum_3]
    calc ∑' j, |fderiv ℝ P t v j|
        ≤ ∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ * ‖v‖ := by
          refine (summableGt_7 _).tsum_le_tsum (fun j => ?_) (hXs.mul_right _)
          rw [hvImpl]
          simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            starRingEndMulRe v (fderiv ℝ P t 1 j) (fderiv ℝ P t I j)
      _ = (∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖) * ‖v‖ := tsum_mul_right
      _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hXc (norm_nonneg _)
  calc ‖linearMapMkContinuous o 1 ho (P t) (fderiv ℝ P t v)‖ ≤ ‖linearMapMkContinuous o 1 ho (P t)‖ * ‖fderiv ℝ P t v‖ :=
        (linearMapMkContinuous o 1 ho (P t)).le_opNorm _
    _ ≤ (‖linearMapMkContinuous o 1 ho‖ * ‖P t‖) * ‖fderiv ℝ P t v‖ :=
        mul_le_mul_of_nonneg_right ((linearMapMkContinuous o 1 ho).le_opNorm _) (norm_nonneg _)
    _ ≤ (1 * 1) * (c * ‖v‖) := by
        gcongr
        · exact normLeK_2 ho zero_le_one
        · exact hSumMemRange.le
    _ = c * ‖v‖ := by ring

end Map

theorem isOpenHasSum : ArithmeticOrderCondition_3 := by
  intro hF hIP ι O f hf hz
  obtain ⟨differentiableOnEqExp, P, hP, hEvalGtElim⟩ := hF ι O f hf hz
  have hO : IsOpen O := hf.1
  have hPp : ∀ s ∈ O, ∀ i, P s i = arithmeticOrder f s i := fun s hs => (hEvalGtElim s hs).1
  have hsum : ∀ s ∈ O, HasSum (arithmeticOrder f s) 1 := fun s hs => (hEvalGtElim s hs).2.1
  have hnn : ∀ s ∈ O, ∀ i, 0 ≤ arithmeticOrder f s i := fun s _ i =>
    div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  have h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1 := fun i => by simp
  refine ⟨differentiableOnEqExp, hsum, fun κ M hκ => ?_, fun o ho =>
    ⟨contDiffOnInProof_10 hO hP hPp ho, fun t ht => ⟨?_, fun κ M hκ => ?_, fun hanti hiso => ?_⟩⟩⟩
  · exact ((conjIdentity κ M hκ).contDiff.comp_contDiffOn hP).congr fun s hs => conjIdentityIdentity_18 hPp hκ hs
  · have fderivInProof_20 := (hEvalGtElim t ht).2.2
    have hl : 0 ≤ relativeInequalityAtDet (fun t => Real.log (arithmeticOrder_5 f t)) t := by simpa using fderivInProof_20 ∅
    have hc := normLeC_30 hO hP hPp hsum hnn ho ht fun A => Real.le_sqrt_of_sq_le (fderivInProof_20 A)
    calc ‖mulEqPosDef o (arithmeticOrder f) t‖ ^ 2 ≤ √(relativeInequalityAtDet (fun t => Real.log (arithmeticOrder_5 f t)) t) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ = _ := Real.sq_sqrt hl
  · have ho' : ∀ i j, |o i j + κ j - κ i| ≤ 1 + 2 * M := fun i j => by
      have := abs_sub (o i j + κ j) (κ i)
      have := abs_add_le (o i j) (κ j)
      linarith [ho i j, hκ i, hκ j]
    rw [fderivIdentity_131 hO hP hPp ho' ht, fderivIdentity_131 hO hP hPp ho ht, fderivEqConjIdentity hO hP hPp hκ ht]
    ext u
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply]
    have hP1 : conjIdentity 1 1 h1 (P t) = 1 := by
      rw [conjIdentityEqSum]
      simpa [hPp t ht] using (hsum t ht).tsum_eq
    rw [hoEqConjIdentity ho hκ ho' h1, conjIdentityEqZero_5 hO hP hPp hsum h1 ht u, hP1]
    ring
  · rw [fderivIdentity_77 hO hP hPp ho hanti ht, sumIdentity_668]
    have hzeroImpl : ∀ u : ℂ, HasSum (fun j => fderiv ℝ P t u j) 0 := fun u => by
      have h := conjIdentityEqZero_5 hO hP hPp hsum h1 ht u
      rw [conjIdentityEqSum] at h
      simp only [Pi.one_apply, one_mul] at h
      simpa [h] using (summableGt_7 (fderiv ℝ P t u)).of_abs.hasSum
    have hvImpl : HasSum (fun j => (⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)) 0 :=
      (Complex.hasSum_iff _ _).2 ⟨hzeroImpl 1, hzeroImpl I⟩
    have key := hIP ι o _ 1 _ ho hiso (hEvalGtElim t ht).2.2 hvImpl
    rw [abs_mul, abs_two]
    linarith

end Arithmetic.MilnorWood.Order
