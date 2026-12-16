module
public import P.EllipticGaloisImages.AuxiliaryFunctions.DetEqMvPowerSeries
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsZModQParam
public import P.EllipticGaloisImages.AuxiliaryFunctions.SummableEqExp
public import P.EllipticGaloisImages.AuxiliaryFunctions.ContinuousOnGtMul

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold Nat

private theorem analyticAtEqMul {a : ℕ → ℂ} {z₀ : ℂ} (h₀ : z₀ ≠ 0)
    (h : Summable fun n => a n * z₀ ^ n) :
    AnalyticAt ℂ (fun z => ∑' n, a n * z ^ n) 0 ∧
      ∀ n, iteratedDeriv n (fun z => ∑' k, a k * z ^ k) 0 = n ! * a n := by
  set P := FormalMultilinearSeries.ofScalars ℂ a
  have hradImpl : (‖z₀‖₊ : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_summable_norm ((summable_norm_iff.mpr h).congr fun n => ?_)
    simp [P, norm_pow]
  have hP := P.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simpa using h₀) hradImpl)
  have hsum : P.sum = fun z => ∑' n, a n * z ^ n := by
    funext z
    simp [P, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  rw [hsum] at hP
  refine ⟨hP.analyticAt, fun n => ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 n]
  simp [P, nsmul_eq_mul]

private theorem atImInftyInProof {P : ℍ → Prop} (h : ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ) :
    ∀ᶠ τ in atImInfty, P τ := by
  obtain ⟨Y, hY⟩ := h
  exact (atImInfty_mem _).mpr ⟨Y + 1, fun τ hτ => hY τ (by linarith)⟩

private theorem existsAtImInftyMem {P : ℍ → Prop} (h : ∀ᶠ τ in atImInfty, P τ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp h
  exact ⟨Y, fun τ hτ => hY τ hτ.le⟩

private theorem bEqC_3 {h : ℝ} (hh : 0 < h) {b c : ℕ → ℂ} {f : ℍ → ℂ}
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ))
    (hc : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => c n * qParam h τ ^ n) (f τ)) : b = c := by
  obtain ⟨τ, hSubmoduleDepIdentity_2, hHasSumEqBy⟩ := (hb.and hc).exists
  obtain ⟨differentiableOnIdentity, dbImpl⟩ := analyticAtEqMul (qParam_ne_zero _) hSubmoduleDepIdentity_2.summable
  obtain ⟨ac, supportEqUpdate⟩ := analyticAtEqMul (qParam_ne_zero _) hHasSumEqBy.summable
  have hq : Tendsto (fun τ : ℍ => qParam h τ) atImInfty (𝓝[≠] 0) :=
    (qParam_tendsto hh).comp tendsto_coe_atImInfty
  have logHeightLeFinrank : (fun z => ∑' n, b n * z ^ n) =ᶠ[𝓝 0] fun z => ∑' n, c n * z ^ n := by
    refine (differentiableOnIdentity.frequently_eq_iff_eventually_eq ac).mp (hq.frequently ?_)
    exact ((hb.and hc).mono fun τ hτ => hτ.1.tsum_eq.trans hτ.2.tsum_eq.symm).frequently
  funext n
  have h1 := logHeightLeFinrank.iteratedDeriv_eq n
  rw [dbImpl, supportEqUpdate] at h1
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) h1

private theorem hasSumGtQParam_3 {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} (hG : MDiff G)
    (hper : ∀ τ : ℍ, G (h +ᵥ τ) = G τ) {a : ℕ → ℂ}
    (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n) (G τ)) (τ : ℍ) :
    HasSum (fun n => a n * qParam h τ ^ n) (G τ) := by
  obtain ⟨τ₀, h₀⟩ := ha.exists
  have han := (analyticAtEqMul (qParam_ne_zero _) h₀.summable).1
  have hlim := (han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).congr'
    (ha.mono fun τ hτ => hτ.tsum_eq)
  have hq := hasSum_qExpansion hh (periodic_comp_ofComplex hper) hG (hlim.isBigO_one ℝ)
  rw [bEqC_3 hh ha (.of_forall hq)]
  exact hq τ

private theorem hasSumGtCoeff {a : ℕ → ℂ} {z s : ℂ} (h : HasSum (fun n => a n * z ^ n) s) (u : ℕ) :
    HasSum (fun n => (if n < u then 0 else a (n - u)) * z ^ n) (z ^ u * s) := by
  rw [← hasSum_nat_add_iff' u, Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi],
    sub_zero]
  convert h.mul_left (z ^ u) using 2 with n
  simp [pow_add]
  ring

private theorem toNatIdentity_3 {h : ℝ} (hh : 0 < h) {a b : ℕ → ℂ} {f : ℍ → ℂ}
    {d : ℤ} (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n)
      (qParam h τ ^ d * f τ))
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ)) (k : ℕ) :
    a k = if (k : ℤ) < d then 0 else b ((k : ℤ) - d).toNat := by
  obtain ⟨u, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · have h1 := bEqC_3 hh ha (hb.mono fun τ hτ => by
      simpa only [zpow_natCast] using hasSumGtCoeff hτ u)
    rw [h1]
    simp
  · have h1 := bEqC_3 hh hb (ha.mono fun τ hτ => by
      have h2 := hasSumGtCoeff hτ u
      rwa [_root_.zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero _ (qParam_ne_zero _))]
        at h2)
    have h3 : ((k : ℤ) - -(u : ℤ)).toNat = k + u := by omega
    have h4 : ¬(k : ℤ) < -(u : ℤ) := by omega
    rw [h3, h1]
    simp [h4]

private def AnalyticAtMDiffCondition (i : ℕ) (F : ℍ → ℂ → ℂ) : Prop :=
  (∀ w, AnalyticAt ℂ (F w) 0) ∧ ∀ j < i, MDiff fun w => iteratedDeriv j (F w) 0

section RestrictIsOpenBaseSecData

variable {i : ℕ} {F G : ℍ → ℂ → ℂ}

private theorem AnalyticAtMDiffCondition.const {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : AnalyticAtMDiffCondition i fun _ => f :=
  ⟨fun _ => hf, fun _ _ => mdifferentiable_const⟩

private theorem AnalyticAtMDiffCondition.matrixInProof_189 {s : ℍ → ℂ} (hs : MDiff s) : AnalyticAtMDiffCondition i fun w _ => s w := by
  refine ⟨fun _ => analyticAt_const, fun j _ => ?_⟩
  simp only [iteratedDeriv_const]
  split_ifs
  · exact hs
  · exact mdifferentiable_const

private theorem AnalyticAtMDiffCondition.congr (hF : AnalyticAtMDiffCondition i F) (h : ∀ w, F w =ᶠ[𝓝 0] G w) : AnalyticAtMDiffCondition i G :=
  ⟨fun w => (hF.1 w).congr (h w), fun j hj => by
    simpa only [fun w => (h w).iteratedDeriv_eq j] using hF.2 j hj⟩

private theorem AnalyticAtMDiffCondition.intermediateFieldGt (hF : AnalyticAtMDiffCondition i F) (hG : AnalyticAtMDiffCondition i G) :
    AnalyticAtMDiffCondition i fun w z => F w z - G w z := by
  refine ⟨fun w => (hF.1 w).sub (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_sub (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  exact (hF.2 j hj).sub (hG.2 j hj)

private theorem AnalyticAtMDiffCondition.mul (hF : AnalyticAtMDiffCondition i F) (hG : AnalyticAtMDiffCondition i G) :
    AnalyticAtMDiffCondition i fun w z => F w z * G w z := by
  refine ⟨fun w => (hF.1 w).mul (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_mul (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  refine UpperHalfPlane.mdifferentiable_iff.mpr ?_
  refine DifferentiableOn.fun_sum (u := Finset.range (j + 1)) fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  exact UpperHalfPlane.mdifferentiable_iff.mp
    ((mdifferentiable_const.mul (hF.2 l (by omega))).mul (hG.2 (j - l) (by omega)))

private theorem AnalyticAtMDiffCondition.pow (hF : AnalyticAtMDiffCondition i F) (n : ℕ) : AnalyticAtMDiffCondition i fun w z => F w z ^ n := by
  induction n with
  | zero => simpa using AnalyticAtMDiffCondition.const (i := i) (f := fun _ => (1 : ℂ)) analyticAt_const
  | succ n ih => simpa [pow_succ] using ih.mul hF

private theorem AnalyticAtMDiffCondition.tendstoBound (hF : AnalyticAtMDiffCondition (i + 1) F) : AnalyticAtMDiffCondition i fun w => deriv (F w) :=
  ⟨fun w => (hF.1 w).deriv, fun j hj => by
    simpa only [iteratedDeriv_succ'] using hF.2 (j + 1) (by omega)⟩

private theorem AnalyticAtMDiffCondition.valueCondition (han : ∀ w, AnalyticAt ℂ (F w) 0) (h0 : MDiff fun w => F w 0)
    (hd : ∀ i, AnalyticAtMDiffCondition i F → AnalyticAtMDiffCondition i fun w => _root_.deriv (F w)) (i : ℕ) : AnalyticAtMDiffCondition i F := by
  induction i with
  | zero => exact ⟨han, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ i ih =>
    refine ⟨han, fun j hj => ?_⟩
    rcases j with _ | j
    · simpa using h0
    · simpa only [iteratedDeriv_succ'] using (hd i ih).2 j (by omega)

private theorem AnalyticAtMDiffCondition.exp (hF : ∀ i, AnalyticAtMDiffCondition i F) (i : ℕ) :
    AnalyticAtMDiffCondition i fun w z => Complex.exp (F w z) := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  refine AnalyticAtMDiffCondition.valueCondition (fun w => ((hF 0).1 w).cexp) (UpperHalfPlane.mdifferentiable_iff.mpr
    (UpperHalfPlane.mdifferentiable_iff.mp h0).cexp) (fun i hi => ?_) i
  refine (hi.mul (hF (i + 1)).tendstoBound).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt] with z hz
  exact (deriv_cexp hz.differentiableAt).symm

private theorem AnalyticAtMDiffCondition.fderivIdentity (hF : ∀ i, AnalyticAtMDiffCondition i F) (hNeInProof : ∀ w, F w 0 ≠ 0) (i : ℕ) :
    AnalyticAtMDiffCondition i fun w z => (F w z)⁻¹ := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  have h1 : MDiff fun w => (F w 0)⁻¹ := by
    convert (mdifferentiable_const (c := (1 : ℂ))).div h0 hNeInProof using 2
    simp
  refine AnalyticAtMDiffCondition.valueCondition (fun w => ((hF 0).1 w).inv (hNeInProof w)) h1 (fun i hi => ?_) i
  refine (((AnalyticAtMDiffCondition.const (f := fun _ => (-1 : ℂ)) analyticAt_const).mul
    (hF (i + 1)).tendstoBound).mul (hi.pow 2)).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt,
    ((hF 0).1 w).continuousAt.eventually_ne (hNeInProof w)] with z hz hz0Impl
  rw [deriv_inv'' hz.differentiableAt hz0Impl, Pi.inv_apply]
  field_simp

private theorem AnalyticAtMDiffCondition.adjoinEqPow_2 (hF : ∀ i, AnalyticAtMDiffCondition i F) (hNeInProof : ∀ w, F w 0 ≠ 0) (n : ℤ) (i : ℕ) :
    AnalyticAtMDiffCondition i fun w z => F w z ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using (hF i).pow m
  · simpa using (AnalyticAtMDiffCondition.fderivIdentity hF hNeInProof i).pow m

private theorem AnalyticAtMDiffCondition.sumGt_11 {a : ℕ → ℍ → ℂ} (ha : ∀ n, MDiff (a n))
    (hs : ∀ w, ∃ z₀ : ℂ, z₀ ≠ 0 ∧ Summable fun n => a n w * z₀ ^ n) :
    AnalyticAtMDiffCondition i fun w z => ∑' n, a n w * z ^ n := by
  choose z₀ h₀ hs using hs
  refine ⟨fun w => (analyticAtEqMul (h₀ w) (hs w)).1, fun j _ => ?_⟩
  simp only [fun w => (analyticAtEqMul (h₀ w) (hs w)).2 j]
  exact mdifferentiable_const.mul (ha j)

end RestrictIsOpenBaseSecData

private theorem hasSumGtIteratedDeriv {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * qParam h τ ^ n) (f (qParam h τ)) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [(qParam_tendsto_atImInfty hh).eventually (Metric.ball_mem_nhds 0 hr)] with τ hτ
  convert Complex.hasSum_taylorSeries_on_ball
    (fun z hz => (hball z hz).differentiableAt.differentiableWithinAt) hτ using 2 with n
  simp only [sub_zero, smul_eq_mul]
  ring

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ} {ψ : matrixZMod_2 p}

private lemma zModEqDet (g : SL(2, ℤ)) (ψ : matrixZMod_2 p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma qParamIdentity_3 (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    qParamIccZMod c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-iccZMod 0 c ψ m₀) * qParamIccZMod_2 c ψ m₀ τ₁ τ₂ *
      Complex.exp (-zModMatrixZMod 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (zModMatrixZMod 0 c ψ τ₁)
  rw [qParamIccZMod, qParamIccZMod_2, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma DetModularGroupCondition.qParamIdentity_2 (H : DetModularGroupCondition t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ iccZMod_2 c ψ m₀ N₀ *
      (qParamIccZMod_2 c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * modularFormDiscriminant_4 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀)) := by
  have hU := H.expEqModularForm ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have hValueNeZero_20 := ModularForm.discriminant_ne_zero τ₂
  have hE : (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero hΔ₁ (pow_ne_zero _ hT))
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) = E at hU hE ⊢
  have he := Complex.exp_ne_zero (zModMatrixZMod 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have zModCastHom_3 : Complex.exp (24 * zModMatrixZMod 0 c ψ τ₁) = Complex.exp (zModMatrixZMod 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ iccZMod_2 c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (corollariesInProof_8 ψ + p)) / (qParam p τ₁ ^ iccZMod 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((corollariesInProof_8 ψ : ℤ) + p) = ((N₀ * (corollariesInProof_8 ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [iccZMod_2, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * iccZMod 0 c ψ m₀ = iccZMod 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (corollariesInProof_8 ψ + p)) =
      (modularFormDiscriminant_4 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ * E /
        Complex.exp (zModMatrixZMod 0 c ψ τ₁) ^ 24 := by
    rw [← hU, zModCastHom_3]
    field_simp
  have hA : qParam p τ₁ ^ iccZMod 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [modularFormDiscriminant_3, qParamIdentity_3, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀ = J
  generalize qParam p τ₁ ^ iccZMod 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * qParamIccZMod_2 c ψ m₀ τ₁ τ₂ ^ 24 *
    modularFormDiscriminant_4 0 ψ τ₁ ^ N₀ * modularFormDiscriminant_4 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

private theorem periodicIdentity (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem mDiff_2 : MDiff modularFormDiscriminant :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

private theorem mDiffGtModularForm {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (himImpl : ∀ z : ℂ, 0 < z.im → 0 < (m z).im) :
    MDiff fun τ : ℍ => ModularForm.discriminant (ofComplex (m τ)) := by
  have hΔ : DifferentiableOn ℂ (ModularForm.discriminant ∘ ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  refine UpperHalfPlane.mdifferentiable_iff.mpr
    ((hΔ.comp hm.differentiableOn himImpl).congr fun z hz => ?_)
  simp [ofComplex_apply_of_im_pos hz]

private theorem mDiff_7 (k : Fin 2) (ψ : matrixZMod_2 p) : MDiff (modularFormDiscriminant_4 k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold modularFormDiscriminant_4
  split_ifs with h
  · exact mDiffGtModularForm (m := fun z => (p : ℂ) * z) (by fun_prop)
      fun z hz => by simpa using mul_pos hp hz
  all_goals
    refine mDiffGtModularForm (m := fun z => (z + _) / (p : ℂ)) (by fun_prop)
      fun z hz => ?_
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hz hp

private theorem analyticAtEqQParam : ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ J 0 = 1 ∧
    ∀ τ : ℍ, J (qParam p τ) = qParam p τ ^ p * modularFormDiscriminant τ := by
  obtain ⟨a, ha0, -, ha⟩ := ModularForm.hasSumIdentity
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨han, hd⟩ := analyticAtEqMul (qParam_ne_zero _) (ha I).summable
  refine ⟨fun z => ∑' n, (a n : ℂ) * (z ^ p) ^ n,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), ?_, fun τ => ?_⟩
  · simpa [zero_pow hp, ha0] using hd 0
  · simp only [← periodicIdentity]
    exact (ha τ).tsum_eq

private theorem analyticAtEqModularForm : ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0 = 1 ∧
    ∀ τ : ℍ, ModularForm.discriminant τ = qParam p τ ^ p * D (qParam p τ) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have han := (ModularForm.differentiableOn_tprod_one_sub_pow_pow 24).analyticAt
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  refine ⟨fun z => ∏' n, (1 - (z ^ p) ^ (n + 1)) ^ 24,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), by simp [zero_pow hp], fun τ => ?_⟩
  simp only [← periodicIdentity]
  exact ModularForm.discriminant_eq_q_prod τ

private theorem aDistinct_2 (τ₂ : ℍ) : ∀ᶠ τ₁ in atImInfty, modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨J, hJImpl, hJ0Impl, hJq⟩ := analyticAtEqQParam (p := 2)
  have hc : ContinuousAt (fun z => J z - z ^ 2 * modularFormDiscriminant τ₂) 0 := hJImpl.continuousAt.sub (by fun_prop)
  filter_upwards [(qParam_tendsto_atImInfty (h := (2 : ℕ)) (by norm_num)).eventually
    (hc.eventually_ne (y := 0) (by simp [hJ0Impl]))] with τ₁ h₁ h
  exact h₁ (by rw [hJq, h, sub_self])

private theorem DetModularGroupCondition.atImInftyEqQParam (H : DetModularGroupCondition t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) {A : ℕ} (hA : iccZModIcc 0 c ψ m₀ N₀ ≤ A) :
    ∃ Φ : ℍ → ℂ → ℂ, (∀ i, AnalyticAtMDiffCondition i Φ) ∧ ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      Φ τ₂ (qParam p τ₁) = qParam p τ₁ ^ A * modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨h, t2SpaceInProof_4, -, differentiableOnEqExp⟩ := H.summableEqExp
  obtain ⟨J, hJImpl, hJ0Impl, hJq⟩ := analyticAtEqQParam (p := p)
  obtain ⟨D, hD, hD0, hAdjoinMembership_3⟩ := analyticAtEqModularForm (p := p)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hA)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have logHeightLeFinrank := fun τ₂ => atImInftyInProof (differentiableOnEqExp ψ hψ τ₂)
  have hs : MDiff fun w : ℍ => ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * modularFormDiscriminant_4 1 ψ w /
      ModularForm.discriminant w) ^ N₀ :=
    ((mdifferentiable_const.mul (mDiff_7 1 ψ)).div
      (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero).pow N₀
  have matInProof_7 : ∀ i, AnalyticAtMDiffCondition i fun w z => ∑' M, h ψ M w * z ^ M := fun i =>
    AnalyticAtMDiffCondition.sumGt_11 (t2SpaceInProof_4 ψ) fun w => (logHeightLeFinrank w).exists.elim fun τ hτ => ⟨_, qParam_ne_zero _, hτ.1⟩
  have hj : ∀ i, AnalyticAtMDiffCondition i fun w z => J z - z ^ p * modularFormDiscriminant w := fun i =>
    (AnalyticAtMDiffCondition.const hJImpl).intermediateFieldGt ((AnalyticAtMDiffCondition.const (analyticAt_id.pow p)).mul
      (AnalyticAtMDiffCondition.matrixInProof_189 mDiff_2))
  have hD' : AnalyticAt ℂ
      (fun z => z ^ a * ((D z ^ 2) ^ N₀)⁻¹ * (D z ^ (c ψ 0 0 - 2 * N₀))⁻¹) 0 :=
    ((analyticAt_id.pow a).mul (((hD.pow 2).pow N₀).inv (by simp [hD0]))).mul
      ((hD.zpow (by simp [hD0])).inv (by simp [hD0]))
  refine ⟨_, fun i => (((AnalyticAtMDiffCondition.const hD').mul ((AnalyticAtMDiffCondition.exp matInProof_7 i).pow 24)).mul
    (AnalyticAtMDiffCondition.matrixInProof_189 hs)).mul (AnalyticAtMDiffCondition.adjoinEqPow_2 hj (fun w => by simp [hJ0Impl, hp])
      (-icc c ψ m₀) i), fun τ₂ => (logHeightLeFinrank τ₂).mono fun τ₁ h₁ => ?_⟩
  have hT : qParam p τ₁ ≠ 0 := qParam_ne_zero _
  have hexpImpl : qParam p τ₁ ^ a * ((qParam p τ₁ ^ p) ^ 2) ^ N₀ = qParam p τ₁ ^ A *
      qParam p τ₁ ^ iccZMod_2 c ψ m₀ N₀ * (qParam p τ₁ ^ p) ^ icc c ψ m₀ := by
    simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
    congr 1
    rw [← ha, iccZModIcc, iccZMod_2]
    push_cast
    ring
  have hE : (qParam p τ₁ ^ p) ^ icc c ψ m₀ ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ hT)
  have hDne : D (qParam p τ₁) ≠ 0 := fun h0 =>
    ModularForm.discriminant_ne_zero τ₁ (by rw [hAdjoinMembership_3, h0, mul_zero])
  have hK : D (qParam p τ₁) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 := zpow_ne_zero _ hDne
  rw [H.qParamIdentity_2 ht hψ, (div_eq_iff (pow_ne_zero p hT)).2 ((hAdjoinMembership_3 τ₁).trans (mul_comm _ _))]
  generalize D (qParam p τ₁) ^ (c ψ 0 0 - 2 * N₀) = k at hK ⊢
  rw [← h₁.2, hJq, ← mul_sub, _root_.zpow_neg, mul_zpow, hAdjoinMembership_3 τ₁,
    (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hT)))).mpr hexpImpl, mul_pow, mul_pow,
    mul_inv, div_eq_mul_inv _ ((modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀)]
  generalize ((modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀)⁻¹ = K
  generalize ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * modularFormDiscriminant_4 1 ψ τ₂ /
      ModularForm.discriminant τ₂) ^ N₀ = s
  generalize (qParam p τ₁ ^ p) ^ icc c ψ m₀ = E at hE ⊢
  field_simp

private theorem summableGtFinsupp {s : (Fin 2 →₀ ℕ) → ℂ} {x y v : ℂ} (hx : x ≠ 0)
    (h : HasSum (fun e : Fin 2 →₀ ℕ => s e * x ^ e 0 * y ^ e 1) v) :
    (∀ k, Summable fun j => s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j) ∧
      HasSum (fun k => (∑' j, s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j) * x ^ k) v := by
  have h1 : HasSum (fun e : ℕ × ℕ =>
      s (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) * y ^ e.2 * x ^ e.1) v := by
    convert (finTwoArrowEquiv' ℕ).symm.hasSum_iff.mpr h using 2 with e
    have he : (finTwoArrowEquiv' ℕ).symm e = Finsupp.single 0 e.1 + Finsupp.single 1 e.2 := by
      ext l
      fin_cases l <;> simp
    simp only [Function.comp_apply, he]
    simp
    ring
  have h2 : ∀ k, Summable fun j => s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j := fun k =>
    (summable_mul_right_iff (pow_ne_zero k hx)).mp (h1.summable.prod_factor k)
  exact ⟨h2, h1.prod_fiberwise fun k => (h2 k).hasSum.mul_right (x ^ k)⟩

theorem DetModularGroupCondition.existsMatrixZModMvPowerSeries (H : DetModularGroupCondition t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : matrixZMod_2 p, ψ.det = t → ∀ k, iccZModIcc k c ψ m₀ N₀ ≤ A) :
    ∃ (ratFuncEqTop : matrixZMod_2 p → ℕ → ℍ → ℂ) (S : matrixZMod_2 p → MvPowerSeries (Fin 2) (subringInProof_6 p)),
      ∀ ψ : matrixZMod_2 p, ψ.det = t → HasSumMvPowerSeriesCondition A (modularFormDiscriminant_3 c ψ m₀ N₀) (S ψ) ∧
        (∀ k, SummableExpCondition p A (ratFuncEqTop ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            subringInProof_6 p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, ratFuncEqTop (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) <
              iccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - iccZMod_2 c ψ m₀ N₀
            then 0
          else ratFuncEqTop ψ ((k : ℤ) - (iccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            iccZMod_2 c ψ m₀ N₀)).toNat τ) ∧
        ∀ τ₂ : ℍ, ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im → modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ →
          HasSum (fun k => ratFuncEqTop ψ k τ₂ * qParam p τ₁ ^ k)
            (qParam p τ₁ ^ A * modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨G, hG, -⟩ := H.detEqMvPowerSeries ht hA
  choose! Φ hΦ hQExpansionIdentity_3 using fun (ψ : matrixZMod_2 p) (hψ : ψ.det = t) =>
    H.atImInftyEqQParam ht hψ (hA ψ hψ 0)
  obtain ⟨ratFuncEqTop, hrf⟩ : ∃ ratFuncEqTop : matrixZMod_2 p → ℕ → ℍ → ℂ,
      ∀ ψ k τ, ratFuncEqTop ψ k τ = (k ! : ℂ)⁻¹ * iteratedDeriv k (Φ ψ τ) 0 := ⟨_, fun _ _ _ => rfl⟩
  have hsum : ∀ ψ : matrixZMod_2 p, ψ.det = t → ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      HasSum (fun k => ratFuncEqTop ψ k τ₂ * qParam p τ₁ ^ k)
        (qParam p τ₁ ^ A * modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂) := fun ψ hψ τ₂ => by
    filter_upwards [hasSumGtIteratedDeriv hp0 ((hΦ ψ hψ 0).1 τ₂), hQExpansionIdentity_3 ψ hψ τ₂] with τ₁ h₁ h₂
    simpa only [hrf, h₂] using h₁
  have hPowEqMatrix : ∀ ψ : matrixZMod_2 p, ψ.det = t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      ratFuncEqTop (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
        if (k : ℤ) < iccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          iccZMod_2 c ψ m₀ N₀ then 0
        else ratFuncEqTop ψ ((k : ℤ) - (iccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          iccZMod_2 c ψ m₀ N₀)).toNat τ := fun ψ hψ g k τ => by
    refine toNatIdentity_3 hp0
      (a := fun k => ratFuncEqTop (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ)) ?_ (hsum ψ hψ τ) k
    filter_upwards [hsum _ ((zModEqDet g ψ).trans hψ) (g • τ),
      atImInftyInProof (H.existsZModQParam ht hψ g τ)] with τ₁ h₁ h₂
    rwa [h₂, mul_left_comm] at h₁
  refine ⟨ratFuncEqTop, fun ψ => mvPowerSeriesSubring c ψ m₀ * G ψ, fun ψ hψ => ⟨hG ψ hψ, fun k => ?_, hPowEqMatrix ψ hψ,
    fun τ₂ => existsAtImInftyMem ((hsum ψ hψ τ₂).mono fun τ₁ h₁ _ => h₁)⟩⟩
  have t2SpaceInProof_4 : MDiff (ratFuncEqTop ψ k) := by
    rw [funext (hrf ψ k)]
    exact mdifferentiable_const.mul ((hΦ ψ hψ (k + 1)).2 k k.lt_succ_self)
  have hq : MDiff fun τ : ℍ => qParam p τ :=
    UpperHalfPlane.mdifferentiable_iff.mpr
      ((differentiable_qParam (h := p)).differentiableOn.congr fun z hz => by
        simp [ofComplex_apply_of_im_pos hz])
  refine ⟨t2SpaceInProof_4, hasSumGtQParam_3 hp0 ((hq.pow A).mul t2SpaceInProof_4) (fun τ => ?_) ?_⟩
  · have hT : (ModularGroup.T ^ (p : ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [ModularGroup.coe_T_zpow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h1 := hPowEqMatrix ψ hψ (ModularGroup.T ^ (p : ℤ)) k τ
    rw [hT, one_mul, modular_T_zpow_smul, sub_self, Int.cast_natCast] at h1
    have h2 : qParam p (((p : ℝ) +ᵥ τ : ℍ) : ℂ) = qParam p τ := by
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      rw [coe_vadd, qParam, qParam, ← Complex.exp_periodic (2 * π * Complex.I * τ / (p : ℝ))]
      congr 1
      push_cast
      field_simp
      ring
    have h3 : ¬(k : ℤ) < 0 := by omega
    simp only [Pi.mul_apply, Pi.pow_apply, h1, h2, h3, ↓reduceIte, sub_zero, Int.toNat_natCast]
  · obtain ⟨Y, hY⟩ := hG ψ hψ
    refine atImInftyInProof ⟨Y, fun τ₂ h₂ => ?_⟩
    have hrows := ((atImInftyInProof ⟨Y, fun τ₁ h₁ => hY τ₁ τ₂ h₁ h₂⟩).and
      (aDistinct_2 τ₂)).mono fun τ₁ h₁ => summableGtFinsupp (qParam_ne_zero _) (h₁.1 h₁.2)
    have heq := bEqC_3 hp0 (hrows.mono fun τ₁ h₁ => h₁.2)
      (c := fun k => qParam p τ₂ ^ A * ratFuncEqTop ψ k τ₂) ((hsum ψ hψ τ₂).mono fun τ₁ h₁ => by
        convert h₁.mul_left (qParam p τ₂ ^ A) using 1
        · funext n
          ring
        · ring)
    obtain ⟨τ₁, h₁⟩ := hrows.exists
    have h₃ := (h₁.1 k).hasSum
    rwa [congrFun heq k] at h₃

end Corollaries
