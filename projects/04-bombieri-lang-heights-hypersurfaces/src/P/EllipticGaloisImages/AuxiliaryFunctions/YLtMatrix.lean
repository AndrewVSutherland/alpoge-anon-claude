module
public import P.EllipticGaloisImages.AuxiliaryFunctions.MatrixZModDetLe
public import P.EllipticGaloisImages.AuxiliaryFunctions.Isomorphic2
public import P.EllipticGaloisImages.FrickeFunctions.HasDerivAtGtModularForm

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ} {ψ : matrixZMod_2 p}

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p}
  {m : matrixZMod_2 p → Fin r → Fin r → subringInProof_6 p} {R : matrixZMod_2 p → ℍ → ℍ → ℂ}

theorem analyticOrderAtBound {f : ℂ → ℂ} {z₀ : ℂ} {M : ℕ} (hf : AnalyticAt ℂ f z₀)
    (h : f =O[𝓝[≠] z₀] fun z => (z - z₀) ^ M) : (M : ℕ∞) ≤ analyticOrderAt f z₀ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
  have hKLtM : k < M := by rw [← hk] at hlt; exact_mod_cast hlt
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hk.symm
  have hO : g =O[𝓝[≠] z₀] fun z => (z - z₀) ^ (M - k) := by
    refine (h.mul (isBigO_refl (fun z => ((z - z₀) ^ k)⁻¹) _)).congr' ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with z hz hNeInProof
      have := pow_ne_zero k (sub_ne_zero.mpr hNeInProof)
      rw [hz, smul_eq_mul]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with z hNeInProof
      exact (pow_sub₀ _ (sub_ne_zero.mpr hNeInProof) hKLtM.le).symm
  have h0 : Tendsto (fun z : ℂ => (z - z₀) ^ (M - k)) (𝓝[≠] z₀) (𝓝 0) := by
    have hc : Continuous fun z : ℂ => (z - z₀) ^ (M - k) := by fun_prop
    simpa [Nat.sub_ne_zero_of_lt hKLtM] using (hc.tendsto z₀).mono_left nhdsWithin_le_nhds
  exact hg0 (tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hO.trans_tendsto h0))

private theorem normLeB_5 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t) :
    ∃ Y B : ℝ, ∀ τ₁ τ₂ : ℍ, Y ≤ τ₁.im → Y ≤ τ₂.im → ‖zModFinsuppSingle c ψ τ₁ τ₂‖ ≤ B := by
  obtain ⟨C, K, hc⟩ := H.existsMatrixZModDet
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlim : Tendsto (fun τ : ℍ => exp |K| * ‖qParam p τ‖) atImInfty (𝓝 0) := by
    simpa using (qParam_tendsto_atImInfty hp).norm.const_mul (exp |K|)
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (hlim.eventually (ge_mem_nhds one_half_pos))
  have g₁ : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr summable_geometric_two
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * (1 / 2) ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => (1 / 2) ^ (j + 1))
      Summable.of_finite g₁ (fun _ => zero_le_one) (fun j => by positivity)
  have g₄ := (Summable.mul_of_nonneg (f := fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * (1 / 2) ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left (3 / 2 * |C|)
  refine ⟨Y, _, fun τ₁ τ₂ h₁ h₂ => tsum_of_norm_bounded g₄.hasSum fun ⟨i, x, j⟩ => ?_⟩
  have hE : 1 ≤ exp |K| := Real.one_le_exp (abs_nonneg K)
  have k₁ : exp |K| * ‖qParam p τ₁‖ ≤ 1 / 2 := hY τ₁ h₁
  have k₂ : exp |K| * ‖qParam p τ₂‖ ≤ 1 / 2 := hY τ₂ h₂
  have l₁ : ‖qParam p τ₁‖ ≤ 1 / 2 := (le_mul_of_one_le_left (norm_nonneg _) hE).trans k₁
  have l₂ : ‖qParam p τ₂‖ ≤ 1 := by linarith [le_mul_of_one_le_left (norm_nonneg (qParam p τ₂)) hE]
  set y : ℂ := ZMod.stdAddChar x * qParam p τ₁ ^ (i + 1) * qParam p τ₂ ^ (j + 1) with hy
  have hynImpl : ‖y‖ = ‖qParam p τ₁‖ ^ (i + 1) * ‖qParam p τ₂‖ ^ (j + 1) := by
    simp [hy, ZMod.stdAddChar_apply]
  have finsuppSingle_53 : ‖-y‖ ≤ 1 / 2 := by
    rw [norm_neg, hynImpl]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) l₂)).trans
      ((pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)).trans l₁)
  have differentiableOnEqExp := Complex.norm_log_one_add_half_le_self finsuppSingle_53
  rw [norm_neg, ← sub_eq_add_neg, hynImpl] at differentiableOnEqExp
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      ((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j),
      sq_nonneg ((i : ℝ) + 1), sq_nonneg ((j : ℝ) + 1), Nat.cast_nonneg (α := ℝ) i,
      Nat.cast_nonneg (α := ℝ) j]
  have hcoefImpl : ‖(finsuppSingle c ψ (i + 1 : ℕ) x (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      |C| * (exp |K| ^ (i + 1) * exp |K| ^ (j + 1)) := by
    rw [Complex.norm_intCast, ← pow_add, ← Real.exp_nat_mul, Nat.cast_add (i + 1), mul_comm _ |K|]
    refine (hc ψ hψ _ _).trans ?_
    gcongr
    · exact le_abs_self C
    · exact le_abs_self K
  rw [norm_mul]
  calc _ ≤ |C| * (exp |K| ^ (i + 1) * exp |K| ^ (j + 1)) *
          (3 / 2 * (‖qParam p τ₁‖ ^ (i + 1) * ‖qParam p τ₂‖ ^ (j + 1))) := by gcongr
    _ = 3 / 2 * |C| * ((exp |K| * ‖qParam p τ₁‖) ^ (i + 1) *
          (1 * (exp |K| * ‖qParam p τ₂‖) ^ (j + 1))) := by ring
    _ ≤ _ := by gcongr

private theorem addEqSub_5 : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y ≤ τ₁.im → Y ≤ τ₂.im →
    modularFormDiscriminant τ₁ = modularFormDiscriminant τ₂ → (∃ k : ℤ, (τ₂ : ℂ) = τ₁ + k) ∧
      (fun τ : ℍ => (τ : ℂ) - τ₂) =O[𝓝 τ₂] fun τ => modularFormDiscriminant τ₁ - modularFormDiscriminant τ := by
  obtain ⟨δ, hδ, hNeInProof⟩ := existsQParam
  have h4 : ∀ᶠ τ : ℍ in atImInfty, ModularForm.E₄ τ ≠ 0 :=
    (EisensteinSeries.tendsto_E_atImInfty).eventually_ne one_ne_zero
  have h6Impl : ∀ᶠ τ : ℍ in atImInfty, ModularForm.E₆ τ ≠ 0 :=
    (EisensteinSeries.tendsto_E_atImInfty).eventually_ne one_ne_zero
  have hq : ∀ᶠ τ : ℍ in atImInfty, ‖qParam 1 (τ : ℂ)‖ ≤ δ :=
    (qParam_tendsto_atImInfty one_pos).norm.eventually (ge_mem_nhds (by simpa using hδ))
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (h4.and (h6Impl.and hq))
  refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ⟨?_, ?_⟩⟩
  · have hqqImpl : qParam 1 (τ₂ : ℂ) = qParam 1 (τ₁ : ℂ) := by
      by_contra h
      exact hNeInProof τ₂ τ₁ (hY τ₂ h₂).2.2 (hY τ₁ h₁).2.2 h hj.symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hqqImpl
    refine ⟨k, mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
    push_cast at hk
    linear_combination hk
  · have hd := hasDerivAtGtOfComplex τ₂
    have hd0Impl : -(2 * π * Complex.I) * ModularForm.E₄ τ₂ ^ 2 * ModularForm.E₆ τ₂ /
        ModularForm.discriminant τ₂ ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.two_pi_I_ne_zero)
        (pow_ne_zero _ (hY τ₂ h₂).1)) (hY τ₂ h₂).2.1) (ModularForm.discriminant_ne_zero τ₂)
    have := ((hd.isTheta_sub hd0Impl).symm.isBigO.comp_tendsto ((continuous_coe.tendsto τ₂).prodMk
      (tendsto_const_pure (b := (τ₂ : ℂ))))).neg_right
    refine this.congr (fun _ => rfl) fun τ => ?_
    simp [hj]

private theorem aBound_19 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t)
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (x : ZMod p) : 0 ≤ finsuppSingle c ψ a x d ∧
      (finsuppSingle c ψ a x d ≠ 0 → a ≤ m₀ ∧ d ≤ m₀) := by
  obtain ⟨-, -, -, hlowImpl, hcong, -, fMembership, -⟩ := H.2.2 ψ hψ
  unfold finsuppSingle
  rw [show -((a : ℤ) * d) = -((a * d : ℕ) : ℤ) by push_cast; ring]
  by_cases hle : a * d ≤ m₀
  · refine ⟨?_, fun _ => ⟨by nlinarith, by nlinarith⟩⟩
    by_cases hc : ((a * d : ℕ) : ZMod p) = (matrixZMod_4 (p := p) a x d).det
    · have h := (fMembership (a * d) (matrixZMod_4 a x d) (Nat.mul_pos ha hd) hle hc).1
      have hw : 0 ≤ zModExp ψ (matrixZMod_4 (p := p) (a : ℤ) x (d : ℤ)) (a * d) := by
        unfold zModExp; positivity
      exact_mod_cast (le_trans (by positivity) h :
        (0 : ℝ) ≤ (c ψ (-((a * d : ℕ) : ℤ)) (matrixZMod_4 a x d) : ℝ))
    · rw [hcong _ _ (by intro h; apply hc; push_cast at h ⊢; exact neg_injective h)]
  · rw [hlowImpl _ _ (neg_lt_neg (by exact_mod_cast not_le.mp hle))]
    simp

private def zMod_165 (p : ℕ) [Fact p.Prime] (m₀ : ℕ) : Finset (ℕ × ℕ × ZMod p) :=
  Finset.Icc 1 m₀ ×ˢ Finset.Icc 1 m₀ ×ˢ Finset.univ

private def ZModRangeCondition (x : ℕ × ℕ × ZMod p) : Prop := x.1 = x.2.1 ∧ p ∣ x.1 ∧ x.2.2 = 0

private def finsuppSingleToNat (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (x : ℕ × ℕ × ZMod p) : ℕ :=
  (24 * finsuppSingle c ψ x.1 x.2.2 x.2.1).toNat

private noncomputable def qParamZMod (x : ℕ × ℕ × ZMod p) (τ₁ : ℍ) (z : ℂ) : ℂ :=
  qParam p z ^ x.2.1 - ZMod.stdAddChar x.2.2 * qParam p τ₁ ^ x.1

open Classical in
private noncomputable def corollariesInProof_240 (x : ℕ × ℕ × ZMod p) (τ₁ τ₂ : ℍ) : ℂ :=
  qParamZMod x τ₁ τ₂ / if ZModRangeCondition x then modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂ else 1

open Classical in
private theorem iccIdentity_4 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t) :
    icc c ψ m₀ = (∑ x ∈ zMod_165 p m₀ with ZModRangeCondition x, finsuppSingleToNat c ψ x : ℕ) := by
  have hp := (Fact.out : p.Prime).pos
  have key : ∀ k : ℕ, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0 =
      finsuppSingle c ψ (p * k : ℕ) 0 (p * k : ℕ) := by
    intro k
    rw [finsuppSingle, sq]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixZMod_4]
  have hE : ∀ x ∈ (zMod_165 p m₀).filter ZModRangeCondition,
      ((finsuppSingleToNat c ψ x : ℕ) : ℤ) = 24 * finsuppSingle c ψ x.1 x.2.2 x.2.1 := fun x hx => by
    simp only [zMod_165, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    have := (aBound_19 H hψ hx.1.1.1 hx.1.2.1.1 x.2.2).1
    exact Int.toNat_of_nonneg (by omega)
  rw [Nat.cast_sum, Finset.sum_congr rfl hE, icc, ← Finset.mul_sum]
  simp only [key]
  congr 1
  refine Finset.sum_bij_ne_zero (fun k _ _ => (p * k, p * k, 0)) (fun k hk h0 => ?_)
    (fun k _ _ k' _ _ h => Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst h))
    (fun ⟨a, d, x⟩ hx h0 => ?_) fun _ _ _ => rfl
  · have h1 : 1 ≤ p * k := Nat.mul_pos hp (Finset.mem_Icc.mp hk).1
    have := ((aBound_19 H hψ h1 h1 0).2 h0).1
    simp [zMod_165, ZModRangeCondition, h1, this]
  · simp only [zMod_165, ZModRangeCondition, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨h1, h2⟩, -⟩, rfl, ⟨k, rfl⟩, rfl⟩ := hx
    exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h1, by nlinarith⟩, h0, rfl⟩

private theorem powEqZMod_5 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) :
    iccZMod_3 c ψ m₀ τ₁ τ₂ ^ 24 / (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀ =
      ∏ x ∈ zMod_165 p m₀, corollariesInProof_240 x τ₁ τ₂ ^ finsuppSingleToNat c ψ x := by
  classical
  simp only [corollariesInProof_240, div_pow, Finset.prod_div_distrib, ite_pow, one_pow]
  rw [iccIdentity_4 H hψ, zpow_natCast, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum,
    iccZMod_3, zMod_165, Finset.prod_product, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [Finset.prod_product, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le
    (aBound_19 H hψ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1 x).1
  simp only [finsuppSingleToNat, qParamZMod, hk, zpow_natCast, ← pow_mul]
  congr 1
  omega

private theorem subIdentity_197 {x : ℕ × ℕ × ZMod p} {τ₁ τ₂ : ℍ} {y : ℤ}
    (hy : (y : ZMod p) = x.2.2) (h : x.1 * (τ₁ : ℂ) + y = x.2.1 * τ₂) :
    (fun τ : ℍ => qParamZMod x τ₁ τ) =O[𝓝 τ₂] fun τ => (τ : ℂ) - τ₂ := by
  have h0 : qParamZMod x τ₁ τ₂ = 0 := by
    rw [qParamZMod, ← hy, ZMod.stdAddChar_coe, qParam, qParam, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add, sub_eq_zero]
    congr 1
    push_cast
    linear_combination (-2 * π * Complex.I / p) * h
  have hd : DifferentiableAt ℂ (qParamZMod x τ₁) τ₂ := by unfold qParamZMod; fun_prop
  simpa [h0, Function.comp_def] using hd.isBigO_sub.comp_tendsto (continuous_coe.tendsto τ₂)

private def ZModCondition_5 (τ₁ τ₂ : ℍ) (x : ℕ × ℕ × ZMod p) : Prop :=
  ∃ y : ℤ, (y : ZMod p) = x.2.2 ∧ x.1 * (τ₁ : ℂ) + y = x.2.1 * τ₂ ∧ ¬(ZModRangeCondition x ∧ (x.1 : ℤ) ∣ y)

private theorem continuousModularForm : Continuous ModularForm.discriminant :=
  CuspForm.discriminant.holo'.continuous

private theorem continuousInProof_45 : Continuous modularFormDiscriminant :=
  ((ModularFormClass.holo ModularForm.E₄).continuous.pow 3).div continuousModularForm
    ModularForm.discriminant_ne_zero

private theorem continuousInProof_97 (k : Fin 2) : Continuous (modularFormDiscriminant_4 k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ∀ f : ℍ → ℂ, Continuous f → (∀ τ, 0 < (f τ).im) →
      Continuous fun τ => ModularForm.discriminant (ofComplex (f τ)) := fun f hf h => by
    simp only [fun τ => ofComplex_apply_of_im_pos (h τ)]
    exact continuousModularForm.comp (hf.upperHalfPlaneMk h)
  unfold modularFormDiscriminant_4
  split_ifs
  · exact key _ (by fun_prop) fun τ => by simpa using mul_pos hp τ.im_pos
  all_goals
    exact key _ (by fun_prop) fun τ => by
      rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos τ.im_pos hp

open Classical in
private theorem zModConditionIdentity {τ₁ τ₂ : ℍ}
    (hJImpl : modularFormDiscriminant τ₁ = modularFormDiscriminant τ₂ → (∃ k : ℤ, (τ₂ : ℂ) = τ₁ + k) ∧
      (fun τ : ℍ => (τ : ℂ) - τ₂) =O[𝓝 τ₂] fun τ => modularFormDiscriminant τ₁ - modularFormDiscriminant τ)
    (x : ℕ × ℕ × ZMod p) : (fun τ => corollariesInProof_240 x τ₁ τ) =O[𝓝 τ₂]
      fun τ => if ZModCondition_5 τ₁ τ₂ x then (τ : ℂ) - τ₂ else 1 := by
  have hU : (fun τ : ℍ => qParamZMod x τ₁ τ) =O[𝓝 τ₂]
      fun τ => if ZModCondition_5 τ₁ τ₂ x then (τ : ℂ) - τ₂ else 1 := by
    split_ifs with h
    · obtain ⟨y, hy, h, -⟩ := h
      exact subIdentity_197 hy h
    · have : Continuous fun τ : ℍ => qParamZMod x τ₁ τ := by unfold qParamZMod; fun_prop
      exact (this.tendsto τ₂).isBigO_one ℂ
  unfold corollariesInProof_240
  by_cases hd : ZModRangeCondition x
  swap
  · simpa [hd] using hU
  simp only [hd, ↓reduceIte]
  by_cases hj : modularFormDiscriminant τ₁ = modularFormDiscriminant τ₂
  · obtain ⟨⟨k, hk⟩, hO⟩ := hJImpl hj
    have hnc : ¬ZModCondition_5 τ₁ τ₂ x := by
      rintro ⟨y, -, h, hn⟩
      refine hn ⟨hd, k, Int.cast_injective (α := ℂ) ?_⟩
      rw [← hd.1, hk] at h
      push_cast
      linear_combination h
    simp only [hnc, ↓reduceIte]
    refine (isBigO_one_iff ℂ).mpr (div_isBoundedUnder_of_isBigO
      ((subIdentity_197 (y := x.1 * k) ?_ ?_).trans hO))
    · rw [hd.2.2, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hd.2.1,
        zero_mul]
    · rw [← hd.1, hk]
      push_cast
      ring
  · have hc : ContinuousAt (fun τ => (modularFormDiscriminant τ₁ - modularFormDiscriminant τ)⁻¹) τ₂ :=
      (continuous_const.sub continuousInProof_45).continuousAt.inv₀ (sub_ne_zero.mpr hj)
    simpa [div_eq_mul_inv] using hU.mul (hc.tendsto.isBigO_one ℂ)

theorem CoreMatrixZModSubringQParamData.sumIdentity_116 (h : CoreMatrixZModSubringQParamData c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : R ψ τ₁ τ₂ = ∑ i', (∑ i, (n : ℂ)⁻¹ * m ψ i i' * b i τ₁) * b i' τ₂ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  rw [← inv_mul_cancel_left₀ hn (R ψ τ₁ τ₂), h.tensor ψ τ₁ τ₂ hψ, Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

theorem CoreMatrixZModSubringQParamData.analyticOnNhdGtOfComplex_2 (h : CoreMatrixZModSubringQParamData c m₀ N₀ t A r b β n m R) (i : Fin r) :
    AnalyticOnNhd ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp (h.expansion i).1).analyticOnNhd isOpen_upperHalfPlaneSet

theorem CoreMatrixZModSubringQParamData.analyticOnNhdGtOfComplex (h : CoreMatrixZModSubringQParamData c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (τ₁ : ℍ) : AnalyticOnNhd ℂ (fun z => R ψ τ₁ (ofComplex z)) {z | 0 < z.im} := by
  simp only [h.sumIdentity_116 hψ]
  exact fun z hz => Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (h.analyticOnNhdGtOfComplex_2 i z hz)

open Classical in
private theorem yLtZMod (h : CoreMatrixZModSubringQParamData c m₀ N₀ t A r b β n m R)
    (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ((∑ x ∈ zMod_165 p m₀ with ZModCondition_5 τ₁ τ₂ x, finsuppSingleToNat c ψ x : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y₁, B, hB⟩ := normLeB_5 H hψ
  obtain ⟨Y₂, hJImpl⟩ := addEqSub_5
  obtain ⟨C, hC⟩ := h.agree ψ hψ
  refine ⟨max (max Y₁ Y₂) (max C 1), fun τ₁ τ₂ h₁ h₂ => ?_⟩
  simp only [max_lt_iff] at h₁ h₂
  replace hJImpl := hJImpl τ₁ τ₂ h₁.1.2.le h₂.1.2.le
  have himImpl : ∀ {Y : ℝ}, Y < τ₂.im → ∀ᶠ τ in 𝓝 τ₂, Y < τ.im := fun hY =>
    continuous_im.continuousAt.eventually (lt_mem_nhds hY)
  have hNeInProof : ∀ᶠ τ in 𝓝[≠] τ₂, modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ := by
    by_cases hj : modularFormDiscriminant τ₁ = modularFormDiscriminant τ₂
    · filter_upwards [nhdsWithin_le_nhds (hJImpl hj).2.eq_zero_imp, self_mem_nhdsWithin] with τ h1 h2 h3
      exact h2 (UpperHalfPlane.ext (sub_eq_zero.mp (h1 (sub_eq_zero.mpr h3))))
    · exact nhdsWithin_le_nhds (continuousInProof_45.continuousAt.eventually_ne (Ne.symm hj)
        |>.mono fun _ => Ne.symm)
  have hexpImpl : (fun τ => Complex.exp (zModFinsuppSingle c ψ τ₁ τ) ^ 24) =O[𝓝 τ₂] fun _ => (1 : ℂ) := by
    refine IsBigO.of_bound (exp B ^ 24) ((himImpl h₂.1.1).mono fun τ hτ => ?_)
    rw [norm_one, mul_one, norm_pow, Complex.norm_exp]
    gcongr
    exact (Complex.re_le_norm _).trans (hB τ₁ τ h₁.1.1.le hτ.le)
  set G : ℍ → ℂ := fun τ => (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) *
    (qParam p τ₁ ^ (-iccZMod 0 c ψ m₀) * qParam p τ ^ (-iccZMod 1 c ψ m₀)) ^ 24 *
    (modularFormDiscriminant_4 0 ψ τ₁ * modularFormDiscriminant_4 1 ψ τ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ)) ^ N₀ with hG
  have hCoeffMemSubring : Continuous G :=
    (continuous_const.mul ((continuous_const.mul ((continuous_qParam.comp continuous_coe).zpow₀ _
      fun _ => Or.inl (qParam_ne_zero _))).pow _)).mul
      (((continuous_const.mul (continuousInProof_97 1)).div
        (continuous_const.mul continuousModularForm) fun τ => mul_ne_zero
          (ModularForm.discriminant_ne_zero _) (ModularForm.discriminant_ne_zero _)).pow _)
  have hP := IsBigO.finsetProd (s := zMod_165 p m₀) fun x _ =>
    (zModConditionIdentity hJImpl x).pow (finsuppSingleToNat c ψ x)
  simp only [ite_pow, one_pow, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum] at hP
  have hR : (fun τ => R ψ τ₁ τ) =O[𝓝[≠] τ₂] fun τ : ℍ =>
      ((τ : ℂ) - τ₂) ^ ∑ x ∈ zMod_165 p m₀ with ZModCondition_5 τ₁ τ₂ x, finsuppSingleToNat c ψ x := by
    refine ((((hCoeffMemSubring.tendsto τ₂).isBigO_one ℂ).mul hexpImpl).mul hP).mono nhdsWithin_le_nhds
      |>.congr' ?_ (by simp)
    filter_upwards [hNeInProof, nhdsWithin_le_nhds (himImpl h₂.2.2)] with τ h1 h2
    rw [hC τ₁ τ (by nlinarith [h₁.2.1, h₁.2.2]) h1, ← powEqZMod_5 H hψ, modularFormDiscriminant_3, qParamIccZMod]
    simp only [hG]
    ring
  refine analyticOrderAtBound (h.analyticOnNhdGtOfComplex hψ τ₁ _ τ₂.im_pos) ?_
  rw [← isOpenEmbedding_coe.map_nhdsWithin_preimage_eq, isBigO_map]
  simpa [Function.comp_def, Set.preimage_compl, ← Set.image_singleton,
    Set.preimage_image_eq _ coe_injective] using hR

open Classical in
private theorem mvPolynomialLeZMod (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t) {τ₁ τ₂ : ℍ}
    {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    (hs : ∀ X ∈ s, NullCondition X τ₁ τ₂ ∧ X 1 0 = 0 ∧ 0 < X 0 0) :
    ∑ X ∈ s, (24 * mvPolynomialInProof_27 c ψ X).toNat ≤
      ∑ x ∈ zMod_165 p m₀ with ZModCondition_5 τ₁ τ₂ x, finsuppSingleToNat c ψ x := by
  set ι : Matrix (Fin 2) (Fin 2) ℤ → ℕ × ℕ × ZMod p := fun X =>
    ((X 0 0).toNat, (X 1 1).toNat, (X 0 1 : ZMod p)) with hι
  have key : ∀ X ∈ s, ∃ (a d : ℕ) (y : ℤ), X = !![(a : ℤ), y; 0, d] ∧ 1 ≤ a ∧ 1 ≤ d ∧
      a * (τ₁ : ℂ) + y = d * τ₂ := fun X hX => by
    obtain ⟨⟨hdetImpl, hc⟩, h10Impl, h00Impl⟩ := hs X hX
    rw [Matrix.det_fin_two, h10Impl, mul_zero, sub_zero] at hdetImpl
    have h11Impl : 0 < X 1 1 := (mul_pos_iff_of_pos_left h00Impl).mp hdetImpl
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h00Impl.le
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h11Impl.le
    refine ⟨a, d, X 0 1, ?_, by omega, by omega, by simpa [ha, hd, h10Impl] using hc⟩
    rw [← ha, ← hd, ← h10Impl]
    exact Matrix.eta_fin_two X
  have hmem : ∀ X ∈ s, (24 * mvPolynomialInProof_27 c ψ X).toNat ≠ 0 →
      ι X ∈ (zMod_165 p m₀).filter (ZModCondition_5 τ₁ τ₂) ∧
        (24 * mvPolynomialInProof_27 c ψ X).toNat = finsuppSingleToNat c ψ (ι X) := fun X hX h0 => by
    obtain ⟨a, d, y, rfl, ha, hd, hc⟩ := key X hX
    have hMvPolynomialEqPointSubmodule : ι !![(a : ℤ), y; 0, d] = (a, d, (y : ZMod p)) := by simp [hι]
    have hL : c ψ (-(!![(a : ℤ), y; 0, d]).det) ((!![(a : ℤ), y; 0, d]).map ((↑) : ℤ → ZMod p)) =
        finsuppSingle c ψ a y d := by
      rw [finsuppSingle, Matrix.det_fin_two_of, mul_zero, sub_zero]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matrixZMod_4]
    rw [hMvPolynomialEqPointSubmodule]
    unfold mvPolynomialInProof_27 at h0 ⊢
    split_ifs at h0 ⊢ with hm
    · simp at h0
    rw [hL] at h0 ⊢
    obtain ⟨h1, h2⟩ := (aBound_19 H hψ ha hd y).2 fun h => by simp [h] at h0
    refine ⟨Finset.mem_filter.mpr ⟨by simp [zMod_165, *], y, rfl, hc, ?_⟩, rfl⟩
    rintro ⟨⟨sumBound, ⟨k, hk⟩, -⟩, u, hu⟩
    dsimp only at sumBound hk hu
    refine hm ⟨k, ⟨!![1, u; 0, 1], by simp⟩, ?_⟩
    rw [← sumBound, hu, hk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun X hX =>
    (hmem X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2).2, ← Finset.sum_image]
  · refine Finset.sum_le_sum_of_subset fun x hx => ?_
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
    exact (hmem X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2).1
  · intro X hX X' hX' h
    obtain ⟨a, d, y, rfl, -, -, hc⟩ := key X (Finset.mem_filter.mp hX).1
    obtain ⟨a', d', y', rfl, -, -, hc'⟩ := key X' (Finset.mem_filter.mp hX').1
    simp only [hι, Prod.mk.injEq] at h
    obtain rfl : a = a' := by simpa using h.1
    obtain rfl : d = d' := by simpa using h.2.1
    rw [Int.cast_injective (α := ℂ) (add_left_cancel (hc.trans hc'.symm))]

theorem CoreMatrixZModSubringQParamData.yLtMatrix (h : CoreMatrixZModSubringQParamData c m₀ N₀ t A r b β n m R)
    (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ∀ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, NullCondition X τ₁ τ₂ ∧ X 1 0 = 0 ∧ 0 < X 0 0) →
        ((∑ X ∈ s, (24 * mvPolynomialInProof_27 c ψ X).toNat : ℕ) : ℕ∞) ≤
          analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y, hY⟩ := yLtZMod h H hψ
  exact ⟨Y, fun τ₁ τ₂ h₁ h₂ s hs =>
    (Nat.cast_le.mpr (mvPolynomialLeZMod H hψ hs)).trans (hY τ₁ τ₂ h₁ h₂)⟩

end Corollaries
