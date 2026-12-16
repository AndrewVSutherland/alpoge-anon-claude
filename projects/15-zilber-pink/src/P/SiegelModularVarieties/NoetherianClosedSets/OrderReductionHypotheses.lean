import P.MixedShimuraVarieties.MixedLieSubalgebras.NatAddHT

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex SiegelModularVarieties Filter Topology

variable {g r M : ℕ}

theorem normIdentity_56 {ι : Type} [Fintype ι] (e : ι ≃ ι) {x y : ι → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, ‖y (e i)‖ = a * ‖x i‖) : ‖y‖ = a * ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) ?_
  · rw [← e.apply_symm_apply i, h]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) ha
  · rw [← Real.norm_of_nonneg ha, ← norm_smul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha, ← h]
    exact norm_le_pi_norm y _

theorem logBound_26 {Y : ℝ} (hY : 2 ≤ Y) : 1 / 2 ≤ Real.log Y := by
  linarith [Real.log_le_log two_pos hY, Real.log_two_gt_d9]

theorem tLeLog {a b Y t : ℝ} (ha : 0 < a) (hb : 0 < b) (hY : 2 ≤ Y) (h : a ≤ Y * (b * Real.exp (-t))) :
    t ≤ (1 + 2 * |Real.log b - Real.log a|) * Real.log Y := by
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by linarith) (by positivity), Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
  nlinarith [le_abs_self (Real.log b - Real.log a),
    mul_le_mul_of_nonneg_left (logBound_26 hY) (abs_nonneg (Real.log b - Real.log a))]

def OrderReductionHypotheses (𝒯 : Finset (Finset (toLexInProof g M))) (Y : ℝ) (x : elimAddCases g r M → ℂ) : Prop :=
  (∃ U ∈ 𝒯, ‖x‖ ^ 4 ^ g ≤ Y * ‖∏ c ∈ U, x (none, c)‖) ∧ ∀ o, ‖x‖ ≤ Y * ‖fun c => x (o, c)‖

variable {c₀ Y : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}

theorem orderReductionHypothesesGtInl {x y : elimAddCases g r M → ℂ} {a : ℝ} (ha : 0 ≤ a) (h1 : ‖y‖ = a * ‖x‖)
    (h2 : ∀ o, ‖fun c => y (o, c)‖ = a * ‖fun c => x (o, c)‖)
    (h3 : ∀ U ∈ 𝒯, ∃ U' ∈ 𝒯, ‖∏ c ∈ U', y (none, c)‖ = a ^ 4 ^ g * ‖∏ c ∈ U, x (none, c)‖) (h : OrderReductionHypotheses 𝒯 Y x) :
    OrderReductionHypotheses 𝒯 Y y := by
  obtain ⟨⟨U, hU, k1Impl⟩, k2Impl⟩ := h
  obtain ⟨U', hU', e⟩ := h3 U hU
  refine ⟨⟨U', hU', ?_⟩, fun o => ?_⟩
  · rw [h1, e, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left k1Impl (by positivity)
  · rw [h1, h2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (k2Impl o) ha

theorem orderReductionHypotheses_7 (hc : ∀ U ∈ 𝒯, U.card = 4 ^ g) (s : ℂ) {x : elimAddCases g r M → ℂ} (h : OrderReductionHypotheses 𝒯 Y x) : OrderReductionHypotheses 𝒯 Y (s • x) :=
  orderReductionHypothesesGtInl (norm_nonneg s) (norm_smul _ _) (fun o => norm_smul s fun c => x (o, c)) (fun U hU => ⟨U, hU, by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hc U hU, norm_mul, norm_pow]⟩) h

theorem orderReductionHypothesesBound {K : Set (elimAddCases g r M → ℂ)} (hK : IsCompact K) (h : ∀ x ∈ K, subalgebraMvPolynomial 𝒯 x) :
    ∃ Y, 2 ≤ Y ∧ ∀ x ∈ K, OrderReductionHypotheses 𝒯 Y x := by
  have mono : ∀ {Y Y' : ℝ} {x : elimAddCases g r M → ℂ}, Y ≤ Y' → OrderReductionHypotheses 𝒯 Y x → OrderReductionHypotheses 𝒯 Y' x := fun l ⟨⟨U, hU, k1Impl⟩, k2Impl⟩ =>
    ⟨⟨U, hU, k1Impl.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩,
      fun o => (k2Impl o).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩
  refine hK.induction_on (p := fun S => ∃ Y, 2 ≤ Y ∧ ∀ x ∈ S, OrderReductionHypotheses 𝒯 Y x) ⟨2, le_rfl, fun _ h => h.elim⟩
    (fun S S' l ⟨Y, h1, h2⟩ => ⟨Y, h1, fun x hx => h2 x (l hx)⟩)
    (fun S S' ⟨Y, h1, h2⟩ ⟨Y', _, h2'⟩ => ⟨max Y Y', le_max_of_le_left h1, fun x hx =>
      hx.elim (fun hx => mono (le_max_left _ _) (h2 x hx)) fun hx => mono (le_max_right _ _) (h2' x hx)⟩)
    fun x hx => ?_
  obtain ⟨⟨U, hU, k1Impl⟩, k2Impl⟩ := h x hx
  have ev : ∀ a b : ℝ, 0 < b → ∀ᶠ Y : ℝ in atTop, a < Y * b := fun a b hb =>
    (tendsto_id.atTop_mul_const hb).eventually_gt_atTop a
  obtain ⟨Y, y1Impl, y2, hRLeY⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((ev (‖x‖ ^ 4 ^ g) _ (norm_pos_iff.2 k1Impl)).and
    (eventually_all.2 fun o => ev ‖x‖ ‖fun c => x (o, c)‖ (norm_pos_iff.2 (Function.ne_iff.2 (k2Impl o)))))).exists
  have e1 : ∀ᶠ y in 𝓝 x, ‖y‖ ^ 4 ^ g < Y * ‖∏ c ∈ U, y (none, c)‖ :=
    ContinuousAt.eventually_lt (continuous_norm.pow _).continuousAt
      (continuous_const.mul (continuous_finset_prod U fun c _ => continuous_apply (none, c)).norm).continuousAt y2
  have e2 : ∀ᶠ y in 𝓝 x, ∀ o, ‖y‖ < Y * ‖fun c => y (o, c)‖ := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuous_norm.continuousAt
      (continuous_const.mul (continuous_pi fun c => continuous_apply (o, c)).norm).continuousAt (hRLeY o)
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (e1.and e2), Y, y1Impl, fun y hy => ⟨⟨U, hU, hy.1.le⟩, fun o => (hy.2 o).le⟩⟩

namespace RealDepData
variable (X : RealDepData)
include X

theorem orderReductionHypothesesArithmetic (hG : ValuationCondition g M c₀ 𝒯) {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r)
    (hy : OrderReductionHypotheses 𝒯 Y (co M T)) : OrderReductionHypotheses 𝒯 Y (co M (arithmeticActionImpl γ.1 T)) := by
  have hM := hG.maxIdentity.1
  obtain ⟨e, he, H⟩ := X.mono (r := r) hG
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  obtain ⟨s, -, mvPolynomialSubring⟩ := H T hT
  have hk : ∀ k, ‖co M (arithmeticActionImpl γ.1 T) (k.1, π k.1 k.2)‖ = ‖s‖ * ‖co M T k‖ := fun k => by
    rw [mvPolynomialSubring, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z k) he.ne', mul_one]
  have h2 : ∀ o, ‖fun c => co M (arithmeticActionImpl γ.1 T) (o, c)‖ = ‖s‖ * ‖fun c => co M T (o, c)‖ := fun o =>
    normIdentity_56 (π o) (norm_nonneg _) fun c => hk (o, c)
  refine orderReductionHypothesesGtInl (norm_nonneg s) (normIdentity_56 (Equiv.prodCongrRight π) (norm_nonneg _) hk) h2 (fun U hU => ?_) hy
  obtain ⟨-, γ₀, b, c, -, e'⟩ := (X.prodEqMul g r).2.2.1 γ h
  obtain ⟨π', ζ', z', hU', H'⟩ := hG.base.mono γ₀
  obtain ⟨s', -, es'⟩ := H' (rankLeMinpoly T) hT.2
  have hk' : ∀ i, ‖spanBound M (arithmeticActionImpl γ₀.1 (rankLeMinpoly T)) (π' i)‖ = ‖s'‖ * ‖spanBound M (rankLeMinpoly T) i‖ := fun i => by
    rw [es', norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z' i) (by positivity), mul_one]
  have h3 := h2 none
  simp only [spanBoundIdentity (X.arithmeticActionMembership h hT).1, spanBoundIdentity hT.1, (X.arithmeticActionIdentity_69 h e' hT).1] at h3 ⊢
  have h4 : ‖s'‖ = ‖s‖ := mul_right_cancel₀ (norm_ne_zero_iff.2 ((X.a2 g M 𝒯 hG.maxIdentity).2.2.2.1 (rankLeMinpoly T) hT.2))
    ((normIdentity_56 π' (norm_nonneg _) hk').symm.trans h3)
  refine ⟨_, hU' U hU, ?_⟩
  simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, hk', Finset.prod_mul_distrib, Finset.prod_const,
    hG.base.card U hU, h4]

theorem logBound_703 (hG : ValuationCondition g M c₀ 𝒯) : ∃ C : ℝ, ∀ T ∈ detEqUniv g r, MatrixIsSymmHermiteHermiteData c₀ (rankLeMinpoly T) → ∀ Y, 2 ≤ Y →
    OrderReductionHypotheses 𝒯 Y (co M T) → relBoundArithmeticAction (rankLeMinpoly T) ≤ C * Real.log Y ∧ ∀ i j, |(ssImpl T i j).im| ≤ C * Real.log Y := by
  obtain ⟨C₁, δ, hδ, hd⟩ := hG.base.decay
  obtain ⟨C₂, hC₂, hl⟩ := hG.low
  obtain ⟨K₁, e₁⟩ : ∃ K, K = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ := ⟨_, rfl⟩
  obtain ⟨K₂, e₂⟩ : ∃ K, K = 1 + 2 * |Real.log C₂ - Real.log δ| := ⟨_, rfl⟩
  obtain ⟨K₃, e₃⟩ : ∃ K, K = 1 + 2 * |Real.log C₁ - Real.log 1| := ⟨_, rfl⟩
  refine ⟨K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁)), fun T hT hr Y hY ⟨⟨U, hU, k1Impl⟩, k2Impl⟩ => ?_⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have hY0Impl : 0 ≤ Y := by linarith
  have hL := logBound_26 hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (spanBoundIdentity hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have n2Impl : ‖co M T‖ ≤ Y * C₁ := (k2Impl none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [spanBoundIdentity hT.1]; exact d2 c) hY0Impl)
  simp only [spanBoundIdentity hT.1] at k1Impl
  have t1 : relBoundArithmeticAction (rankLeMinpoly T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact tLeLog (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (k1Impl.trans (mul_le_mul_of_nonneg_left (d3 U hU) hY0Impl)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have p3Impl : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have primrecGtPair : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(fderivGt (ssImpl T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (fderivGt (ssImpl T) o).im)) * ‖ringHomBound M (rankLeMinpoly T) (morGt T *ᵥ finsuppAntidiagIffDegree o)‖ :=
      normIdentity_56 (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, morGtIdentity hT, norm_mul, expIdentity_10, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, l2Impl⟩ := hl _ hr (morGt T *ᵥ finsuppAntidiagIffDegree o)
    generalize (fderivGt (ssImpl T) o).im = w at hb ⊢
    have u1 := tLeLog (t := Real.pi * w) hδ hC₂ hY (n1.trans ((k2Impl o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right l2Impl (Real.exp_pos _).le) hY0Impl)))
    have primrecGtUnpair := tLeLog (t := -(Real.pi * w) + -(C₂ * (1 + relBoundArithmeticAction (rankLeMinpoly T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans n2Impl)))
    rw [← e₂] at u1
    rw [← e₃] at primrecGtUnpair
    have wittVector : C₂ * (1 + relBoundArithmeticAction (rankLeMinpoly T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  refine ⟨by linarith, fun i j => ?_⟩
  rcases existsIsRelPrimePderiv ((X.maxLeMaxRightMap g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (ringHomEqSupport i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (ringHomEqSupport i))
    have a3 := abs_le.1 (hI (ringHomEqSupport j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem continuousArithmeticAction {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) : ContinuousOn (arithmeticActionImpl γ.1) (detEqUniv g r) := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.prodEqMul g r).2.2.1 γ h
  obtain ⟨-, -, -, c1, c2, c3Impl, -⟩ := X.maxLeMaxRightMap g r
  have c0 : ContinuousOn (fun T : Pt (g + r) => arithmeticActionImpl γ₀.1 (rankLeMinpoly T)) (detEqUniv g r) := by
    simp only [(X.l2Impl g).1]
    exact ((X.l2Impl g).2.2.2 _ ((X.l2Impl g).2.1 γ₀).1).1.comp (continuous_id.matrix_submatrix _ _).continuousOn
      fun T hT => hT.2
  refine ContinuousOn.congr ?_ fun T hT => X.arithmeticActionIdentity_9 h e hT
  generalize toR (derivationInProof γ₀.1) = A
  generalize matrixInProof_4 (b.map Int.cast) = B
  generalize matrixInProof_4 ((2 : ℚ)⁻¹ • c.map Int.cast) = C
  have ofNatCond : Continuous fun v : subringInProof_9 g r ℝ => A * v := continuous_const.matrix_mul continuous_id
  have dvdRflMk : Continuous fun v : subringInProof_9 g r ℝ => (A * v)ᵀ * J (Fin g) ℝ * B - Bᵀ * J (Fin g) ℝ * (A * v) :=
    ((ofNatCond.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub
      (continuous_const.matrix_mul ofNatCond)
  have htFinrankBound : Continuous fun v : subringInProof_9 g r ℝ => (2 : ℝ)⁻¹ • bkImpl B (A * v) := dvdRflMk.const_smul (2 : ℝ)⁻¹
  have dvdRflAlg : Continuous fun v : subringInProof_9 g r ℝ => C + (2 : ℝ)⁻¹ • bkImpl B (A * v) := continuous_const.add htFinrankBound
  have ofNatCond_2 : Continuous fun v : subringInProof_9 g r ℝ => matrixInProof_12 (C + (2 : ℝ)⁻¹ • bkImpl B (A * v)) := dvdRflAlg.matrix_map continuous_ofReal
  exact c3Impl.comp_continuousOn (c0.prodMk (((ofNatCond.comp_continuousOn c1).add continuousOn_const).prodMk
    (c2.add (ofNatCond_2.comp_continuousOn c1))))

theorem formsLtDim (hG : ValuationCondition g M c₀ 𝒯) (K : Set (elimAddCases g r M → ℂ)) (hK : IsCompact K) (hO : ∀ x ∈ K, subalgebraMvPolynomial 𝒯 x) :
    ∃ K' ⊆ detEqUniv g r, IsCompact K' ∧ ∀ T ∈ detEqUniv g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) K' := by
  classical
  obtain ⟨Y, hY, hIsIntegralIdentity⟩ := orderReductionHypothesesBound hK hO
  obtain ⟨C, hC⟩ := X.logBound_703 (r := r) hG
  obtain ⟨G, hGf⟩ := X.baseVarMembership (g := g) (r := r) hG.maxIdentity.1 (dvd_trans ⟨2, rfl⟩ hG.maxIdentity.2.1)
  have mvPolynomialInProof : IsCompact ((fun p : Pt g × subringInProof_9 g r ℝ × Pt r => mvPolynomialEqAeval p.1 p.2.1 p.2.2) ''
      ({τ | MatrixIsSymmHermiteHermiteData c₀ τ ∧ relBoundArithmeticAction τ ≤ C * Real.log Y} ×ˢ (Metric.closedBall (0 : ℝ) 1).matrix ×ˢ
        ((Metric.closedBall (0 : ℂ) (1 + C * Real.log Y)).matrix ∩ {s | sᵀ = s}))) :=
    (((X.valuationSubringMembership g).2.2.1 _ _ hG.red.1).prod ((isCompact_closedBall _ _).matrix.prod
      ((isCompact_closedBall _ _).matrix.inter_right (isClosed_eq continuous_id.matrix_transpose continuous_id)))).image
      (X.maxLeMaxRightMap g r).2.2.2.2.2.1
  generalize hK₀ : (fun p : Pt g × subringInProof_9 g r ℝ × Pt r => mvPolynomialEqAeval p.1 p.2.1 p.2.2) '' _ = K₀ at mvPolynomialInProof
  have k1Impl : K₀ ⊆ detEqUniv g r := by
    rw [← hK₀]
    rintro _ ⟨p, hp, rfl⟩
    exact ((X.maxLeMaxRightMap g r).2.1 _ hp.1.1.1 _ _ hp.2.2.2).1
  refine ⟨⋃ γ ∈ G.filter baseVarInProof, arithmeticActionImpl γ.1 '' K₀, Set.iUnion₂_subset fun γ hγ => ?_, (G.filter baseVarInProof).isCompact_biUnion
    fun γ hγ => mvPolynomialInProof.image_of_continuousOn ((X.continuousArithmeticAction (Finset.mem_filter.1 hγ).2).mono k1Impl), fun T hT s hs => ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact X.arithmeticActionMembership (Finset.mem_filter.1 hγ).2 (k1Impl hS)
  have s0 : s ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := (hO _ hs).2 none
    exact hc (by rw [e, zero_smul]; rfl)
  have hy := orderReductionHypotheses_7 hG.base.card s⁻¹ (hIsIntegralIdentity _ hs)
  rw [inv_smul_smul₀ s0] at hy
  obtain ⟨γ, h, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := (X.maxLeMaxRightMap g r).2.2.2.2.2.2 c₀ hG.red.2 T hT
  obtain ⟨b1Impl, b2Impl⟩ := hC _ m1 prodEqMul Y hY (X.orderReductionHypothesesArithmetic hG h hT hy)
  obtain ⟨γ', g1, g2, continuousLinearMapInProof⟩ := (hGf _ (X.baseVarInProof_3 h)).2
  have subgroupInProof_2 := (hGf γ' g2).1 _ continuousLinearMapInProof
  have decayLog := ((X.subgroupIffBaseVar _).1 subgroupInProof_2).1
  refine ⟨_, subgroupInProof_2, arithmeticActionImpl γ'.1 (arithmeticActionImpl γ.1 T), Set.mem_biUnion (Finset.mem_filter.2 ⟨g1, g2⟩) ⟨_, ?_, rfl⟩, ?_⟩
  · rw [← hK₀]
    exact ⟨(_, _, _), ⟨⟨prodEqMul, b1Impl⟩, fun i j => mem_closedBall_zero_iff.2 (maxLeMaxRightMap i j), fun i j => mem_closedBall_zero_iff.2
      ((norm_le_abs_re_add_abs_im _).trans (add_le_add (modelInProof i j) (b2Impl i j))), ((X.maxLeMaxRightMap g r).1 _ m1).2.1⟩,
      ((X.maxLeMaxRightMap g r).1 _ m1).1⟩
  · rw [← X.arithmeticActionIdentity decayLog g2 m1, ← X.arithmeticActionIdentity (X.baseVarInProof_5 decayLog g2) h hT,
      show γ' * (γ'⁻¹ * γ⁻¹) * γ'⁻¹ * γ' * γ = 1 by group, X.arithmeticActionEqEval]

theorem submoduleInProof_8 : MBImpl := by
  intro g r M c 𝒯 hG
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.maxIdentity.2.1
  refine ⟨fun T hT => ⟨?_, fun o => ?_⟩, X.mono hG, X.subgroupIffBaseVar, X.baseVarMembership hG.maxIdentity.1 h2, X.idealIdentity_2 hG, X.totalDegreeEqAeval_2 hG, X.imm hG, ?_,
    X.formsLtDim hG⟩
  · simp only [spanBoundIdentity hT.1]
    exact hG.base.aevalIdentity_3 _ hT.2
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hG.maxIdentity.1 h2 (rankLeMinpoly T) hT.2).1 (morGt T *ᵥ finsuppAntidiagIffDegree o))
    exact ⟨i, by rw [morGtIdentity hT]; exact mul_ne_zero hi (valueNeZero _)⟩
  · obtain ⟨C, hC⟩ := X.logBound_703 (r := r) hG
    refine ⟨C, fun T hT U hU Y hY k1Impl k2Impl i j => ?_⟩
    obtain ⟨γ, h, m1, prodEqMul, -⟩ := (X.maxLeMaxRightMap g r).2.2.2.2.2.2 c hG.red.2 T hT
    obtain ⟨-, γ₀, b, c', -, e⟩ := (X.prodEqMul g r).2.2.1 γ h
    have := (hC _ m1 prodEqMul Y hY (X.orderReductionHypothesesArithmetic hG h hT ⟨⟨U, hU, k1Impl⟩, k2Impl⟩)).2 i j
    rwa [(X.arithmeticActionIdentity_69 h e hT).2.2, Matrix.add_apply, add_im, matrixInProof_12, Matrix.map_apply, ofReal_im, add_zero] at this

end RealDepData

theorem lawInProof_4 (l2Impl : TendstoFilterCondition) (a2 : submoduleMatrix_4) (valuationSubringMembership : SubmoduleCondition_9) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (hf : IdealMvPolynomialCondition_3) (b1Impl : B1Impl)
    (law : ProbabilityMeasureMeasureCondition) : MBImpl := RealDepData.submoduleInProof_8 ⟨l2Impl, a2, valuationSubringMembership, m1, prodEqMul, maxLeMaxRightMap, modelInProof, hf, b1Impl, law⟩

end OptimalSubvarieties.B
