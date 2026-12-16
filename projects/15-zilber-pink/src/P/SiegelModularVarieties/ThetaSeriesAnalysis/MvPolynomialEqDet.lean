import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymFromBlocks
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SummableGtExp
import P.SiegelModularVarieties.ThetaSeriesAnalysis.DotProductMulVecDotProductCommEq

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.P.M
open SiegelModularVarieties Matrix Complex Filter Topology SiegelModularVarieties.SequenceOfBlowupsCondition.SummableIntIffSummableNatAndNegTheory SiegelModularVarieties.SequenceOfBlowupsCondition.DiteEqRightMulVecTransposeTheory
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 inrSubmodule endInProof_6 NormedAddCommGroupNormedSpace_7)
variable {g : ℕ}

abbrev comapIffValuation (u : Fin g → ℝ) : expSym g := fun i => u i
theorem normBoundInProof_80 (u : Fin g → ℝ) : ‖comapIffValuation u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by simpa using norm_le_pi_norm u i
theorem gcongrExpSym {F : expSym g → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ u, ‖F (comapIffValuation u)‖ ≤ A * Real.exp (B * ‖u‖)) : ExpExpSymCondition F :=
  ⟨A + B, fun u => (h u).trans (by gcongr <;> linarith)⟩
theorem expNonneg_12 {F : expSym g → ℂ} (h : ExpExpSymCondition F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖F (comapIffValuation u)‖ ≤ C * Real.exp (C * ‖u‖) :=
  let ⟨C, h⟩ := h; ⟨C, by simpa using (norm_nonneg _).trans (h 0), h⟩
theorem normBoundInProof_4 (w : expSym g) (u : Fin g → ℝ) : ‖comapIffValuation u ⬝ᵥ w‖ ≤ g * ‖w‖ * ‖u‖ :=
  (starLeNorm _ _).trans (by rw [mul_assoc, mul_comm ‖w‖]; gcongr; exact normBoundInProof_80 u)
theorem expSymGtZ (z : ℂ) : ExpExpSymCondition fun _ : expSym g => z := gcongrExpSym (norm_nonneg z) le_rfl fun u => by simp
theorem expSymSingleGt (w : expSym g) : ExpExpSymCondition fun u => u ⬝ᵥ w := gcongrExpSym (B := g * ‖w‖) zero_le_one (by positivity) fun u =>
  (normBoundInProof_4 w u).trans (by linarith [Real.add_one_le_exp (g * ‖w‖ * ‖u‖)])
theorem expGt_18 {f : expSym g → ℂ} (w : expSym g) (h : ∀ u, ‖f u‖ ≤ ‖u ⬝ᵥ w‖) : ExpExpSymCondition fun u => exp (f u) :=
  gcongrExpSym (B := g * ‖w‖) zero_le_one (by positivity) fun u => by
    rw [one_mul]; exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((h _).trans (normBoundInProof_4 w u)))
theorem addGt_5 {F F' : expSym g → ℂ} (h : ExpExpSymCondition F) (h' : ExpExpSymCondition F') : ExpExpSymCondition (F + F') := by
  obtain ⟨C, c, h⟩ := expNonneg_12 h
  obtain ⟨C', c', h'⟩ := expNonneg_12 h'
  refine gcongrExpSym (A := C + C') (B := C + C') (by positivity) (by positivity) fun u => (norm_add_le _ _).trans ?_
  rw [add_mul C]
  exact add_le_add ((h u).trans (by gcongr; linarith)) ((h' u).trans (by gcongr; linarith))
theorem mulEqHasAntidiagonal_2 {F F' : expSym g → ℂ} (h : ExpExpSymCondition F) (h' : ExpExpSymCondition F') : ExpExpSymCondition (F * F') := by
  obtain ⟨C, c, h⟩ := expNonneg_12 h
  obtain ⟨C', c', h'⟩ := expNonneg_12 h'
  refine gcongrExpSym (A := C * C') (B := C + C') (by positivity) (by positivity) fun u => ?_
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h u) (h' u) (norm_nonneg _) (by positivity)
theorem powGt_24 {F : expSym g → ℂ} (h : ExpExpSymCondition F) (k : ℕ) : ExpExpSymCondition fun u => F u ^ k := by
  induction k with
  | zero => simpa using expSymGtZ 1
  | succ k ih => simp only [pow_succ]; exact mulEqHasAntidiagonal_2 ih h

theorem valuationLtIsAlgebraic {Λ : ℕ} (hΛ : 0 < Λ) (a : Fin g → ℝ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : Summable fun n : Fin g → ℤ =>
    Real.exp (C * ‖fun j => a j + Λ * n j‖ - ε * ‖fun j => a j + Λ * n j‖ ^ 2) := by
  have h1 : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    ((prodGt_26 (fun _ => (Real.exp_pos _).le) (summableGtExp_5 one_pos) g).mul_left
      (Real.exp ((C + g) ^ 2 / (4 * ε) + g * ‖a‖)))
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  set u : Fin g → ℝ := fun j => a j + Λ * n j
  have k : ∀ j, -(‖u‖ + ‖a‖) ≤ -(1 * |(n j : ℝ)|) := fun j => by
    have e : |(Λ : ℝ) * n j| ≤ |u j| + |a j| := by simpa [u] using abs_sub (u j) (a j)
    have := norm_le_pi_norm u j
    have := norm_le_pi_norm a j
    rw [abs_mul, Nat.abs_cast] at e
    simp only [Real.norm_eq_abs] at *
    nlinarith [abs_nonneg (n j : ℝ)]
  have s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => k j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have q : (C + g) * ‖u‖ - ε * ‖u‖ ^ 2 ≤ (C + g) ^ 2 / (4 * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (C + g - 2 * ε * ‖u‖)]
  nlinarith

def canonicalHeights_3 (u : expSym g) : submoduleInProof_9 g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v => Real.pi * I * (u ⬝ᵥ sym v *ᵥ u)
    map_add' := fun e e' => by simp only [symIdentity_22, add_mulVec, dotProduct_add, mul_add]
    map_smul' := fun c e => by simp only [symIdentity_27, smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem canonicalHeightsEqSym (u : expSym g) (v : submoduleInProof_9 g) : canonicalHeights_3 u v = Real.pi * I * (u ⬝ᵥ sym v *ᵥ u) := rfl
theorem canonicalHeightsLeNorm (u : Fin g → ℝ) : ‖canonicalHeights_3 (comapIffValuation u)‖ ≤ Real.pi * (g ^ 2 * ‖u‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [canonicalHeightsEqSym, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  gcongr
  calc _ ≤ g * ‖sym e *ᵥ comapIffValuation u‖ * ‖u‖ := normBoundInProof_4 _ u
    _ ≤ g * (g * (‖e‖ * ‖u‖)) * ‖u‖ := by gcongr; exact (symLeNorm _ _).trans (by gcongr; exact normBoundInProof_80 u)
    _ = _ := by ring

section
variable (Λ : ℕ) (a b : Fin g → ℝ)
abbrev mvPolynomialEqDet (n : Fin g → ℤ) : Fin g → ℝ := fun j => a j + Λ * n j
theorem expIdentity_53 (F : expSym g → ℂ) (v : submoduleInProof_9 g) : smImpl Λ a b F v =
    ∑' n, F (comapIffValuation (mvPolynomialEqDet Λ a n)) * ex (comapIffValuation (mvPolynomialEqDet Λ a n) ⬝ᵥ comapIffValuation b) * exp (canonicalHeights_3 (comapIffValuation (mvPolynomialEqDet Λ a n)) v) := by
  refine tsum_congr fun n => ?_
  have : (fun j => (a j : ℂ) + Λ * n j) = comapIffValuation (mvPolynomialEqDet Λ a n) := by funext j; simp [comapIffValuation, mvPolynomialEqDet]
  simp only [this, ex, canonicalHeightsEqSym, mul_assoc (F _), ← exp_add]
  congr 2; ring
variable {Λ} (hΛ : 0 < Λ)
include hΛ
theorem summableGtExp {F : expSym g → ℂ} (hF : ExpExpSymCondition F) {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) : ∃ r > 0, Summable fun n =>
    ‖F (comapIffValuation (mvPolynomialEqDet Λ a n)) * ex (comapIffValuation (mvPolynomialEqDet Λ a n) ⬝ᵥ comapIffValuation b)‖ * Real.exp ((canonicalHeights_3 (comapIffValuation (mvPolynomialEqDet Λ a n)) v).re + r * ‖canonicalHeights_3 (comapIffValuation (mvPolynomialEqDet Λ a n))‖) := by
  obtain ⟨m, hm, hY⟩ := normBoundInProof_35 hvImpl.2
  obtain ⟨C, c, hF⟩ := expNonneg_12 hF
  have p := Real.pi_pos
  refine ⟨m / (2 * (g ^ 2 + 1)), by positivity, Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((valuationLtIsAlgebraic hΛ a C (ε := Real.pi * m / 2) (by positivity)).mul_left C)⟩
  generalize hu : mvPolynomialEqDet Λ a n = u
  rw [show (fun j => a j + Λ * n j) = u from hu]
  have e1 : ‖ex (comapIffValuation u ⬝ᵥ comapIffValuation b)‖ = 1 := by rw [ex, norm_exp]; simp [dotProduct]
  have e2 : (canonicalHeights_3 (comapIffValuation u) v).re = -(Real.pi * (u ⬝ᵥ (sym v).map im *ᵥ u)) := by
    rw [canonicalHeightsEqSym]; simp [dotProduct, mulVec]
  have e3Impl : m / (2 * (g ^ 2 + 1)) * ‖canonicalHeights_3 (comapIffValuation u)‖ ≤ Real.pi * m / 2 * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (canonicalHeightsLeNorm u) hm.le, mul_nonneg (mul_pos p hm).le (sq_nonneg ‖u‖)]
  rw [norm_mul, e1, mul_one, e2, sub_eq_add_neg, Real.exp_add (C * _), ← mul_assoc]
  refine mul_le_mul (hF u) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hY u) p.le]
theorem expGt_13 {F : expSym g → ℂ} (hF : ExpExpSymCondition F) {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) : Summable fun n =>
    ‖F (comapIffValuation (mvPolynomialEqDet Λ a n)) * ex (comapIffValuation (mvPolynomialEqDet Λ a n) ⬝ᵥ comapIffValuation b) * exp (canonicalHeights_3 (comapIffValuation (mvPolynomialEqDet Λ a n)) v)‖ := by
  obtain ⟨r, hr, h⟩ := summableGtExp a b hΛ hF hvImpl
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [norm_mul, norm_exp]; gcongr; exact le_add_of_nonneg_right (by positivity)
theorem coeffEqZero_7 (h0 : NormedAddCommGroupNormedSpace_7) : ExpSymSmulAnalyticOnNhdSymData (smImpl Λ a b) where
  add F F' h h' v hvImpl := by
    simp only [expIdentity_53, Pi.add_apply, add_mul]
    exact (expGt_13 a b hΛ h hvImpl).of_norm.tsum_add (expGt_13 a b hΛ h' hvImpl).of_norm
  smul z F v := by simp only [expIdentity_53, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  analyticAtGtPolynomial F h v hvImpl := by
    obtain ⟨r, hr, s⟩ := summableGtExp a b hΛ h hvImpl
    rw [funext (expIdentity_53 Λ a b F)]; exact (h0 _ _ _ _ v r hr s).1
  matrixDim_3 F h v hvImpl Δ := by
    obtain ⟨r, hr, s⟩ := summableGtExp a b hΛ h hvImpl
    rw [funext (expIdentity_53 Λ a b F), ← ((h0 _ _ _ _ v r hr s).2 Δ).tsum_eq, expIdentity_53, ← tsum_mul_left]
    exact tsum_congr fun n => by rw [canonicalHeightsEqSym _ Δ]; ring
  gen w k v hvImpl x := by
    let c := fun n => (comapIffValuation (mvPolynomialEqDet Λ a n) ⬝ᵥ w) ^ k * ex (comapIffValuation (mvPolynomialEqDet Λ a n) ⬝ᵥ comapIffValuation b) * exp (canonicalHeights_3 (comapIffValuation (mvPolynomialEqDet Λ a n)) v)
    let ℓ := fun n => ContinuousLinearMap.mul ℂ ℂ (comapIffValuation (mvPolynomialEqDet Λ a n) ⬝ᵥ w)
    obtain ⟨k1Impl, k2Impl⟩ := h0 ℂ _ c ℓ x 1 one_pos ((expGt_13 a b hΛ (mulEqHasAntidiagonal_2 (mulEqHasAntidiagonal_2 (powGt_24 (expSymSingleGt w) k) (expGt_18 (x • w) fun _ => le_rfl))
      (expGt_18 (f := fun u => (‖u ⬝ᵥ w‖ : ℝ)) w fun _ => by simp)) hvImpl).congr fun n => by
        simp only [c, ℓ, Pi.mul_apply, norm_mul, norm_exp, Real.exp_add, ContinuousLinearMap.opNorm_mul_apply, one_mul,
          ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, ofReal_re, mul_comm x]
        ring)
    have e : (fun x : ℂ => smImpl Λ a b (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v) = fun y => ∑' n, c n * exp (ℓ n y) := by
      funext y; rw [expIdentity_53]
      exact tsum_congr fun n => by
        simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm y]; ring
    rw [e]
    refine k1Impl.differentiableAt.hasDerivAt.congr_deriv ?_
    rw [expIdentity_53, deriv, ← (k2Impl 1).tsum_eq]
    exact tsum_congr fun n => by
      simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm x]; ring
end

theorem mulGt_91 {μ : (expSym g → ℂ) → submoduleInProof_9 g → ℂ} (f : ExpSymSmulAnalyticOnNhdSymData μ) (z : ℂ) : ExpSymSmulAnalyticOnNhdSymData fun F v => z * μ F v where
  add F F' h h' v hvImpl := by rw [f.add F F' h h' v hvImpl, mul_add]
  smul y F v := by rw [f.smul]; ring
  analyticAtGtPolynomial F h v hvImpl := analyticAt_const.fun_mul (f.analyticAtGtPolynomial F h v hvImpl)
  matrixDim_3 F h v hvImpl Δ := by
    rw [fderiv_const_mul (f.analyticAtGtPolynomial F h v hvImpl).differentiableAt, ContinuousLinearMap.smul_apply, f.matrixDim_3 F h v hvImpl, smul_eq_mul]; ring
  gen w k v hvImpl x := (f.gen w k v hvImpl x).const_mul z

theorem inrGt_14 (M : ℕ) (c : toLexInProof g M) (F : expSym g → ℂ) (v : submoduleInProof_9 g) : inrInl M c F v = ∑' n : Fin g → ℤ,
    F (fun j => n j - ((c (.inr j) : ℕ) : ℂ) / M) * endInProof_6 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) n := by
  rw [inrInl, smImpl, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have : (fun j => ((-((c (.inr j) : ℕ) : ℝ) / M : ℝ) : ℂ) + (1 : ℕ) * n j) = fun j => (n j : ℂ) - ((c (.inr j) : ℕ) : ℂ) / M := by
    funext j; push_cast; ring
  simp only [this, endInProof_6, ex]
  rw [mul_left_comm, ← exp_add]
  congr 2
  have : (fun j => ((c (.inr j) : ℕ) : ℂ) / M) ⬝ᵥ (fun j => ((c (.inl j) : ℕ) : ℂ) / M) =
      (∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / M ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; push_cast; ring

theorem continuousGtMatrix_2 (i j : Fin g) : Continuous fun v : submoduleInProof_9 g => matrixInProof_43 v i j := by
  simp only [matrixInProof_43, sym, of_apply]; split_ifs <;> fun_prop
theorem matrixIdentity_1006 (i j : Fin g) (a b : ℝ) (x y : submoduleInProof_9 g) : matrixInProof_43 (a • x + b • y) i j = a * matrixInProof_43 x i j + b * matrixInProof_43 y i j := by
  simp only [matrixInProof_43, sym, of_apply]; split_ifs <;> simp
theorem matrixEqFromBlocks (v : submoduleInProof_9 g) (m : Fin g → ℝ) : m ⬝ᵥ (sym v).map im *ᵥ m = ∑ i, ∑ j, m i * m j * matrixInProof_43 v i j := by
  simp only [dotProduct, mulVec, map_apply, matrixInProof_43, Finset.mul_sum, mul_assoc, mul_comm (m _) (im _)]

theorem nonnegativeUnfold (h0 : NormedAddCommGroupNormedSpace_7) : ExpSymExpCondition := by
  intro g
  have n0 : (0 : ℝ) < nonnegativeInProof g := by unfold nonnegativeInProof; positivity
  refine ⟨expSymGtZ, fun w => ⟨expSymSingleGt w, expGt_18 w fun _ => le_rfl⟩, fun F F' h h' => ⟨addGt_5 h h', mulEqHasAntidiagonal_2 h h'⟩, ?_, ?_, ?_,
    fun Λ a b h => coeffEqZero_7 a b h h0, fun M c v => ⟨mulGt_91 (coeffEqZero_7 _ _ one_pos h0) _, ?_, fun j => inrGt_14 M c _ v⟩⟩
  · rintro v ⟨h1, -, h3, -⟩
    refine ⟨symIsSymm_2 v, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
    · exact isHermitian_iff_isSymm.2 ((symIsSymm_2 v).map _)
    · refine (mul_pos_iff_of_pos_left n0).1 ?_
      exact lt_of_le_of_lt (Finset.sum_nonneg fun i _ =>
        mul_nonneg ((mul_pos_iff_of_pos_left n0).1 (zero_lt_one.trans (h1 i))).le (sq_nonneg _)) (h3 m hm)
  · have c := continuousGtMatrix_2 (g := g)
    refine isOpen_iff_mem_nhds.2 fun v ⟨h1, h2, h3, h4⟩ => ?_
    have k : ∀ᶠ u in 𝓝 v, ∀ m ∈ Metric.sphere (0 : Fin g → ℝ) 1,
        ∑ i, matrixInProof_43 u i i * m i ^ 2 < nonnegativeInProof g * ∑ i, ∑ j, m i * m j * matrixInProof_43 u i j :=
      (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun m hm =>
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
          rw [← matrixEqFromBlocks]; exact h3 m (ne_zero_of_mem_unit_sphere ⟨m, hm⟩))
    filter_upwards [k, eventually_all.2 fun i => ContinuousAt.eventually_lt (f := fun _ => (1 : ℝ))
        (g := fun u => nonnegativeInProof g * matrixInProof_43 u i i) (by fun_prop) (by fun_prop) (h1 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ContinuousAt.eventually_lt (f := fun u => |matrixInProof_43 u i j|)
        (g := fun u => nonnegativeInProof g * matrixInProof_43 u i i) (by fun_prop) (by fun_prop) (h2 i j),
      eventually_all.2 fun p => ContinuousAt.eventually_lt (f := fun u : submoduleInProof_9 g => |(u p).re|) (g := fun _ => (2 : ℝ))
        (Continuous.continuousAt (by fun_prop)) (by fun_prop) (h4 p)] with u k k1Impl k2Impl k4
    refine ⟨k1Impl, k2Impl, fun m hm => ?_, k4⟩
    have p := norm_pos_iff.2 hm
    have := k (‖m‖⁻¹ • m) (by simp [norm_smul, p.ne'])
    rw [← matrixEqFromBlocks, mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (matrixInProof_43 u _ _), ← Finset.mul_sum] at this
    exact lt_of_mul_lt_mul_left (a := ‖m‖⁻¹ ^ 2) (this.trans_eq (by ring)) (by positivity)
  · rintro x ⟨x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ y ⟨y1Impl, y2, hRLeY, maxInProof⟩ a b ha hb hab
    have k : ∀ {p q p' q' : ℝ}, p < q → p' < q' → a * p + b * p' < a * q + b * q' := fun h h' => by
      rcases ha.eq_or_lt with rfl | h1
      · simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    have t : ∀ p p' : ℝ, |a * p + b * p'| ≤ a * |p| + b * |p'| := fun p p' => (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    refine ⟨fun i => ?_, fun i j => ?_, fun m hm => ?_, fun p => ?_⟩
    · have := k (x1 i) (y1Impl i); rw [matrixIdentity_1006]; linarith
    · have := k (x2Impl i j) (y2 i j); rw [matrixIdentity_1006, matrixIdentity_1006]; linarith [t (matrixInProof_43 x i j) (matrixInProof_43 y i j)]
    · have := k (powBoundInProof_2 m hm) (hRLeY m hm)
      simp only [matrixEqFromBlocks, matrixIdentity_1006, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, mul_left_comm _ a, mul_left_comm _ b,
        ← Finset.mul_sum] at this ⊢
      exact this
    · have := k (powBoundInProof_8 p) (maxInProof p)
      simp only [Pi.add_apply, Pi.smul_apply, add_re, smul_re, smul_eq_mul]
      linarith [t (x p).re (y p).re]
  · rw [inrGt_14, spanBound, polynomialMvPolynomial]
    refine tsum_congr fun n => ?_
    simp only [endInProof_6, Pi.one_apply, one_mul, sub_eq_add_neg]
    congr 1
    push_cast
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg]

end SiegelOptimalBounds.P.M
