import P.MixedShimuraVarieties.MixedShimuraData.BinaryPolynomial
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.PureShimuraVarieties.GeneralPosition.GeneralPosition

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.SeparatingForms
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Set Filter Topology
open OptimalSubvarieties (eeImpl matrixInProof_12)

theorem summableGtTendsto {ι : Type} {z : ι → ℂ} (hz : Summable fun i => ‖z i‖) (b : ∀ i, ‖z i‖ ≤ 1) :
    (∀ j N, Summable fun i => z i ^ (j + 1) * ((1 + z i) / 2) ^ N) ∧ Tendsto (fun N => ∑' i, z i ^ (0 + 1) * ((1 + z i) / 2) ^ N)
      atTop (𝓝 (∑' i, ((if z i = 1 then 1 else 0 : ℝ) : ℂ))) := by
  have c : ∀ i, z i ≠ 1 → ‖(1 + z i) / 2‖ < 1 := fun i e => by
    have := norm_combo_lt_of_ne (norm_one (α := ℂ)).le (b i) e.symm one_half_pos one_half_pos (add_halves 1)
    rwa [show (1 + z i) / 2 = (1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • z i by simp; ring]
  have k : ∀ j N i, ‖z i ^ (j + 1) * ((1 + z i) / 2) ^ N‖ ≤ ‖z i‖ := fun j N i => by
    rw [norm_mul, norm_pow, norm_pow, pow_succ', mul_assoc]
    refine mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (b i)) (by positivity)
      (pow_le_one₀ (norm_nonneg _) ?_))
    by_cases e : z i = 1
    · simp [e]
    · exact (c i e).le
  refine ⟨fun j N => hz.of_norm_bounded (k j N), tendsto_tsum_of_dominated_convergence hz (fun i => ?_) (.of_forall (k 0))⟩
  split_ifs with e
  · simp [e]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (c i e)).const_mul (z i)
theorem subsetTendstoCofiniteZeroLe {ι : Type} {z : ι → ℝ} (hz : Summable z) {r : ℝ} (h : 0 < r) : {i | r ≤ z i}.Finite :=
  Set.Finite.subset (hz.tendsto_cofinite_zero.eventually_lt_const h) fun i (u : r ≤ z i) (v : z i < r) => v.not_ge u
theorem valueEqZero_191 {ι κ : Type} {z : ι → ℂ} {z' : κ → ℂ} (hz : Summable fun i => ‖z i‖) (hz' : Summable fun i => ‖z' i‖)
    (h : ∀ j, ∑' i, z i ^ (j + 1) = ∑' i, z' i ^ (j + 1)) (i : ι) (hi : ∀ k, ‖z' k‖ < ‖z i‖) : z i = 0 := by_contra fun c => by
  obtain ⟨m, m1, prodEqMul⟩ := exists_max_image _ (fun i => ‖z i‖) (subsetTendstoCofiniteZeroLe hz (norm_pos_iff.2 c)) ⟨i, le_refl ‖z i‖⟩
  have p := (norm_pos_iff.2 c).trans_le m1
  have s : ∀ {ι : Type} {w : ι → ℂ}, (Summable fun i => ‖w i‖) → Summable fun i => ‖w i / z m‖ := fun u => by
    simpa only [norm_div] using u.div_const _
  have b : ∀ k, ‖z' k / z m‖ < 1 := fun k => by rw [norm_div, div_lt_one p]; exact (hi k).trans_le m1
  obtain ⟨a1, a2⟩ := summableGtTendsto (s hz) fun k => by
    rw [norm_div, div_le_one p]; exact (le_total ‖z i‖ ‖z k‖).elim (prodEqMul k) fun u => u.trans m1
  obtain ⟨b1Impl, b2Impl⟩ := summableGtTendsto (s hz') fun k => (b k).le
  have e : ∀ N j, ∑' i, (z i / z m) ^ (j + 1) * ((1 + z i / z m) / 2) ^ N = ∑' i, (z' i / z m) ^ (j + 1) * ((1 + z' i / z m) / 2) ^ N := by
    intro N
    induction N with
    | zero => intro j; simp only [pow_zero, mul_one, div_pow, tsum_div_const, h]
    | succ N ih =>
      intro j
      have r : ∀ x : ℂ, x ^ (j + 1) * ((1 + x) / 2) ^ (N + 1) = (x ^ (j + 1) * ((1 + x) / 2) ^ N + x ^ (j + 1 + 1) * ((1 + x) / 2) ^ N) / 2 :=
        fun x => by ring
      simp only [r, tsum_div_const, (a1 j N).tsum_add (a1 (j + 1) N), (b1Impl j N).tsum_add (b1Impl (j + 1) N), ih]
  have := tendsto_nhds_unique (a2.congr fun N => e N 0) b2Impl
  rw [tsum_congr fun k => congrArg ofReal (if_neg fun q : z' k / z m = 1 => (b k).ne (by rw [q, norm_one])), ← ofReal_tsum, ← ofReal_tsum,
    tsum_zero, ofReal_inj] at this
  refine (Summable.tsum_pos ((s hz).of_nonneg_of_le (fun _ => by positivity) fun k => ?_) (fun _ => by positivity) m ?_).ne' this
  · split_ifs with q
    · rw [q, norm_one]
    · exact norm_nonneg _
  · rw [if_pos (div_self (norm_pos_iff.1 p))]; exact one_pos
theorem logPos_2 {H : Type} [Group H] (Γ : Subgroup H) {T : Set H} (hT : T.Finite) :
    ∃ M : ℕ, 0 < M ∧ ∀ ν : H, (∀ j : ℕ, ∃ t ∈ T, t⁻¹ * ν ^ j ∈ Γ) → ν ^ M ∈ Γ := by
  refine ⟨hT.toFinset.card.factorial, Nat.factorial_pos _, fun ν h => ?_⟩
  choose t t1 t2 using h
  obtain ⟨i, u, j, v, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (hT.toFinset.card + 1))
    (t := hT.toFinset) (by simp) (f := t) fun j _ => hT.mem_toFinset.2 (t1 j)
  wlog l : i < j generalizing i j
  · exact this j v i u ne.symm e.symm (by omega)
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) (show j - i ≤ hT.toFinset.card by have := Finset.mem_range.1 v; omega)
  rw [hc, pow_mul]
  refine pow_mem ?_ c
  have := mul_mem (inv_mem (t2 i)) (t2 j)
  rwa [e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← Nat.add_sub_cancel' l.le, pow_add, inv_mul_cancel_left] at this

variable {n : ℕ} {D : Datum n} {μ₀ μ μ' : MatrixMvPolynomialCondition n ℂ}
theorem singleIdentity_9 (x y : ℂ) : eeImpl (x + y) = eeImpl x * eeImpl y := by rw [eeImpl, mul_add, exp_add]; rfl
theorem inrNeZero (x : ℂ) : eeImpl x ≠ 0 := exp_ne_zero _
theorem normEqExp_7 (x : ℂ) : ‖eeImpl x‖ = Real.exp (-(2 * Real.pi * x.im)) := by simp [eeImpl, norm_exp]
theorem addIdentity_387 (χ χ' : MatrixMvPolynomialCondition n ℚ) : ofRealIdentity_3 ℂ (χ + χ') = ofRealIdentity_3 ℂ χ + ofRealIdentity_3 ℂ χ' := funext fun _ => Rat.cast_add _ _
section
variable {R : Type} [Field R] [CharZero R] {s s' : MatrixMvPolynomialCondition n R}
def isUnitIffEval (D : Datum n) (s : MatrixMvPolynomialCondition n R) : FlipCondition n R := 1 + ad D.L R s
theorem addLePow_6 (h : s ∈ G D R 2) (v : MatrixMvPolynomialCondition n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← mulEqSubring (D := D) v, mulVec_add, mulVec_add, valueEqZero_108 h (matrixEqOne_4 v), valueEqZero_90 h (prodEqMul v), add_zero, add_zero]; exact addMembership_2 h (matrixEqZero_4 v)
theorem mulEqZero_27 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  aEqB_2 fun v => by rw [← mulVec_mulVec, valueEqZero_90 h (addLePow_6 h' v), zero_mulVec]
theorem mulMemNonunits_2 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : isUnitIffEval D s * isUnitIffEval D s' = isUnitIffEval D (s + s') := by
  simp only [isUnitIffEval, addIdentity_2, mul_add, add_mul, mulEqZero_27 h h', one_mul, mul_one, add_zero, add_assoc]
theorem oneIdentity_76 : isUnitIffEval D (0 : MatrixMvPolynomialCondition n R) = 1 := by rw [isUnitIffEval, valueEqZero, add_zero]
theorem normIdentityLeAntisymmEq (h : s ∈ G D R 2) : isUnitIffEval D s * isUnitIffEval D (-s) = 1 := by rw [mulMemNonunits_2 h (neg_mem h), add_neg_cancel, oneIdentity_76]
theorem detNeZero_10 (h : s ∈ G D R 2) : (isUnitIffEval D s).det ≠ 0 := (isUnit_det_of_right_inverse (normIdentityLeAntisymmEq h)).ne_zero
theorem addMulVecOneMulVec (h : s ∈ G D R 2) : MvPolynomialIsHomogeneousCondition D.L (isUnitIffEval D s) := fun x => by
  rw [isUnitIffEval, add_mulVec, one_mulVec, addIdentity_2, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), mulEqZero_27 (addLePow_6 h x) h, mulIdentity_3]
  noncomm_ring
end
theorem matrixIdentity_185 (a b : FlipCondition n ℝ) : matrixInProof_12 (a * b) = matrixInProof_12 a * matrixInProof_12 b := Matrix.map_mul (f := ofRealHom)
theorem matrixEqOne_18 : matrixInProof_12 (1 : FlipCondition n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem matrixEqComapIdentity_2 (s : MatrixMvPolynomialCondition n ℝ) : matrixInProof_12 (isUnitIffEval D s) = isUnitIffEval D (comapIdentity s) := by
  rw [isUnitIffEval, isUnitIffEval, comapIdentityEqOfRealHom, ← matrixEqOne_18]; exact Matrix.map_add _ ofReal_add _ _
theorem idealIdentityIdentity_8 (γ : memPts n) : matrixInProof_12 (idealIdentity ℝ γ) = idealIdentity ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem existsComapIdentityOfReal (x : MatrixMvPolynomialCondition n ℂ) : x = comapIdentity (re ∘ x) + I • comapIdentity (im ∘ x) := funext fun i => by simp [comapIdentity, mul_comm I]
theorem ofRealHomInProof {m : ℕ} {L : LieLattice m} {a : FlipCondition m ℝ} (h : MvPolynomialIsHomogeneousCondition L a) : MvPolynomialIsHomogeneousCondition L (matrixInProof_12 a) := fun x => by
  have e : ∀ u, matrixInProof_12 a * ad L ℂ (comapIdentity u) = ad L ℂ (matrixInProof_12 a *ᵥ comapIdentity u) * matrixInProof_12 a := fun u => by
    rw [matrixInProof_12, ← comapIdentityEqOfReal, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom]; exact (matrixIdentity_185 _ _).symm.trans ((congrArg matrixInProof_12 (h u)).trans (matrixIdentity_185 _ _))
  rw [existsComapIdentityOfReal x, mulVec_add, mulVec_smul, addIdentity_2, addIdentity_2, matrixMapSmulEq, matrixMapSmulEq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem comapIdentityMembership {k : ℕ} {v : MatrixMvPolynomialCondition n ℝ} (h : v ∈ G D ℝ k) : comapIdentity v ∈ G D ℂ k := generalLinearGroupMembership ofRealHom h
variable {a b : FlipCondition n ℝ} {s : MatrixMvPolynomialCondition n ℂ} {B B₀ : FrameMatrix D μ₀} {g : FlipCondition (complexDimension D μ₀) ℂ}
theorem matrixEqS_4 (h : ArithmeticActionCondition_2 D μ₀ a) (u : s ∈ G D ℂ 2) : matrixInProof_12 a *ᵥ s = s := by
  rw [← (mulEqE u).2.2, mulVec_mulVec, ← binaryPolynomialIdentity ofRealHom]
  exact congrArg (· *ᵥ s) ((matrixIdentity_185 _ _).symm.trans (congrArg matrixInProof_12 (aEqB_2 fun v => by rw [← mulVec_mulVec, h.2.2.1 _ (prodEqMul v)])))
theorem matrixIdentity_359 (h : ArithmeticActionCondition_2 D μ₀ a) (u : s ∈ G D ℂ 2) : matrixInProof_12 a * isUnitIffEval D s = isUnitIffEval D s * matrixInProof_12 a := by
  rw [isUnitIffEval, mul_add, add_mul, ofRealHomInProof h.2.1, matrixEqS_4 h u, mul_one, one_mul]
theorem matrixNeZero_32 (h : ArithmeticActionCondition_2 D μ₀ a) : (matrixInProof_12 a).det ≠ 0 := (ofRealHom.map_det a).symm.trans_ne (ofReal_ne_zero.2 h.1)
theorem matrixMembership_23 (h : ArithmeticActionCondition_2 D μ₀ a) (u : μ ∈ hermitianDomain D μ₀) : matrixInProof_12 a *ᵥ μ ∈ hermitianDomain D μ₀ := h.2.2.2.le ⟨μ, u, rfl⟩
def valuationStrictBound (h : FlipCondition n ℂ) (B : FrameMatrix D μ₀) : FrameMatrix D μ₀ := (hᵀ * of B :)
def lamBinEntropy (B : FrameMatrix D μ₀) (g : FlipCondition (complexDimension D μ₀) ℂ) : FrameMatrix D μ₀ := (of B * g :)
def submonoidAbsoluteValue (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) : Set (FrameMatrix D μ₀) := {B | ∃ μ, IsFrame D μ₀ μ B}
def logHeightLeFinrank_2 (a : FlipCondition n ℝ) : ℝ := 1 + ∑ i, ∑ j, |a i j|
theorem mulIdentity_18 (h h' : FlipCondition n ℂ) : valuationStrictBound h' (valuationStrictBound h B) = valuationStrictBound (h * h') B :=
  show h'ᵀ * (hᵀ * of B) = (h * h')ᵀ * of B by rw [transpose_mul, Matrix.mul_assoc]
theorem nIdentity_2 : valuationStrictBound 1 B = B := show (1 : FlipCondition n ℂ)ᵀ * of B = of B by rw [transpose_one, Matrix.one_mul]
theorem matrixMulAssocEq (h : FlipCondition n ℂ) : valuationStrictBound h (lamBinEntropy B g) = lamBinEntropy (valuationStrictBound h B) g := (Matrix.mul_assoc hᵀ (of B) g).symm
theorem matrixMulAssoc_2 {h : FlipCondition n ℂ} (m : MvPolynomialIsHomogeneousCondition D.L h) (d : h.det ≠ 0) (u : μ ∈ hermitianDomain D μ₀) (f : IsFrame D μ₀ (h *ᵥ μ) B) : IsFrame D μ₀ μ (valuationStrictBound h B) :=
  ⟨u, show _ * (hᵀ * of B) = -(hᵀ * of B) by
    rw [← Matrix.mul_assoc, ← transpose_mul, m, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg],
    (rank_mul_eq_right_of_isUnit_det hᵀ (of B) (by rw [det_transpose]; exact d.isUnit)).trans f.2.2⟩
theorem matrixMulAssoc_5 (d : g.det ≠ 0) (f : IsFrame D μ₀ μ B) : IsFrame D μ₀ μ (lamBinEntropy B g) :=
  ⟨f.1, show _ * (of B * g) = -(of B * g) by rw [← Matrix.mul_assoc, f.2.1, Matrix.neg_mul],
    (rank_mul_eq_left_of_isUnit_det g (of B) d.isUnit).trans f.2.2⟩
theorem castInProof_14 (h : ArithmeticActionCondition_2 D μ₀ a) (f : IsFrame D μ₀ μ B) : ∃ μ', μ = matrixInProof_12 a *ᵥ μ' ∧ IsFrame D μ₀ μ' (valuationStrictBound (matrixInProof_12 a) B) := by
  obtain ⟨μ', u, rfl⟩ := h.2.2.2.ge f.1
  exact ⟨μ', rfl, matrixMulAssoc_2 (ofRealHomInProof h.2.1) (matrixNeZero_32 h) u f⟩
theorem matrixMembership_17 (h : ArithmeticActionCondition_2 D μ₀ a) (f : B ∈ submonoidAbsoluteValue D μ₀) : valuationStrictBound (matrixInProof_12 a) B ∈ submonoidAbsoluteValue D μ₀ := let ⟨_, f⟩ := f; (castInProof_14 h f).imp fun _ u => u.2
theorem analyticAtGtMatrix (B : FrameMatrix D μ₀) (i j) : AnalyticAt ℂ (fun x : FrameMatrix D μ₀ => x i j) B :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := B)) i) j
theorem analyticAtGt_8 (h : FlipCondition n ℂ) (B : FrameMatrix D μ₀) : AnalyticAt ℂ (valuationStrictBound h) B := AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
  show AnalyticAt ℂ (fun x : FrameMatrix D μ₀ => ∑ k, h k i * x k j) B from Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (analyticAtGtMatrix B k j)
theorem oneBound_94 (a : FlipCondition n ℝ) : 1 ≤ logHeightLeFinrank_2 a := le_add_of_nonneg_right (by positivity)
theorem powBoundInProof_65 (a : FlipCondition n ℝ) (i j) : |a i j| ≤ logHeightLeFinrank_2 a := by
  have := (Finset.single_le_sum (f := fun j => |a i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |a i j|) (fun _ _ => by positivity) (Finset.mem_univ i))
  rw [logHeightLeFinrank_2]; linarith
theorem mulLeAdd_9 (a b : FlipCondition n ℝ) : logHeightLeFinrank_2 (a * b) ≤ logHeightLeFinrank_2 a * logHeightLeFinrank_2 b := by
  have : ∑ i, ∑ j, |(a * b) i j| ≤ (∑ i, ∑ k, |a i k|) * ∑ k, ∑ j, |b k j| := by
    simp only [Finset.sum_mul, mul_apply]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => ∑ j, |b k j|) (fun _ _ => by positivity) (Finset.mem_univ k))
      (abs_nonneg _)
  have p := oneBound_94 a
  have q := oneBound_94 b
  simp only [logHeightLeFinrank_2] at *
  nlinarith

structure mvPowerSeries_2 (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (k : ℕ) (χ : MatrixMvPolynomialCondition n ℚ) (f : FrameMatrix D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f (submonoidAbsoluteValue D μ₀)
  wt : ∀ B ∈ submonoidAbsoluteValue D μ₀, ∀ g, g.det ≠ 0 → f (lamBinEntropy B g) * g.det ^ k = f B
  index : ∀ s ∈ G D ℂ 2, ∀ B ∈ submonoidAbsoluteValue D μ₀, f (valuationStrictBound (isUnitIffEval D s) B) = eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s) * f B
variable {k k' : ℕ} {χ χ' : MatrixMvPolynomialCondition n ℚ} {f f' : FrameMatrix D μ₀ → ℂ} {Γ : Subgroup (memPts n)}
theorem indexIsForm (h : FrameAnalyticOnDetBijOnData D μ₀ k χ f) : mvPowerSeries_2 D μ₀ k χ f := ⟨h.holo, fun B ⟨μ, u⟩ => h.wt μ B u, fun s v B ⟨μ, u⟩ => h.index s v μ B u⟩
theorem indexBdd (h : IsForm D μ₀ Γ k χ f) : FrameAnalyticOnDetBijOnData D μ₀ k χ f :=
  ⟨h.holo, h.wt, h.index, fun μ B u => (h.bdd μ B u).imp fun _ v => ⟨0, fun a w => by simpa using v a w⟩⟩
theorem mvPowerSeries_2.c (z : ℂ) : mvPowerSeries_2 D μ₀ 0 0 fun _ => z := ⟨analyticOn_const, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp [ofRealIdentity_3, eeImpl, dotProduct]⟩
theorem mvPowerSeries_2.mul (h : mvPowerSeries_2 D μ₀ k χ f) (h' : mvPowerSeries_2 D μ₀ k' χ' f') : mvPowerSeries_2 D μ₀ (k + k') (χ + χ') (f * f') :=
  ⟨h.holo.mul h'.holo, fun B u g v => by rw [Pi.mul_apply, Pi.mul_apply, ← h.wt B u g v, ← h'.wt B u g v]; ring, fun s v B u => by
    rw [Pi.mul_apply, Pi.mul_apply, h.index s v B u, h'.index s v B u, addIdentity_387, add_dotProduct, singleIdentity_9]; ring⟩
theorem isForm_8 (h : IsForm D μ₀ Γ k χ f) (h' : IsForm D μ₀ Γ k χ f') (c c' : ℂ) : IsForm D μ₀ Γ k χ (c • f + c' • f') := by
  refine ⟨(analyticOn_const.mul h.holo).add (analyticOn_const.mul h'.holo), fun μ B u g v => ?_, fun γ v μ B u => ?_, fun s v μ B u => ?_,
    fun μ B u => ?_⟩
  · show (c * f _ + c' * f' _) * _ = c * f B + c' * f' B
    rw [← h.wt μ B u g v, ← h'.wt μ B u g v]; ring
  · exact congrArg₂ (c * · + c' * ·) (h.inv γ v μ B u) (h'.inv γ v μ B u)
  · show c * f _ + c' * f' _ = _ * (c * f B + c' * f' B)
    rw [h.index s v μ B u, h'.index s v μ B u]; ring
  · obtain ⟨C, p⟩ := h.bdd μ B u
    obtain ⟨C', p'⟩ := h'.bdd μ B u
    refine ⟨‖c‖ * C + ‖c'‖ * C', fun a w => (norm_add_le (c * f _) (c' * f' _)).trans ?_⟩
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (p a w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (p' a w) (norm_nonneg _))
def ValuationAlgebraMapCondition (D : Datum n) (χ χ' : MatrixMvPolynomialCondition n ℚ) : Prop := ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x
theorem sMembership_4 (u : s ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (forall_mem_image.2 fun _ v => generalLinearGroupMembership (Rat.castHom ℂ) (D.low v)) u
theorem dotProductSubmoduleEq (χ x : MatrixMvPolynomialCondition n ℚ) : ofRealIdentity_3 ℂ χ ⬝ᵥ ofRealIdentity_3 ℂ x = ((χ ⬝ᵥ x : ℚ) : ℂ) := by simp [ofRealIdentity_3, dotProduct]
theorem ValuationAlgebraMapCondition.c (h : ValuationAlgebraMapCondition D χ χ') (u : s ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ))) : ofRealIdentity_3 ℂ χ ⬝ᵥ s = ofRealIdentity_3 ℂ χ' ⬝ᵥ s :=
  LinearMap.eqOn_span' (f := dotProductBilin ℂ ℂ (ofRealIdentity_3 ℂ χ)) (g := dotProductBilin ℂ ℂ (ofRealIdentity_3 ℂ χ'))
    (forall_mem_image.2 fun x v => (dotProductSubmoduleEq χ x).trans ((congrArg _ (h x v)).trans (dotProductSubmoduleEq χ' x).symm)) u
def toAffinePoint_9 (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (Γ : Subgroup (memPts n)) (k : ℕ) (χ : MatrixMvPolynomialCondition n ℚ) : Submodule ℂ (FrameMatrix D μ₀ → ℂ) :=
  Submodule.span ℂ {F | ∃ χ', IsForm D μ₀ Γ k χ' F ∧ ValuationAlgebraMapCondition D χ' χ}
structure EncArrTopEncData (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) : Prop where
  grp : ∀ a b, ArithmeticActionCondition_2 D μ₀ a → ArithmeticActionCondition_2 D μ₀ b → ArithmeticActionCondition_2 D μ₀ (a * b) ∧ ArithmeticActionCondition_2 D μ₀ a⁻¹
  complexInProof_5 : ∀ μ ∈ hermitianDomain D μ₀, ∀ s ∈ G D ℂ 2, isUnitIffEval D s *ᵥ μ ∈ hermitianDomain D μ₀
  ex : ∀ μ ∈ hermitianDomain D μ₀, ∃ B, IsFrame D μ₀ μ B
  two : ∀ μ B B', IsFrame D μ₀ μ B → IsFrame D μ₀ μ B' → ∃ g, g.det ≠ 0 ∧ B' = lamBinEntropy B g
variable (c : EncArrTopEncData D μ₀)
include c
theorem EncArrTopEncData.negMemMulVecMulVec (u : s ∈ G D ℂ 2) (f : IsFrame D μ₀ μ B) : IsFrame D μ₀ (isUnitIffEval D (-s) *ᵥ μ) (valuationStrictBound (isUnitIffEval D s) B) :=
  matrixMulAssoc_2 (addMulVecOneMulVec u) (detNeZero_10 u) (c.complexInProof_5 μ f.1 _ (neg_mem u)) (by rwa [mulVec_mulVec, normIdentityLeAntisymmEq u, one_mulVec])
theorem EncArrTopEncData.subgroupEquiv_2 {s : MatrixMvPolynomialCondition n ℝ} (u : s ∈ G D ℝ 2) : ArithmeticActionCondition_2 D μ₀ (isUnitIffEval D s) := by
  refine ⟨detNeZero_10 u, addMulVecOneMulVec u, fun t v => by rw [isUnitIffEval, add_mulVec, one_mulVec, valueEqZero_90 u v, add_zero], ?_⟩
  rw [show (isUnitIffEval D s).map ofReal = _ from matrixEqComapIdentity_2 s]
  exact Subset.antisymm (image_subset_iff.2 fun μ m => c.complexInProof_5 μ m _ (comapIdentityMembership u)) fun μ m =>
    ⟨_, c.complexInProof_5 μ m _ (neg_mem (comapIdentityMembership u)), by simp only [mulVec_mulVec, normIdentityLeAntisymmEq (comapIdentityMembership u), one_mulVec]⟩
theorem EncArrTopEncData.formsImpl {F} (h : F ∈ toAffinePoint_9 D μ₀ Γ k χ) : ∃ Φ ∈ forms D μ₀ Γ, ∀ μ B, IsFrame D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (MatrixMvPolynomialCondition n ℚ)) (f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ), (∀ χ' ∈ s, IsForm D μ₀ Γ k χ' (f χ') ∧ ValuationAlgebraMapCondition D χ' χ) ∧
      F = ∑ χ' ∈ s, f χ' := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨by simpa using isForm_8 (p χ u).1 (p χ u).1 z 0, (p χ u).2⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
        simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      · exact ⟨by simpa using isForm_8 (p χ v).1 (p' χ v').1 1 1, (p χ v).2⟩
      · exact p χ v
      · exact p' χ v'
      · exact ((Finset.mem_union.1 u).elim v v').elim
  have q : ∀ μ B, IsFrame D μ₀ μ B → ((if ∀ B, IsFrame D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := c.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).1.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, s, f, fun χ u => ⟨(p χ u).1, fun χ' u' x v => ((p χ u).2 x v).trans ((p χ' u').2 x v).symm⟩, q⟩,
    fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
theorem EncArrTopEncData.isGaloisLeFinrank (A : DimCondition D μ₀ Γ) {W} (h : SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) W) : OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) W = W := by
  obtain ⟨T, t, rfl⟩ := h
  refine Subset.antisymm ?_ fun μ u => ⟨μ, u, 1, one_mem _, 0, zero_mem _, by
    rw [show (1 : memPts n).1.map _ = _ from idealIdentityEqOne, valueEqZero, add_zero, one_mul, one_mulVec]⟩
  rintro _ ⟨μ, u, γ, v, s, w, rfl⟩
  have a : ArithmeticActionCondition_2 D μ₀ (idealIdentity ℝ γ) := A.1 γ v
  have m := c.complexInProof_5 μ u.1 s (sMembership_4 w)
  have m' := matrixMembership_23 a m
  rw [← mulVec_mulVec, show γ.1.map _ = _ from (idealIdentityIdentity_8 γ).symm]
  refine ⟨m', fun F y => ?_⟩
  obtain ⟨k, σ, f, p, q⟩ := t y
  obtain ⟨B, z⟩ := c.ex _ m'
  have z1Impl := matrixMulAssoc_2 (ofRealHomInProof a.2.1) (matrixNeZero_32 a) m z
  have := (q μ _ (matrixMulAssoc_2 (addMulVecOneMulVec (sMembership_4 w)) (detNeZero_10 (sMembership_4 w)) u.1 z1Impl)).1 (u.2 F y)
  refine (q _ B z).2 ?_
  obtain rfl | ⟨χ₁, o⟩ := σ.eq_empty_or_nonempty
  · rfl
  rw [Finset.sum_congr rfl (g := fun χ => eeImpl (ofRealIdentity_3 ℂ χ₁ ⬝ᵥ s) * f χ B) fun χ o' => by
    rw [(indexIsForm (indexBdd (p χ o').1)).index s (sMembership_4 w) _ ⟨_, z1Impl⟩, ValuationAlgebraMapCondition.c ((p χ o').2 χ₁ o) w, idealIdentityIdentity_8]
    exact congrArg _ ((p χ o').1.inv γ v _ B z), ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (inrNeZero _)
omit c in
theorem subNeZeroCastInjective (h : ∀ s ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ)), eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s) = eeImpl (ofRealIdentity_3 ℂ χ' ⬝ᵥ s)) : ValuationAlgebraMapCondition D χ χ' :=
  fun x w => by_contra fun ne => by
    have d : ((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ) ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne ne)
    have := h ((2 * (((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ)))⁻¹ • ofRealIdentity_3 ℂ x) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, w, rfl⟩))
    rw [dotProduct_smul, dotProduct_smul, dotProductSubmoduleEq, dotProductSubmoduleEq, eeImpl, eeImpl, ← div_eq_one_iff_eq (exp_ne_zero _), ← exp_sub, ← mul_sub,
      ← smul_sub, smul_eq_mul, mul_inv, inv_mul_cancel_right₀ d, show 2 * Real.pi * I * 2⁻¹ = Real.pi * I by ring, exp_pi_mul_I] at this
    norm_num at this
theorem EncArrTopEncData.split {W : Set (MatrixMvPolynomialCondition n ℂ)} (w : W ⊆ hermitianDomain D μ₀) (e : OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) W = W) {σ : Finset (MatrixMvPolynomialCondition n ℚ)} {f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ}
    (p : ∀ χ ∈ σ, IsForm D μ₀ Γ k χ (f χ)) (y : IsFrame D μ₀ μ B) (b2Impl : ∑ χ ∈ σ, f χ B ≠ 0)
    (b3Impl : ∀ μ ∈ W, ∀ B, IsFrame D μ₀ μ B → ∑ χ ∈ σ, f χ B = 0) : ∃ Φ ∈ MixedShimura.forms D μ₀ Γ, Φ μ ≠ 0 ∧ ∀ μ ∈ W, Φ μ = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MatrixMvPolynomialCondition n ℚ → Multiplicative (OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ))) →* ℂ, ∀ χ s, ψ χ s = eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s.toAdd.1), by simp [eeImpl]⟩, fun s t => by simp [singleIdentity_9]⟩, fun _ _ => rfl⟩
  have smImpl := fun φ : MatrixMvPolynomialCondition n ℚ → ℂ => Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ) φ
  rw [← smImpl] at b2Impl
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero b2Impl
  obtain ⟨χ₁, -, rfl⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, a1, a2⟩ := c.formsImpl (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = ψ χ₁, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, subNeZeroCastInjective fun s u => (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by
      rw [(Finset.mem_filter.1 v).2, hψ]; rfl)⟩)
  refine ⟨Φ, a1, mt (a2 μ B y).1 (by rwa [Finset.sum_apply]), fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' (w u')
  rw [a2 μ' B' y', Finset.sum_apply]
  refine linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B') (funext fun s => ?_) _ o
  have := b3Impl _ (e.le ⟨μ', u', 1, one_mem _, _, neg_mem s.toAdd.2, by
    rw [show (1 : memPts n).1.map _ = _ from idealIdentityEqOne, one_mul, isUnitIffEval]⟩) _ (c.negMemMulVecMulVec (sMembership_4 s.toAdd.2) y')
  rw [← smImpl] at this
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ v => ?_
  rw [← (Finset.mem_filter.1 v).2, mul_comm, hψ]
  exact ((p χ (Finset.mem_filter.1 v).1).index _ (sMembership_4 s.toAdd.2) _ _ y').symm
theorem EncArrTopEncData.isIntegralInProof_9 (A : DimCondition D μ₀ Γ) (W) : SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) W ↔
    SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ) W ∧ OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, c.isGaloisLeFinrank A h⟩, fun ⟨h, e⟩ => SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.2 ⟨(SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.1 h).1, fun μ u z => ?_⟩⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩, fun _ _ x v => by
      rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, b2Impl, b3Impl⟩ := (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.1 h).2 μ u z
  obtain ⟨B, y⟩ := c.ex μ u
  exact c.split (k := k) (σ := σ) (f := f) (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.1 h).1 e (fun χ o => ⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩) y
    (mt (q μ B y).2 b2Impl) fun μ v B y => (q μ B y).1 (b3Impl μ v)
end MixedShimura.SeparatingForms
