import P.MixedShimuraVarieties.MixedShimuraData.Forms
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.SiegelSubdomainBounds.SubdomainZilberPink.EigenvectorUnitaryPosSemidef
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.Chart
import P.SiegelThetaBounds.ThetaCharacteristics.LinearMapMulRight

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.SeparatingForms
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Set Filter Topology
open OptimalSubvarieties (eeImpl matrixInProof_12)
variable {n : ℕ} {D : Datum n} {μ₀ μ μ' : MatrixMvPolynomialCondition n ℂ} {a b : FlipCondition n ℝ} {s : MatrixMvPolynomialCondition n ℂ} {B B' B₀ : FrameMatrix D μ₀} {g : FlipCondition (complexDimension D μ₀) ℂ}
  {k k' k₀ : ℕ} {χ χ' χ₀ : MatrixMvPolynomialCondition n ℚ} {f f' E : FrameMatrix D μ₀ → ℂ} {Γ : Subgroup (memPts n)} {p p' : ℤ}

theorem mulNeZero_2 {ι : Type} {x x' z z' : ι → ℂ} {X X' Z Z' : ℕ → ℂ} (hx : ∀ j, HasSum (fun i => x i ^ (j + 1)) (X j))
    (hx' : ∀ j, HasSum (fun i => x' i ^ (j + 1)) (X' j)) (hz : ∀ j, HasSum (fun i => z i ^ (j + 1)) (Z j))
    (hz' : ∀ j, HasSum (fun i => z' i ^ (j + 1)) (Z' j)) {i i' : ι} (h : ∀ t t', ‖z' t' * x t‖ < ‖x' i' * z i‖) :
    ∃ j, X' j * Z j - Z' j * X j ≠ 0 := by_contra fun c => by
  refine norm_pos_iff.1 ((norm_nonneg _).trans_lt (h i i')) (valueEqZero_191 (z := fun t : ι × ι => x' t.1 * z t.2) (z' := fun t : ι × ι => z' t.1 * x t.2)
    (by simpa only [zero_add, pow_one] using (hx' 0).summable.norm.mul_norm (hz 0).summable.norm)
    (by simpa only [zero_add, pow_one] using (hz' 0).summable.norm.mul_norm (hx 0).summable.norm) (fun j => ?_) (i', i) fun t => h _ _)
  simp only [mul_pow]
  rw [← tsum_mul_tsum_of_summable_norm (hx' j).summable.norm (hz j).summable.norm, ← tsum_mul_tsum_of_summable_norm
    (hz' j).summable.norm (hx j).summable.norm, (hx j).tsum_eq, (hx' j).tsum_eq, (hz j).tsum_eq, (hz' j).tsum_eq]
  exact sub_eq_zero.1 (not_not.1 fun w => c ⟨j, w⟩)
theorem sizedMatrix_2 {x e : ℂ} {C t : ℝ} {P r : ℕ} (C0 : 0 ≤ C) (e0 : e ≠ 0) (u : ‖x‖ ≤ C * ‖e‖ ^ (-P : ℤ)) (v : ‖e‖ ≤ t) :
    ‖x * e ^ (P + r)‖ ≤ C * t ^ r := by
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at u
  rw [norm_mul, norm_pow, pow_add, ← mul_assoc]
  gcongr
theorem normStrictBound_2 {ι : Type} {e e' x z' : ι → ℂ} {x' z : ℂ} {i i' : ι} {C C' : ℝ} {P : ℕ} (c : 0 ≤ C) (c' : 0 ≤ C') (n : ∀ t, e t ≠ 0)
    (n' : ∀ t, e' t ≠ 0) (m : ∀ t, ‖e t‖ ≤ ‖e i‖) (b : ∀ t, ‖x t‖ ≤ C * ‖e t‖ ^ (-P : ℤ)) (b' : ∀ t, ‖z' t‖ ≤ C' * ‖e' t‖ ^ (-P : ℤ))
    (h : ∀ t, ‖e' i'‖ / 2 ≤ ‖e' t‖ → z' t = 0) (x0 : x' ≠ 0) (z0 : z ≠ 0) : ∀ᶠ r in atTop, ∀ t t',
      ‖z' t' * e' t' ^ (P + r) * (x t * e t ^ (P + r))‖ < ‖x' * e' i' ^ (P + r) * (z * e i ^ (P + r))‖ := by
  have e₁ := n i
  have e₂ := n' i'
  refine (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul (C' * C)).eventually_lt_const
    ((mul_zero _).trans_lt (show 0 < ‖x'‖ * ‖z‖ * (‖e' i'‖ * ‖e i‖) ^ P by positivity))).mono fun r u t t' => lt_of_le_of_lt
      (b := C' * (‖e' i'‖ / 2) ^ r * (C * ‖e i‖ ^ r)) ?_ ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ (sizedMatrix_2 c (n t) (b t) (m t)) (norm_nonneg _) (by positivity)
    rcases le_total (‖e' i'‖ / 2) ‖e' t'‖ with w | w
    · rw [h _ w, zero_mul, norm_zero]; positivity
    · exact sizedMatrix_2 c' (n' t') (b' t') w
  · simp only [norm_mul, norm_pow]
    exact (le_of_eq (by ring)).trans_lt ((mul_lt_mul_of_pos_right u (show 0 < (‖e' i'‖ * ‖e i‖) ^ r by positivity)).trans_eq (by ring))
def ElimInrCondition_2 (B₀ B : FrameMatrix D μ₀) (a : FlipCondition n ℝ) (s : MatrixMvPolynomialCondition n ℂ) (g : FlipCondition (complexDimension D μ₀) ℂ) : Prop :=
  ArithmeticActionCondition_2 D μ₀ a ∧ s ∈ G D ℂ 2 ∧ g.det ≠ 0 ∧ B = lamBinEntropy (valuationStrictBound (isUnitIffEval D s) (valuationStrictBound (matrixInProof_12 a) B₀)) g
def AlgebraicNumbersMatrixIntermediate (B₀ : FrameMatrix D μ₀) (k : ℕ) (χ : MatrixMvPolynomialCondition n ℚ) (f : FrameMatrix D μ₀ → ℂ) : Prop :=
  mvPowerSeries_2 D μ₀ k χ f ∧ ∃ (C : ℝ) (N : ℕ), ∀ a, ArithmeticActionCondition_2 D μ₀ a → ‖f (valuationStrictBound (matrixInProof_12 a) B₀)‖ ≤ C * logHeightLeFinrank_2 a ^ N
def rootsInProof (f : FrameMatrix D μ₀ → ℂ) : Prop := ∀ B ∈ submonoidAbsoluteValue D μ₀, f B ≠ 0
structure CenterInvariant (B₀ : FrameMatrix D μ₀) (k₀ : ℕ) (χ₀ : MatrixMvPolynomialCondition n ℚ) (E : FrameMatrix D μ₀ → ℂ) : Prop extends EncArrTopEncData D μ₀ where
  fr : B₀ ∈ submonoidAbsoluteValue D μ₀
  loc : ∃ (Ω : Set (MatrixMvPolynomialCondition (complexDimension D μ₀) ℂ)) (fb : _ → FrameMatrix D μ₀) (w : FrameMatrix D μ₀ → _) (d : FrameMatrix D μ₀ → FlipCondition _ ℂ), IsOpen Ω ∧ (∀ x, AnalyticAt ℂ fb x) ∧
    MapsTo fb Ω (submonoidAbsoluteValue D μ₀) ∧ (∀ B ∈ submonoidAbsoluteValue D μ₀, AnalyticAt ℂ w B ∧ AnalyticAt ℂ (fun B => (d B).det) B ∧ w B ∈ Ω ∧ (d B).det ≠ 0 ∧
      B = lamBinEntropy (fb (w B)) (d B)) ∧ ∀ x ∈ Ω, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∃ a s g, ElimInrCondition_2 B₀ (fb y) a s g ∧ ‖s‖ ≤ R ∧ ‖g.det⁻¹‖ ≤ R
  sec : mvPowerSeries_2 D μ₀ k₀ χ₀ E
  ne : rootsInProof E
  dec : ∃ (C : ℝ) (N : ℕ), ∀ a, ArithmeticActionCondition_2 D μ₀ a → ∃ s ∈ G D ℝ 2, logHeightLeFinrank_2 (a * isUnitIffEval D s) * ‖E (valuationStrictBound (matrixInProof_12 a) B₀)‖ ^ (N + 1) ≤ C ∧
    logHeightLeFinrank_2 (a * isUnitIffEval D s)⁻¹ * ‖E (valuationStrictBound (matrixInProof_12 a) B₀)‖ ^ (N + 1) ≤ C
  sep : ∀ μ μ' B B', IsFrame D μ₀ μ B → IsFrame D μ₀ μ' B' → (∀ s ∈ G D ℂ 2, μ ≠ isUnitIffEval D s *ᵥ μ') → ∃ f, AlgebraicNumbersMatrixIntermediate B₀ 0 0 f ∧ f B ≠ f B'
  ind : ∀ χ, ∃ (m : ℕ) (f f' : _), AlgebraicNumbersMatrixIntermediate B₀ 0 (χ + m • χ₀) f ∧ AlgebraicNumbersMatrixIntermediate B₀ 0 (m • χ₀) f' ∧ rootsInProof f ∧ rootsInProof f'
def submoduleRatFunc (D : Datum n) (Γ : Subgroup (memPts n)) (𝒳 : Set (MatrixMvPolynomialCondition n ℚ)) : Subgroup Γ where
  carrier := {γ | ∃ s ∈ G D ℝ 2, idealIdentity ℝ γ.1 = isUnitIffEval D s ∧ ∀ χ ∈ 𝒳, eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ comapIdentity s) = 1}
  one_mem' := ⟨0, zero_mem _, idealIdentityEqOne.trans oneIdentity_76.symm, fun _ _ => by simp [eeImpl, comapIdentity, dotProduct]⟩
  mul_mem' := fun ⟨s, u, e, v⟩ ⟨s', u', e', v'⟩ => ⟨s + s', add_mem u u', (idealIdentityIdentity_2 _ _).trans (by rw [e, e', mulMemNonunits_2 u u']), fun χ w => by
    rw [show comapIdentity (s + s') = comapIdentity s + comapIdentity s' from funext fun _ => ofReal_add _ _, dotProduct_add, singleIdentity_9, v χ w, v' χ w, one_mul]⟩
  inv_mem' := fun {γ} ⟨s, u, e, v⟩ => ⟨-s, neg_mem u, left_inv_eq_right_inv (idealIdentityIdentity γ.1).2 (by rw [e, normIdentityLeAntisymmEq u]), fun χ w => by
    rw [show comapIdentity (-s) = -comapIdentity s from funext fun _ => ofReal_neg _, dotProduct_neg, eeImpl, mul_neg, exp_neg, ← eeImpl, v χ w, inv_one]⟩
theorem oneIdentity_127 (m : ℤ) : eeImpl m = 1 := by rw [eeImpl, mul_comm, exp_int_mul_two_pi_mul_I]
theorem continuousInProof_77 : Continuous (logHeightLeFinrank_2 : FlipCondition n ℝ → ℝ) := by unfold logHeightLeFinrank_2; fun_prop
theorem continuousAtGtDerivWeierstrass {R : Type} [RCLike R] : Continuous (isUnitIffEval D : MatrixMvPolynomialCondition n R → _) := by unfold isUnitIffEval ad; fun_prop
theorem cBound_23 {X : Type} [NormedAddCommGroup X] [ProperSpace X] {φ : X → ℝ} (h : Continuous φ) (R : ℝ) :
    ∃ C, 0 < C ∧ ∀ x, ‖x‖ ≤ R → φ x ≤ C :=
  let ⟨C, u⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn h.continuousOn
  ⟨|C| + 1, by positivity, fun x v => by linarith [le_abs_self C, (le_abs_self _).trans (u x (mem_closedBall_zero_iff.2 v))]⟩
theorem EncArrTopEncData.weierstrassPIdentity (c : EncArrTopEncData D μ₀) (A : DimCondition D μ₀ Γ) : ∃ M : ℕ, 0 < M ∧ ∀ z : MatrixMvPolynomialCondition n ℤ, isAdicCompleteIdeal (zeroLocusGt z) ∈ G D ℝ 2 →
    ∃ γ ∈ Γ, idealIdentity ℝ γ = isUnitIffEval D ((M : ℝ) • isAdicCompleteIdeal (zeroLocusGt z)) := by
  obtain ⟨T, t, h⟩ := A.2
  refine (logPos_2 Γ t).imp fun M q => ⟨q.1, fun z u => ?_⟩
  have e : (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ z) = ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt z)) := by
    ext; simp [ad, isAdicCompleteIdeal, zeroLocusGt, Matrix.sum_apply, -zsmul_eq_mul]
  have z0 : ad D.L ℤ z * ad D.L ℤ z = 0 := map_injective Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _ by rw [map_mul, e, mulEqZero_27 u u, map_zero])
  let ν : memPts n := ⟨1 + ad D.L ℤ z, 1 - ad D.L ℤ z, by simp [mul_sub, add_mul, z0], by simp [sub_mul, mul_add, z0]⟩
  have r : ∀ j : ℕ, idealIdentity ℝ (ν ^ j) = isUnitIffEval D ((j : ℝ) • isAdicCompleteIdeal (zeroLocusGt z)) := fun j => by
    induction j with
    | zero => rw [pow_zero, idealIdentityEqOne, Nat.cast_zero, zero_smul, oneIdentity_76]
    | succ j ih =>
      rw [pow_succ, idealIdentityIdentity_2, ih, Nat.cast_succ, add_smul, one_smul, ← mulMemNonunits_2 (Submodule.smul_mem _ _ u) u]
      exact congrArg _ (show (Int.castRingHom ℝ).mapMatrix (1 + _) = _ by rw [map_add, map_one, e, isUnitIffEval])
  exact ⟨_, q.2 ν fun j => h _ (show ArithmeticActionCondition_2 D μ₀ (idealIdentity ℝ _) from r j ▸ c.subgroupEquiv_2 (Submodule.smul_mem _ _ u)), r M⟩
theorem EncArrTopEncData.castGtDistinct (c : EncArrTopEncData D μ₀) (A : DimCondition D μ₀ Γ) {𝒳 : Set (MatrixMvPolynomialCondition n ℚ)} (h : 𝒳.Finite) : ∃ C : ℝ, ∀ s ∈ G D ℝ 2,
    ∃ γ ∈ submoduleRatFunc D Γ 𝒳, ∃ r ∈ G D ℝ 2, idealIdentity ℝ γ.1 = isUnitIffEval D s * isUnitIffEval D r ∧ logHeightLeFinrank_2 (isUnitIffEval D r) ≤ C := by
  have := h.fintype
  obtain ⟨M, M0, q⟩ := c.weierstrassPIdentity A
  obtain ⟨F, subfieldInProof_4, ρ, e⟩ := SiegelModularVarieties.colIdentityMemValuationSubring.cardIdentityEqSingle fun p : (Fin n ⊕ 𝒳) × Fin n => p.1.elim (fun i j => BinaryPolynomialImpl D ℚ i j) (fun χ => χ.1 ᵥ* BinaryPolynomialImpl D ℚ) p.2
  obtain ⟨C, -, w⟩ := cBound_23 (continuousInProof_77.comp ((continuousAtGtDerivWeierstrass (D := D)).comp
    ((continuous_const (y := BinaryPolynomialImpl D ℝ)).matrix_mulVec continuous_id))) (M * F)
  refine ⟨C, fun s u => ?_⟩
  have p : (0 : ℝ) < M * F := by positivity
  obtain ⟨t, t1⟩ : ∃ t : MatrixMvPolynomialCondition n ℤ, ‖((M * F : ℝ) • isAdicCompleteIdeal (zeroLocusGt t)) - s‖ ≤ M * F := ⟨fun j => ⌊s j / (M * F)⌋, (pi_norm_le_iff_of_nonneg p.le).2 fun j => by
    have a1 := (le_div_iff₀ p).1 (Int.floor_le (s j / (M * F)))
    have a2 := (div_lt_iff₀ p).1 (Int.lt_floor_add_one (s j / (M * F)))
    simp only [Pi.sub_apply, Pi.smul_apply, isAdicCompleteIdeal, zeroLocusGt, Rat.cast_intCast, smul_eq_mul, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith⟩
  have e1 : zeroLocusGt (fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℚ) • BinaryPolynomialImpl D ℚ *ᵥ zeroLocusGt t := funext fun i => by
    simp [zeroLocusGt, ← e, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have e2 : isAdicCompleteIdeal (zeroLocusGt fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℝ) • BinaryPolynomialImpl D ℝ *ᵥ isAdicCompleteIdeal (zeroLocusGt t) := by
    rw [e1, ← mvPolynomialEqBinaryPolynomial (R := ℝ)]; exact funext fun i => by simp [isAdicCompleteIdeal, show mvPolynomialInProof_5 ℝ (BinaryPolynomialImpl D ℚ) *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = _ from mvPolynomialIdentity_34 _ _]
  have m := e2.symm ▸ (G D ℝ 2).smul_mem F (prodEqMul (isAdicCompleteIdeal (zeroLocusGt t)))
  obtain ⟨γ, g1, g2⟩ := q _ m
  refine ⟨⟨γ, g1⟩, ⟨_, Submodule.smul_mem _ _ m, g2, fun χ v => Eq.trans (congrArg eeImpl ?_) (oneIdentity_127 (M * ∑ j, ρ (.inr ⟨χ, v⟩, j) * t j))⟩,
    _, prodEqMul _, by rw [g2, mulMemNonunits_2 u (prodEqMul _), id, mulVec_sub, (mulEqE u).2.2, add_sub_cancel, e2, smul_smul, mulVec_smul], w _ t1⟩
  rw [(fun y => funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, ofRealIdentity_3] : ∀ y, comapIdentity ((M : ℝ) • isAdicCompleteIdeal y) = (M : ℂ) • ofRealIdentity_3 ℂ y), dotProduct_smul, dotProductSubmoduleEq, e1,
    dotProduct_smul, dotProduct_mulVec, ← Rat.cast_intCast]
  simp [← e, dotProduct, zeroLocusGt, Finset.mul_sum, mul_assoc]

def matrixGtEval {Λ : Subgroup Γ} (q : Γ ⧸ Λ) (B : FrameMatrix D μ₀) : FrameMatrix D μ₀ := valuationStrictBound (matrixInProof_12 (idealIdentity ℝ q.out.1)) B
def IsAlgebraicInlIdentityCondition (Λ : Subgroup Γ) (f : FrameMatrix D μ₀ → ℂ) : Prop := ∀ γ ∈ Λ, ∀ B ∈ submonoidAbsoluteValue D μ₀, f (valuationStrictBound (matrixInProof_12 (idealIdentity ℝ γ.1)) B) = f B
def Bd (E : FrameMatrix D μ₀ → ℂ) (B : FrameMatrix D μ₀) (p : ℤ) (f : FrameMatrix D μ₀ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ArithmeticActionCondition_2 D μ₀ a → ‖f (valuationStrictBound (matrixInProof_12 a) B)‖ ≤ C * ‖E (valuationStrictBound (matrixInProof_12 a) B)‖ ^ p
def subringInProof_5 (E : FrameMatrix D μ₀ → ℂ) (B : FrameMatrix D μ₀) (Λ : Subgroup Γ) (c : ℕ) : Prop := ∃ u : Γ ⧸ Λ → ℝ, Summable u ∧
  ∀ a, ArithmeticActionCondition_2 D μ₀ a → ∀ γ : Γ, (‖E (valuationStrictBound (matrixInProof_12 a) B)‖ * ‖E (valuationStrictBound (matrixInProof_12 (a * idealIdentity ℝ γ.1)) B)‖) ^ c ≤ u γ
def submoduleInProof_152 (E : FrameMatrix D μ₀ → ℂ) (B₀ : FrameMatrix D μ₀) (Λ : Subgroup Γ) (p : ℤ) (k : ℕ) (χ : MatrixMvPolynomialCondition n ℚ) : Submodule ℂ (FrameMatrix D μ₀ → ℂ) :=
  Submodule.span ℂ {f | ∃ χ', mvPowerSeries_2 D μ₀ k χ' f ∧ ValuationAlgebraMapCondition D χ' χ ∧ IsAlgebraicInlIdentityCondition Λ f ∧ Bd E B₀ p f}
variable {Λ : Subgroup Γ} {c : ℕ} {𝒳 : Set (MatrixMvPolynomialCondition n ℚ)}
theorem mvPowerSeries_2.fderivIdentity (h : mvPowerSeries_2 D μ₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) : IsAlgebraicInlIdentityCondition (submoduleRatFunc D Γ 𝒳) f := fun γ ⟨s, v, e, w⟩ B m => by
  have : eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ comapIdentity s) = 1 := by
    clear h
    induction u using AddSubmonoid.closure_induction with
    | mem χ u => exact w χ u
    | zero => simp [eeImpl, ofRealIdentity_3, dotProduct]
    | add χ χ' _ _ u u' => rw [addIdentity_387, add_dotProduct, singleIdentity_9, u, u', one_mul]
  rw [e, matrixEqComapIdentity_2, h.index _ (comapIdentityMembership v) B m, this, one_mul]
theorem IsAlgebraicInlIdentityCondition.matrixGtEval (A : DimCondition D μ₀ Γ) (h : IsAlgebraicInlIdentityCondition Λ f) (m : B ∈ submonoidAbsoluteValue D μ₀) (γ : Γ) : f (matrixGtEval (γ : Γ ⧸ Λ) B) = f (valuationStrictBound (matrixInProof_12 (idealIdentity ℝ γ.1)) B) := by
  obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  rw [SeparatingForms.matrixGtEval, e, Subgroup.coe_mul, idealIdentityIdentity_2, matrixIdentity_185, ← mulIdentity_18, h _ l.2 _ (matrixMembership_17 (A.1 _ γ.2) m)]
variable (K : CenterInvariant B₀ k₀ χ₀ E)
include K
theorem CenterInvariant.ackMembership : ArithmeticActionCondition_2 D μ₀ 1 := oneIdentity_76 (D := D) (R := ℝ) ▸ K.subgroupEquiv_2 (zero_mem _)
theorem CenterInvariant.aIdentity (h : B ∈ submonoidAbsoluteValue D μ₀) : ∃ a s g, ElimInrCondition_2 B₀ B a s g := by
  obtain ⟨Ω, fb, w, d, -, -, -, l, l'⟩ := K.loc
  obtain ⟨-, -, u, v, e⟩ := l B h
  obtain ⟨R, r⟩ := l' _ u
  obtain ⟨a, s, g, ⟨p1, p2, p3Impl, primrecGtPair⟩, -⟩ := r.self_of_nhds
  exact ⟨a, s, g * d B, p1, p2, by rw [det_mul]; exact mul_ne_zero p3Impl v, e.trans (by rw [primrecGtPair]; exact Matrix.mul_assoc _ g _)⟩
theorem CenterInvariant.val (h : ElimInrCondition_2 B₀ B a s g) (q : mvPowerSeries_2 D μ₀ k χ f) (u : ArithmeticActionCondition_2 D μ₀ b) :
    ‖f (valuationStrictBound (matrixInProof_12 b) B)‖ = ‖eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k * ‖f (valuationStrictBound (matrixInProof_12 (a * b)) B₀)‖ := by
  obtain ⟨p1, p2, p3Impl, rfl⟩ := h
  obtain ⟨μ, m⟩ := matrixMembership_17 (K.grp a b p1 u).1 K.fr
  have := q.wt _ ⟨_, K.negMemMulVecMulVec p2 m⟩ g p3Impl
  rw [q.index s p2 _ ⟨μ, m⟩] at this
  rw [matrixMulAssocEq, mulIdentity_18, ← matrixIdentity_359 u p2, ← mulIdentity_18, mulIdentity_18 (matrixInProof_12 a), ← matrixIdentity_185, ← norm_pow, ← norm_mul, ← norm_mul, mul_right_comm, ← this,
    mul_assoc, ← mul_pow, mul_inv_cancel₀ p3Impl, one_pow, mul_one]
theorem CenterInvariant.epImpl (m : B ∈ submonoidAbsoluteValue D μ₀) (u : ArithmeticActionCondition_2 D μ₀ a) : 0 < ‖E (valuationStrictBound (matrixInProof_12 a) B)‖ := norm_pos_iff.2 (K.ne _ (matrixMembership_17 u m))
theorem CenterInvariant.algebraicIndependentEqZero (m : B ∈ submonoidAbsoluteValue D μ₀) : ∃ a, ArithmeticActionCondition_2 D μ₀ a ∧ ∀ k χ, ∃ κ : ℝ, 0 < κ ∧ ∀ f, mvPowerSeries_2 D μ₀ k χ f → ∀ b, ArithmeticActionCondition_2 D μ₀ b →
    ‖f (valuationStrictBound (matrixInProof_12 b) B)‖ = κ * ‖f (valuationStrictBound (matrixInProof_12 (a * b)) B₀)‖ :=
  let ⟨a, _, _, h⟩ := K.aIdentity m
  ⟨a, h.1, fun _ _ => ⟨_, mul_pos (norm_pos_iff.2 (inrNeZero _)) (pow_pos (norm_pos_iff.2 (inv_ne_zero h.2.2.1)) _), fun _ q _ => K.val h q⟩⟩
theorem CenterInvariant.mono (h : Bd E B₀ p f) (u : p' ≤ p) : Bd E B₀ p' f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨C', C0, h⟩ := h
  obtain ⟨m, rfl⟩ := Int.le.dest u
  refine ⟨C' * max 1 C ^ m, by positivity, fun a v => (h a v).trans ?_⟩
  obtain ⟨s, -, q, -⟩ := d a v
  have e := K.epImpl K.fr v
  have : ‖E (valuationStrictBound (matrixInProof_12 a) B₀)‖ ≤ max 1 C := (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right
    (((le_self_pow₀ w N.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) (oneBound_94 _))).trans q)
  rw [zpow_add₀ e.ne', zpow_natCast, mul_comm (_ ^ p'), mul_assoc]
  gcongr
theorem CenterInvariant.valuationLePow (h : AlgebraicNumbersMatrixIntermediate B₀ k χ f) : ∀ᶠ m : ℕ in atTop, Bd E B₀ (-m) f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨q, C', N', h⟩ := h
  refine (eventually_ge_atTop ((N + 1) * N')).mono fun m u => K.mono (p := -((N + 1) * N' : ℕ)) ⟨|C'| * |C| ^ N', by positivity,
    fun a v => ?_⟩ (by omega)
  obtain ⟨s, w, r, -⟩ := d a v
  have e := K.epImpl K.fr v
  have := h _ (K.grp _ _ v (K.subgroupEquiv_2 w)).1
  rw [matrixIdentity_185, ← mulIdentity_18, matrixEqComapIdentity_2, q.index _ (comapIdentityMembership w) _ (matrixMembership_17 v K.fr), norm_mul, normEqExp_7,
    show (ofRealIdentity_3 ℂ χ ⬝ᵥ comapIdentity s).im = 0 by simp [dotProduct, ofRealIdentity_3, comapIdentity]] at this
  have z := oneBound_94 (a * isUnitIffEval D s)
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_mul]
  refine (mul_le_mul_of_nonneg_right ((le_of_eq (by simp)).trans (this.trans (mul_le_mul_of_nonneg_right (le_abs_self C')
    (by positivity)))) (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (r.trans (le_abs_self C)) _) (abs_nonneg _)
theorem CenterInvariant.smImpl (A : DimCondition D μ₀ Γ) (h : 𝒳.Finite) : ∃ c, ∀ B ∈ submonoidAbsoluteValue D μ₀, subringInProof_5 E B (submoduleRatFunc D Γ 𝒳) c := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨R, r⟩ := K.castGtDistinct A h
  obtain ⟨m, hm⟩ := SubdomainZilberPink.submoduleInProof_10.summableGtPow (fun (γ : Γ) (p : Fin n × Fin n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) (fun γ => logHeightLeFinrank_2 (idealIdentity ℝ γ.1)) 1 1
    (fun γ => oneBound_94 _) fun γ p => by simpa using powBoundInProof_65 (idealIdentity ℝ γ.1) p.1 p.2
  refine ⟨(N + 1) * m, fun B u => ?_⟩
  obtain ⟨a₁, a1, t⟩ := K.algebraicIndependentEqZero u
  obtain ⟨κ, padicAlgCl_21, t⟩ := t k₀ χ₀
  refine ⟨_, (hm.hasSum.tsum_fiberwise (QuotientGroup.mk (s := submoduleRatFunc D Γ 𝒳))).summable.mul_left (((κ * κ) ^ (N + 1) * (C * C * R)) ^ m),
    fun a v γ => ?_⟩
  have v1 := (K.grp _ _ a1 v).1
  have v' := (K.grp _ _ v (A.1 _ γ.2)).1
  have v2 := (K.grp _ _ a1 v').1
  obtain ⟨s, w, -, q⟩ := d _ v1
  obtain ⟨s', w', q', -⟩ := d _ v2
  obtain ⟨l, l1, ρ, l2Impl, expLeNorm, logLeMul⟩ := r _ (add_mem (neg_mem w) w')
  have cm : isUnitIffEval D s * idealIdentity ℝ γ.1 = idealIdentity ℝ γ.1 * isUnitIffEval D s := by
    rw [isUnitIffEval, mul_add, add_mul, (A.1 _ γ.2).2.1, (A.1 _ γ.2).2.2.1 s w, mul_one, one_mul]
  have e : idealIdentity ℝ (γ * l).1 = (a₁ * a * isUnitIffEval D s)⁻¹ * (a₁ * (a * idealIdentity ℝ γ.1) * isUnitIffEval D s') * isUnitIffEval D ρ := by
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left (a₁ * a * isUnitIffEval D s) (idealIdentity ℝ (γ * l).1) (K.grp _ _ v1 (K.subgroupEquiv_2 w)).1.1.isUnit,
      Subgroup.coe_mul, idealIdentityIdentity_2, expLeNorm, ← mulMemNonunits_2 (neg_mem w) w', mul_assoc (a₁ * a), ← mul_assoc (isUnitIffEval D s), cm]
    simp only [mul_assoc, ← mul_assoc (isUnitIffEval D s), normIdentityLeAntisymmEq w, one_mul]
  have z := fun a : FlipCondition n ℝ => zero_le_one.trans (oneBound_94 a)
  have e1 := e ▸ (mulLeAdd_9 _ _).trans (mul_le_mul (mulLeAdd_9 _ _) logLeMul (z _) (mul_nonneg (z _) (z _)))
  have intermediateFieldFrame := (z _).trans logLeMul
  have C0 := le_trans (mul_nonneg (z _) (by positivity)) q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hm.subtype _).le_tsum ⟨γ * l, QuotientGroup.mk_mul_of_mem γ l1⟩ fun _ _ =>
    pow_nonneg (inv_nonneg.2 (z _)) _) (by positivity))
  rw [pow_mul, Function.comp_apply, ← mul_pow, t E K.sec _ v, t E K.sec _ v', mul_mul_mul_comm, mul_pow, mul_assoc]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) m
  rw [← div_eq_mul_inv, le_div_iff₀ (one_pos.trans_le (oneBound_94 _)), mul_pow]
  exact (mul_le_mul_of_nonneg_left e1 (by positivity)).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul q q' (mul_nonneg (z _) (by positivity)) C0) intermediateFieldFrame))
theorem CenterInvariant.isFormGt (A : DimCondition D μ₀ Γ) (S : subringInProof_5 E B₀ Λ c) (q : mvPowerSeries_2 D μ₀ k χ f) (i : IsAlgebraicInlIdentityCondition Λ f) (h : Bd E B₀ (2 * c) f) :
    IsForm D μ₀ Γ k χ (fun B => ∑' q : Γ ⧸ Λ, f (matrixGtEval q B)) ∧ ∀ B ∈ submonoidAbsoluteValue D μ₀, Summable fun q : Γ ⧸ Λ => f (matrixGtEval q B) := by
  obtain ⟨u, hu, S⟩ := S
  have o : ∀ q : Γ ⧸ Λ, ArithmeticActionCondition_2 D μ₀ (idealIdentity ℝ q.out.1) := fun q => A.1 _ q.out.2
  replace S : ∀ a, ArithmeticActionCondition_2 D μ₀ a → ∀ q : Γ ⧸ Λ, (‖E (valuationStrictBound (matrixInProof_12 a) B₀)‖ * ‖E (valuationStrictBound (matrixInProof_12 (a * idealIdentity ℝ q.out.1)) B₀)‖) ^ c ≤ u q :=
    fun a v q => by simpa only [QuotientGroup.out_eq'] using S a v q.out
  obtain ⟨C, C0, h1⟩ := K.mono h (p' := c) (by omega)
  have measurableGtMvPolynomial : ∀ {B a s g} {κ r : ℝ}, ElimInrCondition_2 B₀ B a s g → ‖eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k ≤ κ → 0 < r → r ≤ ‖E (valuationStrictBound (matrixInProof_12 a) B₀)‖ →
      ∀ q : Γ ⧸ Λ, ‖f (matrixGtEval q B)‖ ≤ κ * (C * (u q / r ^ c)) := fun {B a s g κ r} P v tendstoGtAtTop w t => by
    rw [matrixGtEval, K.val P q (o t)]
    refine mul_le_mul v ((h1 _ (K.grp _ _ P.1 (o t)).1).trans (mul_le_mul_of_nonneg_left ?_ C0)) (norm_nonneg _) (le_trans (by positivity) v)
    rw [zpow_natCast, le_div_iff₀' (by positivity), ← mul_pow]
    exact le_trans (by gcongr) (S a P.1 t)
  have injectiveIdentity : ∀ κ r : ℝ, Summable fun q => κ * (C * (u q / r ^ c)) := fun κ r => ((hu.div_const _).mul_left _).mul_left _
  have wt : ∀ B ∈ submonoidAbsoluteValue D μ₀, ∀ g : FlipCondition _ ℂ, g.det ≠ 0 → (∑' t : Γ ⧸ Λ, f (matrixGtEval t (lamBinEntropy B g))) * g.det ^ k = ∑' t : Γ ⧸ Λ, f (matrixGtEval t B) :=
    fun B m g d => tsum_mul_right.symm.trans (tsum_congr fun t => by rw [matrixGtEval, matrixMulAssocEq, q.wt _ (matrixMembership_17 (o t) m) g d, matrixGtEval])
  have F : mvPowerSeries_2 D μ₀ k χ fun B => ∑' q : Γ ⧸ Λ, f (matrixGtEval q B) := ⟨?_, wt, fun s v B m => (tsum_congr fun t => by
    rw [matrixGtEval, mulIdentity_18, ← matrixIdentity_359 (o t) v, ← mulIdentity_18, q.index s v _ (matrixMembership_17 (o t) m), matrixGtEval]).trans tsum_mul_left⟩
  · have lieLeNorm : ∀ δ : Γ, ∀ B ∈ submonoidAbsoluteValue D μ₀, ∑' t : Γ ⧸ Λ, f (matrixGtEval t (valuationStrictBound (matrixInProof_12 (idealIdentity ℝ δ.1)) B)) = ∑' t : Γ ⧸ Λ, f (matrixGtEval t B) := fun δ B m =>
      (tsum_congr fun t => by
        rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, i.matrixGtEval A m, smul_eq_mul, Subgroup.coe_mul, idealIdentityIdentity_2, matrixIdentity_185, ← mulIdentity_18, matrixGtEval]
        ).trans ((MulAction.toPerm δ).tsum_eq fun t : Γ ⧸ Λ => f (matrixGtEval t B))
    refine ⟨⟨F.holo, fun μ B m => wt B ⟨μ, m⟩, fun γ v μ B m => by rw [← lieLeNorm ⟨γ, v⟩ B ⟨μ, m⟩, idealIdentityIdentity_8]; rfl,
      fun s v μ B m => F.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun B m => ?_⟩
    · obtain ⟨a₁, a1, t⟩ := K.algebraicIndependentEqZero ⟨μ, m⟩
      obtain ⟨κ, padicAlgCl_21, t⟩ := t k χ
      obtain ⟨C', C1, h2⟩ := h
      obtain ⟨Z, -, z⟩ := K.mono (f := E) (p := 1) (p' := 0) ⟨1, zero_le_one, fun _ _ => by simp⟩ zero_le_one
      refine ⟨κ * ∑' t, C' * (2 ^ c * u t), fun b v => (t _ F b v).trans_le (mul_le_mul_of_nonneg_left ?_ padicAlgCl_21.le)⟩
      have v := (K.grp _ _ a1 v).1
      generalize a₁ * b = a at v
      have v' := fun γ : Γ => (K.grp _ _ v (A.1 _ γ.2)).1
      have bbImpl : BddAbove (range fun γ : Γ => ‖E (valuationStrictBound (matrixInProof_12 (a * idealIdentity ℝ γ.1)) B₀)‖) := ⟨Z, forall_mem_range.2 fun γ => by simpa using z _ (v' γ)⟩
      obtain ⟨δ, hδ⟩ := exists_lt_of_lt_ciSup (half_lt_self ((K.epImpl K.fr (v' 1)).trans_le (le_ciSup bbImpl 1)))
      rw [← lieLeNorm δ _ (matrixMembership_17 v K.fr)]
      refine tsum_of_norm_bounded ((hu.mul_left _).mul_left _).hasSum fun t => ?_
      have := le_ciSup bbImpl (δ * t.out)
      rw [Subgroup.coe_mul, idealIdentityIdentity_2, ← mul_assoc] at this
      rw [matrixGtEval, mulIdentity_18 (matrixInProof_12 a), ← matrixIdentity_185, mulIdentity_18, ← matrixIdentity_185]
      refine (h2 _ (K.grp _ _ (v' δ) (o t)).1).trans (mul_le_mul_of_nonneg_left (le_trans ?_
        (mul_le_mul_of_nonneg_left (S _ (v' δ) t) (by positivity))) C1)
      rw [_root_.zpow_mul, zpow_natCast, ← mul_pow, zpow_two, ← mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) c
    · obtain ⟨a, s, g, P⟩ := K.aIdentity m
      exact (injectiveIdentity _ _).of_norm_bounded (measurableGtMvPolynomial P le_rfl (K.epImpl K.fr P.1) le_rfl)
  obtain ⟨Ω, fb, w, d, op, afImpl, mp, l, l'⟩ := K.loc
  have analyticAtGtPolynomial : ∀ x ∈ Ω, AnalyticAt ℂ (fun y => ∑' t : Γ ⧸ Λ, f (matrixGtEval t (fb y))) x := fun x m => by
    obtain ⟨R, r⟩ := l' x m
    have b : ∀ χ k, ∃ κ : ℝ, 0 < κ ∧ ∀ (s : MatrixMvPolynomialCondition n ℂ) (δ : ℂ), ‖s‖ ≤ R → ‖δ‖ ≤ R → ‖eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s)‖ * ‖δ‖ ^ k ≤ κ := fun χ k =>
      (cBound_23 (φ := fun p : MatrixMvPolynomialCondition n ℂ × ℂ => ‖eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ p.1)‖ * ‖p.2‖ ^ k) (by unfold eeImpl dotProduct; fun_prop) R).imp fun κ v =>
        ⟨v.1, fun s δ a b => v.2 (s, δ) (max_le a b)⟩
    obtain ⟨κ, -, b1Impl⟩ := b χ k
    obtain ⟨infinitePlaceInProof, padicAlgCl_21, b2Impl⟩ := b χ₀ k₀
    have e0 := norm_pos_iff.2 (K.ne _ (mp m))
    have ev := ((K.sec.holo.continuousOn.comp (fun y _ => (afImpl y).continuousAt.continuousWithinAt) mp).continuousAt
      (op.mem_nhds m)).norm.eventually_const_lt (half_lt_self e0)
    refine SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.analyticAtGtSum (fun t => ((q.holo.comp (fun y _ => ((analyticAtGt_8 _ _).comp (afImpl y)).analyticWithinAt) fun y v =>
      matrixMembership_17 (o t) (mp v)).differentiableOn.mono fun y v => v.1)) (inter_mem (op.mem_nhds m) (r.and ev)) (injectiveIdentity κ (‖E (fb x)‖ / 2 / infinitePlaceInProof))
      fun t y ⟨_, ⟨a, s, g, P, p1, p2⟩, v⟩ => measurableGtMvPolynomial P (b1Impl _ _ p1 p2) (by positivity) ?_ t
    have := K.val P K.sec K.ackMembership
    rw [matrixEqOne_18, nIdentity_2, mul_one] at this
    exact (div_le_iff₀' padicAlgCl_21).2 (v.le.trans (this.trans_le (mul_le_mul_of_nonneg_right (b2Impl _ _ p1 p2) (norm_nonneg _))))
  refine AnalyticOn.congr (f := fun B => (∑' t : Γ ⧸ Λ, f (matrixGtEval t (fb (w B)))) / (d B).det ^ k) (fun B m => ?_) fun B m => ?_
  · obtain ⟨l1, l2Impl, expLeNorm, logLeMul, -⟩ := l B m
    exact (((analyticAtGtPolynomial _ expLeNorm).comp l1).div (l2Impl.pow k) (pow_ne_zero _ logLeMul)).analyticWithinAt
  · obtain ⟨-, -, expLeNorm, logLeMul, addBound_3⟩ := l B m
    exact eq_div_of_mul_eq (pow_ne_zero _ logLeMul) (by rw [← wt _ (mp expLeNorm) _ logLeMul, ← addBound_3])
theorem CenterInvariant.powerSeriesEqTeichmuller (A : DimCondition D μ₀ Γ) (S : subringInProof_5 E B₀ Λ c) (h : f ∈ submoduleInProof_152 E B₀ Λ (2 * c) k χ) :
    ∃ F ∈ toAffinePoint_9 D μ₀ Γ k χ, ∀ B ∈ submonoidAbsoluteValue D μ₀, HasSum (fun q : Γ ⧸ Λ => f (matrixGtEval q B)) (F B) := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨χ', q, a, i, b⟩ := h
    exact ⟨_, Submodule.subset_span ⟨χ', (K.isFormGt A S q i b).1, a⟩, fun B m => ((K.isFormGt A S q i b).2 B m).hasSum⟩
  | zero => exact ⟨0, zero_mem _, fun _ _ => hasSum_zero⟩
  | add f f' _ _ h h' =>
    obtain ⟨F, u, v⟩ := h
    obtain ⟨F', u', v'⟩ := h'
    exact ⟨_, add_mem u u', fun B m => (v B m).add (v' B m)⟩
  | smul z f _ h =>
    obtain ⟨F, u, v⟩ := h
    exact ⟨_, Submodule.smul_mem _ z u, fun B m => (v B m).mul_left z⟩
theorem CenterInvariant.intermediateFieldEqTop_5 (h : f ∈ submoduleInProof_152 E B₀ Λ p k χ) (h' : f' ∈ submoduleInProof_152 E B₀ Λ p' k' χ') : f * f' ∈ submoduleInProof_152 E B₀ Λ (p + p') (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a, i, C, C0, b⟩, f', ⟨ψ', q', a', i', C', C1, b'⟩, rfl⟩
  refine ⟨_, q.mul q', fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v],
    fun γ v B m => congrArg₂ (· * ·) (i γ v B m) (i' γ v B m), C * C', by positivity, fun t v => ?_⟩
  rw [zpow_add₀ (K.epImpl K.fr v).ne', mul_mul_mul_comm]
  exact (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) (by positivity))
theorem CenterInvariant.monoPowLePowLeft (h : f ∈ submoduleInProof_152 E B₀ Λ p k χ) (u : p' ≤ p) : f ∈ submoduleInProof_152 E B₀ Λ p' k χ :=
  Submodule.span_mono (by rintro _ ⟨ψ, q, a, i, b⟩; exact ⟨ψ, q, a, i, K.mono b u⟩) h
theorem CenterInvariant.arithmeticActionEqY : 1 ∈ submoduleInProof_152 E B₀ Λ 0 0 0 :=
  Submodule.subset_span ⟨0, .c 1, fun _ _ => rfl, fun _ _ _ _ => rfl, 1, zero_le_one, fun _ _ => by simp⟩
theorem CenterInvariant.powMemSubmodule_12 (h : f ∈ submoduleInProof_152 E B₀ Λ p k χ) (j : ℕ) : f ^ j ∈ submoduleInProof_152 E B₀ Λ (j * p) (j * k) (j • χ) := by
  induction j with
  | zero => simpa using K.arithmeticActionEqY
  | succ j ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul, succ_nsmul] using K.intermediateFieldEqTop_5 ih h
theorem CenterInvariant.fMemSubmodule_11 (h : AlgebraicNumbersMatrixIntermediate B₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) (v : ValuationAlgebraMapCondition D χ χ') :
    ∀ᶠ m : ℕ in atTop, f ∈ submoduleInProof_152 E B₀ (submoduleRatFunc D Γ 𝒳) (-m) k χ' := (K.valuationLePow h).mono fun _ w => Submodule.subset_span ⟨χ, h.1, v, h.1.fderivIdentity u, w⟩
theorem CenterInvariant.inlInProof_2 (u : χ₀ ∈ 𝒳) (h : f ∈ submoduleInProof_152 E B₀ (submoduleRatFunc D Γ 𝒳) p k χ) {m : ℕ} (v : 2 * c ≤ p + m) (j : ℕ) :
    (f * E ^ m) ^ (j + 1) ∈ submoduleInProof_152 E B₀ (submoduleRatFunc D Γ 𝒳) (2 * c) ((j + 1) * (k + m * k₀)) ((j + 1) • (χ + m • χ₀)) :=
  K.monoPowLePowLeft (K.powMemSubmodule_12 (K.intermediateFieldEqTop_5 h (K.powMemSubmodule_12 (p := 1) (Submodule.subset_span ⟨χ₀, K.sec, fun _ _ => rfl, K.sec.fderivIdentity (AddSubmonoid.subset_closure u),
    1, zero_le_one, fun _ _ => by simp⟩) m)) _) (by push_cast; nlinarith)
theorem CenterInvariant.subInProof_82 (h : f ∈ submoduleInProof_152 E B₀ Λ p k χ) (m : B ∈ submonoidAbsoluteValue D μ₀) : IsAlgebraicInlIdentityCondition Λ f ∧ Bd E B p f := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨ψ, q, -, i, C, C0, b⟩ := h
    obtain ⟨a, a1, t⟩ := K.algebraicIndependentEqZero m
    obtain ⟨κ, padicAlgCl_21, t1⟩ := t k ψ
    obtain ⟨κ', realInProof_50, t2⟩ := t k₀ χ₀
    refine ⟨i, κ * C / κ' ^ p, by positivity, fun z v => ?_⟩
    rw [t1 f q z v, t2 E K.sec z v, mul_zpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (b _ (K.grp _ _ a1 v).1) padicAlgCl_21.le
  | zero => exact ⟨fun _ _ _ _ => rfl, 0, le_rfl, fun _ _ => by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨i, C, C0, b⟩ := h
    obtain ⟨i', C', C1, b'⟩ := h'
    exact ⟨fun γ v B m => congrArg₂ (· + ·) (i γ v B m) (i' γ v B m), C + C', by positivity, fun z v =>
      (norm_add_le _ _).trans ((add_le_add (b z v) (b' z v)).trans_eq (add_mul _ _ _).symm)⟩
  | smul z f _ h =>
    obtain ⟨i, C, C0, b⟩ := h
    exact ⟨fun γ v B m => congrArg (z * ·) (i γ v B m), ‖z‖ * C, by positivity, fun t v =>
      (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (b t v) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩
variable (A : DimCondition D μ₀ Γ)
include A
omit K in
theorem idealIdentityIdentity_10 (y : IsFrame D μ₀ μ B) (q : Γ ⧸ Λ) : ∃ μ', IsFrame D μ₀ μ' (matrixGtEval q B) ∧ μ = idealIdentity ℂ q.out.1 *ᵥ μ' ∧ μ' = idealIdentity ℂ q.out.1⁻¹ *ᵥ μ := by
  obtain ⟨μ', e, v⟩ := castInProof_14 (a := idealIdentity ℝ q.out.1) (A.1 _ q.out.2) y
  rw [idealIdentityIdentity_8] at e
  exact ⟨μ', v, e, by rw [e, mulVec_mulVec, (idealIdentityIdentity _).2, one_mulVec]⟩
theorem CenterInvariant.nontrivialTensorProduct {W} (h : SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (castGtDet D μ₀) W) (e : OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) W = W) :
    SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ) W := by
  refine SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.2 ⟨(SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.1 h).1, fun μ u z => ?_⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, b2Impl, b3Impl⟩ := (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.1 h).2 μ u z
  obtain ⟨B, y⟩ := K.ex μ u
  replace b2Impl := mt (q μ B y).2 b2Impl
  obtain ⟨χ₁, o⟩ := Finset.nonempty_of_sum_ne_zero b2Impl
  obtain ⟨c, S⟩ := K.smImpl A (σ.finite_toSet.insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := ((σ.eventually_all).2 fun χ v => K.fMemSubmodule_11 (Γ := Γ) (𝒳 := insert χ₀ σ) ⟨indexIsForm (p χ v).1, (p χ v).1.matrixEqFinitePlace μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr v)) ((p χ v).2 χ₁ o)).exists
  have G := K.inlInProof_2 (c := c) (m := 2 * c + m) (mem_insert _ _) (sum_mem g) (by omega)
  choose Φ a1 a2 using fun j => K.powerSeriesEqTeichmuller A (S _ K.fr) (G j)
  obtain ⟨j, ne⟩ : ∃ j, Φ j B ≠ 0 := by_contra fun c => by
    have := valueEqZero_191 (z' := fun i : Empty => i.elim) (by simpa only [zero_add, pow_one] using (a2 0 B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.subInProof_82 (G 0) K.fr).1.matrixGtEval A ⟨μ, y⟩ 1
    rw [zero_add, pow_one, this, Subgroup.coe_one, idealIdentityEqOne, matrixEqOne_18, nIdentity_2, Pi.mul_apply, Finset.sum_apply] at i
    exact mul_ne_zero b2Impl (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  obtain ⟨Ψ, c1, c2⟩ := K.formsImpl (a1 j)
  refine ⟨Ψ, c1, mt (c2 μ B y).1 ne, fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := K.ex μ' ((SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.1 h).1 u')
  refine (c2 μ' B' y').2 ((a2 j B' ⟨μ', y'⟩).tsum_eq.symm.trans ((tsum_congr fun t => ?_).trans tsum_zero))
  obtain ⟨μ'', v, -, w⟩ := idealIdentityIdentity_10 A y' t
  rw [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply, (q _ _ v).1 (b3Impl _ (e.le ⟨μ', u', _, inv_mem t.out.2, 0, zero_mem _, by
    rw [valueEqZero, add_zero, mul_one]; exact w⟩)), zero_mul, zero_pow j.succ_ne_zero]
theorem CenterInvariant.aevalElim : ∃ 𝒳 : Set (MatrixMvPolynomialCondition n ℚ), 𝒳.Finite ∧ χ₀ ∈ 𝒳 ∧ ∀ μ μ' B B', IsFrame D μ₀ μ B → IsFrame D μ₀ μ' B' → ¬ Eqv D Γ μ' μ →
    ∃ p χ h R, h ∈ submoduleInProof_152 E B₀ (submoduleRatFunc D Γ 𝒳) p 0 χ ∧ R ∈ submoduleInProof_152 E B₀ (submoduleRatFunc D Γ 𝒳) p 0 χ ∧ h B ≠ 0 ∧ h B' = 0 ∧ rootsInProof R := by
  obtain ⟨M, M0, weierstrassPIdentity⟩ := K.weierstrassPIdentity A
  obtain ⟨l, hl⟩ := D.u.subtype.exists_leftInverse_of_injective D.u.ker_subtype
  obtain ⟨π, isUnitInProof_122, hVNotMem⟩ : ∃ π : FlipCondition n ℚ, (∀ x, π *ᵥ x ∈ D.u) ∧ ∀ x ∈ D.u, π *ᵥ x = x := ⟨LinearMap.toMatrix' (D.u.subtype ∘ₗ l), fun x => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact (l x).2, fun x v => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact congrArg Subtype.val (LinearMap.congr_fun hl ⟨x, v⟩)⟩
  refine ⟨insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j), (finite_range _).insert _, mem_insert _ _, fun μ μ' B B' y y' ne => ?_⟩
  by_cases e : ∀ s ∈ G D ℂ 2, μ ≠ isUnitIffEval D s *ᵥ μ'
  · obtain ⟨f, f1, f2⟩ := K.sep μ μ' B B' y y' e
    obtain ⟨m, g⟩ := (K.fMemSubmodule_11 (Γ := Γ) f1 (zero_mem _) fun _ _ => rfl).exists
    have o := K.monoPowLePowLeft (K.arithmeticActionEqY (Λ := submoduleRatFunc D Γ (insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j)))) (p' := -m) (by omega)
    exact ⟨_, _, f - f B' • 1, 1, sub_mem g (Submodule.smul_mem _ _ o), o, by simpa [sub_eq_zero] using f2, by simp, fun _ _ => one_ne_zero⟩
  push Not at e
  obtain ⟨s, u, rfl⟩ := e
  obtain ⟨i, hi⟩ : ∃ i, eeImpl (ofRealIdentity_3 ℂ (fun j => ((M : ℚ)⁻¹ • (1 - π)) i j) ⬝ᵥ s) ≠ 1 := by_contra fun c => by
    push Not at c
    choose z hz using fun i => exp_eq_one_iff.1 (c i)
    have u' : mvPolynomialInProof_5 ℂ π *ᵥ s ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ)) := submoduleIff_3.2 fun φ => castHomIdentity_2 φ π s ▸ isUnitInProof_122 _
    have e : comapIdentity ((M : ℝ) • isAdicCompleteIdeal (zeroLocusGt z)) + mvPolynomialInProof_5 ℂ π *ᵥ s = s := funext fun i => by
      have := mul_left_cancel₀ two_pi_I_ne_zero ((hz i).trans (mul_comm _ _))
      have M1Impl : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
      simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt, ← this, ofRealIdentity_3, dotProduct, mulVec, mvPolynomialInProof_5, one_apply, apply_ite (Rat.cast : ℚ → ℂ), mul_assoc, ← Finset.mul_sum,
        sub_mul, M1Impl]
    have m : comapIdentity ((M : ℝ) • isAdicCompleteIdeal (zeroLocusGt z)) ∈ G D ℂ 2 := eq_sub_of_add_eq e ▸ sub_mem u (sMembership_4 u')
    obtain ⟨γ, g1, g2⟩ := weierstrassPIdentity z (((G D ℝ 2).smul_mem_iff (Nat.cast_ne_zero.2 M0.ne')).1 (funext fun i => ofReal_injective (by
      have := congrFun (iffSubmoduleMemIInf.1 m) i
      rw [← mapMatrixIdentity_15 ofRealHom, show ofRealHom.mapMatrix _ *ᵥ _ = _ from (comapIdentityEqOfReal _ _).symm] at this
      exact this.trans (by simp [comapIdentity]))))
    exact ne ⟨γ, g1, _, u', by rw [show γ.1.map _ = _ from (idealIdentityIdentity_8 γ).symm, g2, matrixEqComapIdentity_2, ← isUnitIffEval, mulMemNonunits_2 m (sMembership_4 u'), e]⟩
  obtain ⟨m, f, f', f1, f2, n1, n2Impl⟩ := K.ind fun j => ((M : ℚ)⁻¹ • (1 - π)) i j
  have c0 := AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j))) m
  obtain ⟨p, g1, g2⟩ := ((K.fMemSubmodule_11 (Γ := Γ) (χ' := m • χ₀) f1 (add_mem (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) c0) fun x v => by
    rw [add_dotProduct, add_eq_right]
    show (((M : ℚ)⁻¹ • (1 - π)) *ᵥ x) i = 0
    rw [smul_mulVec, sub_mulVec, one_mulVec, hVNotMem x v, sub_self, smul_zero]; rfl).and (K.fMemSubmodule_11 f2 c0 fun _ _ => rfl)).exists
  have z := matrixMulAssoc_2 (addMulVecOneMulVec u) (detNeZero_10 u) y'.1 y
  obtain ⟨g, d, rfl⟩ := K.two _ _ _ z y'
  have w1Impl := (f1.1.wt _ ⟨_, z⟩ g d).trans (f1.1.index s u B ⟨_, y⟩)
  have w2Impl := (f2.1.wt _ ⟨_, z⟩ g d).trans (f2.1.index s u B ⟨_, y⟩)
  rw [pow_zero, mul_one] at w1Impl w2Impl
  refine ⟨_, _, f' _ • f - f _ • f', f', sub_mem (Submodule.smul_mem _ _ g1) (Submodule.smul_mem _ _ g2), g2, fun c => hi ?_,
    sub_eq_zero.2 (mul_comm _ _), n2Impl⟩
  rw [w1Impl, w2Impl, addIdentity_387, add_dotProduct, singleIdentity_9] at c
  refine mul_right_cancel₀ (mul_ne_zero (inrNeZero (ofRealIdentity_3 ℂ (m • χ₀) ⬝ᵥ s)) (mul_ne_zero (n1 B ⟨_, y⟩) (n2Impl B ⟨_, y⟩))) ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at c
  linear_combination -c
theorem CenterInvariant.top (m : B ∈ submonoidAbsoluteValue D μ₀) (S : subringInProof_5 E B Λ c) : (∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (matrixGtEval q B)‖}.Finite) ∧
    ∃ q₀ : Γ ⧸ Λ, ∀ q : Γ ⧸ Λ, ‖E (matrixGtEval q B)‖ ≤ ‖E (matrixGtEval q₀ B)‖ := by
  obtain ⟨u, hu, S⟩ := S
  have e := K.epImpl m K.ackMembership
  have f : ∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (matrixGtEval q B)‖}.Finite := fun r tendstoGtAtTop =>
    (subsetTendstoCofiniteZeroLe hu (r := (‖E (valuationStrictBound (matrixInProof_12 1) B)‖ * r) ^ c) (by positivity)).subset fun q v => by
      have := S 1 K.ackMembership q.out
      rw [one_mul, QuotientGroup.out_eq'] at this
      exact le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v e.le) c) this
  obtain ⟨q, q1Impl, q2Impl⟩ := exists_max_image _ (fun q : Γ ⧸ Λ => ‖E (matrixGtEval q B)‖) (f ‖E (matrixGtEval ((1 : Γ) : Γ ⧸ Λ) B)‖ (K.epImpl m (A.1 _ (Subtype.prop _))))
    ⟨(1 : Γ), le_refl ‖E (matrixGtEval _ B)‖⟩
  exact ⟨f, q, fun t => (le_total _ _).elim (q2Impl t) fun v => v.trans q1Impl⟩
omit K in
theorem existsEqv_3 (y : IsFrame D μ₀ μ B) (y' : IsFrame D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) (q q' : Γ ⧸ Λ) :
    ∃ ν ν', IsFrame D μ₀ ν (matrixGtEval q B) ∧ IsFrame D μ₀ ν' (matrixGtEval q' B') ∧ ¬ Eqv D Γ ν' ν := by
  obtain ⟨ν, v, e, -⟩ := idealIdentityIdentity_10 A y q
  obtain ⟨ν', v', -, e'⟩ := idealIdentityIdentity_10 A y' q'
  refine ⟨ν, ν', v, v', fun ⟨γ, g, s, u, w⟩ => ne ⟨_, mul_mem (mul_mem q.out.2 g) (inv_mem q'.out.2), s, u, ?_⟩⟩
  have := matrixIdentity_359 (a := idealIdentity ℝ q'.out.1⁻¹) (A.1 _ (inv_mem q'.out.2)) (sMembership_4 u)
  rw [idealIdentityIdentity_8, isUnitIffEval] at this
  show μ = (idealIdentity ℂ (q.out.1 * γ * q'.out.1⁻¹) * _) *ᵥ μ'
  rw [idealIdentityIdentity_2, idealIdentityIdentity_2, mul_assoc, this, e, w, e']
  simp only [mulVec_mulVec, mul_assoc]
omit A in
theorem CenterInvariant.inlMemInr {ι : Type} {T : Set ι} (t : T.Finite) {β : ι → FrameMatrix D μ₀} (h : ∀ i, ∃ p χ h R, h ∈ submoduleInProof_152 E B₀ Λ p 0 χ ∧ R ∈ submoduleInProof_152 E B₀ Λ p 0 χ ∧
    h B ≠ 0 ∧ h (β i) = 0 ∧ rootsInProof R) : ∃ p χ h R, h ∈ submoduleInProof_152 E B₀ Λ p 0 χ ∧ R ∈ submoduleInProof_152 E B₀ Λ p 0 χ ∧ h B ≠ 0 ∧ (∀ i ∈ T, h (β i) = 0) ∧ rootsInProof R := by
  induction T, t using Set.Finite.induction_on with
  | empty => exact ⟨0, 0, 1, 1, K.arithmeticActionEqY, K.arithmeticActionEqY, one_ne_zero, fun _ v => v.elim, fun _ _ => one_ne_zero⟩
  | @insert i T _ _ ih =>
    obtain ⟨p, χ, f, R, h1, r1, h2, h3, r2⟩ := ih
    obtain ⟨p', χ', f', R', h1Impl, hOfRealEqDet, h2', h3Impl, hOfRealEqDet_2⟩ := h i
    have a := And.intro (K.intermediateFieldEqTop_5 h1 h1Impl) (K.intermediateFieldEqTop_5 r1 hOfRealEqDet)
    rw [Nat.add_zero] at a
    exact ⟨_, _, _, _, a.1, a.2, mul_ne_zero h2 h2', forall_mem_insert.2 ⟨mul_eq_zero_of_right _ h3Impl, fun q v =>
      mul_eq_zero_of_left (h3 q v) _⟩, fun B m => mul_ne_zero (r2 B m) (hOfRealEqDet_2 B m)⟩
theorem CenterInvariant.existsAevalElimTop (y : IsFrame D μ₀ μ B) (y' : IsFrame D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) :
    ∃ k χ, ∃ F ∈ toAffinePoint_9 D μ₀ Γ k χ, F B ≠ 0 ∧ F B' = 0 := by
  obtain ⟨𝒳, x1, x2Impl, kl⟩ := K.aevalElim A
  obtain ⟨c, S⟩ := K.smImpl A x1
  obtain ⟨-, q₁, t₁⟩ := K.top A ⟨μ, y⟩ (S B ⟨μ, y⟩)
  have o : ∀ q : Γ ⧸ submoduleRatFunc D Γ 𝒳, ArithmeticActionCondition_2 D μ₀ (idealIdentity ℝ q.out.1) := fun q => A.1 _ q.out.2
  have n : ∀ B ∈ submonoidAbsoluteValue D μ₀, ∀ q : Γ ⧸ submoduleRatFunc D Γ 𝒳, E (matrixGtEval q B) ≠ 0 := fun B m q => K.ne _ (matrixMembership_17 (o q) m)
  obtain ⟨p, χ, h, R, h1, r1, h2, h3, r2⟩ := K.inlMemInr (β := fun q => matrixGtEval q B') ((K.top A ⟨μ', y'⟩ (S B' ⟨μ', y'⟩)).1 _
    (half_pos (norm_pos_iff.2 (n _ ⟨_, y'⟩ q₁)))) fun q => let ⟨ν, ν', v, v', w⟩ := existsEqv_3 A y y' ne q₁ q; kl ν ν' _ _ v v' w
  obtain ⟨P, hP⟩ : ∃ P : ℕ, -(P : ℤ) ≤ p := ⟨p.natAbs, by omega⟩
  obtain ⟨C₁, c₁, b₁⟩ := (K.subInProof_82 (K.monoPowLePowLeft r1 hP) ⟨μ, y⟩).2
  obtain ⟨C₂, c₂, b₂⟩ := (K.subInProof_82 (K.monoPowLePowLeft h1 hP) ⟨μ', y'⟩).2
  obtain ⟨r, addBound, zMod_4⟩ := ((normStrictBound_2 (x := fun t => R (matrixGtEval t B)) (x' := R (matrixGtEval q₁ B')) c₁ c₂ (n _ ⟨_, y⟩) (n _ ⟨_, y'⟩) t₁ (fun t => b₁ _ (o t))
    (fun t => b₂ _ (o t)) h3 (r2 _ (matrixMembership_17 (o _) ⟨_, y'⟩)) h2).and (eventually_ge_atTop (2 * c))).exists
  choose Φ a1 a2 using fun j => K.powerSeriesEqTeichmuller A (S _ K.fr) (K.inlInProof_2 (m := P + r) x2Impl r1 (by omega) j)
  choose Ψ b1Impl b2Impl using fun j => K.powerSeriesEqTeichmuller A (S _ K.fr) (K.inlInProof_2 (m := P + r) x2Impl h1 (by omega) j)
  simp only [Pi.pow_apply, Pi.mul_apply] at a2 b2Impl
  obtain ⟨j, w⟩ := mulNeZero_2 (fun j => a2 j B ⟨_, y⟩) (fun j => a2 j B' ⟨_, y'⟩) (fun j => b2Impl j B ⟨_, y⟩) (fun j => b2Impl j B' ⟨_, y'⟩) addBound
  exact ⟨_, _, Φ j B' • Ψ j - Ψ j B' • Φ j, sub_mem (Submodule.smul_mem _ _ (b1Impl j)) (Submodule.smul_mem _ _ (a1 j)), w,
    sub_eq_zero.2 (mul_comm _ _)⟩
omit K A in
theorem mulMemAdd_16 (h : f ∈ toAffinePoint_9 D μ₀ Γ k χ) (h' : f' ∈ toAffinePoint_9 D μ₀ Γ k' χ') : f * f' ∈ toAffinePoint_9 D μ₀ Γ (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a⟩, f', ⟨ψ', q', a'⟩, rfl⟩
  have := (indexIsForm (indexBdd q)).mul (indexIsForm (indexBdd q'))
  refine ⟨_, ⟨this.holo, fun μ B m => this.wt B ⟨μ, m⟩, fun γ v μ B m => congrArg₂ (· * ·) (q.inv γ v μ B m) (q'.inv γ v μ B m),
    fun s v μ B m => this.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v]⟩
  obtain ⟨C, b⟩ := q.bdd μ B m
  obtain ⟨C', b'⟩ := q'.bdd μ B m
  exact ⟨C * C', fun t v => (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) ((norm_nonneg _).trans (b t v)))⟩
theorem CenterInvariant.iffClosedForms : (∀ W, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ) W ↔ SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (castGtDet D μ₀) W ∧ OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) W = W) ∧
    ∀ μ ∈ hermitianDomain D μ₀, ∀ T ⊆ hermitianDomain D μ₀, T.Finite → μ ∉ OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) T → ∃ F ∈ forms D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0 := by
  refine ⟨fun W => ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, K.isGaloisLeFinrank A h⟩, fun h => K.nontrivialTensorProduct A h.1 h.2⟩, fun μ u T t1 t2 ne => ?_⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨indexBdd (p χ o).1, (p χ o).2⟩, q⟩
  choose! β y using K.ex
  obtain ⟨k, χ, F, a1, a2, a3⟩ : ∃ k χ, ∃ F ∈ toAffinePoint_9 D μ₀ Γ k χ, F (β μ) ≠ 0 ∧ ∀ t ∈ T, F (β t) = 0 := by
    refine t2.induction_on_subset _ ⟨0, 0, 1, Submodule.subset_span ⟨0, ⟨analyticOn_const, fun μ B m => (mvPowerSeries_2.c 1).wt B ⟨μ, m⟩,
      fun _ _ _ _ _ => rfl, fun s v μ B m => (mvPowerSeries_2.c 1).index s v B ⟨μ, m⟩, fun _ _ _ => ⟨1, fun _ _ => norm_one.le⟩⟩, fun _ _ => rfl⟩,
      one_ne_zero, fun _ v => v.elim⟩ ?_
    rintro t S v - - ⟨k, χ, F, a1, a2, a3⟩
    obtain ⟨k', χ', F', b1Impl, b2Impl, b3Impl⟩ := K.existsAevalElimTop A (y μ u) (y t (t1 v)) fun w => ne ⟨t, v, w⟩
    exact ⟨_, _, _, mulMemAdd_16 a1 b1Impl, mul_ne_zero a2 b2Impl, forall_mem_insert.2 ⟨mul_eq_zero_of_right _ b3Impl, fun q w => mul_eq_zero_of_left (a3 q w) _⟩⟩
  obtain ⟨Ψ, c1, c2⟩ := K.formsImpl a1
  exact ⟨Ψ, c1, mt (c2 μ _ (y μ u)).1 a2, fun t v => (c2 t _ (y t (t1 v))).2 (a3 t v)⟩
end MixedShimura.SeparatingForms
