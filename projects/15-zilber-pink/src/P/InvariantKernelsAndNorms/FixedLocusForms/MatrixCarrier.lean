import Mathlib
import P.InvariantKernelsAndNorms.FixedLocusForms.SubringMatrixCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix Complex
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2

theorem matrixEqOne_100 {m : ℕ} : matrixInProof_6 (1 : FlipCondition m ℚ) = 1 := by
  unfold matrixInProof_6; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem matrixIff_38 {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} : y ∈ subgroupRingAut D (matrixInProof_6 1) ↔ y ∈ D.X := by
  simp [subgroupRingAut, matrixEqOne_100]

theorem yMembership_18 {D : Dt} {l : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ subgroupRingAut D (matrixInProof_6 l)) : y ∈ D.X := by
  simp only [subgroupRingAut, Set.mem_setOf_eq] at h; exact h.1

theorem valueNonneg_425 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ cardEqT D y := by
  unfold AutomorphicForms.cardEqT; exact norm_nonneg _

theorem valueNonneg_287 (D : Dt) (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ idealEqLog D k f y := by
  unfold idealEqLog; positivity

theorem valueEqZero_1390 (D : Dt) (k : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : idealEqLog D k 0 y = 0 := by
  unfold idealEqLog; simp

theorem subLeAdd_22 (D : Dt) (k : ℕ) (f g : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) :
    idealEqLog D k (f - g) y ≤ idealEqLog D k f y + idealEqLog D k g y := by
  unfold idealEqLog; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem addBound_537 (D : Dt) (k : ℕ) (f g : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) :
    idealEqLog D k (f + g) y ≤ idealEqLog D k f y + idealEqLog D k g y := by
  unfold idealEqLog; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem normIdentity_43 (D : Dt) (k : ℕ) (c : ℂ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) :
    idealEqLog D k (c • f) y = ‖c‖ * idealEqLog D k f y := by
  unfold idealEqLog; rw [Pi.smul_apply, norm_smul]; ring

theorem addEqMul_31 (D : Dt) (a b : ℕ) (f g : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) :
    idealEqLog D (a + b) (f * g) y = idealEqLog D a f y * idealEqLog D b g y := by
  unfold idealEqLog
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (valueNonneg_425 D y) a)]; ring

theorem unfoldAddApply {D : Dt} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData (f + g) := by
  unfold Dt.OpensDifferentiableAtToMulData at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem unfoldSubApply_2 {D : Dt} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData (f - g) := by
  unfold Dt.OpensDifferentiableAtToMulData at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem unfoldMulApply_2 {D : Dt} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData (f * g) := by
  unfold Dt.OpensDifferentiableAtToMulData at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem unfoldConstSmul {D : Dt} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (c : ℂ) : D.OpensDifferentiableAtToMulData (c • f) := by
  unfold Dt.OpensDifferentiableAtToMulData at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem unfoldDifferentiableOnConstMap_2 {D : Dt} : D.OpensDifferentiableAtToMulData (0 : MatrixMvPolynomialCondition D.n ℝ → ℂ) := by
  unfold Dt.OpensDifferentiableAtToMulData
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem normBoundInProof_245 {m : ℕ} {S : Set (MatrixMvPolynomialCondition m ℝ)} {f g : MatrixMvPolynomialCondition m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y + g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨|C| + |C'|, j + j', fun y hy => ?_⟩
  have p1 : (1:ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have a1 : (1 + ‖y‖) ^ j ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have a2 : (1 + ‖y‖) ^ j' ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have q0 : 0 ≤ (1 + ‖y‖) ^ j := by positivity
  have hRightNeZeroOfMulDistinct : 0 ≤ (1 + ‖y‖) ^ j' := by positivity
  have b1Impl : C * (1 + ‖y‖) ^ j ≤ |C| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) q0) (mul_le_mul_of_nonneg_left a1 (abs_nonneg C))
  have b2Impl : C' * (1 + ‖y‖) ^ j' ≤ |C'| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C') hRightNeZeroOfMulDistinct) (mul_le_mul_of_nonneg_left a2 (abs_nonneg C'))
  have := norm_add_le (f y) (g y)
  have := h y hy
  have := h' y hy
  nlinarith

theorem normBoundInProof_259 {m : ℕ} {S : Set (MatrixMvPolynomialCondition m ℝ)} {g : MatrixMvPolynomialCondition m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem normBoundInProof_195 {m : ℕ} {S : Set (MatrixMvPolynomialCondition m ℝ)} {f g : MatrixMvPolynomialCondition m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y * g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨C * C', j + j', fun y hy => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ j) * (C' * (1 + ‖y‖) ^ j') :=
        mul_le_mul (h y hy) (h' y hy) (norm_nonneg _) (le_trans (norm_nonneg _) (h y hy))
    _ = C * C' * ((1 + ‖y‖) ^ j * (1 + ‖y‖) ^ j') := by ring

theorem normBoundInProof_246 {m : ℕ} {S : Set (MatrixMvPolynomialCondition m ℝ)} {f : MatrixMvPolynomialCondition m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem unfoldNormBound_8 {D : Dt} {l : FlipCondition D.n ℚ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : InvariantKernel.distLeAdd D l f) (hg : InvariantKernel.distLeAdd D l g) :
    InvariantKernel.distLeAdd D l (f + g) := by
  unfold InvariantKernel.distLeAdd at *
  exact ⟨unfoldAddApply hf.1 hg.1, normBoundInProof_245 hf.2 hg.2⟩

theorem unfoldNormBound_7 {D : Dt} {l : FlipCondition D.n ℚ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : InvariantKernel.distLeAdd D l f) (hg : InvariantKernel.distLeAdd D l g) :
    InvariantKernel.distLeAdd D l (f - g) := by
  unfold InvariantKernel.distLeAdd at *
  refine ⟨unfoldSubApply_2 hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := normBoundInProof_245 hf.2 (normBoundInProof_259 hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem unfoldNormBound_6 {D : Dt} {l : FlipCondition D.n ℚ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : InvariantKernel.distLeAdd D l f) (hg : InvariantKernel.distLeAdd D l g) :
    InvariantKernel.distLeAdd D l (f * g) := by
  unfold InvariantKernel.distLeAdd at *
  exact ⟨unfoldMulApply_2 hf.1 hg.1, normBoundInProof_195 hf.2 hg.2⟩

theorem unfoldNormBound_4 {D : Dt} {l : FlipCondition D.n ℚ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : InvariantKernel.distLeAdd D l f) (c : ℂ) :
    InvariantKernel.distLeAdd D l (c • f) := by
  unfold InvariantKernel.distLeAdd at *
  exact ⟨unfoldConstSmul hf.1 c, normBoundInProof_246 c hf.2⟩

theorem unfoldMap_2 {D : Dt} {l : FlipCondition D.n ℚ} : InvariantKernel.distLeAdd D l (0 : MatrixMvPolynomialCondition D.n ℝ → ℂ) := by
  unfold InvariantKernel.distLeAdd
  exact ⟨unfoldDifferentiableOnConstMap_2, 0, 0, fun y _ => by simp⟩

theorem unfoldMatrixIff_2 {D : Dt} {u : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hu : InvariantKernel.distLeAdd D 1 u) (l : FlipCondition D.n ℚ) : InvariantKernel.distLeAdd D l u := by
  unfold InvariantKernel.distLeAdd at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (matrixIff_38.mpr (yMembership_18 hy))⟩

theorem arithmeticActionEqCastGt_3 {D : Dt} {Γ : Subgroup (memPts D.n)} {K : ℕ} {v : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hvImpl : mvPowerSeries_2 D Γ 1 K v)
    {γ : memPts D.n} (hγ : γ ∈ Γ) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : v (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ K * v y := by
  unfold mvPowerSeries_2 at hvImpl
  exact hvImpl.2 γ hγ (by rw [mul_one, one_mul]) y (matrixIff_38.mpr hy)

theorem unfoldInProof_22 {D : Dt} {Γ : Subgroup (memPts D.n)} {K : ℕ} {v : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hvImpl : mvPowerSeries_2 D Γ 1 K v) :
    InvariantKernel.distLeAdd D 1 v := by
  unfold mvPowerSeries_2 at hvImpl; exact hvImpl.1

theorem unfoldHy_3 {D : Dt} {Γ : Subgroup (memPts D.n)} {K : ℕ} {v w : MatrixMvPolynomialCondition D.n ℝ → ℂ}
    (hvImpl : mvPowerSeries_2 D Γ 1 K v) (hw : mvPowerSeries_2 D Γ 1 K w) : mvPowerSeries_2 D Γ 1 K (v + w) := by
  unfold mvPowerSeries_2
  refine ⟨unfoldNormBound_8 (unfoldInProof_22 hvImpl) (unfoldInProof_22 hw), fun γ hγ _ y hy => ?_⟩
  have hy' := matrixIff_38.mp hy
  simp only [Pi.add_apply]
  rw [arithmeticActionEqCastGt_3 hvImpl hγ hy', arithmeticActionEqCastGt_3 hw hγ hy']; ring

theorem unfoldHy_4 {D : Dt} {Γ : Subgroup (memPts D.n)} {K : ℕ} {v : MatrixMvPolynomialCondition D.n ℝ → ℂ}
    (hvImpl : mvPowerSeries_2 D Γ 1 K v) (c : ℂ) : mvPowerSeries_2 D Γ 1 K (c • v) := by
  unfold mvPowerSeries_2
  refine ⟨unfoldNormBound_4 (unfoldInProof_22 hvImpl) c, fun γ hγ _ y hy => ?_⟩
  have hy' := matrixIff_38.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [arithmeticActionEqCastGt_3 hvImpl hγ hy']; ring

theorem unfoldUnfoldMapMap_2 {D : Dt} {Γ : Subgroup (memPts D.n)} {K : ℕ} : mvPowerSeries_2 D Γ 1 K (0 : MatrixMvPolynomialCondition D.n ℝ → ℂ) := by
  unfold mvPowerSeries_2
  exact ⟨unfoldMap_2, fun γ _ _ y _ => by simp⟩

theorem unfoldCastNonneg_4 {D : Dt} {Z Z' : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} (h : Z ≤ Z') (hT : SecNilIsNilpotentSecData D Z y) : SecNilIsNilpotentSecData D Z' y := by
  unfold SecNilIsNilpotentSecData at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have hZImpl : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (isAdicCompleteIdeal (zeroLocusGt a) ⬝ᵥ D.summableGtExp y *ᵥ isAdicCompleteIdeal (zeroLocusGt a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem unfoldLeTrans_5 {D : Dt} {y₀ : MatrixMvPolynomialCondition D.n ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → FlipCondition D.n ℚ} {x : MatrixMvPolynomialCondition D.n ℝ} (h : AevalIffSubgroupCondition D y₀ t η T l x) (hT : T ≤ T') : AevalIffSubgroupCondition D y₀ t η T' l x := by
  unfold AevalIffSubgroupCondition submoduleAddSubmonoid at *
  obtain ⟨⟨intermediateFieldAdjoin_53, hsdImpl, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨unfoldCastNonneg_4 hT intermediateFieldAdjoin_53, hsdImpl, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem unfoldInProof_20 {D : Dt} {y₀ : MatrixMvPolynomialCondition D.n ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {η : ℝ} {Γ : Subgroup (memPts D.n)}
    {B T T' k : ℕ} {f : AddSubgroupDiffDifferentiableData D} (hT : NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T k f) (h : T' ≤ T) : NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T' k f := by
  unfold NormedAddCommGroupNormedSpaceAddData at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (unfoldLeTrans_5 hx h)⟩

theorem addGtMul_9 {D : Dt} {y₀ : MatrixMvPolynomialCondition D.n ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {η : ℝ} {Γ : Subgroup (memPts D.n)}
    {B T k k₀ : ℕ} {f : AddSubgroupDiffDifferentiableData D} {u : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hT : NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T k f) (hu : mvPowerSeries_2 D Γ 1 k₀ u) :
    NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold NormedAddCommGroupNormedSpaceAddData ForAllDataInProof at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨unfoldNormBound_6 (unfoldMatrixIff_2 (unfoldInProof_22 hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := arithmeticActionEqCastGt_3 hu hγ (yMembership_18 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem subGt_50 {D : Dt} {y₀ : MatrixMvPolynomialCondition D.n ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {η : ℝ} {Γ : Subgroup (memPts D.n)}
    {B T K : ℕ} {F : AddSubgroupDiffDifferentiableData D} {v : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hT : NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T K F) (hvImpl : mvPowerSeries_2 D Γ 1 K v) (c : ℂ) :
    NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold NormedAddCommGroupNormedSpaceAddData ForAllDataInProof at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨unfoldNormBound_4 (unfoldNormBound_7 (h1 i l hl y hy).1 (unfoldMatrixIff_2 (unfoldInProof_22 hvImpl) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := arithmeticActionEqCastGt_3 hvImpl hγ (yMembership_18 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]


theorem unfoldInProof_16 {D : Dt} {Γ Γ' : Subgroup (memPts D.n)} {l : FlipCondition D.n ℚ} {K : ℕ} {v : MatrixMvPolynomialCondition D.n ℝ → ℂ}
    (hvImpl : mvPowerSeries_2 D Γ' l K v) (h : Γ ≤ Γ') : mvPowerSeries_2 D Γ l K v := by
  unfold mvPowerSeries_2 at *
  exact ⟨hvImpl.1, fun γ hγ => hvImpl.2 γ (h hγ)⟩

theorem sumMembership_69 {D : Dt} {l : FlipCondition D.n ℚ} {ι : Type} (s : Finset ι) (F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ)
    (h : ∀ j ∈ s, InvariantKernel.distLeAdd D l (F j)) : InvariantKernel.distLeAdd D l (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (unfoldMap_2 (D := D) (l := l))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact unfoldNormBound_8 (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mulEqL {D : Dt} {γ : memPts D.n} {l : FlipCondition D.n ℚ} (h : isAlgebraicIff γ * l = l * isAlgebraicIff γ) : isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹ = l := by
  have h1 : isAlgebraicIff γ * isAlgebraicIff γ⁻¹ = 1 := by
    unfold isAlgebraicIff
    show ((↑γ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) * ((↑γ⁻¹ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) = 1
    rw [← Matrix.map_mul, Units.mul_inv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [h, mul_assoc, h1, mul_one]

theorem sumGt_44 {D : Dt} {y₀ : MatrixMvPolynomialCondition D.n ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {η : ℝ} {Γ : Subgroup (memPts D.n)}
    {B T k m : ℕ} {f : Fin m → AddSubgroupDiffDifferentiableData D} (hf : ∀ j, NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T k (f j)) (a : Fin m → ℂ) :
    NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T k (fun i l => ∑ j, a j • f j i l) := by
  unfold NormedAddCommGroupNormedSpaceAddData ForAllDataInProof at *
  refine ⟨fun i l hl y hy => ⟨sumMembership_69 _ _ fun j _ => unfoldNormBound_4 ((hf j).1 i l hl y hy).1 (a j), fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [((hf j).1 i l hl y hy).2 γ hγ]; ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [(hf j).2 l x hl hx]

theorem sumBound_88 {D : Dt} {k m : ℕ} (a : Fin m → ℂ) (F : Fin m → MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ)
    (h : ∀ j, idealEqLog D k (F j) y ≤ 1) : idealEqLog D k (∑ j, a j • F j) y ≤ ∑ j, ‖a j‖ := by
  unfold idealEqLog at *
  rw [Finset.sum_apply]
  calc ‖∑ j, (a j • F j) y‖ * √(cardEqT D y ^ k) ≤ (∑ j, ‖(a j • F j) y‖) * √(cardEqT D y ^ k) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ = ∑ j, ‖a j‖ * (‖F j y‖ * √(cardEqT D y ^ k)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, norm_smul]; ring
    _ ≤ ∑ j, ‖a j‖ * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
    _ = ∑ j, ‖a j‖ := by simp

theorem powLeB_2 (s B κ d₀ K Y isAdicCompleteIdeal_2 algebraMapInProof e₁ c : ℕ) (hs : 2 ≤ s) (hK : K + 2 ≤ s) (hY : Y + 2 ≤ s)
    (hd : d₀ ≤ s ^ e₁) (he₁ : 1 ≤ e₁)
    (hc : 3 * (isAdicCompleteIdeal_2 + (algebraMapInProof + e₁) * isAdicCompleteIdeal_2) + 2 * (5 ^ isAdicCompleteIdeal_2 * 3 ^ ((algebraMapInProof + e₁) * isAdicCompleteIdeal_2) * ((algebraMapInProof + e₁) * isAdicCompleteIdeal_2 + 1).factorial) + 1 ≤ c)
    (hB : s ^ c ≤ B)
    (hκ : (κ : ℝ) ≤ ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ algebraMapInProof + Real.log ((d₀ : ℝ) + 2) + 1) :
    (s + κ) ^ isAdicCompleteIdeal_2 ≤ B := by
  obtain ⟨m, hm⟩ : ∃ m, m = (algebraMapInProof + e₁) * isAdicCompleteIdeal_2 := ⟨_, rfl⟩
  rw [← hm] at hc
  have hc1 : 1 ≤ c := by omega
  have hscImpl : s ≤ s ^ c := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ c := Nat.pow_le_pow_right (by omega) hc1
  have hsB : s ≤ B := le_trans hscImpl hB
  have hSMemR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have integerInProof_17 : ((s : ℝ)) ^ c ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB0 : (0 : ℝ) < B := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log B := ⟨_, rfl⟩
  have hExpEqIdeal : Real.exp L = B := by rw [hL]; exact Real.exp_log hB0
  have hL0Impl : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hB1
  have hIndepIdentity : (Y : ℝ) + 2 ≤ B := by exact_mod_cast (by omega : Y + 2 ≤ B)
  have hLogBound_41 : Real.log ((B : ℝ) + Y + 2) ≤ 1 + L := by
    have h1 : Real.log ((B : ℝ) + Y + 2) ≤ Real.log (2 * B) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hB0.ne'] at h1
    have := Real.log_two_lt_d9
    rw [hL]; linarith
  have hLogEqLogNonneg_12 : 0 ≤ Real.log ((B : ℝ) + Y + 2) := Real.log_nonneg (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = s + L + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hsA : (s : ℝ) ≤ A := by rw [hA]; linarith
  have hMulDistinct_2 : (K : ℝ) + 2 ≤ s := by exact_mod_cast hK
  have hP : ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ algebraMapInProof ≤ A ^ algebraMapInProof :=
    pow_le_pow_left₀ (by positivity) (by rw [hA]; linarith) algebraMapInProof
  have hD : Real.log ((d₀ : ℝ) + 2) ≤ (s : ℝ) ^ e₁ + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < d₀ + 2)
    have h2 : (d₀ : ℝ) ≤ (s : ℝ) ^ e₁ := by exact_mod_cast hd
    linarith
  have e1 : A ≤ A ^ (algebraMapInProof + e₁) := le_self_pow₀ hA1 (by omega)
  have e2 : A ^ algebraMapInProof ≤ A ^ (algebraMapInProof + e₁) := pow_le_pow_right₀ hA1 (by omega)
  have e3Impl : (s : ℝ) ^ e₁ ≤ A ^ (algebraMapInProof + e₁) :=
    le_trans (pow_le_pow_left₀ (by positivity) hsA e₁) (pow_le_pow_right₀ hA1 (by omega))
  have e4 : (1 : ℝ) ≤ A ^ (algebraMapInProof + e₁) := one_le_pow₀ hA1
  have hsum : (s : ℝ) + κ ≤ 5 * A ^ (algebraMapInProof + e₁) := by linarith
  have hpowImpl : ((s : ℝ) + κ) ^ isAdicCompleteIdeal_2 ≤ 5 ^ isAdicCompleteIdeal_2 * A ^ m := by
    calc ((s : ℝ) + κ) ^ isAdicCompleteIdeal_2 ≤ (5 * A ^ (algebraMapInProof + e₁)) ^ isAdicCompleteIdeal_2 := pow_le_pow_left₀ (by positivity) hsum isAdicCompleteIdeal_2
      _ = 5 ^ isAdicCompleteIdeal_2 * A ^ m := by rw [mul_pow, ← pow_mul, hm]
  have hPowEqBy_628 : ((s : ℝ) + κ) ^ isAdicCompleteIdeal_2 ≤ B := by
    refine le_trans hpowImpl ?_
    have hEquivIdentity : 4 * (s : ℝ) ≤ (s : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ s) (by linarith : (0:ℝ) ≤ s - 2))
        (by linarith : (0:ℝ) ≤ s + 2)]
    rcases le_or_gt L s with hBaseChangeIdentity_2 | hBaseChangeIdentity_2
    · have hA3 : A ≤ (s : ℝ) ^ 3 := by rw [hA]; linarith
      have h5 : (5 : ℝ) ≤ (s : ℝ) ^ 3 :=    by linarith
      calc (5 : ℝ) ^ isAdicCompleteIdeal_2 * A ^ m ≤ ((s : ℝ) ^ 3) ^ isAdicCompleteIdeal_2 * ((s : ℝ) ^ 3) ^ m :=
            mul_le_mul (pow_le_pow_left₀    (by norm_num) h5 isAdicCompleteIdeal_2) (pow_le_pow_left₀ (by linarith) hA3 m)
              (by positivity) (by positivity)
        _ = (s : ℝ) ^ (3 * (isAdicCompleteIdeal_2 + m)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
        _ ≤ (s : ℝ) ^ c := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ B := integerInProof_17
    · have hL1Impl : 1 ≤ L := by linarith
      have hA3 : A ≤ 3 * L := by rw [hA]; linarith
      have hLc : (c : ℝ) / 2 ≤    L := by
        have h1 : Real.log ((s    : ℝ) ^ c) ≤ L := by rw [hL]; exact Real.log_le_log (by positivity) integerInProof_17
        rw [Real.log_pow] at h1
        have h2 : Real.log 2 ≤    Real.log s := Real.log_le_log (by norm_num) hSMemR
        have := Real.log_two_gt_d9
        have h3 : (c : ℝ) * (1/2) ≤ c * Real.log s := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hQ : ((5 ^ isAdicCompleteIdeal_2 * 3 ^ m * (m + 1).factorial : ℕ) : ℝ) ≤ L := by
        have : ((2 * (5 ^ isAdicCompleteIdeal_2 * 3 ^ m * (m + 1).factorial) : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega)
        push_cast at this ⊢; linarith
      push_cast at hQ
      have hfac : (0 : ℝ) < (m    + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      have hexpImpl := Real.pow_div_factorial_le_exp L hL0Impl (m + 1)
      rw [hExpEqIdeal] at hexpImpl
      calc (5 : ℝ) ^ isAdicCompleteIdeal_2 * A ^ m ≤ 5 ^ isAdicCompleteIdeal_2 * (3 * L) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hA3 m) (by positivity)
        _ = (5 ^ isAdicCompleteIdeal_2 * 3 ^ m * (m + 1).factorial) * L ^ m / (m + 1).factorial := by
            rw [mul_pow, eq_div_iff hfac.ne']; ring
        _ ≤ L * L ^ m / (m + 1).factorial := by
            apply div_le_div_of_nonneg_right _ hfac.le
            exact mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = L ^ (m + 1) / (m +    1).factorial := by rw [pow_succ]; ring
        _ ≤ B := hexpImpl
  exact_mod_cast hPowEqBy_628

open scoped BoundedContinuousFunction

def MatrixCarrier_3 (D : Dt) (t : Fin 2 → FlipCondition D.n ℚ) (B : ℕ) : Type :=
  {p : Fin 2 × FlipCondition D.n ℚ × MatrixMvPolynomialCondition D.n ℝ // KInProof D B (t p.1) p.2.1 ∧ p.2.2 ∈ subgroupRingAut D (matrixInProof_6 p.2.1)}

instance instTopologicalSpaceMatrixCarrier (D : Dt) (t : Fin 2 → FlipCondition D.n ℚ) (B : ℕ) : TopologicalSpace (MatrixCarrier_3 D t B) := ⊥

instance instDiscreteTopologyMatrixCarrier (D : Dt) (t : Fin 2 → FlipCondition D.n ℚ) (B : ℕ) : DiscreteTopology (MatrixCarrier_3 D t B) := ⟨rfl⟩

def boundedContinuousFunctionInProof_2 {D : Dt} {t : Fin 2 → FlipCondition D.n ℚ} {B : ℕ} (K : ℕ) (F : AddSubgroupDiffDifferentiableData D) (p : MatrixCarrier_3 D t B) : ℂ :=
  F p.1.1 p.1.2.1 p.1.2.2 * ((√(cardEqT D p.1.2.2 ^ K) : ℝ) : ℂ)

theorem normIdentity_57 {D : Dt} {t : Fin 2 → FlipCondition D.n ℚ} {B : ℕ} (K : ℕ) (F : AddSubgroupDiffDifferentiableData D) (p : MatrixCarrier_3 D t B) :
    ‖boundedContinuousFunctionInProof_2 K F p‖ = idealEqLog D K (F p.1.1 p.1.2.1) p.1.2.2 := by
  unfold boundedContinuousFunctionInProof_2 idealEqLog; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

def matrixCarrier_4 {D : Dt} {t : Fin 2 → FlipCondition D.n ℚ} {B : ℕ} (K : ℕ) (F : AddSubgroupDiffDifferentiableData D) (C : ℝ)
    (h : ∀ p : MatrixCarrier_3 D t B, ‖boundedContinuousFunctionInProof_2 K F p‖ ≤ C) : MatrixCarrier_3 D t B →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfDiscrete (boundedContinuousFunctionInProof_2 K F) (2 * C) fun x y => by
    have := dist_le_norm_add_norm (boundedContinuousFunctionInProof_2 K F x) (boundedContinuousFunctionInProof_2 K F y); linarith [h x, h y]

theorem matrixCarrierIdentity_4 {D : Dt} {t : Fin 2 → FlipCondition D.n ℚ} {B : ℕ} (K : ℕ) (F : AddSubgroupDiffDifferentiableData D) (C : ℝ)
    (h : ∀ p : MatrixCarrier_3 D t B, ‖boundedContinuousFunctionInProof_2 K F p‖ ≤ C) (p : MatrixCarrier_3 D t B) : matrixCarrier_4 K F C h p = boundedContinuousFunctionInProof_2 K F p := rfl

def boundedContinuousFunctionInProof {D : Dt} {m : ℕ} (f : Fin m → AddSubgroupDiffDifferentiableData D) (a : Fin m → ℂ) : AddSubgroupDiffDifferentiableData D := fun i l => ∑ j, a j • f j i l

def matrixCarrier_2 {D : Dt} {t : Fin 2 → FlipCondition D.n ℚ} {B : ℕ} (i : Fin 2) (l : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ)
    (hl : KInProof D B (t i) l) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) : MatrixCarrier_3 D t B := Subtype.mk (i, l, y) ⟨hl, hy⟩

theorem subringExpCondition : AutomorphicForms.BasisAevalIdentityCondition → InvariantKernel.LieCardCondition → ExpCondition_17 → SubMembershipMatrixCondition → NormedAddCommGroupNormedSpace → SpanForAllDataCondition := by
  intro hclosedInProof_3 germInProof_18 boundedContinuousFunctionInProof_4 finrankLog_3 boundedContinuousFunctionInProof_5 η hη D₀ y₀ t₀ hCutEqMin n
  obtain ⟨isAdicCompleteIdeal_2, powMembership, -, hA⟩ := boundedContinuousFunctionInProof_4 η hη D₀ y₀ t₀ hCutEqMin n
  obtain ⟨algebraMapInProof, mvPolynomialInProof_1027, -, hL⟩ := finrankLog_3 D₀ y₀ t₀ hCutEqMin n
  obtain ⟨countableMvPolynomial, hM⟩ := germInProof_18 D₀ hCutEqMin.existsMvPolynomialIdeal.1 n
  obtain ⟨c, hCNotMemAdjoin, hAlgebraMapLeT, hc⟩ : ∃ c : ℕ, isAdicCompleteIdeal_2 ≤ c ∧ algebraMapInProof ≤ c ∧ 3 * (isAdicCompleteIdeal_2 + (algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2) +
      2 * (5 ^ isAdicCompleteIdeal_2 * 3 ^ ((algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2) * ((algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2 + 1).factorial) + 1 ≤ c :=
    ⟨3 * (isAdicCompleteIdeal_2 + (algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2) + 2 * (5 ^ isAdicCompleteIdeal_2 * 3 ^ ((algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2) *
      ((algebraMapInProof + (countableMvPolynomial + n + 1)) * isAdicCompleteIdeal_2 + 1).factorial) + 1 + isAdicCompleteIdeal_2 + algebraMapInProof, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t boundedContinuousFunctionInProof_3 hn hBC hEx Γ Y B hstabInProof k k₀ N z f hk hk₀ hB spanInProof_20 hf
  have hΓ : Γ ≤ D.subMembership 3 := hstabInProof.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := hclosedInProof_3 D
  have transvectionInProof_6 : ∀ y ∈ D.X, 0 < cardEqT D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have hs2Impl : 2 ≤ X + Y + 2 := by omega
  have h2InProof_4 : c < 2 ^ c := Nat.lt_two_pow_self
  have hXc : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left hs2Impl c
  have hBoundedContinuousFunction_2 : isAdicCompleteIdeal_2 ≤ k₀ := by omega
  have hKStrictBound : (X + 2) ^ algebraMapInProof ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) algebraMapInProof) (Nat.pow_le_pow_right (by omega) hAlgebraMapLeT)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, hBoundedContinuousFunction_5, hBoundedContinuousFunction_3, hBoundedContinuousFunction_4⟩ := hL D ι X t boundedContinuousFunctionInProof_3 hn hBC hEx B k₀ hKStrictBound
  have hUnfoldIdentity_20 : mvPowerSeries_2 D Γ 1 k₀ u₀ := unfoldInProof_16 hBoundedContinuousFunction_5.1 hΓ
  have hde : existsFderivContDiff D ≤ n := by
    unfold existsFderivContDiff complexDimension
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ countableMvPolynomial * Y * (k₀ + k + 1) ^ existsFderivContDiff D := ⟨_, rfl⟩
  have hPowEqBy_275 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (countableMvPolynomial + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ countableMvPolynomial ≤ (X + Y + k + k₀ + 2) ^ countableMvPolynomial := Nat.pow_le_pow_left (by omega) countableMvPolynomial
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ existsFderivContDiff D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ countableMvPolynomial * Y * (k₀ + k + 1) ^ existsFderivContDiff D ≤ (X + Y + k + k₀ + 2) ^ countableMvPolynomial * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (countableMvPolynomial + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ algebraMapInProof := ⟨_, rfl⟩
  have hBoundedContinuousFunction : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have hLogEqBy : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  have hOneStrictBound_3 : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have hCardBound_13 : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ algebraMapInProof + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 hLogEqBy)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ isAdicCompleteIdeal_2 ≤ B := by
    have := powLeB_2 (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y isAdicCompleteIdeal_2 algebraMapInProof (countableMvPolynomial + n + 1) c (by omega) (by omega) (by omega)
      hPowEqBy_275 (by omega) hc hB hCardBound_13
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, mvPowerSeries_2 D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F boundedContinuousFunctionInProof_3 hn hBC hstabInProof h1 h2
  have ncardInProof_5 : ∀ a, NormedAddCommGroupNormedSpaceAddData D (aevalIff_2 ι y₀) t η Γ B (B ^ c) k (boundedContinuousFunctionInProof f a) := fun a => sumGt_44 (fun j => (hf j).1) a
  have hAevalIffIdentity_4 : ∀ a, NormedAddCommGroupNormedSpaceAddData D (aevalIff_2 ι y₀) t η Γ B (B ^ isAdicCompleteIdeal_2) k (boundedContinuousFunctionInProof f a) :=
    fun a => unfoldInProof_20 (ncardInProof_5 a) (Nat.pow_le_pow_right hB1 hCNotMemAdjoin)
  have hLe : ∀ j i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold ForAllDataFamCondition ForAllDataInProof at this; exact this
  have hSumIdentity_35 : ∀ a i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D k (boundedContinuousFunctionInProof f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => sumBound_88 a (fun j => f j i l) y (fun j => hLe j i l hl y hy)
  have hByIdentity_291 : ∀ a i l y, KInProof D B (t i) l → y ∈ subgroupRingAut D (matrixInProof_6 l) → mvPowerSeries_2 D Γ l k (boundedContinuousFunctionInProof f a i l) := by
    intro a i l y hl hy
    have h := ncardInProof_5 a
    unfold NormedAddCommGroupNormedSpaceAddData ForAllDataInProof at h
    unfold mvPowerSeries_2
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [mulEqL hcomm] at e
  have hlowImpl : ∀ a i l y, KInProof D B (t i) l → y ∈ subgroupRingAut D (matrixInProof_6 l) → ∀ M : ℝ,
      (∀ y' ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u₀ * boundedContinuousFunctionInProof f a i l) y' ≤ M) →
        idealEqLog D k (boundedContinuousFunctionInProof f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have hNeInProof : (idealEqLog D k (boundedContinuousFunctionInProof f a i l) '' subgroupRingAut D (matrixInProof_6 l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (idealEqLog D k (boundedContinuousFunctionInProof f a i l) '' subgroupRingAut D (matrixInProof_6 l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact hSumIdentity_35 a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (hBoundedContinuousFunction_4 Γ Y k (boundedContinuousFunctionInProof f a i l) _ i l hstabInProof hl (hByIdentity_291 a i l y hl hy)).2 hk
      (isLUB_csSup hNeInProof hbdd)
    calc idealEqLog D k (boundedContinuousFunctionInProof f a i l) y ≤ sSup (idealEqLog D k (boundedContinuousFunctionInProof f a i l) '' subgroupRingAut D (matrixInProof_6 l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le

  have hgb : ∀ j (p : MatrixCarrier_3 D t B), ‖boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [normIdentity_57]
    show idealEqLog D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [addEqMul_31]
    have a1 := hBoundedContinuousFunction_3 _ (yMembership_18 p.2.2)
    have a2 := hLe j _ _ p.2.1 _ p.2.2
    have a3 := valueNonneg_287 D k (f j p.1.1 p.1.2.1) p.1.2.2
    have a4Impl := valueNonneg_287 D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (MatrixCarrier_3 D t B →ᵇ ℂ),
      g = fun j => matrixCarrier_4 (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have hLogEqBy_10 : ∀ (a : Fin (N + 1) → ℂ) (p : MatrixCarrier_3 D t B),
      (∑ j, a j • g j) p = boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, matrixCarrierIdentity_4, boundedContinuousFunctionInProof_2, boundedContinuousFunctionInProof, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (MatrixCarrier_3 D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, mvPowerSeries_2 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', unfoldHy_3 hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold boundedContinuousFunctionInProof_2; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, unfoldUnfoldMapMap_2, fun p => by simp [boundedContinuousFunctionInProof_2]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, unfoldHy_4 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold boundedContinuousFunctionInProof_2; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have hmemV : ∀ φ, φ ∈ V ↔ ∃ w, mvPowerSeries_2 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have hRankEqBy : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, mvPowerSeries_2 D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : MatrixCarrier_3 D t B →ᵇ ℂ) p = boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => w) p := fun φ => (hmemV _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : MatrixCarrier_3 D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(cardEqT D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold boundedContinuousFunctionInProof_2; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (yMembership_18 p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => spanInProof_20.2 _ (hW φ).1
    choose b hb using hb
    have hLinearIndependentEqBy_4 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := hLinearIndependentEqBy_4.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2

  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (MatrixCarrier_3 D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have orderTopInProof_2 : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have monicInProof_33 : ∀ i l y, KInProof D B (t i) l → y ∈ subgroupRingAut D (matrixInProof_6 l) → idealEqLog D k (boundedContinuousFunctionInProof f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply hlowImpl a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (matrixCarrier_2 i l y' hl hy')
      rw [hLogEqBy_10, normIdentity_57] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have hHaIdentity : ∀ i l, boundedContinuousFunctionInProof f a i l = (m : ℂ) • boundedContinuousFunctionInProof f a' i l := by
      intro i l; funext y
      have hmneImpl : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [boundedContinuousFunctionInProof, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have hmC : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have hPowIdentity_64 : ForAllDataFamCondition D t B k (boundedContinuousFunctionInProof f a') 1 := by
      unfold ForAllDataFamCondition ForAllDataInProof; intro i l hl y hy
      have h1 := monicInProof_33 i l y hl hy
      rw [hHaIdentity, normIdentity_43, hmC] at h1
      nlinarith [valueNonneg_287 D k (boundedContinuousFunctionInProof f a' i l) y]
    obtain ⟨v', hv', hHv⟩ := hA D ι X t boundedContinuousFunctionInProof_3 hn hBC hEx Γ Y B hstabInProof k k₀ κ (boundedContinuousFunctionInProof f a') u₀ hBoundedContinuousFunction_2 hBA (hAevalIffIdentity_4 a')
      hPowIdentity_64 hUnfoldIdentity_20 hBoundedContinuousFunction_3
    unfold ForAllDataFamCondition ForAllDataInProof at hHv
    have hExpIdentity_8 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : MatrixCarrier_3 D t B, ‖boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) p -
        boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (hHaIdentity p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) p - boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a' i l - v') p := by
        unfold boundedContinuousFunctionInProof_2
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(cardEqT D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, hmC, normIdentity_57]
      exact mul_le_mul_of_nonneg_left (hHv _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : MatrixCarrier_3 D t B, ‖boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [hLogEqBy_10] at h2
      have h3 := norm_sub_norm_le (boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) p)
        (boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (boundedContinuousFunctionInProof_2 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (boundedContinuousFunctionInProof_2 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨matrixCarrier_4 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (hmemV _).mpr ⟨(m : ℂ) • v', unfoldHy_4 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - matrixCarrier_4 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, matrixCarrierIdentity_4, hLogEqBy_10]
      exact hdiff p
    have hNdImpl : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have hd2Impl : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have hExpEqBy_13 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log hd2Impl, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - matrixCarrier_4 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul hNdImpl hnorm (norm_nonneg _) hd2Impl.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hExpEqBy_13 hd2Impl.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ hd2Impl.ne', one_mul]
  have unitInProof_4 := boundedContinuousFunctionInProof_5 (MatrixCarrier_3 D t B →ᵇ ℂ) U V (min N d₀) hRankEqBy orderTopInProof_2
  have hDepPos_3 : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have linearIndependentInProof_54 : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := linearIndependentInProof_54.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans unitInProof_4
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hDepPos_3
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold ForAllDataInProof
  intro i l hl y hy
  have hzeroImpl : ∀ y' ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u₀ * boundedContinuousFunctionInProof f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (matrixCarrier_2 i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [hLogEqBy_10] at h1
    have h2 := normIdentity_57 (k₀ + k) (fun i l => u₀ * boundedContinuousFunctionInProof f a i l) (matrixCarrier_2 i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := hlowImpl a i l y hl hy 0 hzeroImpl
  rw [mul_zero] at h1
  have h2 : idealEqLog D k (boundedContinuousFunctionInProof f a i l) y = 0 := le_antisymm h1 (valueNonneg_287 _ _ _ _)
  unfold idealEqLog at h2
  have hsq : 0 < √(cardEqT D y ^ k) := Real.sqrt_pos.mpr (pow_pos (transvectionInProof_6 y (yMembership_18 hy)) k)
  have h3 : ‖boundedContinuousFunctionInProof f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [boundedContinuousFunctionInProof, Finset.sum_apply] using h3

end PureShimura.FixedLocusForms
