import Mathlib
import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix Complex
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
open SiegelModularVarieties (Pt matrixSymplecticGroup PrimesPminLogPminData)

theorem matrixEqOne_66 {m : ℕ} : matrixInProof_6 (1 : FlipCondition m ℚ) = 1 := by
  unfold matrixInProof_6; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem matrixIff_7 {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} : y ∈ subgroupRingAut D (matrixInProof_6 1) ↔ y ∈ D.X := by
  simp [subgroupRingAut, matrixEqOne_66]

theorem yMembership_16 {D : Dt} {l : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ subgroupRingAut D (matrixInProof_6 l)) : y ∈ D.X := by
  simp only [subgroupRingAut, Set.mem_setOf_eq] at h; exact h.1

theorem valueNonneg_450 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ cardEqT D y := by
  unfold AutomorphicForms.cardEqT; exact norm_nonneg _

theorem valueNonneg_87 (D : Dt) (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ idealEqLog D k f y := by
  unfold idealEqLog; positivity

theorem valueEqZero_648 (D : Dt) (k : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : idealEqLog D k 0 y = 0 := by
  unfold idealEqLog; simp

theorem subLeAdd_10 (D : Dt) (k : ℕ) (f g : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) :
    idealEqLog D k (f - g) y ≤ idealEqLog D k f y + idealEqLog D k g y := by
  unfold idealEqLog; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem addBound_316 (D : Dt) (k : ℕ) (f g : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) :
    idealEqLog D k (f + g) y ≤ idealEqLog D k f y + idealEqLog D k g y := by
  unfold idealEqLog; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem normIdentity_18 (D : Dt) (k : ℕ) (c : ℂ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) :
    idealEqLog D k (c • f) y = ‖c‖ * idealEqLog D k f y := by
  unfold idealEqLog; rw [Pi.smul_apply, norm_smul]; ring

theorem addEqMul_15 (D : Dt) (a b : ℕ) (f g : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) :
    idealEqLog D (a + b) (f * g) y = idealEqLog D a f y * idealEqLog D b g y := by
  unfold idealEqLog
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (valueNonneg_450 D y) a)]; ring

theorem unfoldAddApply_2 {D : Dt} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData (f + g) := by
  unfold Dt.OpensDifferentiableAtToMulData at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem unfoldSubApply {D : Dt} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData (f - g) := by
  unfold Dt.OpensDifferentiableAtToMulData at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem unfoldMulApply {D : Dt} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData (f * g) := by
  unfold Dt.OpensDifferentiableAtToMulData at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem unfoldConstSmul_2 {D : Dt} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (c : ℂ) : D.OpensDifferentiableAtToMulData (c • f) := by
  unfold Dt.OpensDifferentiableAtToMulData at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem unfoldDifferentiableOnConstMap {D : Dt} : D.OpensDifferentiableAtToMulData (0 : MatrixMvPolynomialCondition D.n ℝ → ℂ) := by
  unfold Dt.OpensDifferentiableAtToMulData
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem normBoundInProof_234 {m : ℕ} {S : Set (MatrixMvPolynomialCondition m ℝ)} {f g : MatrixMvPolynomialCondition m ℝ → ℂ}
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

theorem normBoundInProof_255 {m : ℕ} {S : Set (MatrixMvPolynomialCondition m ℝ)} {g : MatrixMvPolynomialCondition m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem normBoundInProof_107 {m : ℕ} {S : Set (MatrixMvPolynomialCondition m ℝ)} {f g : MatrixMvPolynomialCondition m ℝ → ℂ}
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

theorem normBoundInProof_155 {m : ℕ} {S : Set (MatrixMvPolynomialCondition m ℝ)} {f : MatrixMvPolynomialCondition m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem unfoldNormBound_3 {D : Dt} {l : FlipCondition D.n ℚ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : InvariantKernel.distLeAdd D l f) (hg : InvariantKernel.distLeAdd D l g) :
    InvariantKernel.distLeAdd D l (f + g) := by
  unfold InvariantKernel.distLeAdd at *
  exact ⟨unfoldAddApply_2 hf.1 hg.1, normBoundInProof_234 hf.2 hg.2⟩

theorem unfoldNormBound_5 {D : Dt} {l : FlipCondition D.n ℚ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : InvariantKernel.distLeAdd D l f) (hg : InvariantKernel.distLeAdd D l g) :
    InvariantKernel.distLeAdd D l (f - g) := by
  unfold InvariantKernel.distLeAdd at *
  refine ⟨unfoldSubApply hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := normBoundInProof_234 hf.2 (normBoundInProof_255 hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem unfoldNormBound {D : Dt} {l : FlipCondition D.n ℚ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : InvariantKernel.distLeAdd D l f) (hg : InvariantKernel.distLeAdd D l g) :
    InvariantKernel.distLeAdd D l (f * g) := by
  unfold InvariantKernel.distLeAdd at *
  exact ⟨unfoldMulApply hf.1 hg.1, normBoundInProof_107 hf.2 hg.2⟩

theorem unfoldNormBound_2 {D : Dt} {l : FlipCondition D.n ℚ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : InvariantKernel.distLeAdd D l f) (c : ℂ) :
    InvariantKernel.distLeAdd D l (c • f) := by
  unfold InvariantKernel.distLeAdd at *
  exact ⟨unfoldConstSmul_2 hf.1 c, normBoundInProof_155 c hf.2⟩

theorem unfoldMap {D : Dt} {l : FlipCondition D.n ℚ} : InvariantKernel.distLeAdd D l (0 : MatrixMvPolynomialCondition D.n ℝ → ℂ) := by
  unfold InvariantKernel.distLeAdd
  exact ⟨unfoldDifferentiableOnConstMap, 0, 0, fun y _ => by simp⟩

theorem unfoldMatrixIff {D : Dt} {u : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hu : InvariantKernel.distLeAdd D 1 u) (l : FlipCondition D.n ℚ) : InvariantKernel.distLeAdd D l u := by
  unfold InvariantKernel.distLeAdd at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (matrixIff_7.mpr (yMembership_16 hy))⟩

theorem arithmeticActionEqCastGt {D : Dt} {Γ : Subgroup (memPts D.n)} {K : ℕ} {v : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hvImpl : mvPowerSeries_2 D Γ 1 K v)
    {γ : memPts D.n} (hγ : γ ∈ Γ) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : v (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ K * v y := by
  unfold mvPowerSeries_2 at hvImpl
  exact hvImpl.2 γ hγ (by rw [mul_one, one_mul]) y (matrixIff_7.mpr hy)

theorem unfoldInProof_23 {D : Dt} {Γ : Subgroup (memPts D.n)} {K : ℕ} {v : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hvImpl : mvPowerSeries_2 D Γ 1 K v) :
    InvariantKernel.distLeAdd D 1 v := by
  unfold mvPowerSeries_2 at hvImpl; exact hvImpl.1

theorem unfoldHy_2 {D : Dt} {Γ : Subgroup (memPts D.n)} {K : ℕ} {v w : MatrixMvPolynomialCondition D.n ℝ → ℂ}
    (hvImpl : mvPowerSeries_2 D Γ 1 K v) (hw : mvPowerSeries_2 D Γ 1 K w) : mvPowerSeries_2 D Γ 1 K (v + w) := by
  unfold mvPowerSeries_2
  refine ⟨unfoldNormBound_3 (unfoldInProof_23 hvImpl) (unfoldInProof_23 hw), fun γ hγ _ y hy => ?_⟩
  have hy' := matrixIff_7.mp hy
  simp only [Pi.add_apply]
  rw [arithmeticActionEqCastGt hvImpl hγ hy', arithmeticActionEqCastGt hw hγ hy']; ring

theorem unfoldHy {D : Dt} {Γ : Subgroup (memPts D.n)} {K : ℕ} {v : MatrixMvPolynomialCondition D.n ℝ → ℂ}
    (hvImpl : mvPowerSeries_2 D Γ 1 K v) (c : ℂ) : mvPowerSeries_2 D Γ 1 K (c • v) := by
  unfold mvPowerSeries_2
  refine ⟨unfoldNormBound_2 (unfoldInProof_23 hvImpl) c, fun γ hγ _ y hy => ?_⟩
  have hy' := matrixIff_7.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [arithmeticActionEqCastGt hvImpl hγ hy']; ring

theorem unfoldUnfoldMapMap {D : Dt} {Γ : Subgroup (memPts D.n)} {K : ℕ} : mvPowerSeries_2 D Γ 1 K (0 : MatrixMvPolynomialCondition D.n ℝ → ℂ) := by
  unfold mvPowerSeries_2
  exact ⟨unfoldMap, fun γ _ _ y _ => by simp⟩

theorem unfoldCastNonneg_2 {D : Dt} {Z Z' : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} (h : Z ≤ Z') (hT : SecNilIsNilpotentSecData D Z y) : SecNilIsNilpotentSecData D Z' y := by
  unfold SecNilIsNilpotentSecData at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have hZImpl : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (isAdicCompleteIdeal (zeroLocusGt a) ⬝ᵥ D.summableGtExp y *ᵥ isAdicCompleteIdeal (zeroLocusGt a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem unfoldLeTrans_4 {D : Dt} {y₀ : MatrixMvPolynomialCondition D.n ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → FlipCondition D.n ℚ} {x : MatrixMvPolynomialCondition D.n ℝ} (h : AevalIffSubgroupCondition D y₀ t η T l x) (hT : T ≤ T') : AevalIffSubgroupCondition D y₀ t η T' l x := by
  unfold AevalIffSubgroupCondition submoduleAddSubmonoid at *
  obtain ⟨⟨intermediateFieldAdjoin_53, hsdImpl, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨unfoldCastNonneg_2 hT intermediateFieldAdjoin_53, hsdImpl, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem unfoldInProof_4 {D : Dt} {y₀ : MatrixMvPolynomialCondition D.n ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {η : ℝ} {Γ : Subgroup (memPts D.n)}
    {B T T' k : ℕ} {f : AddSubgroupDiffDifferentiableData D} (hT : NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T k f) (h : T' ≤ T) : NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T' k f := by
  unfold NormedAddCommGroupNormedSpaceAddData at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (unfoldLeTrans_4 hx h)⟩

theorem addGtMul_6 {D : Dt} {y₀ : MatrixMvPolynomialCondition D.n ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {η : ℝ} {Γ : Subgroup (memPts D.n)}
    {B T k k₀ : ℕ} {f : AddSubgroupDiffDifferentiableData D} {u : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hT : NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T k f) (hu : mvPowerSeries_2 D Γ 1 k₀ u) :
    NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold NormedAddCommGroupNormedSpaceAddData ForAllDataInProof at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨unfoldNormBound (unfoldMatrixIff (unfoldInProof_23 hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := arithmeticActionEqCastGt hu hγ (yMembership_16 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem subGt_6 {D : Dt} {y₀ : MatrixMvPolynomialCondition D.n ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {η : ℝ} {Γ : Subgroup (memPts D.n)}
    {B T K : ℕ} {F : AddSubgroupDiffDifferentiableData D} {v : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hT : NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T K F) (hvImpl : mvPowerSeries_2 D Γ 1 K v) (c : ℂ) :
    NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold NormedAddCommGroupNormedSpaceAddData ForAllDataInProof at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨unfoldNormBound_2 (unfoldNormBound_5 (h1 i l hl y hy).1 (unfoldMatrixIff (unfoldInProof_23 hvImpl) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := arithmeticActionEqCastGt hvImpl hγ (yMembership_16 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]

theorem subsemiringDep_16 (D : Dt) : D.subsemiringDep D 1 := by
  unfold Dt.subsemiringDep Dt.Hom
  refine ⟨by simp [Matrix.rank_one], rfl, fun x => by simp, fun y hy => ?_⟩
  rw [show ((1 : FlipCondition D.n ℚ).map (Rat.cast : ℚ → ℝ)) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one,
    Matrix.one_mulVec]
  exact hy

theorem onePosLeRfl {D : Dt} : DenMatrixCondition 1 (1 : FlipCondition D.n ℚ) := by
  refine ⟨1, one_pos, le_rfl, fun i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem expLeOne_5 (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-x)]

theorem expLePow_13 (m : ℕ) : Real.exp (-(m : ℝ)) ≤ (2⁻¹ : ℝ) ^ m := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : Real.exp (-1) ≤ 2⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h2
  calc Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 m

theorem powLeExp_23 (κ : ℕ) : (2⁻¹ : ℝ) ^ (2 * κ) ≤ Real.exp (-(κ : ℝ)) := by
  have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  have h1 : (2⁻¹ : ℝ) ^ 2 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    calc (2⁻¹ : ℝ) ^ 2 = 4⁻¹ := by norm_num
      _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) h4
  calc (2⁻¹ : ℝ) ^ (2 * κ) = ((2⁻¹ : ℝ) ^ 2) ^ κ := pow_mul _ _ _
    _ ≤ (Real.exp (-1)) ^ κ := pow_le_pow_left₀ (by positivity) h1 κ
    _ = Real.exp (-(κ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem expLePow_15 (cS κ : ℕ) : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) +
    2 * (((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ))) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
  have hx : ((2 * κ + 2 * cS + 3 : ℕ) : ℝ) = ((2 * κ : ℕ) : ℝ) + ((2 * cS + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hx, neg_add, Real.exp_add]
  have ha : Real.exp (-((2 * κ : ℕ) : ℝ)) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := expLePow_13 (2 * κ)
  have hb := expLeOne_5 ((2 * cS + 3 : ℕ) : ℝ)
  have ha0 := (Real.exp_pos (-((2 * κ : ℕ) : ℝ))).le
  have hb0Impl := (Real.exp_pos (-((2 * cS + 3 : ℕ) : ℝ))).le
  have hm := mul_le_mul_of_nonneg_left hb ha0
  push_cast at ha ha0 hb0Impl hb hm ⊢
  nlinarith

theorem powBoundInProof_934 (W k k₀ κ cS continuousGtFderiv : ℕ) :
    (W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv + 2) ^ cS ≤
      (W + k + k₀ + κ + 2) ^ ((2 * cS + 10) * (continuousGtFderiv + 2) * (cS + 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = W + k + k₀ + κ + 2 := ⟨_, rfl⟩
  rw [← hs]
  have hs2Impl : 2 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hb : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ (2 * cS + 8) * s := by
    have : cS * 2 ≤ cS * s := Nat.mul_le_mul_left _ hs2Impl
    nlinarith
  have hA' : 2 * cS + 8 ≤ s ^ (2 * cS + 8) :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hs2Impl _)
  have hb' : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ s ^ (2 * cS + 9) := by
    calc _ ≤ (2 * cS + 8) * s := hb
      _ ≤ s ^ (2 * cS + 8) * s := Nat.mul_le_mul_right _ hA'
      _ = s ^ (2 * cS + 9) := (pow_succ s _).symm
  have hZImpl : (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv ≤ s ^ ((2 * cS + 9) * (continuousGtFderiv + 1)) := by
    calc _ ≤ (s ^ (2 * cS + 9)) ^ continuousGtFderiv := Nat.pow_le_pow_left hb' continuousGtFderiv
      _ = s ^ ((2 * cS + 9) * continuousGtFderiv) := (pow_mul s _ continuousGtFderiv).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.mul_le_mul_left _ (Nat.le_succ continuousGtFderiv))
  have constantZeroNumberField : s ≤ s ^ ((2 * cS + 9) * (continuousGtFderiv + 1)) := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hsum : W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv + 2 ≤
      s ^ ((2 * cS + 9) * (continuousGtFderiv + 1) + 1) := by
    have h1 : W + (k₀ + k) + 2 ≤ s := by omega
    have h2 : s ^ ((2 * cS + 9) * (continuousGtFderiv + 1)) * 2 ≤ s ^ ((2 * cS + 9) * (continuousGtFderiv + 1)) * s := Nat.mul_le_mul_left _ hs2Impl
    rw [pow_succ]; omega
  have hexpImpl : ((2 * cS + 9) * (continuousGtFderiv + 1) + 1) * cS ≤ (2 * cS + 10) * (continuousGtFderiv + 2) * (cS + 1) := by
    have e1 : (2 * cS + 9) * (continuousGtFderiv + 1) + 1 ≤ (2 * cS + 10) * (continuousGtFderiv + 2) := by nlinarith
    exact Nat.mul_le_mul e1 (Nat.le_succ cS)
  calc _ ≤ (s ^ ((2 * cS + 9) * (continuousGtFderiv + 1) + 1)) ^ cS := Nat.pow_le_pow_left hsum cS
    _ = s ^ (((2 * cS + 9) * (continuousGtFderiv + 1) + 1) * cS) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hs1 hexpImpl

theorem hSHD : ExpConditionForAllDataCondition := by
  intro hS hD η hη D₀ y₀ t₀ hCutEqMin n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ hCutEqMin n
  obtain ⟨continuousGtFderiv, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (continuousGtFderiv + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t boundedContinuousFunctionInProof_3 hn hBC hEx Γ Y B hstabInProof k k₀ κ f u₀ hk₀ hB hT hLe minimalPeriodInProof hBoundedContinuousFunction_3
  have hdetImpl : |(isKillingDistinct D.L ℤ).det| ≤ (X : ℤ) := by unfold PrimeMatrixCondition at hBC; exact hBC.2.2.2.2.1
  have hDrestrict := hD' D X hn boundedContinuousFunctionInProof_3 hdetImpl
  have hSc := hS' D ι X t boundedContinuousFunctionInProof_3 hn hBC hEx Γ Y B hstabInProof
  have hCNotMemAdjoin : cS + 1 ≤ (2 * cS + 10) * (continuousGtFderiv + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hk0Impl : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have hcKImpl : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have hdec : ∀ (K κ' : ℕ) (C : ℝ) (w : MatrixMvPolynomialCondition D.n ℝ → ℂ), 0 < K → 1 ≤ C → mvPowerSeries_2 D Γ 1 K w →
      (∀ y ∈ D.X, idealEqLog D K w y ≤ C) → ∀ y ∈ D.X, ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + K + κ' + 2) ^ continuousGtFderiv) y →
        idealEqLog D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy intermediateFieldAdjoin_53
    have hC0Impl : 0 < C := by linarith
    have hnCImpl : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hC0Impl.le]
    have hb : ∀ y ∈ subgroupRingAut D (matrixInProof_6 1), idealEqLog D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [normIdentity_18, hnCImpl]
      exact (inv_mul_le_iff₀ hC0Impl).mpr (by linarith [hwb y (matrixIff_7.mp hy)])
    have := hDrestrict Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) hstabInProof (subsemiringDep_16 D) (mul_one _) onePosLeRfl hK0
      (unfoldHy hw _) hb y (matrixIff_7.mpr hy) intermediateFieldAdjoin_53
    rw [normIdentity_18, hnCImpl] at this
    exact (inv_mul_le_iff₀ hC0Impl).mp this
  have hNormOfNat : ∀ y, ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y →
      ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y := by
    intro y h h'
    exact h (unfoldCastNonneg_2 (Nat.pow_le_pow_left (by omega) _) h')
  have hPowIdentity_64 : ∀ i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D k (f i l) y ≤ 1 := by
    unfold ForAllDataFamCondition ForAllDataInProof at hLe; exact hLe
  have hGLeSize : ∀ i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [addEqMul_15]
    have a := hBoundedContinuousFunction_3 y (yMembership_16 hy)
    have b := hPowIdentity_64 i l hl y hy
    have c0 := valueNonneg_87 D k₀ u₀ y
    have c1 := valueNonneg_87 D k (f i l) y
    nlinarith
  have hgSImpl : ∀ i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l),
      ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y →
        idealEqLog D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy intermediateFieldAdjoin_53
    rw [addEqMul_15]
    have a := hdec k₀ (2 * κ + 2 * cS + 3) 1 u₀ hk0Impl le_rfl minimalPeriodInProof hBoundedContinuousFunction_3 y (yMembership_16 hy) (hNormOfNat y intermediateFieldAdjoin_53)
    have b := hPowIdentity_64 i l hl y hy
    have c1 := valueNonneg_87 D k (f i l) y
    rw [one_mul] at a
    calc idealEqLog D k₀ u₀ y * idealEqLog D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have hExpIdentity_3 : NormedAddCommGroupNormedSpaceAddData D (aevalIff_2 ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    addGtMul_6 (unfoldInProof_4 hT (Nat.pow_le_pow_right hsB (by omega))) minimalPeriodInProof
  have hBZ : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv + 2) ^ cS ≤ B :=
    le_trans (powBoundInProof_934 (X + Y) k k₀ κ cS continuousGtFderiv) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have subalgebraInProof_4 : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact expLePow_15 cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, mvPowerSeries_2 D Γ 1 (k₀ + k) v ∧
      (∀ i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y →
        idealEqLog D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, unfoldUnfoldMapMap, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact hGLeSize i l hl y hy
      · rw [valueEqZero_648]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, hvImpl, hv1, hv2Impl⟩ := ih (by omega)
      have intermediateFieldInProof_131 := subGt_6 hExpIdentity_3 hvImpl ((2 : ℂ) ^ j)
      have hunitInProof_8 : ForAllDataFamCondition D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold ForAllDataFamCondition ForAllDataInProof
        intro i l hl y hy
        rw [normIdentity_18, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * idealEqLog D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, hubImpl, hu2⟩ := hSc (k₀ + k) _ _ hcKImpl hBZ intermediateFieldInProof_131 hunitInProof_8
      unfold ForAllDataInProof at hu2
      have hPMemS : ∀ y ∈ D.X, ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y →
          idealEqLog D (k₀ + k) u y ≤ E := by
        intro y hy intermediateFieldAdjoin_53
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact hdec (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [hubImpl y hy]) y hy intermediateFieldAdjoin_53
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, unfoldHy_2 hvImpl (unfoldHy hu _), fun i l hl y hy => ?_,
        fun y hy intermediateFieldAdjoin_53 => ?_⟩
      · by_cases intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y
        · have h2 : idealEqLog D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy intermediateFieldAdjoin_53
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : idealEqLog D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * idealEqLog D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold idealEqLog; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := hgSImpl i l hl y hy intermediateFieldAdjoin_53
          have b := hv2Impl y (yMembership_16 hy) intermediateFieldAdjoin_53
          have c := hPMemS y (yMembership_16 hy) intermediateFieldAdjoin_53
          have s1 := subLeAdd_10 D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := addBound_316 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [normIdentity_18, hn2] at s2
          have hpowImpl : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have q1Impl : (2⁻¹ : ℝ) ^ j * idealEqLog D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have q2Impl : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 subalgebraInProof_4
          nlinarith
      · have b := hv2Impl y hy intermediateFieldAdjoin_53
        have c := hPMemS y hy intermediateFieldAdjoin_53
        have s2 := addBound_316 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [normIdentity_18, hn2] at s2
        have q1Impl : (2⁻¹ : ℝ) ^ j * idealEqLog D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, hvImpl, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, hvImpl, ?_⟩
  unfold ForAllDataFamCondition ForAllDataInProof
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (powLeExp_23 κ)

end PureShimura.FixedLocusForms
