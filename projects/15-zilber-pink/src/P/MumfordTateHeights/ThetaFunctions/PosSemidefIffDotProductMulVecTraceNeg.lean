import P.MumfordTateHeights.ThetaFunctions.LtOfLeOfNeSubAddCancel
import P.MumfordTateHeights.ThetaFunctions.TraceTraceSingleMul
import P.SiegelModularVarieties.SiegelComplexStructures.Bound

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {t : matrixSymplecticGroup g ℝ} {τ τ' : Pt g}

def addSubgroupLam (ε : ℝ) (t : matrixSymplecticGroup g ℝ) : Prop := 0 < ε ∧ (-(J (Fin g) ℝ * t) - ε • 1).PosSemidef
def SubIffCondition_2 (t : matrixSymplecticGroup g ℝ) (τ : Pt g) : Prop := τ ∈ pNeEval g ∧ ofRealIdentity τ * t = t * ofRealIdentity τ

theorem evalEqSuccAbove {A B : matrixSymplecticGroup g ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (Y : matrixSymplecticGroup g ℝ) :
    0 ≤ (Yᵀ * A * Y * B).trace ∧ (A.PosDef → (Yᵀ * A * Y * B).trace = 0 → Y = 0) := by
  obtain ⟨R, rfl⟩ := MapTraceTraceTheory.sIdentity_4 B hB
  rw [show (Yᵀ * A * Y * (Rᵀ * R)).trace = ((Y * Rᵀ)ᵀ * A * (Y * Rᵀ)).trace by
    rw [← mul_assoc, trace_mul_comm, transpose_mul, transpose_transpose]; simp only [mul_assoc]]
  exact ⟨(hA.conjTranspose_mul_mul_same (Y * Rᵀ)).trace_nonneg, fun h e => hB.isUnit.mul_right_cancel (by
    rw [← mul_assoc, yEqZero_18 h e, zero_mul, zero_mul])⟩

theorem matrixGeneralLinearGroup (A : matrixSymplecticGroup g ℝ) (ε : ℝ) : (J (Fin g) ℝ)ᴴ * (-(J (Fin g) ℝ * A) - ε • 1) * J (Fin g) ℝ = -(A * J (Fin g) ℝ) - ε • 1 := by
  rw [conjTranspose_eq_transpose_of_trivial, J_transpose]
  simp [mul_sub, add_mul, ← mul_assoc, J_squared, sub_eq_add_neg, mul_add]

theorem posDefInProof_30 {A : matrixSymplecticGroup g ℝ} (h : (-(J (Fin g) ℝ * A)).PosDef) : (-(A * J (Fin g) ℝ)).PosDef := by
  have := matrixGeneralLinearGroup A 0
  simp only [zero_smul, sub_zero] at this
  exact this ▸ h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)))

theorem addSubgroupLam.aIdentity {ε : ℝ} (h : addSubgroupLam ε t) : (-(J (Fin g) ℝ * t)).PosDef := by
  simpa using PosDef.posSemidef_add h.2 (PosDef.one.smul h.1)

theorem addSubgroupLam.aevalIdentity_2 {ε : ℝ} (h : addSubgroupLam ε t) : SubringIsHomogeneousOneData t := by
  have := h.aIdentity.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg] at this
  rw [SubringIsHomogeneousOneData, this, neg_add_cancel]

theorem mvPolynomialEqAdjoin {A : matrixSymplecticGroup g ℝ} (hs : Aᵀ = A) {a ε : ℝ} (h : ∀ i j, |A i j| ≤ a) (hε : Fintype.card (idealMvPowerSeries_2 g) * a ≤ ε) :
    (A + ε • 1).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨by simp [IsHermitian, hs], fun x => ?_⟩
  have h1 : ∑ i, ∑ j, -(a / 2 * (x i * x i) + a / 2 * (x j * x j)) ≤ x ⬝ᵥ A *ᵥ x := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (mul_self_nonneg (x i + x j)),
      mul_nonneg (sub_nonneg.2 this.2) (mul_self_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at h1
  have h2 : 0 ≤ ∑ i, x i * x i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [show x ⬝ᵥ x = ∑ i, x i * x i from rfl]
  linarith [mul_le_mul_of_nonneg_right hε h2]

theorem mulBoundInProof_18 {A : matrixSymplecticGroup g ℝ} {a : ℝ} (h : ∀ i j, |A i j| ≤ a) (i j) : |(J (Fin g) ℝ * A) i j| ≤ a ∧ |(A * J (Fin g) ℝ) i j| ≤ a := by
  constructor
  · rcases i with i | i <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _
  · rcases j with j | j <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _

theorem addSubgroupLam.add {ε δ a : ℝ} (h : addSubgroupLam (ε + δ) t) (h0 : 0 < ε) {u : matrixSymplecticGroup g ℝ} (hu : SubringIsHomogeneousOneData u) (ha : ∀ i j, |u i j| ≤ a)
    (hδ : Fintype.card (idealMvPowerSeries_2 g) * a ≤ δ) : addSubgroupLam ε (t + u) := by
  refine ⟨h0, ?_⟩
  convert h.2.add (mvPolynomialEqAdjoin (A := -(J (Fin g) ℝ * u)) (by
    rw [transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg, eq_neg_of_add_eq_zero_left hu])
    (fun i j => (abs_neg _).trans_le (mulBoundInProof_18 ha i j).1) hδ) using 1
  rw [mul_add]
  module

theorem addSubgroupLam.conv {ε δ a b : ℝ} {u : matrixSymplecticGroup g ℝ} (h : addSubgroupLam ε t) (h' : addSubgroupLam δ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < a + b) :
    addSubgroupLam (a * ε + b * δ) (a • t + b • u) := by
  refine ⟨by nlinarith [h.1, h'.1, mul_nonneg ha h.1.le, mul_nonneg hb h'.1.le, mul_pos e (mul_pos h.1 h'.1),
    mul_nonneg ha (mul_self_nonneg ε), mul_nonneg hb (mul_self_nonneg δ)], ?_⟩
  convert (h.2.smul ha).add (h'.2.smul hb) using 1
  rw [mul_add, mul_smul_comm, mul_smul_comm]
  module

theorem continuousAtGtOfReal {α : Type} [TopologicalSpace α] {a b : α → Matrix (Fin g) (Fin g) ℝ} (ha : Continuous a)
    (hb : Continuous b) {x : α} (u : IsUnit (b x).det) :
    ContinuousAt (fun x => (a x * (b x)⁻¹).map ofReal + I • (b x)⁻¹.map ofReal) x := by
  have c1 : ContinuousAt (fun x => (b x)⁻¹) x :=
    (continuousAt_matrix_inv (b x) (NormedRing.inverse_continuousAt u.unit)).comp hb.continuousAt
  have c2 : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map ofReal := continuous_id.matrix_map continuous_ofReal
  exact (c2.continuousAt.comp (ha.continuousAt.mul c1)).add ((c2.continuousAt.comp c1).const_smul I)

variable (h1 : coefficientNormImpl)
include h1

theorem posDefNegInjective (h : τ ∈ pNeEval g) {a c : ℝ} (ha : ∀ i j, |ofRealIdentity τ i j| ≤ a) (c0 : 0 < c)
    (hc : Fintype.card (idealMvPowerSeries_2 g) * a ≤ c) : addSubgroupLam c⁻¹ (ofRealIdentity τ) := by
  obtain ⟨j1Impl, -, hValuationSubringGtPowerSeries, -⟩ := (h1 g).1 τ h
  have p := posDefInProof_30 hValuationSubringGtPowerSeries
  have s : (ofRealIdentity τ * J (Fin g) ℝ)ᵀ = ofRealIdentity τ * J (Fin g) ℝ := neg_injective p.1.eq
  have e : matrixInProof_17 τ * (ofRealIdentity τ * J (Fin g) ℝ) = -1 := by
    rw [matrixInProof_17]; linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ - J (Fin g) ℝ * j1Impl * J (Fin g) ℝ
  have e' : ofRealIdentity τ * J (Fin g) ℝ * matrixInProof_17 τ = -1 := by rw [mul_assoc, matrixIdentity_255, j1Impl]
  refine ⟨inv_pos.2 c0, ?_⟩
  convert ((p.posSemidef.conjTranspose_mul_mul_same (matrixInProof_17 τ - c⁻¹ • 1)).add
    ((mvPolynomialEqAdjoin s (fun i j => (mulBoundInProof_18 ha i j).2) hc).smul (mul_self_nonneg c⁻¹))) using 1
  rw [conjTranspose_sub, hValuationSubringGtPowerSeries.1.eq, conjTranspose_smul, conjTranspose_one, star_trivial, ← matrixInProof_17]
  simp only [sub_mul, mul_sub, mul_neg, neg_mul, e, e', smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
    smul_smul, inv_mul_cancel_right₀ c0.ne']
  module

theorem existsIsUnitFactorial_5 {ε : ℝ} (h : addSubgroupLam ε t) (f : SubIffCondition_2 t τ) {A : matrixSymplecticGroup g ℝ} (hA : A * t = t * A) : ofRealIdentity τ * A = A * ofRealIdentity τ := by
  obtain ⟨j1Impl, -, hValuationSubringGtPowerSeries, -⟩ := (h1 g).1 τ f.1
  have a := evalEqSuccAbove h.aIdentity.posSemidef (posDefInProof_30 hValuationSubringGtPowerSeries) (ofRealIdentity τ * A - A * ofRealIdentity τ)
  have b := evalEqSuccAbove hValuationSubringGtPowerSeries.posSemidef (posDefInProof_30 h.aIdentity) (ofRealIdentity τ * A - A * ofRealIdentity τ)
  refine sub_eq_zero.1 (a.2 h.aIdentity (le_antisymm (le_of_le_of_eq (le_add_of_nonneg_right b.1) ?_) a.1))
  rw [← trace_add, matrixInProof_17, ← trace_zero (idealMvPowerSeries_2 g) ℝ]
  generalize (ofRealIdentity τ * A - A * ofRealIdentity τ)ᵀ = Z
  congr 1
  linear_combination (norm := noncomm_ring) Z * J (Fin g) ℝ * (j1Impl * A * t - t * A * j1Impl - hA - f.2 * A * ofRealIdentity τ -
    ofRealIdentity τ * hA * ofRealIdentity τ - ofRealIdentity τ * A * f.2) * J (Fin g) ℝ

theorem isUnitMulLeftCancelEq (h : τ ∈ pNeEval g) (h' : τ' ∈ pNeEval g) (k : ofRealIdentity τ * ofRealIdentity τ' = ofRealIdentity τ' * ofRealIdentity τ) : τ' = τ := by
  obtain ⟨j1Impl, -, j2Impl, -⟩ := (h1 g).1 τ h
  obtain ⟨hValuationSubringGtPowerSeries, -, hPowerSeriesGt, -⟩ := (h1 g).1 τ' h'
  refine (h1 g).2.1 h' h ((j2Impl.add hPowerSeriesGt).isUnit.mul_left_cancel ?_)
  rw [matrixInProof_17, matrixInProof_17]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (j1Impl - hValuationSubringGtPowerSeries - k)

theorem submatrixLeTrace (ht : SubringIsHomogeneousOneData t) (f : SubIffCondition_2 t τ) : 2 * |(ofRealIdentity τ * t).trace| ≤ Fintype.card (idealMvPowerSeries_2 g) - (t * t).trace := by
  obtain ⟨j1Impl, j2Impl, hValuationSubringGtPowerSeries, -⟩ := (h1 g).1 τ f.1
  have k : ∀ u : matrixSymplecticGroup g ℝ, SubringIsHomogeneousOneData u → ofRealIdentity τ * u = u * ofRealIdentity τ → 2 * (ofRealIdentity τ * u).trace ≤ Fintype.card (idealMvPowerSeries_2 g) - (u * u).trace :=
    fun u (hu : _ = _) e => by
      have := (evalEqSuccAbove hValuationSubringGtPowerSeries.posSemidef (posDefInProof_30 hValuationSubringGtPowerSeries) (ofRealIdentity τ + u)).1
      rw [SubringIsHomogeneousOneData] at j2Impl
      rw [show (ofRealIdentity τ + u)ᵀ * matrixInProof_17 τ * (ofRealIdentity τ + u) * -(ofRealIdentity τ * J (Fin g) ℝ) = J (Fin g) ℝ * (ofRealIdentity τ * u + ofRealIdentity τ * u - 1 + u * u) * J (Fin g) ℝ by
        rw [matrixInProof_17, transpose_add]
        linear_combination (norm := noncomm_ring) (j2Impl + hu) * ofRealIdentity τ * (ofRealIdentity τ + u) * ofRealIdentity τ * J (Fin g) ℝ +
          J (Fin g) ℝ * (j1Impl - e - (ofRealIdentity τ + u) * (j1Impl * ofRealIdentity τ + e * ofRealIdentity τ + u * j1Impl)) * J (Fin g) ℝ,
        trace_mul_comm, ← mul_assoc, J_squared] at this
      simp only [neg_mul, one_mul, trace_neg, trace_add, trace_sub, trace_one] at this
      linarith
  have a := k t ht f.2
  have b := k (-t) (by rw [SubringIsHomogeneousOneData, transpose_neg, neg_mul, mul_neg, ← neg_add, show _ = _ from ht, neg_zero]) (by simp [f.2])
  simp only [mul_neg, neg_mul, neg_neg, trace_neg] at b
  cases abs_cases (ofRealIdentity τ * t).trace <;> linarith

theorem addSubgroupLam.algebraicIndependentEqZero {ε : ℝ} (h : addSubgroupLam ε t) (f : τ ∈ pNeEval g) : ε * (matrixInProof_17 τ).trace ≤ (-(t * ofRealIdentity τ)).trace := by
  have := (evalEqSuccAbove (matrixGeneralLinearGroup t ε ▸ h.2.conjTranspose_mul_mul_same _) ((h1 g).1 τ f).2.2.1 1).1
  rwa [transpose_one, one_mul, mul_one, sub_mul, neg_mul, mul_assoc, matrixIdentity_255, smul_mul_assoc, one_mul, trace_sub,
    trace_smul, sub_nonneg] at this

theorem addSubgroupLam.valuationLePow {ε : ℝ} (h : addSubgroupLam ε t) (f : SubIffCondition_2 t τ) :
    2 * (ε * (matrixInProof_17 τ).trace) ≤ Fintype.card (idealMvPowerSeries_2 g) - (t * t).trace := by
  have := h.algebraicIndependentEqZero h1 f.1
  rw [← f.2, trace_neg] at this
  linarith [submatrixLeTrace h1 h.aevalIdentity_2 f, neg_abs_le (ofRealIdentity τ * t).trace]

theorem existsValuationSubringAlgebraMap (b : ℝ) : IsCompact {τ ∈ pNeEval g | (matrixInProof_17 τ).trace ≤ b} := by
  let K : Set (matrixSymplecticGroup g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧ J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ Q.trace ≤ b}
  have hK : IsCompact K := (isCompact_Icc (a := -b) (b := b)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and (isClosed_le (by fun_prop) continuous_const)))
    fun Q hQ i j => abs_le.1 ((oneLeTrace (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2)
  have k : ∀ Q ∈ K, ∃ τ ∈ pNeEval g, matrixInProof_17 τ = Q := fun Q hQ =>
    (surjectiveMvPolynomial (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1).imp fun τ h =>
      ⟨h.1, by simp [matrixInProof_17, h.2, ← mul_assoc, J_squared]⟩
  let y : matrixSymplecticGroup g ℝ → Matrix (Fin g) (Fin g) ℝ := fun Q => (J (Fin g) ℝ * Q).toBlocks₂₁⁻¹
  let φ : matrixSymplecticGroup g ℝ × Matrix (Fin g) (Fin g) ℝ → Pt g := fun p =>
    ((J (Fin g) ℝ * p.1).toBlocks₁₁ * p.2).map ofReal + I • p.2.map ofReal
  have u : ∀ τ ∈ pNeEval g, IsUnit (τ.map im).det := fun τ h => (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have e : ∀ τ ∈ pNeEval g, φ (matrixInProof_17 τ, y (matrixInProof_17 τ)) = τ := fun τ h => by
    simp only [φ, y, matrixIdentity_255, ofRealIdentity, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ (u τ h),
      nonsing_inv_mul_cancel_right _ _ (u τ h)]
    ext i j
    simp [mul_comm I]
  have c : ∀ a b : Fin g → idealMvPowerSeries_2 g, Continuous fun Q : matrixSymplecticGroup g ℝ => (J (Fin g) ℝ * Q).submatrix a b := fun a b => by fun_prop
  convert hK.image_of_continuousOn (f := fun Q => φ (Q, y Q)) fun Q hQ => ContinuousAt.continuousWithinAt ?_
  · ext τ
    refine ⟨fun h => ⟨_, ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ h.1).2.2.1.posSemidef,
      by rw [matrixIdentity_255, ((h1 g).1 τ h.1).1], h.2⟩, e τ h.1⟩, ?_⟩
    rintro ⟨Q, hQ, rfl⟩
    obtain ⟨τ, h, rfl⟩ := k Q hQ
    simp only [e τ h]
    exact ⟨h, hQ.2.2⟩
  · obtain ⟨τ, h, rfl⟩ := k Q hQ
    have c1 : Continuous fun Q : matrixSymplecticGroup g ℝ => (J (Fin g) ℝ * Q).toBlocks₁₁ := c .inl .inl
    have c2 : Continuous fun Q : matrixSymplecticGroup g ℝ => (J (Fin g) ℝ * Q).toBlocks₂₁ := c .inr .inl
    refine continuousAtGtOfReal c1 c2 ?_
    rw [matrixIdentity_255, ofRealIdentity, toBlocks_fromBlocks₂₁]
    exact isUnit_nonsing_inv_det _ (u τ h)

theorem matrixIff_27 (h : τ ∈ pNeEval g) : SubIffCondition_2 t τ ↔ matrixInProof_36 τ * t.map ofReal * matrixInProof_37 τ = 0 := by
  obtain ⟨-, j2Impl, -, -, gcdCondition_10⟩ := (h1 g).1 τ h
  have a : (ofRealIdentity τ).map ofReal * matrixInProof_37 τ = I • matrixInProof_37 τ := (gcdCondition_10 _).2 rfl
  have mm : ∀ A B : matrixSymplecticGroup g ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal := fun A B =>
    Matrix.map_mul (f := ofRealHom)
  refine ⟨fun f => ?_, fun e => ⟨h, ?_⟩⟩
  · have b : matrixInProof_36 τ = (matrixInProof_37 τ)ᵀ * (J (Fin g) ℝ).map ofReal := by
      rw [show (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ from Matrix.map_J _ ofRealHom]
      simp [matrixInProof_36, matrixInProof_37, J, transpose_fromRows, h.1.eq, fromCols_mul_fromBlocks]
    have c : matrixInProof_36 τ * (ofRealIdentity τ).map ofReal = -I • matrixInProof_36 τ := by
      rw [b, Matrix.mul_assoc, ← mm, eq_neg_of_add_eq_zero_right j2Impl, Matrix.map_neg _ ofReal_neg, mm, Matrix.mul_neg,
        ← Matrix.mul_assoc, transpose_map, ← transpose_mul, a, transpose_smul, Matrix.smul_mul, neg_smul]
    have := congrArg (fun A : matrixSymplecticGroup g ℝ => matrixInProof_36 τ * A.map ofReal * matrixInProof_37 τ) f.2
    simp only [mm, ← Matrix.mul_assoc, c] at this
    rw [Matrix.mul_assoc _ ((ofRealIdentity τ).map ofReal), a, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, neg_smul,
      neg_eq_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
    exact this.resolve_left (by simp)
  · rw [Matrix.mul_assoc, ← fromRows_toRows (_ * matrixInProof_37 τ), matrixInProof_36, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at e
    have b : t.map ofReal * matrixInProof_37 τ = matrixInProof_37 τ * (t.map ofReal * matrixInProof_37 τ).toRows₂ := by
      nth_rw 2 [matrixInProof_37]
      rw [fromRows_mul, ← e, Matrix.one_mul, fromRows_toRows]
    refine sub_eq_zero.1 (add_eq_left.1 ((gcdCondition_10 _).1 (show _ * matrixInProof_37 τ = I • matrixInProof_37 τ from ?_)))
    rw [Matrix.map_add _ ofReal_add, Matrix.map_sub _ ofReal_sub, mm, mm, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, a, Matrix.mul_smul, b, ← Matrix.mul_assoc, a, Matrix.smul_mul, sub_self,
      add_zero]

theorem traceNonneg_2 (h6Impl : GrpOverDetCondition) (h7 : IsSymmMatrixCondition) (h8Impl : LieSubmoduleSubmoduleCondition_5) {𝔫 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔫 τ)
    (hm : ∀ τ' ∈ submoduleSubmodule 𝔫 τ, (-(t * ofRealIdentity τ)).trace ≤ (-(t * ofRealIdentity τ')).trace) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_2 𝔫)
    (ha : ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0) : 0 ≤ (t * (ofRealIdentity τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, a4Impl⟩ := h6Impl g τ h.1
  obtain ⟨-, b1Impl, b2Impl, b3Impl⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := b1Impl Y ha (submoduleIffLinearMap h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ metricStrictBound τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp a4Impl fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have c3Impl := ge_of_tendsto (((by fun_prop : Continuous fun A : matrixSymplecticGroup g ℝ =>
    (t * (ofRealIdentity τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr tendstoGtAtTop
    have d1 := hm _ ((h8Impl g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((b3Impl 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (b2Impl _ hr).1
    rw [show complexOrderIsSymm τ ((r : ℂ) • s) = r • Y by
      rw [← s2, complexOrderIsSymm, complexOrderIsSymm, xiImpl, xiImpl, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [Function.comp_apply] at d1 ⊢
    generalize ofRealIdentity (grpOverComplexOrder τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = ofRealIdentity τ - r • (ofRealIdentity τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) tendstoGtAtTop)
  rw [mul_add, trace_add] at c3Impl
  linarith

theorem existsSubmoduleSubmodule_4 (h5 : LieSubmoduleCondition) (h6Impl : GrpOverDetCondition) (h7 : IsSymmMatrixCondition) (h8Impl : LieSubmoduleSubmoduleCondition_5) (h9Impl : LieSubmoduleSubmoduleCondition) {𝔫 : Lie g} (h : SubSubmoduleCondition 𝔫 τ) {ε : ℝ}
    (c : addSubgroupLam ε t) (ht : t ∈ submoduleInProof_2 𝔫) : ∃ τ₁ ∈ submoduleSubmodule 𝔫 τ, SubIffCondition_2 t τ₁ := by
  have K := existsValuationSubringAlgebraMap (g := g) h1 ((-(t * ofRealIdentity τ)).trace / ε)
  have cc := (h1 g).2.2.1.mono (Set.sep_subset _ fun τ' => (matrixInProof_17 τ').trace ≤ (-(t * ofRealIdentity τ)).trace / ε)
  have hm : ∀ τ' ∈ pNeEval g, (-(t * ofRealIdentity τ')).trace ≤ (-(t * ofRealIdentity τ)).trace → (matrixInProof_17 τ').trace ≤ _ := fun τ' a b =>
    (le_div_iff₀' c.1).2 ((c.algebraicIndependentEqZero h1 a).trans b)
  obtain ⟨τ₁, m1, m0⟩ := (K.of_isClosed_subset (cc.preimage_isClosed_of_isClosed K.isClosed
    ((submoduleInProof_2 𝔫).closed_of_finiteDimensional.preimage (continuous_sub_right (ofRealIdentity τ)))) Set.inter_subset_left).exists_isMinOn
    ⟨τ, ⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩ (f := fun τ => (-(t * ofRealIdentity τ)).trace)
    ((by fun_prop : Continuous fun A : matrixSymplecticGroup g ℝ => (-(t * A)).trace).comp_continuousOn (cc.mono Set.inter_subset_left))
  have prodEqMul : ∀ τ' ∈ submoduleSubmodule 𝔫 τ, (-(t * ofRealIdentity τ₁)).trace ≤ (-(t * ofRealIdentity τ')).trace := fun τ' h' => (le_total _ _).elim
    (fun a => m0 ⟨⟨h'.1, hm τ' h'.1 a⟩, h'.2⟩) (le_trans (m0 ⟨⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩))
  obtain ⟨n1, e, -⟩ := (h9Impl g 𝔫 τ h).2.1 τ₁ ⟨m1.1.1, m1.2⟩
  rw [← e] at prodEqMul
  obtain ⟨j1Impl, -⟩ := (h1 g).1 τ₁ n1.1
  have analyticAtGtPolynomial : ∀ B, ofRealIdentity τ₁ * (ofRealIdentity τ₁ * B - B * ofRealIdentity τ₁) + (ofRealIdentity τ₁ * B - B * ofRealIdentity τ₁) * ofRealIdentity τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) j1Impl * B - B * j1Impl
  have k2Impl : ∀ Y ∈ submoduleInProof_2 𝔫, ofRealIdentity τ₁ * Y + Y * ofRealIdentity τ₁ = 0 → (t * Y).trace = 0 := fun Y hY ha => by
    have e : ofRealIdentity τ₁ * (ofRealIdentity τ₁ * Y - Y * ofRealIdentity τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) j1Impl * (Y + Y) - ofRealIdentity τ₁ * ha
    have c1 := traceNonneg_2 h1 h6Impl h7 h8Impl n1 prodEqMul (mulMemSubmodule_2 n1 hY) (analyticAtGtPolynomial Y)
    have c2 := traceNonneg_2 h1 h6Impl h7 h8Impl n1 prodEqMul (neg_mem (mulMemSubmodule_2 n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, analyticAtGtPolynomial, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith

  exact ⟨τ₁, ⟨m1.1.1, m1.2⟩, n1.1, (sub_eq_zero.1 ((h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (mulMemSubmodule_2 n1 ht))
    fun Z hZImpl => by rw [traceIdentity_7, k2Impl _ (mulMemSubmodule_2 n1 hZImpl) (analyticAtGtPolynomial Z)])).symm⟩

end SiegelModularVarieties.MumfordTateBounds.T
