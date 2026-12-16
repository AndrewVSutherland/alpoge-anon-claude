import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SubmatrixDet
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SpaceEqSubmatrixDet
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ALtDet
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.MvPolynomialMemMatrix
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.MatrixEqMul
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.ContinuousMatrix

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.VecMulVecStarTheory

namespace Arithmetic.Hyperbolic

open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ConjTransposeVecMulVecTraceVecMulTheory
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.PosDefIffEigenvaluesPosGeomMeanLeTheory
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ExistsContinuousSumOneOfIsOpenIsTheory
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ConjTransposeVecMulVecPairingTheory
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.MatrixVecMulVecMatrixSubmatrixTheory

private def SpaceDetIdentityCondition {N R : ℕ} (n : ℕ) (H : Space N → Fin N → Fin N → ℂ)
    (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (φ : Space N → ℝ) (y : Space N)
    (c : Matrix (Fin R) (Fin R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : Space R, m * detIdentity x ≤ (star x ⬝ᵥ c *ᵥ x).re) ∧
  (Matrix.of (H y) * matrixInProof_205 (fun i l => MvPolynomial.eval y (σ i l)) c).trace.re < n ∧
  Real.exp (-φ y) <
    submatrixDet_2 n (matrixInProof_218 y * matrixInProof_205 (fun i l => MvPolynomial.eval y (σ i l)) c * matrixInProof_218 y)

private theorem matrixIdentity_482 {N R : ℕ} (s : Fin R → Space N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    matrixInProof_205 s (c₁ + c₂) = matrixInProof_205 s c₁ + matrixInProof_205 s c₂ := by
  simp only [matrixInProof_205, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem matrixIdentity_480 {N R : ℕ} (s : Fin R → Space N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    matrixInProof_205 s (t • c) = t • matrixInProof_205 s c := by
  simp only [matrixInProof_205, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem distBoundEqDetIdentity {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : Space R) :
    distBound_4 (Sᴴ * S) w = detIdentity (S *ᵥ w) := by
  unfold distBound_4 detIdentity
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem isHermitianInProof_2 {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem starIdentity_21 {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : Space R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem matrixIdentity_487 {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → Space N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * matrixInProof_205 s (a • c₁ + b • c₂)).trace.re = a * (A * matrixInProof_205 s c₁).trace.re + b * (A * matrixInProof_205 s c₂).trace.re := by
  rw [matrixIdentity_482, matrixIdentity_480, matrixIdentity_480, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]


theorem formHeightHspan : CardConditionCondition := by
  intro fderivInProof_19 hclosedInProof_3 formHeightImpl N n C δ φ hsup
  obtain ⟨hcpt, ⟨R, e, σ, hhom, hspanImpl⟩, hptImpl⟩ := hclosedInProof_3 N n C.toCone
  obtain ⟨⟨H, hHc, hH⟩, ⟨b0Impl, hb0Impl⟩, -, -⟩ := formHeightImpl N n C δ φ hsup.1
  set S : Set (Space N) := {y ∈ C.pts | detIdentity y = 1} with hSdef
  set s : Space N → Fin R → Space N := fun y i l => MvPolynomial.eval y (σ i l) with hsdef
  have hPts : ∀ y ∈ C.pts, ∀ i, C.EqnCondition y (s y i) := fun y hy i =>
    (hspanImpl y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have polynomialEval_20 : ∀ y ∈ C.pts, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine valueEqZero_269 ((hH y hy).1) fun V a => ?_
    have := ((hb0Impl y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ SpaceDetIdentityCondition n H σ φ y c} := by
    rintro y ⟨hy, hy1⟩ c₁ ⟨hh₁, ⟨m₁, hm₁, smulRe_3⟩, hΦ₁, hSubMembershipBound⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, smulRe_2⟩, hΦ₂, smulRe⟩ a b ha hb hab
    obtain ⟨V, hV⟩ := (hptImpl y hy).2.1
    have hValuationEqOne_4 : ∀ i, s y i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space N)) :=
      fun i => (hptImpl y hy).2.2.1 _ hV _ (hPts y hy i)
    obtain ⟨U, M, extInProof_24⟩ := matrixEqMul_35 hy1 hValuationEqOne_4
    refine ⟨(isHermitianInProof_2 hh₁ a).add (isHermitianInProof_2 hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [starIdentity_21]
      nlinarith [mul_le_mul_of_nonneg_left (smulRe_3 x) ha, mul_le_mul_of_nonneg_left (smulRe_2 x) hb]
    · show (Matrix.of (H y) * matrixInProof_205 (s y) (a • c₁ + b • c₂)).trace.re < n
      rw [matrixIdentity_487]
      have h1 : a * (Matrix.of (H y) * matrixInProof_205 (s y) c₁).trace.re ≤ a * n := mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * matrixInProof_205 (s y) c₂).trace.re ≤ b * n := mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin R) (Fin R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : Space R,
          m * detIdentity x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, hCastNonnegIdentity⟩
        exact (posDefInProof_8 hc hm hCastNonnegIdentity).posSemidef.transpose.conjTranspose_mul_mul_same M
      have hMatrixPosSemidef : ∀ c : Matrix (Fin R) (Fin R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          submatrixDet_2 n (matrixInProof_218 y * matrixInProof_205 (s y) c * matrixInProof_218 y) =
            (Mᴴ * cᵀ * M).det.re * cardEqT (N := N) (fun a l => U l a) := fun c hc => by
        rw [extInProof_24 c, submatrixDetEqDet fderivInProof_19 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, smulRe_3⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, smulRe_2⟩
      have hSmulRe := hMatrixPosSemidef c₁ hP₁ ▸ hSubMembershipBound
      have hSmulRe_2 := hMatrixPosSemidef c₂ hP₂ ▸ smulRe
      have schemeAt_5 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < cardEqT (N := N) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos schemeAt_5 hg
        linarith [Real.exp_pos (-φ y)]
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := aLtDet (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos (Real.exp_pos (-φ y)) hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 hSmulRe
          · simpa using (div_lt_iff₀ hg).2 hSmulRe_2)
      have hSphereMembership_4 : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) < submatrixDet_2 n (matrixInProof_218 y * matrixInProof_205 (s y) (a • c₁ + b • c₂) * matrixInProof_218 y)
      rw [hMatrixPosSemidef _ hSphereMembership_4, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ c, SpaceDetIdentityCondition n H σ φ y c →
      ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → SpaceDetIdentityCondition n H σ φ p.1 p.2 := by
    rintro y ⟨hy, hy1⟩ c ⟨⟨m, hm, hCastNonnegIdentity⟩, hΦ, hΓ⟩
    have hscImpl : Continuous fun p : Space N × Matrix (Fin R) (Fin R) ℂ => s p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (σ i l)).comp continuous_fst
    have hF : Continuous fun p : Space N × Matrix (Fin R) (Fin R) ℂ => matrixInProof_205 (s p.1) p.2 :=
      spaceGtMatrix.comp (hscImpl.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : Space N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}, p.1 ∈ C.pts := fun p hp => hp.1
    have hAevalEqAlgebraMap_4 : ContinuousWithinAt (fun p : Space N × Matrix (Fin R) (Fin R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, c) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, c)) (hHc y hy) continuous_fst.continuousWithinAt hT
    have hContinuousGt : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have hContinuousWithinAtGt : ContinuousWithinAt (fun p : Space N × Matrix (Fin R) (Fin R) ℂ =>
        (Matrix.of (H p.1) * matrixInProof_205 (s p.1) p.2).trace.re) {p | p.1 ∈ S} (y, c) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, c))
        (f := fun p : Space N × Matrix (Fin R) (Fin R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), matrixInProof_205 (s p.1) p.2))
        hContinuousGt.continuousAt (hAevalEqAlgebraMap_4.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : Space N × Matrix (Fin R) (Fin R) ℂ => Real.exp (-φ p.1))
        {p | p.1 ∈ S} (y, c) := by
      have : ContinuousWithinAt φ C.pts y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact (this.comp continuous_fst.continuousWithinAt hT).neg.rexp
    have hQuotientEqCircleMap : Continuous fun p : Space N × Matrix (Fin R) (Fin R) ℂ =>
        submatrixDet_2 n (matrixInProof_218 p.1 * matrixInProof_205 (s p.1) p.2 * matrixInProof_218 p.1) :=
      continuousSubmatrixDet.comp
        (((continuousMatrix_2.comp continuous_fst).matrix_mul hF).matrix_mul (continuousMatrix_2.comp continuous_fst))
    have h1 : ∀ᶠ p in 𝓝[{p : Space N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        (Matrix.of (H p.1) * matrixInProof_205 (s p.1) p.2).trace.re < n :=
      hContinuousWithinAtGt.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : Space N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        Real.exp (-φ p.1) < submatrixDet_2 n (matrixInProof_218 p.1 * matrixInProof_205 (s p.1) p.2 * matrixInProof_218 p.1) :=
      hφw.eventually_lt hQuotientEqCircleMap.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, c)).eventually (spaceLeStar hm hCastNonnegIdentity)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have hNeInProof : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ SpaceDetIdentityCondition n H σ φ y c := by
    rintro y ⟨hy, hy1⟩
    obtain ⟨V, hV, hDerivation_3, hSmulRe_3⟩ := hsup.2 y hy
    have hVs : ∀ j, V j ∈ Submodule.span ℂ (Set.range (s y)) := fun j =>
      (hspanImpl y hy (V j)).1 (by simpa using hV.2.1 j.succ)
    choose Sc hSc using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hVs j)
    set S' : Matrix (Fin n) (Fin R) ℂ := Matrix.of Sc
    have hξ : ∀ ξ : Space N, ξ ⬝ᵥ y = 0 → detIdentity (fun j => ξ ⬝ᵥ V j) = distBound_4 (S'ᴴ * S') fun i => ξ ⬝ᵥ s y i := by
      intro ξ _
      rw [distBoundEqDetIdentity]
      congr 1
      funext j
      rw [← hSc j, dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hIsHermitianEqMatrix : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    have mvPowerSeriesConstantCoeff_4 := distBoundEqMatrix hy1 (hH y hy).1 (polynomialEval_20 y hy) hIsHermitianEqMatrix hξ
    have hValueNonneg_44 := spaceEqSubmatrixDet fderivInProof_19 hy1 hIsHermitianEqMatrix hξ
    simp only [(hH y hy).2] at hDerivation_3
    rw [mvPowerSeriesConstantCoeff_4] at hDerivation_3
    rw [hy1, one_pow, mul_one, hValueNonneg_44] at hSmulRe_3
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin R) (Fin R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hMatrixEqBy_3 : ∀ᶠ t in 𝓝 (0 : ℝ), (Matrix.of (H y) * matrixInProof_205 (s y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * matrixInProof_205 (s y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (spaceGtMatrix.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hDerivation_3)
    have hExpLtSubmatrixDet : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) <
        submatrixDet_2 n (matrixInProof_218 y * matrixInProof_205 (s y) (S'ᴴ * S' + t • 1) * matrixInProof_218 y) := by
      have : Continuous fun t : ℝ => submatrixDet_2 n (matrixInProof_218 y * matrixInProof_205 (s y) (S'ᴴ * S' + t • 1) *
          matrixInProof_218 y) :=
        continuousSubmatrixDet.comp ((continuous_const.matrix_mul
          (spaceGtMatrix.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using hSmulRe_3)
    have logHeightLeFinrank : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (hMatrixEqBy_3.and hExpLtSubmatrixDet)
    obtain ⟨t, ⟨hAndSelfMemNhdsWithin_2, hAndSelfMemNhdsWithin⟩, ht⟩ := (logHeightLeFinrank.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, hIsHermitianEqMatrix.add (isHermitianInProof_2 Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩, hAndSelfMemNhdsWithin_2, hAndSelfMemNhdsWithin⟩
    have := distBoundEqDetIdentity S' x
    unfold distBound_4 at this
    have hx : 0 ≤ detIdentity (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = detIdentity x := by
      simp only [detIdentity, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have complexInProof_22 : ∀ y ∈ S, ∀ c, SpaceDetIdentityCondition n H σ φ y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      SpaceDetIdentityCondition n H σ φ (a • y) c := by
    rintro y ⟨hy, hy1⟩ c ⟨hCastNonnegIdentity, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have hsa : s (a • y) = fun i => a ^ e • s y i := by
      funext i l
      simp [s, mvPolynomialIdentity_5 (hhom i l) a y, smul_eq_mul]
    have hae : ‖a ^ e‖ = 1 := by rw [norm_pow, ha, one_pow]
    have hAnalyticOnNhdEqIsOpenBall : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine isHermitianSpaceEq (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((hb0Impl y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, distBoundIdentity, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨hCastNonnegIdentity, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * matrixInProof_205 (s (a • y)) c).trace.re < n
      rw [hAnalyticOnNhdEqIsOpenBall, hsa, matrixIdentity_291 _ _ hae]
      exact hΦ
    · show Real.exp (-φ (a • y)) < submatrixDet_2 n (matrixInProof_218 (a • y) * matrixInProof_205 (s (a • y)) c * matrixInProof_218 (a • y))
      rw [hφa, hsa, matrixIdentity_291 _ _ hae, matrixIdentity_344 _ ha]
      exact hΓ
  obtain ⟨c, hc⟩ := mvPolynomialMemMatrix hcpt (fun y hy => hy.2) _ hconv hopen hNeInProof complexInProof_22
  refine ⟨R, e, σ, c, hhom, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨hIsHermitianEqMatrix, ⟨m, hm, hCastNonnegIdentity⟩, hΦ, hΓ⟩ := hc y hyS
  refine ⟨hPts y hy, fun V hV => (hspanImpl y hy V).1 hV, posDefInProof_8 hIsHermitianEqMatrix hm hCastNonnegIdentity, fun b _ hξ => ⟨?_, ?_⟩⟩
  · have := distBoundEqMatrix hy1 (hH y hy).1 (polynomialEval_20 y hy) hIsHermitianEqMatrix hξ
    simp only [(hH y hy).2]
    rw [this]
    exact hΦ.le
  · rw [spaceEqSubmatrixDet fderivInProof_19 hy1 hIsHermitianEqMatrix hξ]
    exact hΓ.le

end Arithmetic.Hyperbolic
