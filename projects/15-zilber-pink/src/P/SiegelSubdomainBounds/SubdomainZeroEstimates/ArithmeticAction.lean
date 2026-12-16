import P.InvariantKernelsAndNorms.WeightFiltrations.LieTry
import P.InvariantKernelsAndNorms.RootOfUnityAverages.OfRealHomEvalEqProdRoots
import P.InvariantKernelsAndNorms.RootOfUnityAverages.IsHermitianConjTransposeEq
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.SubmoduleMatrix
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.FromBlocksHc

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix Complex
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR SubringIsHomogeneousOneData coefficientNormInProof_2 zmultiplesInProof matrixInProof_17 spanBound MatrixIsSymmHermiteHermiteData)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
variable {g M : ℕ} {τ : Pt g} {S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℝ} {β : ℝ}

def submoduleInProof_23 (S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℝ) : Prop := Sᵀ * J (Fin g) ℝ * S = 0 ∧ Function.Injective S.mulVec ∧
  ∃ Z : Matrix (idealMvPowerSeries_2 g) (Fin g) ℤ, S = Z.map (Int.castRingHom ℝ)
def subgroupEquiv (τ : Pt g) (S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℝ) : ℝ := (Sᵀ * matrixInProof_17 τ * S).det
def primrecGtEncode (τ : Pt g) (S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℝ) : ℂ := (matrixInProof_36 τ * S.map ofReal).det
def isUnitIffEval (M : ℕ) (τ : Pt g) : ℝ := (‖spanBound M τ‖ ^ 2) ^ 2 * (τ.map im).det

theorem existsComapIdentityOfReal (τ : Pt g) : τ = matrixInProof_12 (τ.map re) + I • matrixInProof_12 (τ.map im) :=
  Matrix.ext fun i j => (re_add_im (τ i j)).symm.trans (congrArg _ (mul_comm _ _))
theorem valuationLtIsAlgebraic (h : τ ∈ pNeEval g) (l : Sᵀ * J (Fin g) ℝ * S = 0) : subgroupEquiv τ S * (τ.map im).det = ‖primrecGtEncode τ S‖ ^ 2 := by
  have u := h.2.det_pos.ne'.isUnit
  have y1Impl := mul_nonsing_inv _ u
  have y2 := nonsing_inv_mul _ u
  have mvPolynomialBound_2 : (τ.map re)ᵀ = τ.map re := h.1.map _
  have subIsSymm : (τ.map im)ᵀ = τ.map im := h.1.map _
  have e := existsComapIdentityOfReal τ
  rw [subgroupEquiv, primrecGtEncode, matrixInProof_17, ofRealIdentity, ← fromRows_toRows S, matrixInProof_36, fromRows_map, fromCols_mul_fromRows]
  rw [← fromRows_toRows S] at l
  generalize τ.map re = X, τ.map im = Y, S.toRows₁ = A, S.toRows₂ = B at *
  generalize Y⁻¹ = Z at *
  simp only [transpose_fromRows, J, fromBlocks_multiply, fromBlocks_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, neg_neg] at l ⊢
  have e1 : A.map ofReal + -(τ * B.map ofReal) = matrixInProof_12 (A - X * B) - I • matrixInProof_12 (Y * B) := by
    rw [e, map_sub, map_mul, map_mul, add_mul, smul_mul_assoc]
    exact (sub_eq_add_neg _ _).symm.trans (sub_sub _ _ _).symm
  have e2 : ∀ a b : Matrix (Fin g) (Fin g) ℝ, (matrixInProof_12 a - I • matrixInProof_12 b)ᴴ = matrixInProof_12 aᵀ + I • matrixInProof_12 bᵀ := fun a b =>
    Matrix.ext fun i j => by simp [SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_199]
  have e3Impl : ∀ a b d e : Matrix (Fin g) (Fin g) ℝ, (matrixInProof_12 a + I • matrixInProof_12 b) * matrixInProof_12 Z * (matrixInProof_12 d - I • matrixInProof_12 e) =
      matrixInProof_12 (a * Z * d + b * Z * e) + I • matrixInProof_12 (b * Z * d - a * Z * e) := fun a b d e => by
    simp only [map_add, map_sub, map_mul, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, I_mul_I,
      neg_smul, one_smul]
    abel
  have e4 := congrArg det (e3Impl (A - X * B)ᵀ (Y * B)ᵀ (A - X * B) (Y * B))
  have d : ∀ a : Matrix (Fin g) (Fin g) ℝ, (matrixInProof_12 a).det = (a.det : ℝ) := fun a => (ofRealHom.map_det a).symm
  rw [← e2, det_mul, det_mul, det_conjTranspose, mul_right_comm, ← e1, transpose_sub, transpose_mul, transpose_mul, mvPolynomialBound_2, subIsSymm,
    mul_assoc Bᵀ Y, y1Impl, mul_assoc _ Z (Y * B), ← mul_assoc Z, y2, show Bᵀ * 1 * (A - X * B) - (Aᵀ - Bᵀ * X) * (1 * B) = 0 by
      rw [← l]; simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel, map_zero, smul_zero, add_zero, d, d, show star _ * _ = _ from conj_mul' _] at e4
  rw [← mul_one (_ ^ 2), ← det_one (n := Fin g), ← y2, det_mul Z, ← mul_assoc (_ ^ 2), show _ * Z.det = _ by exact_mod_cast e4]
  congr 2
  clear * -
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_mul, mul_zero]
  abel

theorem subgroupEquivPos (h : τ ∈ pNeEval g) (l : submoduleInProof_23 S) : 0 < subgroupEquiv τ S :=
  (((coefficientNormInProof_2 g).1 τ h).2.2.1.conjTranspose_mul_mul_same l.2.1).det_pos

theorem low (h : τ ∈ pNeEval g) (l : submoduleInProof_23 S) (b0Impl : 0 < β) (b : ∀ i j, |(ofRealIdentity τ * J (Fin g) ℝ) i j| ≤ β) :
    1 ≤ ((Fintype.card (idealMvPowerSeries_2 g) ^ 2 + 1) * β) ^ g * subgroupEquiv τ S := by
  obtain ⟨a1, -, a2, -⟩ := (coefficientNormInProof_2 g).1 τ h
  obtain ⟨t, ht⟩ : ∃ t, t = (Fintype.card (idealMvPowerSeries_2 g) ^ 2 + 1) * β := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have e : matrixInProof_17 τ * (ofRealIdentity τ * J (Fin g) ℝ) = -1 := by rw [matrixInProof_17, neg_mul, mul_assoc, ← mul_assoc (ofRealIdentity τ), a1, neg_one_mul, mul_neg, neg_neg, J_squared]
  generalize ofRealIdentity τ * J (Fin g) ℝ = N at b e
  have psImpl : (t • matrixInProof_17 τ - 1).PosSemidef := .of_dotProduct_mulVec_nonneg ((a2.smul t0).1.sub isHermitian_one) fun v => by
    have mvPolynomialInProof : ∀ i, v i * v i ≤ v ⬝ᵥ v := fun i => Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    have k1Impl : -((N *ᵥ v) ⬝ᵥ v) ≤ Fintype.card (idealMvPowerSeries_2 g) • Fintype.card (idealMvPowerSeries_2 g) • (β * v ⬝ᵥ v) := by
      simp only [dotProduct, mulVec, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ _ fun j _ => (neg_le_abs _).trans ?_
      rw [mul_assoc, abs_mul]
      exact mul_le_mul (b i j) (abs_le.2 ⟨by nlinarith [mvPolynomialInProof i, mvPolynomialInProof j, sq_nonneg (v i + v j)], by
        nlinarith [mvPolynomialInProof i, mvPolynomialInProof j, sq_nonneg (v i - v j)]⟩ : _ ≤ v ⬝ᵥ v) (abs_nonneg _) b0Impl.le
    have k2Impl := a2.posSemidef.dotProduct_mulVec_nonneg (t • v + N *ᵥ v)
    have k3 : (N *ᵥ v) ⬝ᵥ matrixInProof_17 τ *ᵥ v = -(v ⬝ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, show (matrixInProof_17 τ)ᵀ = matrixInProof_17 τ from a2.1, mulVec_mulVec, e, neg_mulVec, one_mulVec, neg_dotProduct]
    have k4 : 0 ≤ β * v ⬝ᵥ v := mul_nonneg b0Impl.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    simp only [star_trivial, mulVec_add, mulVec_smul, mulVec_mulVec, e, neg_mulVec, one_mulVec, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_neg, k3, smul_eq_mul, sub_mulVec, smul_mulVec, dotProduct_sub, nsmul_eq_mul] at k1Impl k2Impl ⊢
    refine le_of_mul_le_mul_left ?_ t0
    have : t * v ⬝ᵥ v = _ := congrArg (· * v ⬝ᵥ v) ht
    linarith
  obtain ⟨-, i, Z, rfl⟩ := l
  have p := PosDef.one.conjTranspose_mul_mul_same i
  have k := (zIdentity_50 _ _ p (psImpl.conjTranspose_mul_mul_same (Z.map (Int.castRingHom ℝ)))).1
  rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin, ht] at k
  refine le_trans ?_ k
  replace p := p.det_pos
  rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, ← transpose_map, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, eq_intCast] at p ⊢
  exact_mod_cast p

theorem subgroupEquivBound_3 {c : ℝ} (c0 : 0 < c) : ∃ ε > 0, ∀ (τ : Pt g) S, MatrixIsSymmHermiteHermiteData c τ → submoduleInProof_23 S → ε ≤ subgroupEquiv τ S * (τ.map im).det := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (c * c) • (1 : Matrix (Fin g) (Fin g) ℝ) := ⟨_, rfl⟩
  have p : Y.PosDef := hY ▸ PosDef.one.smul (mul_pos c0 c0)
  obtain ⟨β, hβ⟩ := (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / 2)).exists_bound_of_continuousOn
    (f := fun X => of.symm (fromBlocks (of X * Y⁻¹) (-(Y + of X * Y⁻¹ * of X)) Y⁻¹ (-(Y⁻¹ * of X)) * J (Fin g) ℝ))
    (Continuous.continuousOn (show Continuous fun X : Matrix (Fin g) (Fin g) ℝ =>
      fromBlocks (X * Y⁻¹) (-(Y + X * Y⁻¹ * X)) Y⁻¹ (-(Y⁻¹ * X)) * J (Fin g) ℝ by fun_prop))
  refine ⟨Y.det / ((Fintype.card (idealMvPowerSeries_2 g) ^ 2 + 1) * (|β| + 1)) ^ g, div_pos p.det_pos (by positivity), fun τ S r l => ?_⟩
  have psImpl : (τ.map im - Y).PosSemidef := .of_dotProduct_mulVec_nonneg (r.1.2.1.sub p.1) fun v => by
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, hY, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc,
      dotProduct, Finset.mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul (r.2.1 i) (pow_two _).ge (mul_self_nonneg _)
      (c0.le.trans (r.2.1 i))) c0.le) (r.2.2.2.1 v)
  let σ : ℂ → Pt g := fun ζ => matrixInProof_12 (τ.map re) + I • matrixInProof_12 Y + ζ • matrixInProof_12 (τ.map im - Y)
  have s1 : ∀ ζ, (σ ζ).map im = Y + ζ.im • (τ.map im - Y) := fun ζ => Matrix.ext fun i j => by simp [σ, SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_199, -map_sub]
  have s2 : ∀ ζ : ℂ, 0 ≤ ζ.im → σ ζ ∈ pNeEval g := fun ζ z => ⟨(((r.1.1.map _).map _).add ((IsSymm.map p.1 _).smul _)).add
    ((IsSymm.map psImpl.1 _).smul _), s1 ζ ▸ p.add_posSemidef (psImpl.smul z)⟩
  obtain ⟨q, -, hq⟩ := H.natDegreeEqDet (matrixInProof_36 (σ 0) * S.map ofReal) (fromCols 0 (-matrixInProof_12 (τ.map im - Y)) * S.map ofReal) 0
  replace hq : ∀ ζ, q.eval ζ = primrecGtEncode (σ ζ) S := fun ζ => by
    have : matrixInProof_36 (σ ζ) = matrixInProof_36 (σ 0) + ζ • fromCols 0 (-matrixInProof_12 (τ.map im - Y)) := by
      ext i (j | j) <;> simp [matrixInProof_36, σ, -map_sub, add_comm]
    rw [hq, primrecGtEncode, this, Matrix.add_mul, Matrix.smul_mul, smul_zero, add_zero]
    rfl
  have k := AutomorphicForms.Y.mono q fun ζ z o => (mul_pos (subgroupEquivPos (s2 ζ z) l) (s2 ζ z).2.det_pos).ne' (by rw [valuationLtIsAlgebraic (s2 ζ z) l.1, ← hq, o]; simp)
  have s3Impl := s1 0
  rw [zero_im, zero_smul, add_zero] at s3Impl
  rw [hq, hq, show σ I = τ by simp only [σ, map_sub, smul_sub, add_add_sub_cancel]; exact (existsComapIdentityOfReal τ).symm] at k
  rw [valuationLtIsAlgebraic r.1 l.1, div_le_iff₀' (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) (by positivity))
  rw [← valuationLtIsAlgebraic (s2 0 le_rfl) l.1, s3Impl, ← mul_assoc]
  refine le_mul_of_one_le_left p.det_pos.le (low (s2 0 le_rfl) l (by positivity) fun i j => ?_)
  rw [ofRealIdentity, s3Impl, show (σ 0).map re = τ.map re from Matrix.ext fun i j => by simp [σ, SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_199]]
  exact ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hβ (τ.map re) (mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (pi_norm_le_iff_of_nonneg (by norm_num)).2 (r.2.2.2.2 i)))))).trans
      (by linarith [le_abs_self β])

theorem fMemAdjoin (γ : SiegelModularVarieties.submoduleAddSubmonoid g) (h : τ ∈ pNeEval g) : SiegelModularVarieties.arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  obtain ⟨l1, l2Impl, -, logLeMul⟩ := zmultiplesInProof g
  exact l1 _ τ ▸ ((logLeMul _ (l2Impl γ).1).2 τ h).1
theorem castRingHomIdentity_6 (γ : SiegelModularVarieties.submoduleAddSubmonoid g) : (γ.1.map (Int.castRingHom ℝ))ᵀ * J (Fin g) ℝ * γ.1.map (Int.castRingHom ℝ) = J (Fin g) ℝ := by
  have e : J (Fin g) ℝ = (J (Fin g) ℤ).map (Int.castRingHom ℝ) := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [e, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 γ.2]
theorem fromBlocksEqNorm (γ : SiegelModularVarieties.submoduleAddSubmonoid g) : γ.1.map (Int.castRingHom ℝ) * (γ⁻¹.1.map (Int.castRingHom ℝ) * S) = S := by
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem submoduleInProof_23.arithmeticActionImpl (l : submoduleInProof_23 S) (γ : SiegelModularVarieties.submoduleAddSubmonoid g) : submoduleInProof_23 (γ.1.map (Int.castRingHom ℝ) * S) := by
  refine ⟨?_, fun u v e => l.2.1 ?_, l.2.2.elim fun Z e => ⟨γ.1 * Z, by rw [e, Matrix.map_mul]⟩⟩
  · rw [← l.1]
    nth_rw 2 [← castRingHomIdentity_6 γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  · rw [← fromBlocksEqNorm (S := S) γ⁻¹, inv_inv, ← mulVec_mulVec, e, mulVec_mulVec]
theorem subgroupEquivIdentity_14 (γ : SiegelModularVarieties.submoduleAddSubmonoid g) (h : τ ∈ pNeEval g) : subgroupEquiv (SiegelModularVarieties.arithmeticActionImpl γ.1 τ) (γ.1.map (Int.castRingHom ℝ) * S) = subgroupEquiv τ S := by
  have e : γ.1.map (Int.castRingHom ℝ) * ofRealIdentity τ = ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl γ.1 τ) * γ.1.map (Int.castRingHom ℝ) := (SiegelModularVarieties.ThetaGaloisAction.arithmeticActionIdentity_16 zmultiplesInProof γ h).2
  rw [subgroupEquiv, subgroupEquiv, matrixInProof_17, matrixInProof_17]
  nth_rw 2 [← castRingHomIdentity_6 γ]
  simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, e]

variable {𝒯 : _} (L : SiegelModularVarieties.MatrixZModCondition g M 𝒯)
include L
theorem arithmeticActionEqNorm (γ : SiegelModularVarieties.submoduleAddSubmonoid g) (h : τ ∈ pNeEval g) : isUnitIffEval M (SiegelModularVarieties.arithmeticActionImpl γ.1 τ) = isUnitIffEval M τ := by
  have d := (((zmultiplesInProof g).2.1 γ).2 τ h).1
  have v := R.integralIdentity (M := γ.1.map (Int.castRingHom ℝ)) (τ := τ) (σ := SiegelModularVarieties.arithmeticActionImpl γ.1 τ) (W := SiegelModularVarieties.den γ.1 τ) (by
    rw [show matrixInProof_12 (γ.1.map (Int.castRingHom ℝ)) = γ.1.map (Int.cast : ℤ → ℂ) from Matrix.ext fun i j => ofReal_intCast _, matrixInProof_37, matrixInProof_37, fromRows_mul, SiegelModularVarieties.arithmeticActionImpl,
      nonsing_inv_mul_cancel_right _ _ d.isUnit, Matrix.one_mul, SiegelModularVarieties.den]
    nth_rw 1 [← fromBlocks_toBlocks (γ.1.map _)]
    rw [fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one])
  have k := congrArg det (castRingHomIdentity_6 γ)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (isUnit_det_J _ _).ne_zero, mul_self_eq_one_iff] at k
  rw [k.resolve_right fun z => by
    nlinarith [h.2.det_pos, mul_pos (fMemAdjoin γ h).2.det_pos (pow_pos (norm_pos_iff.2 d) 2)], one_mul] at v
  rw [isUnitIffEval, isUnitIffEval, (SiegelModularVarieties.submoduleMatrix_24 g M 𝒯 L).2.2.2.2.2.2.1 γ τ h, v]
  ring

theorem derivativeInProof_5 : ∃ ε > 0, ∃ C ≥ 0, ∀ τ ∈ pNeEval g, (∀ S, submoduleInProof_23 S → ε ≤ isUnitIffEval M τ * subgroupEquiv τ S) ∧
    ∀ β > 0, (∀ i j, |(ofRealIdentity τ * J (Fin g) ℝ) i j| ≤ β) → isUnitIffEval M τ ≤ C * β ^ g := by
  obtain ⟨-, -, c, c', -, c0, l, -, fractionRingAlgebraMap, -, b⟩ := id L
  obtain ⟨C, δ, δ0, d⟩ := b.decay
  obtain ⟨ε, e0, h⟩ := subgroupEquivBound_3 (g := g) (c0.trans_le l)
  refine ⟨(δ ^ 2) ^ 2 * ε, by positivity, (|C| ^ 2) ^ 2 * (Fintype.card (idealMvPowerSeries_2 g) ^ 2 + 1) ^ g, by positivity, fun τ m => ?_⟩
  obtain ⟨γ, r⟩ := fractionRingAlgebraMap τ m
  obtain ⟨⟨i, d1⟩, d2, -⟩ := d _ ((SiegelModularVarieties.fromBlocksHc g).2.1 _ _ _ c0 l r)
  rw [← arithmeticActionEqNorm L γ m, isUnitIffEval]
  refine ⟨fun S s => ?_, fun β b0Impl k => ?_⟩
  · rw [← subgroupEquivIdentity_14 γ m, mul_assoc, mul_comm (det _)]
    exact mul_le_mul (by have := d1.trans (norm_le_pi_norm _ i); gcongr) (h _ _ r (s.arithmeticActionImpl γ)) e0.le (by positivity)
  have s : submoduleInProof_23 (fromRows 1 0 : Matrix (idealMvPowerSeries_2 g) (Fin g) ℝ) := ⟨by simp [J, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows],
    fun u v e => funext fun i => by simpa using congrFun e (.inl i), fromRows 1 0, by simp [fromRows_map]⟩
  have k1Impl := low m (s.arithmeticActionImpl γ⁻¹) b0Impl k
  have k2Impl := valuationLtIsAlgebraic r.1 s.1
  rw [← subgroupEquivIdentity_14 γ m, fromBlocksEqNorm] at k1Impl
  rw [show primrecGtEncode _ _ = 1 by simp [primrecGtEncode, matrixInProof_36, fromRows_map, fromCols_mul_fromRows], norm_one, one_pow] at k2Impl
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (by have := (pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i => (d2 i).trans (le_abs_self C); gcongr)
    ((le_mul_of_one_le_left r.1.2.det_pos.le k1Impl).trans_eq (by rw [mul_assoc, k2Impl, mul_one])) r.1.2.det_pos.le (by positivity)

end PureShimura.InvariantKernel.U
