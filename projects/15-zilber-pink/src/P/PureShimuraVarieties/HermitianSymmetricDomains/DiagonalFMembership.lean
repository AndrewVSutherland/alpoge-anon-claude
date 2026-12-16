import P.SiegelThetaBounds.ThetaMapImages.IsConnectedCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.ScalarColumnImage
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.EvalIff
import P.SiegelModularVarieties.ProductLieSubalgebras.CardEqMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.OfRealHomEqCoeDiagonalMulVecSingleTheory
open Matrix PureShimura.L PureShimura.AdelicGaloisAction.CastAddHomCompLeftTheory
variable {D : Dt} {W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} {N : ℝ} {e : FlipCondition D.n ℝ} {w t y : MatrixMvPolynomialCondition D.n ℝ}

structure diagonalFMembership (D : Dt) (W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)) (N : ℝ) (e : FlipCondition D.n ℝ) : Prop where
  mem : ∀ w, e *ᵥ w ∈ W
  killingFormEqZero : ∀ w, ∀ z ∈ W, (e *ᵥ w) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z = N * (w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z)
  nd : ∀ w ∈ W, (∀ z ∈ W, w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z = 0) → w = 0
theorem diagonalFMembership.aevalEqU (h : diagonalFMembership D W N e) (m : w ∈ W) : e *ᵥ w = N • w := sub_eq_zero.1 (h.nd _ (sub_mem (h.mem w) (W.smul_mem _ m))
  fun _ k => by rw [sub_dotProduct, h.killingFormEqZero w _ k, smul_dotProduct, smul_eq_mul, sub_self])
theorem diagonalFMembership.comapIffValuation_2 (h : diagonalFMembership D W N e) (k : ∀ z ∈ W, ad D.L ℝ t *ᵥ z ∈ W) : Commute e (ad D.L ℝ t) := ext_iff_mulVec.2 fun z => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_eq_zero.1 (h.nd _ (sub_mem (h.mem _) (k _ (h.mem z))) fun u m => by
    rw [sub_dotProduct, h.killingFormEqZero _ u m, vecMulTransposeDotProductMulVecEq, vecMulTransposeDotProductMulVecEq, h.killingFormEqZero _ _ (k u m), mul_neg, sub_self])
theorem diagonalFMembership.polynomialMvPolynomial (h : diagonalFMembership D W N e) (k : ∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) : Commute e (matrixInProof_21 D.L y) :=
  (Commute.one_right e).add_right (((h.comapIffValuation_2 k).pow_right 2).smul_right _)
theorem mIdentity_66 {n : ℕ} {Q M M' : FlipCondition n ℝ} (h : Q.PosDef) (s : Mᵀ * Q = Q * M') :
    0 ≤ (M' * M).trace ∧ ((M' * M).trace = 0 → M = 0) := by
  obtain ⟨P, P', -, e1, e2, -⟩ := mulEqDiagonal_3 (T := 1) h (by rw [transpose_one, one_mul, mul_one])
  have e3Impl := mul_eq_one_comm.1 e1
  have e4 : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, e3Impl, transpose_one]
  rw [show (M' * M).trace = ((P' * M * P)ᴴ * (P' * M * P)).trace by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      show Pᵀ * (Mᵀ * P'ᵀ) * (P' * M * P) = P' * (M' * M) * P by
        linear_combination (norm := noncomm_ring) Pᵀ * s * M * P - Pᵀ * Mᵀ * e2 * M * P + Pᵀ * e2 * M' * M * P +
          e4 * P' * M' * M * P, trace_mul_cycle, e1, one_mul]]
  exact ⟨(posSemidef_conjTranspose_mul_self _).trace_nonneg, fun z => by
    linear_combination (norm := noncomm_ring) P * trace_conjTranspose_mul_self_eq_zero_iff.1 z * P' - e1 * M * P * P' -
      M * e1⟩
theorem mulIdentity_1562 (h : y ∈ pts D.L) {r : FlipCondition D.n ℝ} (s : rᵀ * matrixInProof_17 D.L y = matrixInProof_17 D.L y * r) (i : r * r = r) (x : MatrixMvPolynomialCondition D.n ℝ) :
    (ad D.L ℝ (matrixInProof_21 D.L y *ᵥ x) * ad D.L ℝ x * r).trace ≤ 0 ∧
      ((ad D.L ℝ (matrixInProof_21 D.L y *ᵥ x) * ad D.L ℝ x * r).trace = 0 → ad D.L ℝ x * r = 0) := by
  have a := matrixInProof_71 h.1 (matrixInProof_21 D.L y *ᵥ x)
  rw [sumIffAeval h] at a
  have k := mIdentity_66 (M := ad D.L ℝ x * r) (M' := -(r * ad D.L ℝ (matrixInProof_21 D.L y *ᵥ x))) (matrixPosDef h) (by
    rw [transpose_mul]
    simp only [matrixInProof_17] at s ⊢
    linear_combination (norm := noncomm_ring) -(rᵀ * mulIdentity_13 (L := D.L) x * matrixInProof_21 D.L y) - rᵀ * isKillingDistinct D.L ℝ * a -
      s * ad D.L ℝ (matrixInProof_21 D.L y *ᵥ x))
  rwa [neg_mul, trace_neg, neg_nonneg, neg_eq_zero, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, i, ← mul_assoc] at k

theorem sMemEval {U V : CoeffConstantZeroCondition D.n} (sqrtInProof : D.SubSubmoduleCondition U y) (oLeToSubring : D.SubSubmoduleCondition V y) (le : V ≤ U)
    (id : ∀ x ∈ submoduleInProof_2 U, ∀ z ∈ submoduleInProof_2 V, ad D.L ℝ x *ᵥ z ∈ submoduleInProof_2 V) (pf : D.aevalEqPolynomial V = V) {p T : FlipCondition D.n ℝ} {d : ℝ} (inlInr_2 : N ≠ 0)
    (d0 : d ≠ 0) (E : diagonalFMembership D (submoduleInProof_2 U) N e) (P : diagonalFMembership D (submoduleInProof_2 V) 1 p) (hT : ∀ a b, a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ T *ᵥ b =
      d * (ad D.L ℝ (e *ᵥ a) * ad D.L ℝ (e *ᵥ b) * p).trace) : p * T = T ∧ (∀ c, T *ᵥ c = 0 → p *ᵥ c = 0) ∧
    Tᵀ * matrixInProof_17 D.L y = matrixInProof_17 D.L y * T ∧ ∀ μ x, x ≠ 0 → T *ᵥ x = μ • x → |μ| ≤ |d| * N ^ 2 := by
  have h : y ∈ pts D.L := connectedComponentIn_subset _ _ sqrtInProof.1
  have u := (isUnit_iff_isUnit_det _).2 (detNeZero (R := ℝ) h).isUnit
  have l := submoduleIff_2.2 le
  have c1 := fun a => P.comapIffValuation_2 (id _ (E.mem a))
  have c2 := P.polynomialMvPolynomial (wMembership oLeToSubring.2.2)
  have c3Impl := E.polynomialMvPolynomial (wMembership sqrtInProof.2.2)
  have mulBoundInProof : ∀ a b, a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ p *ᵥ b = (p *ᵥ a) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ b := fun a b => by
    rw [traceIdentityTraceMulCommEq _ b, ← one_mul (b ⬝ᵥ _), ← P.killingFormEqZero b _ (P.mem a), traceIdentityTraceMulCommEq (p *ᵥ b), P.killingFormEqZero a _ (P.mem b), one_mul]
  have ii : p * p = p := ext_iff_mulVec.2 fun a => by rw [← mulVec_mulVec, P.aevalEqU (P.mem a), one_smul]
  have z1Impl : ∀ a, ad D.L ℝ (e *ᵥ p *ᵥ a) * p = ad D.L ℝ (e *ᵥ a) * p := fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec b, ← mulVec_mulVec b]
    refine sub_eq_zero.1 (P.nd _ (sub_mem (id _ (E.mem _) _ (P.mem b)) (id _ (E.mem _) _ (P.mem b))) fun z m => ?_)
    have k := id _ (l (P.mem b)) z m
    rw [sub_dotProduct, mulVecDotProductEq, mulVecDotProductEq (e *ᵥ a), neg_dotProduct, neg_dotProduct, vecMulTransposeDotProductMulVecEq, vecMulTransposeDotProductMulVecEq, E.killingFormEqZero _ _ (l k),
      E.killingFormEqZero _ _ (l k), P.killingFormEqZero _ _ k, one_mul, sub_self]
  have t1 : p * T = T := u.mul_left_cancel (mvPolynomialIdentity_4 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulBoundInProof, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _),
      ← (c1 b).eq, ← mul_assoc (ad D.L ℝ _), ← mul_assoc (ad D.L ℝ _), z1Impl])
  have t2 : T * p = T := u.mul_left_cancel (mvPolynomialIdentity_4 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _), z1Impl])
  have q1Impl : ∀ a b, a ⬝ᵥ matrixInProof_17 D.L y *ᵥ b = -((matrixInProof_21 D.L y *ᵥ a) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ b) := fun a b => by
    rw [matrixInProof_17, ← matrixIdentity_114 h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s : pᵀ * matrixInProof_17 D.L y = matrixInProof_17 D.L y * p := mvPolynomialIdentity_4 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, q1Impl, q1Impl, mulBoundInProof, mulVec_mulVec a p, c2.eq,
      mulVec_mulVec a]
  have g : ∀ x ∈ submoduleInProof_2 V, x ⬝ᵥ matrixInProof_17 D.L y *ᵥ T *ᵥ x =
      d * N ^ 2 * -(ad D.L ℝ (matrixInProof_21 D.L y *ᵥ x) * ad D.L ℝ x * p).trace := fun x m => by
    rw [q1Impl, hT, mulVec_mulVec, c3Impl.eq, ← mulVec_mulVec, E.aevalEqU (l m), mulVec_smul, matrixMapSmulEq, matrixMapSmulEq, smul_mul_smul_comm,
      smul_mul_assoc, trace_smul, smul_eq_mul]
    ring
  refine ⟨t1, fun c z => P.nd _ (P.mem c) fun x m => ?_, mvPolynomialIdentity_4 fun a b => ?_, fun μ x x0 k => ?_⟩
  · have k := g _ (P.mem c)
    rw [mulVec_mulVec c T, t2, z, mulVec_zero, dotProduct_zero] at k
    replace k := (mulIdentity_1562 h s ii _).2 (neg_eq_zero.1 ((mul_eq_zero.1 k.symm).resolve_left (mul_ne_zero d0 (pow_ne_zero 2 inlInr_2))))
    refine (toBilin'_apply' _ _ _).symm.trans ((submoduleIff (W := LinearMap.ker (toBilin' (isKillingDistinct D.L ℝ) (p *ᵥ c)))).2
      (fun v a => ?_) m)
    rw [← pf] at a
    induction a using Submodule.span_induction with
    | mem v a =>
      obtain ⟨a, a1, b, -, rfl⟩ := a
      refine (toBilin'_apply' _ _ _).trans (neg_eq_zero.1 ?_)
      rw [← matrixIdentityMapNegEq_2, ← vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, ← one_smul ℝ (isAdicCompleteIdeal a), ← P.aevalEqU (submoduleMembership a1), mulVec_mulVec, k, zero_mulVec, neg_zero,
        zero_dotProduct]
    | zero => exact (show isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero).symm ▸ zero_mem _
    | add v w _ _ a b => exact (addIdentity_26 v w).symm ▸ add_mem a b
    | smul r w _ a => exact (show isAdicCompleteIdeal (r • w) = (r : ℝ) • isAdicCompleteIdeal w from funext fun i => Rat.cast_mul _ _).symm ▸
        Submodule.smul_mem _ _ a
  · have k : ∀ a, ad D.L ℝ (e *ᵥ matrixInProof_21 D.L y *ᵥ a) = matrixInProof_21 D.L y * ad D.L ℝ (e *ᵥ a) * matrixInProof_21 D.L y := fun a => by
      rw [mulVec_mulVec, c3Impl.eq, ← mulVec_mulVec, (matrixInProof_71 h.1).singleIdentity_3 (matrixEqOne_6 h.1)]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, q1Impl a, matrixInProof_17, neg_mulVec, dotProduct_neg,
      ← mulVec_mulVec, traceIdentityTraceMulCommEq, hT, hT, k, k, mul_assoc (_ * ad D.L ℝ (e *ᵥ a)), mul_assoc (_ * ad D.L ℝ (e *ᵥ a)),
      trace_mul_comm (_ * ad D.L ℝ (e *ᵥ a)) (_ * _ * _), mul_assoc _ p, (c2.mul_right (c1 a)).eq]
    simp only [mul_assoc]
  obtain rfl | valueNeZero_2 := eq_or_ne μ 0
  · rw [abs_zero]; positivity
  have a := g x (((submoduleInProof_2 V).smul_mem_iff valueNeZero_2).1 (by rw [← k, ← t1, ← mulVec_mulVec]; exact P.mem _))
  have b := (mulIdentity_1562 h s ii x).1
  have c := (mulIdentity_1562 h (r := 1 - p) (by rw [transpose_sub, transpose_one, sub_mul, mul_sub, s, one_mul, mul_one])
    (by rw [sub_mul, mul_sub p, ii, one_mul, mul_one, sub_self, sub_zero]) x).1
  have o := (matrixPosDef h).dotProduct_mulVec_pos x0
  rw [mul_sub, mul_one, trace_sub, ← traceIdentity, ← neg_eq_iff_eq_neg.2 (q1Impl x x)] at c
  rw [star_trivial] at o
  rw [k, mulVec_smul, dotProduct_smul, smul_eq_mul] at a
  refine le_of_mul_le_mul_right ?_ o
  rw [← abs_of_pos o, ← abs_mul, a, abs_of_pos o, abs_mul, abs_mul, abs_pow, sq_abs, abs_of_nonneg (neg_nonneg.2 b)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem colLeSpan : ContainsSpecialLinearCardCondition := by
  intro D
  refine ⟨((isKillingDistinct D.L ℤ).det.natAbs + 3) * D.n, fun U V y N sqrtInProof oLeToSubring le id pf totalDegreeIffEval => ?_⟩
  obtain ⟨v, idealSpan⟩ := AdelicGaloisAction.existsSingleMatrixIff totalDegreeIffEval
  obtain ⟨M, w, finrankEqSubmodule⟩ := existsCastEqZeroSubmoduleMembership oLeToSubring
  have M0 : (M : ℝ) ≠ 0 := (AdelicGaloisAction.LeAddOneMapMonoTheory.valuationBound_7 finrankEqSubmodule).ne'
  have E : diagonalFMembership D (submoduleInProof_2 U) N (cardIdentity_2 v) := ⟨AdelicGaloisAction.LeAddOneMapMonoTheory.valuationEqOne_3 idealSpan, fun a _ m => AdelicGaloisAction.LeAddOneMapMonoTheory.subInProof_7 idealSpan a m, wEqZero_2 sqrtInProof⟩
  have P0 : diagonalFMembership D (submoduleInProof_2 V) M (cardIdentity_2 w) := ⟨AdelicGaloisAction.LeAddOneMapMonoTheory.valuationEqOne_3 finrankEqSubmodule, fun a _ m => AdelicGaloisAction.LeAddOneMapMonoTheory.subInProof_7 finrankEqSubmodule a m, wEqZero_2 oLeToSubring⟩
  have P : diagonalFMembership D (submoduleInProof_2 V) 1 ((M : ℝ)⁻¹ • cardIdentity_2 w) := ⟨fun a => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (P0.mem a),
    fun a z m => by rw [smul_mulVec, smul_dotProduct, P0.killingFormEqZero a z m, smul_eq_mul, inv_mul_cancel_left₀ M0, one_mul], P0.nd⟩
  have rtImpl : ∀ S : FlipCondition D.n ℤ, (cardIdentity_2 S * ((M : ℝ)⁻¹ • cardIdentity_2 w)).trace = ((M : ℚ)⁻¹ * (S * w).trace : ℚ) := fun S => by
    rw [mul_smul_comm, trace_smul, ← map_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast]
    exact congrArg _ (AdelicGaloisAction.LeAddOneMapMonoTheory.matrixEqTrace_2 _)
  generalize (M : ℝ)⁻¹ • cardIdentity_2 w = p at P rtImpl
  replace id : ∀ x ∈ submoduleInProof_2 U, ∀ z ∈ submoduleInProof_2 V, ad D.L ℝ x *ᵥ z ∈ submoduleInProof_2 V := submoduleMembership_3 fun x a z b => submoduleMembership (id x a z b)
  obtain ⟨G, hG⟩ : ∃ G : FlipCondition D.n ℝ, ∀ a b, a ⬝ᵥ G *ᵥ b = (ad D.L ℝ (cardIdentity_2 v *ᵥ a) * ad D.L ℝ (cardIdentity_2 v *ᵥ b) * p).trace :=
    ⟨toBilin'.symm (((LinearMap.mul ℝ _).compl₁₂ (matrixInProof_14 D.L ℝ ∘ₗ (cardIdentity_2 v).mulVecLin) (matrixInProof_14 D.L ℝ ∘ₗ (cardIdentity_2 v).mulVecLin)).compr₂
      (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ p)), fun a b => by
        rw [← toBilin'_apply', LinearEquiv.apply_symm_apply]; rfl⟩
  have gi : ∀ i j, ∃ g : ℤ, (g : ℝ) = G i j := fun i j => by
    have s : ∀ i, ad D.L ℝ (cardIdentity_2 v *ᵥ Pi.single i 1) = cardIdentity_2 (ad D.L ℤ (v *ᵥ Pi.single i 1)) := fun i => by
      rw [cardIdentityIdentity]
      exact congrArg _ (funext fun j => by simp [isAdicCompleteIdeal, zeroLocusGt])
    have k := hG (Pi.single i 1) (Pi.single j 1)
    have c : p * (ad D.L ℝ (cardIdentity_2 v *ᵥ Pi.single i 1) * ad D.L ℝ (cardIdentity_2 v *ᵥ Pi.single j 1) * p) = _ * _ * p :=
      ext_iff_mulVec.2 fun a => by
        rw [← mulVec_mulVec a p, P.aevalEqU, one_smul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact id _ (E.mem _) _ (id _ (E.mem _) _ (P.mem a))
    rw [s, s, ← map_mul] at c k
    rw [mulVec_single_one, single_one_dotProduct] at k
    exact (SiegelModularVarieties.MapTraceTraceTheory.isIntegralAlgebraMap _ p _ c (rtImpl _)).imp fun _ e => e.trans k.symm
  choose g hg using gi
  have mulLeCast : cardIdentity_2 (isKillingDistinct D.L ℤ) = isKillingDistinct D.L ℝ := rfl
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := sMemEval sqrtInProof oLeToSubring le id pf (T := cardIdentity_2 ((isKillingDistinct D.L ℤ).adjugate * of g)) (d := (isKillingDistinct D.L ℤ).det)
    (AdelicGaloisAction.LeAddOneMapMonoTheory.valuationBound_7 idealSpan).ne' (((Int.castRingHom ℝ).map_det _).trans_ne (detNeZero D.mem)) E P fun a b => by
      rw [mulVec_mulVec, ← mulLeCast, ← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul,
        show cardIdentity_2 (of g) = G from Matrix.ext hg, smul_mulVec, dotProduct_smul, hG, zsmul_eq_mul]
  generalize (isKillingDistinct D.L ℤ).adjugate * of g = T, (isKillingDistinct D.L ℤ).det = d at t1 t2 t3Impl univPiFinset ⊢
  have b2Impl : (2 : ℝ) ≤ N + 2 := le_add_of_nonneg_left N.cast_nonneg
  obtain ⟨N', k, S, n0, n1, -, n2Impl⟩ := SiegelModularVarieties.MapTraceTraceTheory.cardEqMatrix T ((N + 2) ^ (d.natAbs + 2)) (one_le_pow₀ (one_le_two.trans b2Impl))
    fun z hz => by
      obtain ⟨x, x0, hx⟩ := (SiegelModularVarieties.MapTraceTraceTheory.mulEqDiagonal_2 _ z).1 hz
      obtain ⟨A, A', δ, e1, -, e2⟩ := mulEqDiagonal_3 (matrixPosDef (connectedComponentIn_subset _ _ sqrtInProof.1)) t3Impl
      have e3Impl := mul_eq_one_comm.1 e1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show Complex.ofRealHom.mapMatrix A' *ᵥ x ≠ 0 from fun e => x0 (by
        rw [← one_mulVec x, ← map_one Complex.ofRealHom.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, e, mulVec_zero]))
      have e4 := congrArg (fun x => (Complex.ofRealHom.mapMatrix A' *ᵥ x) i) hx
      simp only [show T.map (Int.castRingHom ℂ) = Complex.ofRealHom.mapMatrix (cardIdentity_2 T) from
        Matrix.ext fun i j => (Complex.ofReal_intCast _).symm] at e4
      rw [mulVec_mulVec, ← map_mul, e2, ← mul_assoc, ← mul_assoc, e3Impl, one_mul, map_mul, ← mulVec_mulVec, mulVec_smul,
        RingHom.mapMatrix_apply _ (diagonal δ), diagonal_map (map_zero _), mulVec_diagonal] at e4
      rw [← mul_right_cancel₀ hi e4, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, pow_add]
      refine (univPiFinset _ (A *ᵥ Pi.single i 1) (fun e => ?_) ?_).trans (mul_le_mul ?_ (by gcongr; linarith) (by positivity)
        (by positivity))
      · simpa [mulVec_mulVec, e3Impl, -mulVec_single] using congrArg (A' *ᵥ ·) e
      · rw [e2, mulVec_mulVec, mul_assoc, e3Impl, mul_one, ← mulVec_mulVec, ← mulVec_smul, diagonal_mulVec_single,
          ← Pi.single_smul, smul_eq_mul]
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ d.natAbs).trans (by gcongr)
  have ltOfLeOfNeSubAddCancel : ∀ k c, cardIdentity_2 T ^ k *ᵥ c = 0 → p *ᵥ c = 0 := fun k => by
    induction k with
    | zero => exact fun c e => by rw [← one_mulVec c, ← pow_zero (cardIdentity_2 T), e, mulVec_zero]
    | succ k ih => exact fun c e => t2 c (by rw [← t1, ← mulVec_mulVec, ih _ (by rw [mulVec_mulVec, ← pow_succ, e])])
  refine ⟨N', (Nat.cast_le (α := ℝ)).1 (n1.trans ?_), n0, fun a => ⟨(T * S) *ᵥ a, submoduleIff_8.1 ?_, fun x m => ?_⟩⟩
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_two, pow_mul, pow_succ' _ (d.natAbs + 2)]
    gcongr
  · rw [mulIdentity_7, map_mul, ← t1, mul_assoc, ← mulVec_mulVec]
    exact P.mem _
  · have e := P.killingFormEqZero (isAdicCompleteIdeal (zeroLocusGt (((N' : ℤ) • (1 : FlipCondition D.n ℤ) - T * S) *ᵥ a))) _ (submoduleMembership m)
    rw [ltOfLeOfNeSubAddCancel k _ (by rw [mulIdentity_7, mulVec_mulVec, ← map_pow, ← map_mul, n2Impl, map_zero, zero_mulVec]), zero_dotProduct, one_mul,
      TorCondition.mulVecDotProductEq_3, sub_mulVec, smul_mulVec, one_mulVec] at e
    exact (congrArg (· ⬝ᵥ _) (funext fun i => by simp [zeroLocusGt])).trans (Rat.cast_eq_zero.1 e.symm)

end PureShimura.H.OfRealHomEqCoeDiagonalMulVecSingleTheory
