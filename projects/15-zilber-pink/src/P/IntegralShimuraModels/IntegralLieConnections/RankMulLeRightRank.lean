import P.IntegralShimuraModels.IntegralLieConnections.RowMat
import P.PureShimuraVarieties.GaloisActionOnPoints.HasDerivAtPiOfReal
import P.PureShimuraVarieties.LieLattices.LieIMulI

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.CharZeroSubmoduleCondition
open Matrix Complex Filter Topology PureShimura.L
open matrixInProof_3 (DepTauCardDepData Frame)

theorem cardEqAlgebraMap {F : Type} [Field F] {n : ℕ} {p : FlipCondition n F} (h : p * p = p) :
    ∃ (A : Matrix (Fin p.rank) (Fin n) F) (B : Matrix (Fin n) (Fin p.rank) F), A * B = 1 ∧ B * A = p := by
  let V := LinearMap.range p.mulVecLin
  let b : Module.Basis (Fin p.rank) F V := Module.finBasis F V
  refine ⟨LinearMap.toMatrix (Pi.basisFun F _) b p.mulVecLin.rangeRestrict,
    LinearMap.toMatrix b (Pi.basisFun F _) V.subtype, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    refine LinearMap.ext fun ⟨_, x, rfl⟩ => Subtype.ext ?_
    show p *ᵥ p *ᵥ x = p *ᵥ x
    rw [mulVec_mulVec, h]
  · rw [← LinearMap.toMatrix_comp]; ext i j; simp
theorem traceEqRank_2 {F : Type} [Field F] {n : ℕ} {p : FlipCondition n F} (h : p * p = p) : p.trace = p.rank := by
  obtain ⟨A, B, a, b⟩ := cardEqAlgebraMap h
  exact (congrArg trace b).symm.trans (by rw [trace_mul_comm, a]; simp)
variable {D : Dt}
theorem equivPerm_3 (x : MatrixMvPolynomialCondition D.n ℂ) : (ad D.L ℂ x)ᵀ * isKillingDistinct D.L ℂ = -(isKillingDistinct D.L ℂ * ad D.L ℂ x) := mvPolynomialIdentity_4 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, vecMulTransposeDotProductMulVecEq, neg_mulVec, dotProduct_neg, mulVec_mulVec]
theorem dDvdT (x : MatrixMvPolynomialCondition D.n ℂ) : (ad D.L ℂ x).trace = 0 := by
  have u := (detNeZero (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => trace (M * (isKillingDistinct D.L ℂ)⁻¹)) (equivPerm_3 x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u] at this
  linear_combination this / 2
theorem rankEqTrace (D : Dt) : (D.natDegreeNeEval_2 D.y₀).rank = complexDimension D.L D.y₀ ∧ (D.pm D.y₀).trace = (D.natDegreeNeEval_2 D.y₀).rank := by
  have t := traceEqRank_2 (MonodromyFramework.AlgImpl.mulIdentity_73 (D := D) D.mem)
  have z : (D.ofRealIdentity_2 D.y₀).trace = 0 := dDvdT _
  have c := D.mem.1
  have q : -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ := by rw [neg_mul, neg_mul, ← pow_three', c, neg_neg]
  have r : (-ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀).rank = (ad D.L ℝ D.y₀).rank :=
    (rank_mul_le_right _ _).antisymm ((congrArg rank q).ge.trans (rank_mul_le_left _ _))
  have s := traceEqRank_2 (p := -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀) (by rw [← mul_assoc, mul_neg, q])
  have s' : (D.ofRealIdentity_2 D.y₀ ^ 2).trace = -((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [r, neg_mul, trace_neg, neg_eq_iff_eq_neg] at s
    rw [Dt.ofRealIdentity_2, MonodromyFramework.AlgImpl.comapIdentityEqOfRealHom_2, ← map_pow, sq, ← ofReal_natCast, ← ofReal_neg, ← s]
    simp [trace, Matrix.mul_apply]
  have p : (D.natDegreeNeEval_2 D.y₀).trace = 2⁻¹ * ((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [Dt.natDegreeNeEval_2, trace_neg, trace_smul, trace_add, trace_smul, z, s']; simp
  refine ⟨?_, by rw [← t, p, Dt.pm, trace_smul, trace_sub, trace_smul, z, s']; simp⟩
  have : ((ad D.L ℝ D.y₀).rank : ℂ) = (2 * (D.natDegreeNeEval_2 D.y₀).rank : ℕ) := by push_cast; rw [← t, p]; ring
  rw [complexDimension, Nat.cast_injective this]; omega
theorem cenImpl {e : FlipCondition D.n ℝ} (subIdentity_4 : GaloisActionOnPoints.SubmoduleSpanCondition_4 D e) (v : MatrixMvPolynomialCondition D.n ℂ) (h : ad D.L ℂ v * D.ofRealIdentity_2 D.y₀ = 0) : e.map ofReal *ᵥ v = 0 := by
  have c := comapIdentityIdentity D.mem
  refine GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.colLeSpan subIdentity_4 GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.memConnectedComponentInMemMem one_ne_zero (W := {v | ad D.L ℂ v * ad D.L ℂ (comapIdentity D.y₀) = 0}) (fun Z w m => ?_) (fun w m => ?_) v h
  · have m : ad D.L ℂ w * ad D.L ℂ (comapIdentity D.y₀) = 0 := m
    have k : ad D.L ℂ (comapIdentity D.y₀) *ᵥ (comapIdentity Z + ad D.L ℂ (comapIdentity D.y₀) *ᵥ ad D.L ℂ (comapIdentity D.y₀) *ᵥ comapIdentity Z) = 0 := by
      rw [mulVec_add, MonodromyFramework.AlgImpl.expIdentity D.mem, add_neg_cancel]
    have e : ad D.L ℂ (comapIdentity Z) *ᵥ w = ad D.L ℂ (comapIdentity Z + ad D.L ℂ (comapIdentity D.y₀) *ᵥ ad D.L ℂ (comapIdentity D.y₀) *ᵥ comapIdentity Z) *ᵥ w := by
      rw [addIdentity_2, add_mulVec, mulVecDotProductEq (_ *ᵥ _) w, mulVec_mulVec, m]; simp
    replace k := congrArg (ad D.L ℂ) k
    rw [mulIdentity_3, valueEqZero, sub_eq_zero] at k
    show _ * _ = 0
    rw [e, mulIdentity_3, sub_mul, mul_assoc, m, mul_assoc, ← k, ← mul_assoc, m]; simp
  · have m : ad D.L ℂ w * ad D.L ℂ (comapIdentity D.y₀) = 0 := m
    have m' : ad D.L ℂ (comapIdentity D.y₀) * ad D.L ℂ w = 0 := by
      have := congrArg (·ᵀ * isKillingDistinct D.L ℂ) m
      simp only [transpose_mul, mul_assoc, equivPerm_3, mul_neg, transpose_zero, zero_mul] at this
      rw [← mul_assoc, equivPerm_3, neg_mul, neg_neg, mul_assoc] at this
      exact ((isUnit_iff_isUnit_det _).2 (detNeZero (R := ℂ) D.mem).isUnit).mul_right_eq_zero.1 this
    have : ad D.L ℂ (comapIdentity D.y₀) *ᵥ w = 0 := xEqZero_2 D.mem (by rw [mulIdentity_3, m, m', sub_zero])
    simp [this]

theorem sMemEval (s0 : LieTraceCondition) (sq : SubalgebraStdCondition_3) {N : ℕ} {A : Matrix (Fin N) (Fin D.n) ℂ} {B : Matrix (Fin D.n) (Fin N) ℂ} (differentiableOnIdentity : A * B = 1)
    (l : ∀ x, B * A * ad D.L ℂ x = ad D.L ℂ ((B * A) *ᵥ x) ∧ ad D.L ℂ x * (B * A) = ad D.L ℂ ((B * A) *ᵥ x))
    (kl : (B * A)ᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * (B * A)) (toSubringInProof : ∀ x, CutOutInWeightContainsSpecial D x ↔ (B * A) *ᵥ x = 0)
    (id : ∀ v, ad D.L ℂ v * D.ofRealIdentity_2 D.y₀ = 0 → (B * A) *ᵥ v = 0) (eyImpl : (B * A) *ᵥ comapIdentity D.y₀ = comapIdentity D.y₀) :
    ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l), ∃ ν 𝒬 E₀, submoduleInProof_7 s H ν 𝒬 ∧ FInProof D s E₀ := by
  let c : Fin N → FlipCondition N ℂ := fun i => A * ad D.L ℂ (B *ᵥ Pi.single i 1) * B
  have ae : A * (B * A) = A := by rw [← Matrix.mul_assoc, differentiableOnIdentity, Matrix.one_mul]
  have evalIdentity : B * A * B = B := by rw [Matrix.mul_assoc, differentiableOnIdentity, Matrix.mul_one]
  have hc : ∀ x, continuousInProof_2 c x = A * ad D.L ℂ (B *ᵥ x) * B := fun x => by
    have : B *ᵥ x = ∑ i, x i • B *ᵥ Pi.single i 1 := by
      ext j; simp [mulVec, dotProduct, mul_comm, Finset.sum_apply]
    rw [this, sumIdentity_2, Matrix.mul_sum, Matrix.sum_mul]; simp only [matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul]; rfl
  have k1Impl : ∀ x, A * ad D.L ℂ x * B * A = A * ad D.L ℂ x := fun x => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (l x).2, ← (l x).1, ← Matrix.mul_assoc, ae]
  have k2Impl : ∀ x, continuousInProof_2 c (A *ᵥ x) = A * ad D.L ℂ x * B := fun x => by rw [hc, mulVec_mulVec, ← (l x).1, ← Matrix.mul_assoc, ae]
  have k3 : ∀ x (M : FlipCondition D.n ℂ), A * ad D.L ℂ x * B * (A * M * B) = A * (ad D.L ℂ x * M) * B := fun x M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, k1Impl, Matrix.mul_assoc A]
  have en : ∀ i k j, c i k j = (A *ᵥ ad D.L ℂ (B *ᵥ Pi.single i 1) *ᵥ B *ᵥ Pi.single j 1) k := fun i k j => by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl
  have decreasingByInProof : ad D.L ℂ (-I • comapIdentity D.y₀) = -I • D.ofRealIdentity_2 D.y₀ := matrixMapSmulEq _ _
  have isUnitComap : continuousInProof_2 c (A *ᵥ (-I • comapIdentity D.y₀)) ^ 3 = continuousInProof_2 c (A *ᵥ (-I • comapIdentity D.y₀)) := by
    rw [k2Impl, pow_three, k3, k3, ← pow_three, decreasingByInProof, smul_pow, Dt.ofRealIdentity_2, comapIdentityIdentity D.mem]
    congr 2; rw [smul_neg, ← neg_smul]; congr 1; rw [pow_three]; linear_combination I * I_mul_I
  obtain ⟨r, H, ν, g, st, isUnitDet_2, existsCastSubmatrix, valuationLtOne⟩ := s0 N c (A *ᵥ (-I • comapIdentity D.y₀))
    ⟨fun i j k => by rw [en, en, mulVecDotProductEq, mulVec_neg]; rfl, fun i j => by
      rw [show ∑ k, c i k j • c k = continuousInProof_2 c _ from Finset.sum_congr rfl fun k _ => congrArg (· • c k) (en i k j), k2Impl, mulIdentity_3,
        k3, k3, Matrix.mul_sub, Matrix.sub_mul]⟩
    (fun d => by
      obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 d
      have e : (of fun i j => (c i * c j).trace) = Bᵀ * isKillingDistinct D.L ℂ * B := by
        ext i j
        rw [of_apply, k3, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, (l _).2, mulVec_mulVec, evalIdentity, ← traceIdentity,
          mulVec_mulVec, mulVec_single_one, mulVec_single_one, Matrix.mul_assoc]; rfl
      have := congrArg (Aᵀ *ᵥ ·) hx
      simp only [e, mulVec_mulVec, mulVec_zero] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, kl, Matrix.mul_assoc, evalIdentity, ← mulVec_mulVec] at this
      have := congrArg (A *ᵥ ·) (eq_zero_of_mulVec_eq_zero (detNeZero D.mem) this)
      exact x0 (by simpa [differentiableOnIdentity] using this)) isUnitComap
    (fun z hz => by
      rw [k2Impl, hc, k3] at hz
      have := congrArg (B * · * A) hz
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (l _).1, mulVec_mulVec, evalIdentity, Matrix.mul_assoc, Matrix.mul_assoc,
        (l _).2, mulVec_smul, eyImpl, decreasingByInProof, Matrix.mul_smul, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero)] at this
      have := congrArg (A *ᵥ ·) (id _ this)
      simpa [differentiableOnIdentity, evalIdentity, ae] using this)
  obtain ⟨𝒬, lieLeNorm⟩ := sq N r H st
  have d3 : ∀ i, -(H.wt i ⬝ᵥ ν) = -1 ∨ -(H.wt i ⬝ᵥ ν) = 0 ∨ -(H.wt i ⬝ᵥ ν) = 1 := fun i => by
    have := congrArg (g * ·) isUnitComap
    simp only [pow_three] at this
    rw [← mul_assoc, valuationLtOne, mul_assoc, ← mul_assoc g, valuationLtOne, mul_assoc, valuationLtOne, ← mul_assoc, ← mul_assoc, isUnitDet_2.mul_left_inj,
      diagonal_mul_diagonal, diagonal_mul_diagonal] at this
    have := congrFun (diagonal_injective this) i
    generalize -(H.wt i ⬝ᵥ ν) = d at this ⊢
    have e : (d + 1) * d * (d - 1) = 0 := by
      have : d * d * d = d := by exact_mod_cast this
      linear_combination this
    simp only [mul_eq_zero] at e; omega
  let w : Fin N → Fin 3 := fun i => ⟨(1 - H.wt i ⬝ᵥ ν).toNat, by have := d3 i; omega⟩
  have hw : ∀ i, ((w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ ν := fun i => Int.toNat_of_nonneg (by have := d3 i; omega)
  let s : DepTauCardDepData := ⟨N, H.L, w, fun a b c h => by
    have := congrArg (· ⬝ᵥ ν) (H.grImpl a b c h)
    simp only [add_dotProduct] at this
    have := hw a; have := hw b; have := hw c; omega, _, (Fintype.equivFin _).symm⟩
  have gi : g * A * (B * g⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, differentiableOnIdentity, Matrix.one_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 isUnitDet_2)]
  have integrableGt : B * g⁻¹ * (g * A) = B * A := by
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 isUnitDet_2)]
  have grImpl : g * A * (-I • D.ofRealIdentity_2 D.y₀) = (diagonal fun a => ((w a : ℕ) : ℂ) - 1) * (g * A) := by
    rw [Matrix.mul_assoc, ← decreasingByInProof, ← k1Impl, ← k2Impl, ← Matrix.mul_assoc, valuationLtOne, Matrix.mul_assoc]
    congr 2; funext a
    have := congrArg (Int.cast : ℤ → ℂ) (hw a)
    push_cast at this ⊢
    rw [this]; ring
  have g1 : ∀ a, (g * A) a ᵥ* D.ofRealIdentity_2 D.y₀ = (I * (((w a : ℕ) : ℂ) - 1)) • (g * A) a := fun a => funext fun k => by
    have := congrFun (congrFun grImpl a) k
    rw [Matrix.mul_smul, diagonal_mul] at this
    have e : -I * ((g * A) a ᵥ* D.ofRealIdentity_2 D.y₀) k = _ := this
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination I * e + ((g * A) a ᵥ* D.ofRealIdentity_2 D.y₀) k * I_mul_I
  have g2 : ∀ a, (g * A) a ᵥ* D.natDegreeNeEval_2 D.y₀ = (if w a = 2 then (1 : ℂ) else 0) • (g * A) a ∧
      (g * A) a ᵥ* D.pm D.y₀ = (if w a = 0 then (1 : ℂ) else 0) • (g * A) a := fun a => by
    simp only [Dt.natDegreeNeEval_2, Dt.pm, Matrix.vecMul_neg, vecMul_smul, vecMul_add, vecMul_sub, pow_two, ← vecMul_vecMul, g1, smul_vecMul, smul_smul,
      ← add_smul, ← sub_smul, ← neg_smul]
    generalize w a = t
    constructor <;> congr 1 <;> fin_cases t <;> simp <;> norm_num
  have singleIdentity : B * A * D.ofRealIdentity_2 D.y₀ = D.ofRealIdentity_2 D.y₀ := by rw [Dt.ofRealIdentity_2, (l _).1, eyImpl]
  have m1 : (Fintype.card {a // w a = 0}) = (D.natDegreeNeEval_2 D.y₀).rank := by
    have e : g * A * D.pm D.y₀ = (diagonal fun a => if w a = 0 then (1 : ℂ) else 0) * (g * A) := by
      ext a k; rw [diagonal_mul]; exact congrFun (g2 a).2 k
    have := congrArg (fun M => trace (B * g⁻¹ * M)) e
    rw [← Matrix.mul_assoc, integrableGt, trace_mul_comm (B * g⁻¹), Matrix.mul_assoc (diagonal _), gi, Matrix.mul_one, Dt.pm, mul_smul_comm,
      mul_sub, mul_smul_comm, pow_two, ← mul_assoc, singleIdentity, ← pow_two, ← Dt.pm, (rankEqTrace D).2, trace_diagonal, Finset.sum_boole] at this
    rw [Fintype.card_subtype]; exact_mod_cast this.symm
  refine ⟨s, r, H, ν, 𝒬, g * A, ⟨⟨rfl, st, hw⟩, lieLeNorm⟩, m1.trans (rankEqTrace D).1, ⟨?_, fun x => ?_, fun x => ?_, ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩, grImpl⟩
  · exact (rank_le_height _).antisymm (by simpa [gi] using rank_mul_le_left (g * A) (B * g⁻¹))
  · show g * A * _ = ad H.L ℂ ((g * A) *ᵥ x) * (g * A)
    rw [Matrix.mul_assoc, ← k1Impl, ← k2Impl, ← Matrix.mul_assoc, existsCastSubmatrix, mulVec_mulVec, Matrix.mul_assoc]
  · refine .trans ⟨fun h => ?_, fun h => ?_⟩ (toSubringInProof x).symm
    · have h : (g * A) *ᵥ x = 0 := h
      rw [← integrableGt, ← mulVec_mulVec, h, mulVec_zero]
    · show (g * A) *ᵥ x = 0
      rw [← ae, ← Matrix.mul_assoc, ← mulVec_mulVec, h, mulVec_zero]
  · have e : B * g⁻¹ * (g * A * D.natDegreeNeEval_2 D.y₀) = D.natDegreeNeEval_2 D.y₀ := by
      rw [← Matrix.mul_assoc, integrableGt, Dt.natDegreeNeEval_2, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, singleIdentity]
    exact ((rank_mul_le_right _ _).antisymm ((congrArg rank e).ge.trans (rank_mul_le_right _ _))).trans m1.symm
  · exact (g2 a).1.trans (by rw [ite_eq_right h, zero_smul])
  · exact (g2 a).2.trans (by rw [ite_eq_left h, one_smul])

theorem existsUnivIdentityConvLhs (s0 : LieTraceCondition) (sq : SubalgebraStdCondition_3) : SubringMatrixConditionCondition := fun D => by
  obtain ⟨e, subIdentity_4⟩ := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ex D
  have E := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.epsilonMulVecMulVec D e subIdentity_4
  have eeImpl : e.map ofReal * e.map ofReal = e.map ofReal := by
    have := congrArg ofRealHom.mapMatrix E.1
    rwa [map_mul] at this
  obtain ⟨A, B, differentiableOnIdentity, boundedDegreePolynomial⟩ := cardEqAlgebraMap eeImpl
  refine sMemEval s0 sq differentiableOnIdentity (by rw [boundedDegreePolynomial]; exact E.2.1) (by rw [boundedDegreePolynomial]; exact (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.subalgebraMatrixOfReal subIdentity_4).isKillingDistinct) (fun x => ?_) (by rw [boundedDegreePolynomial]; exact cenImpl subIdentity_4)
    (by rw [boundedDegreePolynomial]; exact GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ofRealEqComapIdentity_2 subIdentity_4 GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.memConnectedComponentInMemMem)
  rw [boundedDegreePolynomial]
  refine ⟨fun h => GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.colLeSpan subIdentity_4 GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.memConnectedComponentInMemMem (neg_ne_zero.2 I_ne_zero) GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.comapIdentityMembership_2
    (fun w m => m.self_of_nhdsWithin GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.memConnectedComponentInMemMem) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (comapIdentity z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩
  rw [Dt.ofRealIdentity_2, ← GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ofRealEqComapIdentity_2 subIdentity_4 hy, ← (E.2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]

end PureShimura.IntegralLieConnections.CharZeroSubmoduleCondition
