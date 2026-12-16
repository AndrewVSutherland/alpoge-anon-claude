import P.PadicFrobeniusMethod.FrobeniusEigenvalues.CommuteBs
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.IffMatrixSubring
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.TopConditionCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt PureShimura.L
open SubgroupZModCondition (subringInProof MvPolynomialIsHomogeneousCondition_2 isAlgebraicIff)
section
variable {p n N N' : ℕ} {Lt : LieLattice n} {q : primesSubringMonomial p} {c c' : ℤ} {h : MatrixMvPolynomialCondition n ℚ_[q.1.1]} {τ τ' g : FlipCondition n (expAevalIdentity p)}
end
theorem kLeAdd_3 (A countablePolynomial n : ℕ) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 A).depGt ((PureShimuraBounds.Y.subringInProof_5 countablePolynomial).depGt (PureShimuraBounds.Y.subringInProof_5 n))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun c => ∀ Z i j k : ℕ, 3 ≤ Z → i ≤ (3 * Z) ^ countablePolynomial → j ≤ (3 * Z) ^ countablePolynomial → k ≤ n →
    Le Z (A * (i + j) + k : ℕ) c :=
  ⟨_, fun Z i j k z a b d =>
    have z2Impl : (2 : ℝ) ≤ Z := by exact_mod_cast (by omega : 2 ≤ Z)
    have t := ((Le.c z2Impl 3).dNotMemAdjoin (j := 1) ⟨z2Impl, Z.cast_nonneg, (pow_one _).ge⟩).valuationIdentity_7 countablePolynomial
    ((Le.c z2Impl A).dNotMemAdjoin ((t.nonnegativeInProof a).sumLeMul (t.nonnegativeInProof b))).sumLeMul ((Le.c z2Impl n).nonnegativeInProof d)⟩
variable {D : Dt}
theorem selGrp_4 (grp : MvPolynomialTopCondition_7) (withLpEqStar : MvPolynomialTopCondition_21) (red : MvPolynomialTopCondition_5) (rat : MvPolynomialTopCondition_20) (logPos_2 : MvPolynomialTopCondition_37) (selGrp_3 : MvPolynomialTopCondition_94) (keep : LieCondition_2) (evalEqSum : CoreConditionSpanInsertCondition) (logLeNatAbs : PrimeLieCondition) (finiteDimensionalLeN : CharZeroCondition_8)
    (subalgebraInProof_271 : SpecialPointFrobenius.DetMatrixCondition_2) : MvPolynomialTopCondition_93 := fun D C g selImpl => by
  obtain ⟨cG, hG, grp⟩ := grp D C g selImpl
  obtain ⟨spanBoundSubmodule, hI, withLpEqStar⟩ := withLpEqStar D C g selImpl
  obtain ⟨c3Impl, -, red⟩ := red D C g selImpl
  obtain ⟨ofNatCond, -, rat⟩ := rat D C g selImpl
  obtain ⟨countablePolynomial, -, logPos_2⟩ := logPos_2 D C g selImpl
  obtain ⟨dvdRflAlg, -, selGrp_3⟩ := selGrp_3 D C g selImpl
  obtain ⟨cBImpl, valuationLePow⟩ := iffMatrixSubring D.n
  obtain ⟨dvdRflMk, b4Impl⟩ := kLeAdd_3 (cG * cBImpl) countablePolynomial (spanBoundSubmodule * D.n)
  refine ⟨cG + spanBoundSubmodule + c3Impl + ofNatCond + countablePolynomial + dvdRflAlg + dvdRflMk + 3, by omega, fun p hp e eg hc q P b γ u h2 bs m0 lieSubalgebraLieSpan ⟨U₀, a0, factorialBound⟩ cg => ?_⟩
  obtain ⟨gp, sub, -, -, tau⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨hRangeIffIdentity, arrGtSubring⟩ := withLpEqStar p e eg (by omega)
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  have p3Impl : 3 < p := by omega
  have hBsInProof := bs.2.2.2.1
  have u0 : (isKillingDistinct D.L ℚ).det ≠ 0 := detNeZero D.mem
  have lq : ∀ M, ∀ k ∈ existsSingle D p M, rulesImpl ‖(q.1.1 : ℚ_[q.1.1])‖ (evalIdentity_26 q k - 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[q.1.1] {evalIdentity_26 q k} ∧
      ∀ z, ad D.L _ a *ᵥ z = 0 ↔ evalIdentity_26 q k *ᵥ z = z := fun M k m a => logLeNatAbs D _ _ h2 (lieEvalIdentity (arrGtSubring k m.1).1 q) fun i j => ⟨a i j, by
    rw [inv_eq_right_inv (B := evalIdentity_26 q k⁻¹) (by rw [← map_mul, K.mulEqOne_4 p3Impl m.1, map_one])]
    exact iffMatrixMatrix.1 m.2.2 q i j⟩
  have matrixInProof_58 : ∀ M, ∀ k ∈ existsSingle D p M, rulesImpl ‖(M : ℚ_[q.1.1])‖ (evalIdentity_26 q k - 1) := fun M k m => by
    have := rulesIff.1 (normIff_2.1 m.2.1 q)
    rwa [map_sub, map_one] at this
  obtain ⟨a, a1, a2⟩ := lq 3 γ hBsInProof (expSymIffSubring lieSubalgebraLieSpan q cg)
  obtain ⟨h, h', z, z', b1Impl, b2Impl, b3Impl⟩ := factorialBound a ((selGrp_3 p e eg (by omega) P b γ bs q).countableLeIntermediateField a1)
    fun x m => vMembership_7 (evalIdentityMemFilter (keep D C _ _ u U₀ m0 a0) lieSubalgebraLieSpan q) a1 _ (polynomialMemFilter m)
  have subringInProof_22 : ∀ M N, subringInProof p M → ∀ θ ∈ subgroupZMod D p, KillingFormToSubmoduleCondition P (P.existsDetNatAbs θ) → IsUnitMvPolynomialCondition N θ → ∀ τ ∈ e.subfieldOneMem, Commute τ γ → Commute τ θ →
      ∃ i ≤ (M * N * p) ^ countablePolynomial, ∃ j ≤ (M * N * p) ^ countablePolynomial, i ≠ j ∧ ∃ κ ∈ existsSingle D p M, ∃ η ∈ e.subfieldOneMem, η = τ ^ i * κ * τ⁻¹ ^ j ∧ Commute η γ ∧
        Commute η θ ∧ KillingFormToSubmoduleCondition P (P.existsDetNatAbs η) := fun M N l θ m r d τ m' k k' => by
    have t : ∀ (i : ℕ) {x}, Commute τ x → (τ ^ i)⁻¹ * x * τ ^ i = x := fun i x k => by
      rw [Matrix.mul_assoc, ← (k.pow_left i).eq, ← Matrix.mul_assoc, K.mulEqOne_5 p3Impl (powMemSubgroupZMod (sub m') i), Matrix.one_mul]
    obtain ⟨i, i1Impl, j, j1Impl, ne, κ, realInProof_50, hOneBound_26, hNormEqBy, hMulEqLeMulOfOneLeLeft_3, hLtInProof⟩ := logPos_2 p e eg (by omega) M N γ θ ℕ (Finset.range ((M * N * p) ^ countablePolynomial + 1))
      (fun _ => P) (τ ^ ·) l (by simp) m fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1, r, powMemSubgroupZMod (sub m') i,
        by rw [t i k]; exact onePosOfMulEqOne p3Impl hBsInProof, by rwa [t i k']⟩
    exact ⟨i, Finset.mem_range_succ_iff.1 i1Impl, j, Finset.mem_range_succ_iff.1 j1Impl, ne, κ, realInProof_50, _, hOneBound_26, by rw [inv_pow'], hNormEqBy, hMulEqLeMulOfOneLeLeft_3,
      ((r2 _ _).2 hLtInProof).1⟩
  have lv : ∀ m, subringInProof p (3 * q.1.1 ^ m) := fun m => ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos m), dvd_mul_right _ _,
    (K.c3Impl p3Impl).mul_left (K.isRelPrimeBind hp.out q m)⟩
  have subInProof_6 : ∀ x ∈ e.subfieldOneMem, ∀ k : ℕ, x ^ k ∈ e.subfieldOneMem := fun x m k =>
    Nat.rec (pow_zero x ▸ gi.1) (fun k ih => pow_succ x k ▸ (gi.2 _ ih).2.2 _ m) k
  have lieLeNorm : ∀ τ ∈ e.subfieldOneMem, ∀ j : ℕ, τ⁻¹ ^ j * τ ^ j = 1 := fun τ m j => by rw [inv_pow', K.mulEqOne_5 p3Impl (powMemSubgroupZMod (sub m) j)]
  have mvPolynomialNeZero_2 : ∀ {i j : ℕ}, i ≠ j → j * (-cG : ℤ) + i * cG ≠ 0 := fun {i j} ne f => ne (by
    have : (cG : ℤ) * i = cG * j := by linarith
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.2 hG.ne') this)
  constructor
  · obtain ⟨τ, hOneBound_28, (bsInProof : EvalIdentityCastNeZeroCondition D.L q cG h τ)⟩ := tau q h z
    obtain ⟨P₀, w, hUNotMemP, ePImpl⟩ := AevalCharZeroCondition.valuationEqOne_4 z
    obtain ⟨r, tendstoGtAtTop, colIdentity⟩ := rulesPos P₀
    obtain ⟨s, s0, bs'⟩ := rulesPos P₀⁻¹
    obtain ⟨m, hm⟩ := small q.1.1 (s * r)
    have finrankEqProd : ∀ k ∈ existsSingle D p (3 * q.1.1 ^ (m + 1)), rulesImpl ‖(q.1.1 : ℚ_[q.1.1])‖ (cjImpl (matrixRange hUNotMemP).2 (matrixRange hUNotMemP).1 (evalIdentity_26 q k) - 1) := fun k f => by
      rw [subIdentity_46]
      refine fun i j => ((bs'.mul (fun i j => (matrixInProof_58 _ k f i j).trans (oneDivisibility q (dvd_mul_left _ _))) s0.le (norm_nonneg _)).mul colIdentity
        (by positivity) tendstoGtAtTop.le i j).trans ?_
      rw [pow_succ, Nat.cast_mul, norm_mul]
      nlinarith [norm_nonneg (q.1.1 : ℚ_[q.1.1])]
    obtain ⟨i, -, j, -, ne, κ, realInProof_50, η, hOneBound_26, hNormEqBy, hMulEqLeMulOfOneLeLeft_3, -, hLtInProof⟩ := subringInProof_22 _ 1 (lv (m + 1)) 1 (sub gi.1) (by rw [pIdentity_4]; exact (r1 P bs.subalgebraSubring).1)
      (mulOneMulIdentity one_pos) τ hOneBound_28 (bsInProof.specIdentity_2 z (arrGtSubring γ hBsInProof.1).1 ((a2 h).1 (by rw [mulVecDotProductEq, b1Impl, neg_zero]))) (.one_right _)
    have e1 : P₀⁻¹ * evalIdentity_26 q (τ⁻¹ ^ j) * (evalIdentity_26 q (τ ^ j) * P₀) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P₀, ← map_mul, lieLeNorm τ hOneBound_28, map_one, Matrix.one_mul, (matrixRange hUNotMemP).2]
    have e2 : cjImpl e1 (mul_eq_one_comm.1 e1) (evalIdentity_26 q η) = (diagonal fun a => (q.1.1 : ℚ_[q.1.1]) ^ ((j * (-cG : ℤ) + i * cG) * w a)) *
        cjImpl (matrixRange hUNotMemP).2 (matrixRange hUNotMemP).1 (evalIdentity_26 q κ) := by
      simp only [cjImpl, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← Matrix.one_mul (diagonal _), ← (matrixRange hUNotMemP).2, Matrix.mul_assoc _ P₀, ← mulEqDiagonal_7 fun a =>
        (((bsInProof.fderivIdentity (K.mulEqOne_5 p3Impl (sub hOneBound_28))).pow j).mul (bsInProof.pow i)).2 _ _ (ePImpl a), hNormEqBy]
      simp only [map_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₀, (matrixRange hUNotMemP).1, Matrix.one_mul, ← Matrix.mul_assoc _ (evalIdentity_26 q (τ ^ j)), ← map_mul, lieLeNorm τ hOneBound_28, map_one,
        Matrix.one_mul]
    refine ⟨η, hOneBound_26, hLtInProof, hMulEqLeMulOfOneLeLeft_3, fun k mvPolynomialInProof => finiteDimensionalLeN D _ _ (P₀ * (diagonal fun a => if w a = 0 then 1 else 0) * (P₀⁻¹ * evalIdentity_26 q (τ⁻¹ ^ j))) h
      (hRangeIffIdentity _ (subInProof_6 η hOneBound_26 k) q) (AevalCharZeroCondition.ssImpl z) b2Impl ?_ fun v f f' => ?_⟩
    · rw [← Matrix.mul_assoc (ad D.L _ h), ← Matrix.mul_assoc (ad D.L _ h), mulEqDiagonal_7 ePImpl, Matrix.mul_assoc P₀, diagonal_mul_diagonal,
        show (diagonal _ : FlipCondition D.n ℚ_[q.1.1]) = 0 from diagonal_eq_zero.2 (funext fun a => by split_ifs <;> simp [*]),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← one_mulVec v, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, hyp (finrankEqProd κ realInProof_50) (finrankEqProd _ (K.existsSingleMembership p3Impl realInProof_50)) (by
        rw [← map_mul, ← map_mul, K.mulEqOne_5 p3Impl realInProof_50.1, map_one, map_one]) mvPolynomialInProof (j := D.n) (v := (P₀⁻¹ * evalIdentity_26 q (τ⁻¹ ^ j)) *ᵥ v) (by
          rw [← e2, ← map_pow, ← map_pow, subIdentity_46, ← map_pow, show cjImpl e1 _ _ = _ * _ * _ from rfl, mulVec_mulVec,
            Matrix.mul_assoc _ (evalIdentity_26 q (τ ^ j) * P₀), mul_eq_one_comm.1 e1, Matrix.mul_one, ← mulVec_mulVec]
          exact by rw [show (evalIdentity_26 q (η ^ k) - 1) ^ D.n *ᵥ v = 0 from f, mulVec_zero]) fun a o => ?_, mulVec_zero]
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_zero P₀, (mulVec_injective_iff_isUnit.2 hUNotMemP).eq_iff] at f'
      have := congrFun f' a
      rwa [mulVec_diagonal, if_pos ((mul_eq_zero.1 o).resolve_left (mvPolynomialNeZero_2 ne)), one_mul] at this
  · intro t θ N cN polynomialMvPolynomial isSymmOneUnivIdentity coeffIffRange
    obtain ⟨h, z, hb, hColIdentityEqDivEqMulInv⟩ := valuationLePow D.L _ h' u0 z'
    have pointSubmoduleLePow : ∀ x, ad D.L _ h *ᵥ x = 0 ↔ evalIdentity_26 q γ *ᵥ x = x := fun x => ((hColIdentityEqDivEqMulInv x).symm.trans (b3Impl x).symm).trans (a2 x)
    obtain ⟨τ, hOneBound_28, (bsInProof : EvalIdentityCastNeZeroCondition D.L q cG h τ)⟩ := tau q h z
    have hFderivIdentityIdentity := bsInProof.fderivIdentity (K.mulEqOne_5 p3Impl (sub hOneBound_28))
    have hOutIdentity_4 := matrixNormNonnegEq hp.out p3Impl lieSubalgebraLieSpan (evalEqSum D C _ _ u m0 t isSymmOneUnivIdentity)
    have mapNegY : matrixInProof_10 p θ ∈ subgroupZMod D p := K.matrixMemSubgroupZMod polynomialMvPolynomial.1
    have hEvalIdentityEqPowOne : evalIdentity_26 q (matrixInProof_10 p θ) *ᵥ h = h := (pow_one (θ.map Rat.cast : FlipCondition D.n ℚ_[q.1.1]) ▸ (polynomialMvPolynomial.cardEqLinearMap one_pos h).2 (by
      rw [mulVecDotProductEq, (pointSubmoduleLePow _).2 (aevalIff_17.1 hOutIdentity_4 q), neg_zero]) :)
    have hMatrixIdentity_17 : ∀ i : ℕ, KillingFormToSubmoduleCondition P (P.existsDetNatAbs (matrixInProof_10 p θ ^ i)) := fun i => by
      induction i with
      | zero => rw [pow_zero, pIdentity_4]; exact (r1 P bs.subalgebraSubring).1
      | succ i ih => exact (((r2 _ _).2 ih).2.1 ⟨P.y, _, P.E * matrixInProof_3.idealEqFinrank θ⁻¹⟩ (.inr ⟨N, cN, θ, polynomialMvPolynomial.1, (polynomialMvPolynomial.y isSymmOneUnivIdentity).symm,
          by simp [Pt.existsDetNatAbs, bs.1, pow_succ'], by rw [Matrix.mul_assoc, ← castEqMatrix, K.mulEqOne_2 polynomialMvPolynomial.1, singleIdentity_4, Matrix.mul_one]; rfl⟩)).fieldIdentity P.E
    have hSpecIdentityIdentity_3 := bsInProof.specIdentity_2 z (arrGtSubring γ hBsInProof.1).1 ((pointSubmoduleLePow h).1 (valueEqZero_5 h))
    have hSpecIdentityIdentity_2 := bsInProof.specIdentity_2 z (arrGtSubring _ mapNegY).1 hEvalIdentityEqPowOne
    have groupInProof_4 : IsUnitMvPolynomialCondition N (matrixInProof_10 p θ) := matrixInProof_575 (rightNeZeroOfMulDet polynomialMvPolynomial.1)
    obtain ⟨i, i1Impl, j, j1Impl, ne, κ, realInProof_50, η, hOneBound_26, hNormEqBy, hMulEqLeMulOfOneLeLeft_3, hLtInProof, hSubringPowOne⟩ := subringInProof_22 _ N (lv 1) _ mapNegY (pow_one (matrixInProof_10 p θ) ▸ hMatrixIdentity_17 1) groupInProof_4 τ hOneBound_28 hSpecIdentityIdentity_3 hSpecIdentityIdentity_2
    have hCommuteEqBy : Commute κ γ := by
      have := (((continuousAtGtOfReal (gi.2 _ hOneBound_28).1 hSpecIdentityIdentity_3).pow_left i).mul_left hMulEqLeMulOfOneLeLeft_3).mul_left (hSpecIdentityIdentity_3.pow_left j)
      rwa [hNormEqBy, Matrix.mul_assoc, Matrix.mul_assoc, lieLeNorm τ hOneBound_28, Matrix.mul_one, ← Matrix.mul_assoc, lieLeNorm τ hOneBound_28, Matrix.one_mul] at this
    have hBsInProof_2 := (arrGtSubring κ realInProof_50.1).1
    have hEvalIdentityIdentity_5 : evalIdentity_26 q κ *ᵥ h = h := by
      obtain ⟨x, -, x2Impl⟩ := lq _ κ realInProof_50 fun i j => (matrixInProof_58 _ κ realInProof_50 i j).trans (oneDivisibility q ((dvd_pow_self _ one_ne_zero).mul_left _))
      have := (x2Impl a).2 (submoduleMatrix_37 u0 (lieEvalIdentity hBsInProof_2 q) (Algebra.commute_of_mem_adjoin_singleton_of_commute a1 (hCommuteEqBy.map (evalIdentity_26 q))))
      exact (x2Impl h).1 (by rw [mulVecDotProductEq, (hColIdentityEqDivEqMulInv x).1 ((b3Impl x).1 (by rw [mulVecDotProductEq, this, neg_zero])), neg_zero])
    have T := (hFderivIdentityIdentity.pow j).mul (bsInProof.pow i)
    have hPowIdentity_135 : η = τ⁻¹ ^ j * τ ^ i * κ := by
      rw [hNormEqBy, ← ((hFderivIdentityIdentity.pow j).specIdentity_2 z ⟨((gi.2 _ (subInProof_6 τ hOneBound_28 i)).1).mul hBsInProof_2.1, MvPolynomialIsHomogeneousCondition.mul (arrGtSubring _ (powMemSubgroupZMod (sub hOneBound_28) i)).1.2 hBsInProof_2.2⟩ (by
        rw [map_mul, ← mulVec_mulVec, hEvalIdentityIdentity_5, (bsInProof.pow i).2 h 0 (by simp [valueEqZero_5])]; simp)).eq, Matrix.mul_assoc]
    have hSpecIdentityIdentity := T.specIdentity_2 z hBsInProof_2 hEvalIdentityIdentity_5
    have hMulEqLeMulOfPosRight : κ ∈ existsSingle D p 3 := ⟨realInProof_50.1, fun i j q' => (realInProof_50.2.1 i j q').trans (oneDivisibility q' (dvd_mul_right _ _)), realInProof_50.2.2⟩
    obtain ⟨_, hy, -⟩ := bs.subalgebraSubring.1
    obtain ⟨k, k1Impl, k2Impl⟩ := polynomialMvPolynomial.evalEqZero subalgebraInProof_271 hy isSymmOneUnivIdentity hI (hLtInProof.map (evalIdentity_26 q))
    have hMatrixEqPowMul : matrixInProof_10 p θ ^ (spanBoundSubmodule * k) ∈ e.subfieldOneMem := pow_mul (matrixInProof_10 p θ) spanBoundSubmodule k ▸ subInProof_6 _ (arrGtSubring _ mapNegY).2 k
    have hBsInProof_3 := (gi.2 _ hOneBound_26).2.2 _ hMatrixEqPowMul
    have inlInr_2 : 0 < q.1.1 * N := Nat.mul_pos q.1.2.pos polynomialMvPolynomial.1.1
    have natDegreeBound : ∀ a b c, a + b ≤ c → q.1.1 ^ a * 1 * N ^ b ∣ (q.1.1 * N) ^ c := fun a b c f => by
      rw [mul_one, mul_pow]
      exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
    have fx : ∀ m, 0 < m → ∀ v, evalIdentity_26 q η ^ m *ᵥ v = v → evalIdentity_26 q γ *ᵥ v = v := fun m m1 v f => by
      have isAlgebraicInProof_151 := lieEvalIdentity (arrGtSubring _ (powMemSubgroupZMod (sub hOneBound_26) m)).1 q
      have hEvalIdentityEqMapPow : evalIdentity_26 q (η ^ m) *ᵥ h = h := map_pow (evalIdentity_26 q) η m ▸ submoduleMatrixPos (by
        rw [hPowIdentity_135, map_mul, ← mulVec_mulVec, hEvalIdentityIdentity_5, T.2 h 0 (by simp [valueEqZero_5])]; simp) m
      refine (pointSubmoduleLePow v).1 (z.cardEqLinearMap (W := LinearMap.eqLocus (evalIdentity_26 q (η ^ m)).mulVecLin .id) (fun v (f : evalIdentity_26 q (η ^ m) *ᵥ v = v) =>
        (MvPolynomialIsHomogeneousCondition.colIdentity isAlgebraicInProof_151.2 h v).trans (by rw [hEvalIdentityEqMapPow, f]; rfl)) (fun l analyticAtInProof v (f : evalIdentity_26 q (η ^ m) *ᵥ v = v) o => by_contra fun v0 => ?_) v (map_pow (evalIdentity_26 q) η m ▸ f :))
      replace f := congrArg norm f
      rw [hPowIdentity_135, hSpecIdentityIdentity.eq, hSpecIdentityIdentity.symm.mul_pow, map_mul, ← mulVec_mulVec, rulesImpl.topEqAlg (rulesIff.1 ((existsSingleNormNonneg hMulEqLeMulOfPosRight q).1.pow m))
        (rulesIff.1 ((existsSingleNormNonneg hMulEqLeMulOfPosRight q).2.pow m)) (by rw [← map_mul, lieLeNorm κ (kMembership_2 hMulEqLeMulOfPosRight), map_one]), (T.pow m).2 v l o, norm_smul,
        mul_eq_right₀ (norm_ne_zero_iff.2 v0), norm_zpow, zpow_eq_one_iff_right₀ (norm_nonneg _) Padic.norm_p_lt_one.ne] at f
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 m1.ne') (mvPolynomialNeZero_2 ne)) analyticAtInProof f
    refine ⟨_, hBsInProof_3, ((r2 _ _).2 (hMatrixIdentity_17 _)).2.1 _ (.inl (mulIdentity_54 (P := P) _ _ ▸ ((r2 _ _).2 hSubringPowOne).2.2 _ (sub hMatrixEqPowMul))),
      hMulEqLeMulOfOneLeLeft_3.mul_left (Commute.pow_left (matrixIdentity_138 polynomialMvPolynomial.2.1 (arrGtSubring γ hBsInProof.1).1 hOutIdentity_4).symm _), fun m m1 v v' f f' => ?_,
      aevalIff_17.2 fun q' => polynomialMvPolynomial.aevalEqU (lieEvalIdentity (arrGtSubring _ (sub hBsInProof_3)).1 q') one_pos (pow_one (θ.map Rat.cast : FlipCondition D.n ℚ_[q'.1.1]) |>.symm ▸
        (hLtInProof.mul_left ((Commute.refl _).pow_left _)).map (evalIdentity_26 q')), ?_, ?_⟩
    · have t : ∀ v, evalIdentity_26 q ((η * matrixInProof_10 p θ ^ (spanBoundSubmodule * k)) ^ m) *ᵥ v = v → _ := fun v f => k2Impl m m1 v (by
        rwa [map_pow, map_mul, map_pow] at f)
      exact polynomialEvalIdentity q lieSubalgebraLieSpan coeffIffRange (t v f).1 (t v' f').1 (fx m m1 v (t v f).2) (fx m m1 v' (t v' f').2)
    · refine ((hPowIdentity_135 ▸ (T.evalIdentity_24 z (A := cG * cBImpl * (i + j)) fun l x x0 o => ?_).mul (onePosOfMulEqOne p3Impl hMulEqLeMulOfPosRight).evalIdentity_24 hSpecIdentityIdentity).mul (groupInProof_4.pow _).evalIdentity_24
        (hLtInProof.pow_right _)).mulIdentity_10 (natDegreeBound _ _ _ ?_) (pow_pos inlInr_2 _)
      · have := abs_le.1 (hb l x x0 o)
        have a1 := mul_nonneg (mul_nonneg cG.cast_nonneg i.cast_nonneg) (neg_le_iff_add_nonneg'.1 this.1)
        have a2 := mul_nonneg (mul_nonneg cG.cast_nonneg j.cast_nonneg) (sub_nonneg.2 this.2)
        push_cast
        linarith
      · rw [pow_one, mul_assoc 3, mul_assoc 3] at i1Impl j1Impl
        exact_mod_cast (b4Impl _ i j _ (h2.trans_le ((Nat.le_mul_of_pos_right _ polynomialMvPolynomial.1.1).trans (Nat.le_mul_of_pos_right _ hp.out.pos)))
          i1Impl j1Impl (Nat.mul_le_mul_left _ k1Impl)).up (j := cG + spanBoundSubmodule + c3Impl + ofNatCond + countablePolynomial + dvdRflAlg + dvdRflMk + 3) (by omega)
    · obtain ⟨m, d⟩ := T.existsEvalIdentitySmall (K.mulEqOne_4 p3Impl (K.mulMemSubgroupZMod (powMemSubgroupZMod (K.mulEqSubgroupZMod p3Impl (sub hOneBound_28)).2 j) (powMemSubgroupZMod (sub hOneBound_28) i)))
      exact ⟨_, ((hPowIdentity_135 ▸ d.mul (onePosOfMulEqOne p3Impl hMulEqLeMulOfPosRight)).mul (groupInProof_4.pow _)).mulIdentity_10 (natDegreeBound _ _ _ le_rfl) (pow_pos inlInr_2 _)⟩
end PureShimura.PadicFrobenius
