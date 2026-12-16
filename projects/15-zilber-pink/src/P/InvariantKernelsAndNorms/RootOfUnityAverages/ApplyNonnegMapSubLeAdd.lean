import P.InvariantKernelsAndNorms.InvariantDistanceBounds.InfDistIsBounded
import P.InvariantKernelsAndNorms.RootOfUnityAverages.FinrankIdentity
import P.InvariantKernelsAndNorms.RootOfUnityAverages.AdditiveToMul
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousContinuous
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SumIteMulVecSum
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SubLeftMulVecNeg

set_option autoImplicit false
noncomputable section
namespace PureShimura.SupportMonomialDegCondition
open Matrix Complex Finset PureShimura.L
open InvariantKernel (instValuationSubringMax derivLogDeriv matrixZMod ModelClosedConditionCondition PrimrecPrimrecRelCondition_2)
open AutomorphicForms (kroneckerMapEqTrace)
open NormedSpace (exp)

section
variable {n : ℕ} {L : LieLattice n} {y b : MatrixMvPolynomialCondition n ℝ} {N : Seminorm ℝ (MatrixMvPolynomialCondition n ℝ)}
variable (L) in
structure matrixInProof_2 (y : MatrixMvPolynomialCondition n ℝ) (N : Seminorm ℝ (MatrixMvPolynomialCondition n ℝ)) : Prop where
  sq : ∀ v, N v ^ 2 = v ⬝ᵥ matrixInProof_17 L y *ᵥ v
  cs : ∀ u v, |u ⬝ᵥ matrixInProof_17 L y *ᵥ v| ≤ N u * N v
  z : ∀ v, N v ≤ 0 → v = 0
  colIdentity : ∀ v w, N (ad L ℝ v *ᵥ w) ≤ N v * N w
  kl : ∀ u v, |u ⬝ᵥ isKillingDistinct L ℝ *ᵥ v| ≤ N u * N v
  J : ∀ w, N (ad L ℝ y *ᵥ w) ≤ N w
  pp : ∀ v, PpImpl L y v → N (ad L ℝ v *ᵥ y) = N v ∧ N v ^ 2 = v ⬝ᵥ isKillingDistinct L ℝ *ᵥ v
  top : ∀ v, (∀ w, N (ad L ℝ v *ᵥ w) ≤ N w) → N v ^ 2 ≤ n
  mulMemOfReal : ∀ v w, PpImpl L y v → PpImpl L y w → 2 * N (ad L ℝ v *ᵥ w) ^ 2 ≤ N v ^ 2 * N w ^ 2
theorem idealIdentity_4 (u v : MatrixMvPolynomialCondition n ℝ) : u ⬝ᵥ matrixInProof_17 L y *ᵥ v = -(u ⬝ᵥ isKillingDistinct L ℝ *ᵥ matrixInProof_21 L y *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec, matrixInProof_17]
theorem absLeOfSqLeSqPts {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (z : 0 ≤ b := by positivity) : a ≤ b := (abs_le_of_sq_le_sq' h z).2
theorem matrixIdentity_1072 (h : y ∈ pts L) (v : MatrixMvPolynomialCondition n ℝ) : (ad L ℝ v)ᵀ * matrixInProof_17 L y = matrixInProof_17 L y * ad L ℝ (-(matrixInProof_21 L y *ᵥ v)) := by
  rw [matrixInProof_17, mul_neg, ← mul_assoc, mulIdentity_13, matrixMapNegEq, neg_mul, neg_neg, neg_mul_neg, mul_assoc, mul_assoc, matrixInProof_71 h.1, sumIffAeval h]
theorem existsMatrix_4 (h : y ∈ pts L) : ∃ N, matrixInProof_2 L y N := by
  obtain ⟨N, n1, n2Impl, toNNRealSubmodule⟩ := traceBound (matrixPosDef h)
  have kl : ∀ u v, |u ⬝ᵥ isKillingDistinct L ℝ *ᵥ v| ≤ N u * N v := fun u v => by
    have := n2Impl u (matrixInProof_21 L y *ᵥ v)
    rwa [idealIdentity_4, sumIffAeval h, abs_neg, (pow_left_inj₀ (apply_nonneg N (matrixInProof_21 L y *ᵥ v)) (apply_nonneg N v) two_ne_zero).1 (by
      rw [n1, n1, idealIdentity_4, idealIdentity_4, sumIffAeval h, traceIdentityTraceMulCommEq])] at this
  have j : ∀ w, N (ad L ℝ y *ᵥ w) ^ 2 = -(w ⬝ᵥ matrixInProof_17 L y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ w) := fun w => by
    rw [n1, countableLeIntermediateField (matrixIdentity_1072 h y), matrixEqY, matrixMapNegEq, neg_mulVec, mulVec_neg, dotProduct_neg]
  have mulIdentity_5 : ∀ v, PpImpl L y v → N v ^ 2 = v ⬝ᵥ isKillingDistinct L ℝ *ᵥ v := fun v p => by rw [n1, idealIdentity_4, p, mulVec_neg, dotProduct_neg, neg_neg]
  refine ⟨N, n1, n2Impl, fun v l => by_contra fun o => ?_, fun v w => absLeOfSqLeSqPts ?_, kl, fun w => absLeOfSqLeSqPts ?_, fun v p => ⟨?_, mulIdentity_5 v p⟩,
    fun v l => ?_, fun v w p q => ?_⟩
  · have : 0 < v ⬝ᵥ _ := (matrixPosDef h).dotProduct_mulVec_pos o
    rw [← n1, le_antisymm l (apply_nonneg N v)] at this
    simp at this
  · have := (toNNRealSubmodule _ _ (matrixIdentity_1072 h (-(matrixInProof_21 L y *ᵥ v)))).1 w
    rwa [mulVec_neg, sumIffAeval h, neg_neg, ← traceIdentity, mulVec_neg, dotProduct_neg, ← idealIdentity_4, ← n1, ← mul_pow] at this
  · have a := idealIdentity_4 (L := L) (y := y) w (matrixInProof_21 L y *ᵥ w)
    rw [sumIffAeval h, matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← n1] at a
    linarith [j w, (abs_le.1 (kl w w)).2]
  · refine (pow_left_inj₀ (apply_nonneg N _) (apply_nonneg N v) two_ne_zero).1 ?_
    rw [mulVecDotProductEq, map_neg_eq_map, j, iffMatrixAddMulVec.1 p, mulVec_neg, dotProduct_neg, neg_neg, n1]
  · have := (toNNRealSubmodule _ _ (matrixIdentity_1072 h v)).2 l
    rwa [← traceIdentity, traceIdentityTraceMulCommEq, mulVec_neg, dotProduct_neg, ← idealIdentity_4, ← n1] at this
  · have a := p.normLeSingle h
    have t := matrixEqOne_6 h.1
    have := (toNNRealSubmodule ((1 - matrixInProof_21 L y) * ad L ℝ v) (ad L ℝ v * (1 - matrixInProof_21 L y)) (by
      rw [transpose_mul, ← mul_assoc (matrixInProof_17 L y), ← p.sym h, transpose_sub, transpose_one, matrixInProof_17]
      linear_combination (norm := noncomm_ring) (ad L ℝ v)ᵀ * matrixIdentity_114 h * matrixInProof_21 L y)).1 w
    rw [show ad L ℝ v * (1 - matrixInProof_21 L y) * ((1 - matrixInProof_21 L y) * ad L ℝ v) = ad L ℝ v * ad L ℝ v + ad L ℝ v * ad L ℝ v +
      (ad L ℝ v * (ad L ℝ v * matrixInProof_21 L y) - ad L ℝ v * matrixInProof_21 L y * ad L ℝ v) by
        linear_combination (norm := noncomm_ring) ad L ℝ v * t * ad L ℝ v - ad L ℝ v * a, trace_add, trace_add, trace_sub,
      trace_mul_comm _ (_ * matrixInProof_21 L y), ← traceIdentity, ← mulIdentity_5 v p, ← mulVec_mulVec, sub_mulVec, one_mulVec, q, sub_neg_eq_add, ← two_smul ℝ,
      mulVec_smul, map_smul_eq_mul, Real.norm_two] at this
    linarith
theorem matrixInProof_2.aevalIdentity_5 (m : matrixInProof_2 L y N) (x v : MatrixMvPolynomialCondition n ℝ) : v ⬝ᵥ matrixInProof_17 L x *ᵥ v ≤ (1 + N (x - y)) ^ 4 * N v ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by simp⟩
  have e : matrixInProof_21 L (y + d) *ᵥ v = matrixInProof_21 L y *ᵥ v + (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ d *ᵥ v + ad L ℝ d *ᵥ ad L ℝ y *ᵥ v +
      ad L ℝ d *ᵥ ad L ℝ d *ᵥ v) := by
    simp only [matrixInProof_21, addIdentity_2, pow_two, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add]; module
  have d0 := apply_nonneg N d
  have v0 := apply_nonneg N v
  have a := (neg_le_abs _).trans ((m.kl v _).trans (mul_le_mul_of_nonneg_left ((map_add_le_add N _ _).trans (add_le_add
    ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (m.colIdentity d v)) ((m.colIdentity d _).trans (mul_le_mul_of_nonneg_left (m.J v) d0))))
    ((m.colIdentity d _).trans (mul_le_mul_of_nonneg_left (m.colIdentity d v) d0)))) v0))
  rw [add_sub_cancel_left, idealIdentity_4, e, mulVec_add, dotProduct_add, neg_add, ← idealIdentity_4, ← m.sq, mulVec_smul, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_nonneg (sq_nonneg (N v * N d)) (show 0 ≤ 4 + 4 * N d + N d ^ 2 by positivity)]
theorem subIdentity_50 (k : b ∈ fromBlocksIdentity L y) : primrecGtUnpair_2 L y b - y - ad L ℝ b *ᵥ (primrecGtUnpair_2 L y b - y) = (2 : ℝ) • ad L ℝ b *ᵥ y := by
  have := (evalIff_5 (z := y) k).1 rfl
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
  rw [mulVec_sub]; linear_combination (norm := module) this
theorem matrixInProof_2.xiImpl (m : matrixInProof_2 L y N) (h : y ∈ pts L) (p : PpImpl L y b) :
    ‖star (Lie.xiImpl L y b) ⬝ᵥ (matrixInProof_17 L y).map ofReal *ᵥ Lie.xiImpl L y b‖ = 2 * N b ^ 2 := by
  have e : ∀ u v, star (comapIdentity u) ⬝ᵥ (matrixInProof_17 L y).map ofReal *ᵥ comapIdentity v = (u ⬝ᵥ matrixInProof_17 L y *ᵥ v : ℝ) := fun u v => by
    rw [← comapIdentityEqOfReal]; simp [comapIdentity, dotProduct]
  have s : ∀ u v, u ⬝ᵥ matrixInProof_17 L y *ᵥ v = v ⬝ᵥ matrixInProof_17 L y *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, show (matrixInProof_17 L y)ᵀ = _ from (matrixPosDef h).1]
  have j : N (ad L ℝ y *ᵥ b) = N b := by rw [mulVecDotProductEq, map_neg_eq_map, (m.pp b p).1]
  refine (congrArg norm ?_).trans (Complex.norm_of_nonneg (by positivity))
  simp only [Lie.xiImpl, Lie.colIdentity, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, e, s b (_ *ᵥ b), ← m.sq, j, smul_eq_mul, star_def, conj_I]
  push_cast
  linear_combination -(N b : ℂ) ^ 2 * I_mul_I
theorem matrixInProof_2.finrankIdentity (m : matrixInProof_2 L y N) (h : y ∈ pts L) (k : b ∈ fromBlocksIdentity L y) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.subringInProof_4 L y b t c)
    (l : ∀ a, 1 - t a ^ 2 ≠ 0) : (∀ a, 2 ≤ N (c a) ^ 2) ∧ ∑ a, N (c a) ^ 2 ≤ n ∧ N (primrecGtUnpair_2 L y b - y) ^ 2 =
      ∑ a, 4 * (t a ^ 2 / (1 - t a ^ 2)) * (1 + 2 * (t a ^ 2 / (1 - t a ^ 2))) * N (c a) ^ 2 ∧
      (primrecGtUnpair_2 L y b - y) ⬝ᵥ matrixInProof_17 L y *ᵥ y = ∑ a, 2 * (t a ^ 2 / (1 - t a ^ 2)) * N (c a) ^ 2 := by
  have p : ∀ a, PpImpl L y (c a) := fun a => lieIff_5.1 (f.pos a).2.2.1
  obtain ⟨u, hu⟩ : ∃ u : Fin s → MatrixMvPolynomialCondition n ℝ, ∀ a, ad L ℝ (c a) *ᵥ y = u a := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin s → MatrixMvPolynomialCondition n ℝ, ∀ a, ad L ℝ (c a) *ᵥ u a = w a := ⟨_, fun _ => rfl⟩
  have h3 : ∀ a, ad L ℝ (c a) *ᵥ w a = u a := fun a => by
    rw [← hw, ← hu, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f.pos a).2.2.2]
  have o : ∀ a a', a' ≠ a → ad L ℝ (c a') *ᵥ u a = 0 ∧ ad L ℝ (c a') *ᵥ w a = 0 := fun a a' d => by
    have : ad L ℝ (c a') *ᵥ u a = 0 := hu a ▸ (f.killingFormEqZero _ _ d).2
    exact ⟨this, by rw [← hw, arithmeticEqMvPolynomial, this, show ad L ℝ (c a') *ᵥ c a = 0 from (f.killingFormEqZero _ _ d).1]; simp [valueEqZero]⟩
  have A : ∀ v, ad L ℝ b *ᵥ v = ∑ a, t a • ad L ℝ (c a) *ᵥ v := fun v => by
    simp only [f.sum, sumIdentity_2, sum_mulVec, matrixMapSmulEq, smul_mulVec]
  have valuationSubringArithmeticAction : ∀ a, ad L ℝ b *ᵥ u a = t a • w a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).1, smul_zero]) (by simp), hw]
  have submoduleSubmodule_3 : ∀ a, ad L ℝ b *ᵥ w a = t a • u a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).2, smul_zero]) (by simp), h3]
  have nu : ∀ a, u a ⬝ᵥ matrixInProof_17 L y *ᵥ u a = N (c a) ^ 2 := fun a => by rw [← m.sq, ← hu, (m.pp _ (p a)).1]
  have sigmaInProof : ∀ a v, w a ⬝ᵥ matrixInProof_17 L y *ᵥ v = u a ⬝ᵥ matrixInProof_17 L y *ᵥ ad L ℝ (c a) *ᵥ v := fun a v => by rw [← hw, countableLeIntermediateField ((p a).sym h)]
  have uy : ∀ a, u a ⬝ᵥ matrixInProof_17 L y *ᵥ y = 0 := fun a => by
    have := vecMulTransposeDotProductMulVecEq (L := L) (c a) y y
    rw [hu, traceIdentityTraceMulCommEq y] at this
    rw [idealIdentity_4, matrixEqY]; linarith
  have wyImpl : ∀ a, w a ⬝ᵥ matrixInProof_17 L y *ᵥ y = N (c a) ^ 2 := fun a => by rw [sigmaInProof, hu, nu]
  have d : primrecGtUnpair_2 L y b - y = ∑ a, (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) := sub_eq_of_eq_add' ((evalIff_5 k).2 (by
    have : ∀ a, (1 - ad L ℝ b) *ᵥ (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) = (2 : ℝ) • t a • u a := fun a => by
      have := l a
      rw [mulVec_smul, sub_mulVec, one_mulVec, mulVec_add, mulVec_smul, valuationSubringArithmeticAction, submoduleSubmodule_3]
      match_scalars <;> field_simp <;> ring
    simp only [mulVec_add (1 - _) y, mulVec_sum, this, ← smul_sum]
    simp only [← hu, ← A, sub_mulVec, add_mulVec]; module)).symm
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · have := m.mulMemOfReal _ (u a) (p a) (by rw [← hu, mulVecDotProductEq, ← mulVec_neg]; exact mulVecMulVecNegMulVec h _)
    rw [hw, m.sq (w a), sigmaInProof, h3, m.sq (u a), nu] at this
    exact le_of_mul_le_mul_right this (pow_pos (lt_of_not_ge fun z => (f.pos a).2.1 (m.z _ z)) 2)
  · have e : N (∑ a, w a) ^ 2 = ∑ a, N (c a) ^ 2 := by
      rw [m.sq, sum_dotProduct]
      exact sum_congr rfl fun a _ => by rw [sigmaInProof, mulVec_sum (ad _ _ _), sum_eq_single a (fun a' _ d => (o _ _ d.symm).2) (by simp), h3, nu]
    have := (le_abs_self _).trans (m.cs (∑ a, w a) y)
    simp only [sum_dotProduct, wyImpl] at this
    nlinarith [m.top y m.J, sq_nonneg (N (∑ a, w a) - N y)]
  · rw [m.sq]
    nth_rw 1 [d]
    rw [sum_dotProduct]
    refine sum_congr rfl fun a _ => ?_
    have e := congrArg (((1 + t a ^ 2) • u a + (2 * t a) • w a) ⬝ᵥ matrixInProof_17 L y *ᵥ ·) (subIdentity_50 k)
    generalize primrecGtUnpair_2 L y b - y = d at e ⊢
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← countableLeIntermediateField (k.1.sym h), mulVec_add, valuationSubringArithmeticAction, submoduleSubmodule_3, add_dotProduct,
      smul_dotProduct, uy, wyImpl, smul_eq_mul] at e ⊢
    have := l a
    field_simp
    linear_combination 2 * t a * e
  · simp only [d, sum_dotProduct, smul_dotProduct, add_dotProduct, uy, wyImpl, smul_eq_mul]
    exact sum_congr rfl fun a _ => by ring
end

variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ}
open AutomorphicForms.P in
theorem subInProof_11 {b : MatrixMvPolynomialCondition D.n ℝ} (h : b ∈ Lie.tailGt D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.subringInProof_4 D.L D.y₀ b t c)
    (q : ∀ i, 0 < 1 - t i ^ 2) : AutomorphicForms.cardEqT D (primrecGtUnpair_2 D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := fieldIdentity (D := D)
  have e := lieInProof_13 _ D.L _ D.mem b h s t c f B hB
  have a := detIdentity_9 hB (ringHomEqSupport D (Lie.expBound_7 D.L (Lie.xiImpl D.L D.y₀ b)) * Lie.expBound_7 D.L (Lie.xiImpl D.L D.y₀ b))
  rw [Matrix.mul_assoc (ringHomEqSupport _ _), ← Matrix.mul_assoc _ (ringHomEqSupport _ _), Matrix.mul_assoc _ _ (ringHomEqSupport _ _),
    show ∀ M, isKillingDistinct D.L ℂ * ringHomEqSupport D M = Mᴴ * isKillingDistinct D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ isUnitDet_3,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [ofApplyEqRange, E, lieIdentity D.mem ((lieIdentity_4 D.mem).le h)]
  refine (congrArg norm (mul_right_cancel₀ (SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.cardEqT hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem xIdentity_6 (hx : x ∈ D.X) (hy : y ∈ D.X) : ∃ b ∈ fromBlocksIdentity D.L y, primrecGtUnpair_2 D.L y b = x := (isClosedIdentity (yMemPts hy)).1.le ((connectedComponentInEqPtsEq hy).ge hx)
theorem topEqLam (hx : x ∈ D.X) (hy : y ∈ D.X) {c : ℕ} (hc : 8 * D.n < c) : (0 < matrixZMod D x y ∧ matrixZMod D x y * (1 + derivLogDeriv D y x / c) ≤ 1 ∧
    1 ≤ matrixZMod D x y * (1 + derivLogDeriv D y x) ^ c) ∧ derivLogDeriv D y x ≤ 2 * ((x - y) ⬝ᵥ matrixInProof_17 D.L y *ᵥ y) + ((x - y) ⬝ᵥ matrixInProof_17 D.L y *ᵥ y) ^ 2 ∧
      0 ≤ (x - y) ⬝ᵥ matrixInProof_17 D.L y *ᵥ y := by
  obtain ⟨b, k, rfl⟩ := xIdentity_6 hx hy
  have h := yMemPts hy
  have k' := (lieIdentity_4 h).ge k
  obtain ⟨N, m⟩ := existsMatrix_4 h
  obtain ⟨s, t, e, f, ht, -⟩ := lieInProof_9 _ D.L _ h b k'.1
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 k' i) two_ne_zero)
  obtain ⟨f1, f2, f3Impl, f4⟩ := m.finrankIdentity h k f fun a => (q a).ne'
  have r : matrixZMod D (primrecGtUnpair_2 D.L y b) y = ∏ a, (1 - t a ^ 2) ^ N (e a) ^ 2 := by
    have a := AutomorphicForms.P.cardEqLinearMap continuousContinuous comapIdentityConnectedComponentIn hy hx
    rw [matrixZMod, mul_comm, ← a, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (a.trans_ne (mul_pos (AutomorphicForms.P.valuePos_30 continuousContinuous comapIdentityConnectedComponentIn hy)
      (AutomorphicForms.P.valuePos_30 continuousContinuous comapIdentityConnectedComponentIn hx)).ne'))]
    exact (subInProof_11 (D := AutomorphicForms.P.normLeC hy) k' f q).trans (prod_congr rfl fun a _ => by rw [(m.pp _ (lieIff_5.1 (f.pos a).2.2.1)).2])
  have := finrankIdentity_2 (c := c) (fun a => ⟨q a, div_nonneg (sq_nonneg _) (q a).le, by have := (q a).ne'; field_simp; ring, f1 a⟩)
    (by have : (8 * D.n : ℝ) < c := by exact_mod_cast hc
        linarith) ((m.sq _).symm.trans f3Impl)
  rw [r, f4]
  exact ⟨this.1, this.2, sum_nonneg fun a _ => by have := q a; positivity⟩

theorem matrixInProof_2.valuationLePow {N} (m : matrixInProof_2 D.L y N) (h : y ∈ pts D.L) {b} (k : b ∈ fromBlocksIdentity D.L y) : N b ^ 2 ≤ D.n ∧ N b ≤ N (primrecGtUnpair_2 D.L y b - y) := by
  have A : ∀ w, N (ad D.L ℝ b *ᵥ w) ≤ N w := fun w => absLeOfSqLeSqPts (by
    have : 0 ≤ w ⬝ᵥ (matrixInProof_17 D.L y * (1 - ad D.L ℝ b ^ 2)) *ᵥ w := ((lieIdentity_4 h).ge k).2.posSemidef.dotProduct_mulVec_nonneg w
    rwa [← mulVec_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, dotProduct_sub, ← countableLeIntermediateField (k.1.sym h), ← m.sq,
      ← m.sq, sub_nonneg] at this)
  have B := (map_sub_le_add N (primrecGtUnpair_2 D.L y b - y) _).trans (add_le_add le_rfl (A (primrecGtUnpair_2 D.L y b - y)))
  rw [subIdentity_50 k, map_smul_eq_mul, Real.norm_two, (m.pp b k.1).1] at B
  exact ⟨m.top b A, by linarith⟩

theorem ackBound (topEquivFin : ModelClosedConditionCondition) : PrimrecPrimrecRelCondition_2 := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := topEqLam hx hy (c := 8 * n + 4) (by omega)
  have h := yMemPts hy
  obtain ⟨N, m⟩ := existsMatrix_4 h
  obtain ⟨N', m'⟩ := existsMatrix_4 (yMemPts hx)
  have e : ∀ v, instValuationSubringMax D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, instValuationSubringMax D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.aevalIdentity_5 x v).trans ?_, fun T p powerSeries => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [derivLogDeriv, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((topEquivFin D y hy).2.2.1 x hx).2.2.1, derivLogDeriv, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t powerSeries, mul_nonneg n0 powerSeries]
  · obtain ⟨b, k, rfl⟩ := xIdentity_6 hx hy
    obtain ⟨A, B⟩ := m.valuationLePow h k
    rw [lieIdentity h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), derivLogDeriv, e]
    refine (m.xiImpl h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.colIdentity v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩

theorem evalGt : InvariantKernel.CharZeroFamCondition_2 := fun _ => ⟨400, by norm_num, fun D _ x hx v hvImpl => by
  have h := yMemPts hx
  obtain ⟨N, m⟩ := existsMatrix_4 h
  have e : ∀ v, derivLogDeriv D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have hValuePos_3 := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := absLeOfSqLeSqPts (by rw [e] at hvImpl; push_cast at hvImpl; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := topEqLam hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ matrixInProof_17 D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [idealIdentity_4, matrixEqY, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, y1Impl⟩, aevalEqZero⟩ := (existsValuationSubringAlgebraMap (matrixPosDef h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v)})
    ((isClosedIdentity D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := yMemPts hy
  have y2 := H y hy y1Impl
  have hRLeY : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (detNeZero h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) = 0 := ArithmeticBoundConditionCondition.existsMonicNatDegree (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← matrixMapSmulEq]
      refine (congrArg (fun z => -(z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => aevalEqZero ⟨expMembership _ hy, o⟩) y1Impl.trans
    rwa [mul_one, mul_zero, add_zero, mulVecDotProductEq, neg_dotProduct, neg_neg, vecMulTransposeDotProductMulVecEq, neg_eq_zero, dotProduct_comm] at this)
  have maxInProof : ad D.L ℝ v *ᵥ y = 0 := by rw [mulVecDotProductEq, hRLeY, neg_zero]
  obtain ⟨N', m'⟩ := existsMatrix_4 h'
  have ofRealInv : N' (y - v) ≤ 1 / 2 := absLeOfSqLeSqPts (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.aevalIdentity_5 y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have hAddEqCastAdd : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.colIdentity (y - v) (ad D.L ℝ y *ᵥ w)
    rw [subIdentity, sub_mulVec, arithmeticEqMvPolynomial v, maxInProof, z, valueEqZero, zero_mulVec, mulVec_zero, add_zero, sub_zero, mulVecDotProductEq, map_neg_eq_map,
      (m'.pp _ (mulVecMulVecNegMulVec h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ maxInProof⟩, hAddEqCastAdd⟩
  obtain ⟨b, k, rfl⟩ := xIdentity_6 hz hy
  have t : matrixInProof_21 D.L y *ᵥ (primrecGtUnpair_2 D.L y b - y) = primrecGtUnpair_2 D.L y b - y := by
    rw [mulVec_sub, matrixEqY, matrixInProof_21, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, hAddEqCastAdd _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (matrixInProof_21 D.L y *ᵥ ·) (subIdentity_50 k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (matrixInProof_71 h'.1).colIdentity, t, show matrixInProof_21 D.L y *ᵥ b = -b from k.1, matrixEqY, matrixMapNegEq,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • subIdentity_50 k⟩
end PureShimura.SupportMonomialDegCondition
