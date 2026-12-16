import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Matrix
open scoped ComplexOrder

namespace Arithmetic.Hyperbolic

private theorem eNNRealEqSum {N : ℕ} (v : Space N) : (detIdentity v : ℂ) = star v ⬝ᵥ v := by
  simp only [detIdentity, dotProduct, Complex.ofReal_sum, Complex.ofReal_pow, Pi.star_apply, Complex.star_def,
    Complex.conj_mul']

private theorem valueNonneg_9 {N : ℕ} (v : Space N) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem arithmeticPos_2 {N : ℕ} {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  refine (valueNonneg_9 y).lt_of_ne fun h => hy ?_
  have : star y ⬝ᵥ y = 0 := by rw [← eNNRealEqSum, ← h, Complex.ofReal_zero]
  exact dotProduct_star_self_eq_zero.mp this

private theorem detSubmatrix_2 {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (A * C).det = ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

private theorem detGt_2 {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) (τ : Equiv.Perm (Fin k)) :
    ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det *
        ((Equiv.Perm.sign τ : ℤ) * ∏ j, C (p j) (τ.symm j)) := by
  rw [← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => A a ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) b)) =
      (of fun a b => A a (p b)).submatrix id τ := by
    ext a b; rfl
  have h2 : ∏ i, C ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) i) i = ∏ j, C (p j) (τ.symm j) := by
    rw [← Equiv.prod_comp τ (fun j => C (p j) (τ.symm j))]
    simp only [Equiv.symm_apply_apply]; rfl
  rw [h1, h2, det_permute']
  ring

private theorem detGt {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (k.factorial : R) * (A * C).det =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * (of fun a b => C (p a) b).det := by
  have hk : (k.factorial : R) * (A * C).det = ∑ τ : Equiv.Perm (Fin k), (A * C).det := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hk]
  rw [Finset.sum_congr rfl fun τ _ => (detSubmatrix_2 A C).trans (detGt_2 A C τ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← det_transpose, det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun τ => ?_
  simp [Equiv.Perm.inv_def]

private theorem factorialEqDetIdentity_2 {N k : ℕ} (B : Fin k → Space N) :
    (k.factorial : ℂ) * (of fun a b => star (B a) ⬝ᵥ B b).det = (detIdentity (adjugateEqPerm B) : ℂ) := by
  have hAC : (of fun a b => star (B a) ⬝ᵥ B b) =
      (of fun a i => star (B a i)) * (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) := by
    ext a b; simp [mul_apply, dotProduct]
  rw [hAC, detGt]
  unfold detIdentity
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => (of fun a i => star (B a i) : Matrix (Fin k) (Fin N) ℂ) a (p b)).det =
      starRingEnd ℂ (adjugateEqPerm B p) := by
    rw [adjugateEqPerm, RingHom.map_det]; rfl
  have h2 : (of fun a b => (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) (p a) b).det = adjugateEqPerm B p := by
    rw [adjugateEqPerm, ← det_transpose]; rfl
  rw [h1, h2, Complex.conj_mul']

private theorem factorialEqDetIdentity {N k : ℕ} (B : Fin k → Space N) :
    (k.factorial : ℝ) * cardEqT B = detIdentity (adjugateEqPerm B) := by
  have h := congrArg Complex.re (factorialEqDetIdentity_2 B)
  simpa [cardEqT] using h

private theorem linearIndependentIff_5 {N k : ℕ} (B : Fin k → Space N) : 0 < cardEqT B ↔ LinearIndependent ℂ B := by
  classical
  set G := (of fun a b => star (B a) ⬝ᵥ B b : Matrix (Fin k) (Fin k) ℂ) with hG
  have hnn : 0 ≤ cardEqT B := by
    have h := factorialEqDetIdentity B
    have : 0 ≤ detIdentity (adjugateEqPerm B) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← h] at this
    exact nonneg_of_mul_nonneg_right this (by exact_mod_cast Nat.factorial_pos k)
  have hdetImpl : G.det = (cardEqT B : ℂ) := by
    have h1 := factorialEqDetIdentity_2 B
    rw [← factorialEqDetIdentity B] at h1
    have hNeInProof : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    apply mul_left_cancel₀ hNeInProof
    rw [h1]; push_cast; ring
  have transvectionInProof_6 : Matrix.gram ℂ (fun a => (WithLp.toLp 2 (B a) : EuclideanSpace ℂ (Fin N))) = G := by
    ext a b
    simp [hG, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hnn.lt_iff_ne', ← Complex.ofReal_ne_zero, ← hdetImpl, ← transvectionInProof_6,
    Matrix.det_gram_ne_zero_iff_linearIndependent]
  constructor
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm.toLinearMap h
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap h

private theorem sumEqDet_3 {N k : ℕ} (B : Fin k → Space N) (M : Matrix (Fin k) (Fin k) ℂ) :
    cardEqT (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * cardEqT B := by
  have hmat : (of fun a b => star (∑ c, M a c • B c) ⬝ᵥ ∑ d, M b d • B d : Matrix (Fin k) (Fin k) ℂ) =
      M.map (starRingEnd ℂ) * (of fun a b => star (B a) ⬝ᵥ B b) * Mᵀ := by
    ext a b
    simp only [of_apply, star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, mul_apply, map_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Complex.star_def]
    ring
  unfold cardEqT
  rw [hmat, det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    mul_comm _ M.det, ← mul_assoc, mul_comm M.det, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]

private theorem spaceEqDetIdentity_2 {N k : ℕ} (y : Space N) (hy : y ≠ 0) (V : Fin k → Space N) :
    cardEqT (Fin.cons y V : Fin (k + 1) → Space N) =
      detIdentity y * cardEqT (fun j => V j - (star y ⬝ᵥ V j / (detIdentity y : ℂ)) • y) := by
  set c : Fin k → ℂ := fun j => star y ⬝ᵥ V j / (detIdentity y : ℂ) with hc
  set W : Fin k → Space N := fun j => V j - c j • y with hW
  have hny : (detIdentity y : ℂ) ≠ 0 := by
    rw [eNNRealEqSum]
    intro h
    exact hy (dotProduct_star_self_eq_zero.mp h)
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    of fun a b => (if a = b then 1 else 0) - (if b = 0 then (Fin.cons 0 c : Fin (k + 1) → ℂ) a else 0) with hM
  have hMdet : M.det = 1 := by
    rw [det_of_isLowerTriangular M ?_]
    · refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hM]
    · intro i j hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij (Fin.not_lt_zero _)
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      simp [hM, hj, ne_of_lt hij']
  have extInProof_2 : (fun a => ∑ b, M a b • (Fin.cons y V : Fin (k + 1) → Space N) b) = Fin.cons y W := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [Fin.sum_univ_succ]
      simp [hM, Fin.succ_ne_zero]
      exact Finset.sum_eq_zero fun x _ => by simp [(Fin.succ_ne_zero x).symm]
    · rw [Fin.sum_univ_succ]
      simp only [hM, of_apply, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false, ite_true,
        Fin.succ_inj, sub_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, hW]
      simp [sub_eq_add_neg, add_comm]
  have h1 := sumEqDet_3 (Fin.cons y V : Fin (k + 1) → Space N) M
  rw [extInProof_2, hMdet, norm_one, one_pow, one_mul] at h1
  rw [← h1]
  unfold cardEqT
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hz : ∀ j : Fin k, star y ⬝ᵥ W j = 0 := by
    intro j
    simp only [hW, hc, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← eNNRealEqSum]
    field_simp
    ring
  simp only [of_apply, Fin.cons_zero, Fin.cons_succ, hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, ← eNNRealEqSum, Fin.succAbove_zero]
  rw [Complex.re_ofReal_mul]
  rfl

private theorem prodLeSum_5 {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / k) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one)
    (by simp; exact_mod_cast hk) (fun i _ => hz i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at h
  have hp : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => hz i
  calc ∏ i, z i = ((∏ i, z i) ^ ((k : ℝ)⁻¹)) ^ k := (Real.rpow_inv_natCast_pow hp hk.ne').symm
    _ ≤ ((∑ i, z i) / k) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h k

private theorem detIdentityBound_32 {N k : ℕ} (W : Fin k → Space N) :
    cardEqT W ≤ ((∑ j, detIdentity (W j)) / k) ^ k := by
  set G : Matrix (Fin k) (Fin k) ℂ := of fun a b => star (W a) ⬝ᵥ W b with hG
  have hG' : G = Matrix.gram ℂ (fun a => WithLp.toLp 2 (W a) : Fin k → EuclideanSpace ℂ (Fin N)) := by
    ext a b
    simp [hG, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have matrixInProof_957 : G.PosSemidef := hG' ▸ Matrix.posSemidef_gram ℂ _
  have h2 : G.trace = ∑ j, (detIdentity (W j) : ℂ) := by simp [Matrix.trace, hG, eNNRealEqSum]
  have htrImpl : ∑ j, detIdentity (W j) = ∑ i, matrixInProof_957.isHermitian.eigenvalues i := by
    have := congrArg Complex.re (h2.symm.trans matrixInProof_957.isHermitian.trace_eq_sum_eigenvalues)
    simpa using this
  have hdetImpl : cardEqT W = ∏ i, matrixInProof_957.isHermitian.eigenvalues i := by
    show G.det.re = _
    rw [matrixInProof_957.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    exact Complex.ofReal_re _
  rw [hdetImpl, htrImpl]
  exact prodLeSum_5 _ matrixInProof_957.eigenvalues_nonneg

private theorem detIdentityIdentity_20 {N : ℕ} (y : Space N) (hy : y ≠ 0) (V : Space N) :
    detIdentity (V - (star y ⬝ᵥ V / (detIdentity y : ℂ)) • y) = detIdentity y * measurableEqCons y V := by
  have hn : (detIdentity y : ℂ) ≠ 0 := by exact_mod_cast (arithmeticPos_2 hy).ne'
  have hconj : star (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, mul_comm]
  have hnorm : ((‖star y ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) = (star V ⬝ᵥ y) * (star y ⬝ᵥ V) := by
    rw [← hconj, Complex.ofReal_pow, Complex.star_def]; exact (Complex.conj_mul' _).symm
  apply Complex.ofReal_injective
  rw [eNNRealEqSum (V - _)]
  simp only [measurableEqCons, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, hnorm]
  simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    star_div₀, hconj, Complex.star_def, Complex.conj_ofReal, ← eNNRealEqSum]
  field_simp
  ring

private theorem fderivEqDeriv (hL : SpaceContDiffAtCondition) {N : ℕ} (y : Space N) (hy : y ≠ 0) (V : Space N) :
    fderivInProof (fun z => Real.log (detIdentity z)) y V = measurableEqCons y V := by
  have hpos := arithmeticPos_2 hy
  have hContDiffEqContDiffId : ContDiffAt ℝ 2 (detIdentity : Space N → ℝ) y := by
    have : ContDiff ℝ 2 (detIdentity : Space N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact this.contDiffAt
  have differentiableOnEqExp : ContDiffAt ℝ 2 Real.log (detIdentity y) := Real.contDiffAt_log.mpr hpos.ne'
  have h := hL.2.2.1 (Space N) Real.log detIdentity y V hContDiffEqContDiffId differentiableOnEqExp
  have hd : deriv (deriv Real.log) (detIdentity y) = -(detIdentity y ^ 2)⁻¹ := by
    rw [Real.deriv_log', deriv_inv]
  change fderivInProof (Real.log ∘ detIdentity) y V = _
  rw [h, hd, Real.deriv_log, (hL.2.2.2 N y V).1, (hL.2.2.2 N y V).2, measurableEqCons]
  field_simp
  ring

private theorem valueNonneg_191 {N : ℕ} (y V : Space N) : 0 ≤ measurableEqCons y V := by
  by_cases hy : y = 0
  · simp [measurableEqCons, hy, detIdentity]
  have h := detIdentityIdentity_20 y hy V
  have := valueNonneg_9 (V - (star y ⬝ᵥ V / (detIdentity y : ℂ)) • y)
  exact nonneg_of_mul_nonneg_right (h ▸ this) (arithmeticPos_2 hy)

private theorem derivLeD {N : ℕ} (y : Space N) (hy : y ≠ 0) (V : Space N) :
    measurableEqCons y V ≤ detIdentity V / detIdentity y := by
  have h := arithmeticPos_2 hy
  rw [measurableEqCons, div_le_div_iff₀ (by positivity) h]
  nlinarith [sq_nonneg ‖star y ⬝ᵥ V‖, valueNonneg_9 V]

private theorem addIdentity_284 {N : ℕ} (y : Space N) (hy : y ≠ 0) (V : Space N) (c a : ℂ) (hc : c ≠ 0) :
    measurableEqCons (c • y) (c • V + a • y) = measurableEqCons y V := by
  have hny : (detIdentity y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (arithmeticPos_2 hy).ne'
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj : (starRingEnd ℂ) (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, map_sum, mul_comm]
  apply Complex.ofReal_injective
  simp only [measurableEqCons]
  push_cast
  simp only [eNNRealEqSum, ← Complex.ofReal_pow, hsq]
  simp only [star_add, star_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, map_add, map_mul, Complex.star_def, Complex.conj_conj, hconj]
  rw [← eNNRealEqSum] at *
  rw [Complex.conj_ofReal]
  have hc' : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).mpr hc
  field_simp
  ring

theorem valueNonnegAddIdentity : ArithmeticHyperbolicCondition_11 := by
  intro hL N k
  refine ⟨fun B => ⟨factorialEqDetIdentity B, linearIndependentIff_5 B, sumEqDet_3 B⟩, fun y hy => ⟨fun V => ?_,
    fun V => ⟨fderivEqDeriv hL y hy V, valueNonneg_191 y V, derivLeD y hy V,
      fun c a hc => addIdentity_284 y hy V c a hc⟩⟩⟩
  have hy0 : 0 < detIdentity y := arithmeticPos_2 hy
  rw [spaceEqDetIdentity_2 y hy V]
  calc detIdentity y * cardEqT (fun j => V j - (star y ⬝ᵥ V j / (detIdentity y : ℂ)) • y)
      ≤ detIdentity y * ((∑ j, detIdentity (V j - (star y ⬝ᵥ V j / (detIdentity y : ℂ)) • y)) / k) ^ k :=
        mul_le_mul_of_nonneg_left (detIdentityBound_32 _) hy0.le
    _ = detIdentity y ^ (k + 1) * ((∑ j, measurableEqCons y (V j)) / k) ^ k := by
        simp_rw [detIdentityIdentity_20 y hy, ← Finset.mul_sum, mul_div_assoc, mul_pow, pow_succ]
        ring

end Arithmetic.Hyperbolic
