import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.SubRightOneRight
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.CommuteTraceTheory
open Matrix Finset Polynomial

def numberFieldInProof (m c : ℕ) : Prop := ∀ (ψ e : Matrix (Fin m) (Fin m) ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → TrdegOverCondition B ψ → TrdegOverCondition B ψ⁻¹ → TrdegOverCondition B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin m) ℚ) (σ' : Matrix (Fin m) (Fin g ⊕ Fin g) ℚ), σ * σ' = 1 ∧
    σ' * σ = e ∧ σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ TrdegOverCondition ((B + 2) ^ c) σ ∧ TrdegOverCondition ((B + 2) ^ c) σ'
variable {m c g d T T' : ℕ} {a π ψ : Matrix (Fin m) (Fin m) ℚ} {Q j : Matrix (Fin m) (Fin m) ℝ}
theorem mapJCastHomEq : R (J (Fin g) ℚ) = J (Fin g) ℝ := map_J (Fin g) (Rat.castHom ℝ)
theorem R1Impl {n n' : Type} [Fintype n] [DecidableEq n'] {Y : Matrix n' n ℚ} {K : Matrix n n' ℚ} (h : Y * K = 1) : R Y * R K = 1 := by
  simpa using congrArg R h
theorem overEqLift {n n' : Type} [Fintype n] [Fintype n'] [DecidableEq n'] {Y : Matrix n' n ℝ} {K : Matrix n n' ℝ} (h : Y * K = 1)
    {A B : Matrix n' n' ℝ} (e : K * A = K * B) : A = B := by
  simpa [← Matrix.mul_assoc, h] using congrArg (Y * ·) e
theorem castAddInProof_2.isPullbackSpec {F n n' : Type} [CommRing F] [Fintype n] [Fintype n'] {G A : Matrix n n F} {K : Matrix n n' F} {C : Matrix n' n' F}
    (s : castAddInProof_2 G A (-A)) (e : A * K = K * C) : castAddInProof_2 (Kᵀ * G * K) C (-C) := by
  rw [castAddInProof_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← e, transpose_mul, Matrix.mul_assoc Kᵀ, s, mul_neg, mul_neg,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc _ K, ← e]
  simp only [Matrix.mul_assoc]
theorem aevalNeIdeal [NeZero (ringHomEqSupport a)] {C : Matrix (Fin (ringHomEqSupport a)) (Fin (ringHomEqSupport a)) ℚ} (subIsSymm : numberFieldInProof m c) (ir : Irreducible (minpoly ℚ a)) (uniformPointsSucc : TrdegOverCondition 1 a) (k : ψᵀ = -ψ)
    (u : ψ.det ≠ 0) (mulBoundInProof : castAddInProof_2 ψ a (-a)) (g2 : ringHomEqSupport a = 2 * g) (toSubringInProof : ∀ v, a * matrixInProof_383 a v = matrixInProof_383 a v * C) (subIffAsIdeal : submoduleMatrix_23 (R C))
    (t : -(R C * R C).trace ≤ T) (subRightInProof : TrdegOverCondition T ψ) (commuteInProof_60 : TrdegOverCondition T ψ⁻¹) (l1 : ringHomEqSupport a * 4 ≤ T) (l2Impl : (ringHomEqSupport a).factorial ≤ T) (ja : j * R a = R a * j) (h : RangeIsAlgClosedCondition Q)
    (x : idealMvPolynomial_6 ψ a Q j T π) (p0 : 0 < π.rank) (l : π.rank ≤ ringHomEqSupport a) : ∃ (K : Matrix (Fin m) (Fin (ringHomEqSupport a)) ℚ) (Y : Matrix (Fin (ringHomEqSupport a)) (Fin m) ℚ)
      (t : Matrix (Fin (ringHomEqSupport a)) (Fin (ringHomEqSupport a)) ℝ), addSubgroupInProof (((T + 2) ^ (c + (ringHomEqSupport a + 2))) ^ (6 * ringHomEqSupport a + 8)) ψ π K Y ∧
      a * K = K * C ∧ Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  have d0 := NeZero.pos (ringHomEqSupport a)
  obtain ⟨v, v0⟩ := not_forall.1 fun z : ∀ v, π *ᵥ v = 0 => p0.ne' (by rw [mEqZero_2 z, rank_zero])
  obtain ⟨-, -, r, -⟩ := mulIdentity_41 ir x.i x.c v0 (by rw [mulVec_mulVec, x.i])
  obtain ⟨σ, σ', s1, s2, s3Impl, -, s4Impl⟩ := subIsSymm ψ π g T k u subRightInProof commuteInProof_60 x.d x.i x.s (by omega)
  obtain ⟨U, u1, primrecGtUnpair, -⟩ := x.finrankBound s1 s2
  have : Nonempty (Fin g ⊕ Fin g) := ⟨.inl ⟨0, by omega⟩⟩
  obtain ⟨w, finsuppStrictBound, w1Impl⟩ := (h.pull (R1Impl s1)).castRingHomIdentity (by
    rw [primrecGtUnpair, s3Impl, mapJCastHomEq, det_mul, mul_pow, sq, sq, ← det_mul, ← det_mul, J_squared, u1, ← det_mul]; simp)
  obtain ⟨Y, y1Impl, -, y2⟩ := mulIdentity_41 ir x.i x.c (v := σ' *ᵥ fun i => w i) (fun z => finsuppStrictBound (funext fun i => by
    simpa [s1] using congrFun (congrArg (σ *ᵥ ·) z) i)) (by rw [mulVec_mulVec, ← s2, Matrix.mul_assoc, s1, Matrix.mul_one])
  have derivationMvPolynomial : TrdegOverCondition ((T + 2) ^ c) (matrixInProof_383 a (σ' *ᵥ fun i => w i)) := valuationIffMul.2 ((valuationIffMul.1 s4Impl).imp fun q z => ⟨z.1, z.2.1, fun i l => by
    simp only [matrixInProof_383, of_apply, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun r _ => sum_mem fun s _ => by
      rw [mul_left_comm, ← mul_assoc (q : ℚ)]; exact mul_mem (subringIff_20.1 (uniformPointsSucc.pow l) i r) (mul_mem (z.2.2 r s) (intCast_mem _ _))⟩)
  have mvPolynomialInProof : R (matrixInProof_383 a (σ' *ᵥ fun i => w i)) *ᵥ Pi.single 0 1 = R σ' *ᵥ fun i => w i := funext fun i => by
    rw [mulVec_single_one]; simp [R, matrixInProof_383, -mulVec_mulVec]; simp [mulVec, dotProduct]
  have toSubringInProof := toSubringInProof (σ' *ᵥ fun i => w i)
  generalize matrixInProof_383 a (σ' *ᵥ fun i => w i) = K at *
  obtain ⟨s, t1, t2, t3Impl, univPiFinset⟩ := x.finrankBound y1Impl (y2 l)
  have kroneckerMapEqTrace : R a * R K = R K * R C := by simpa using congrArg R toSubringInProof
  have cm : Commute s (R C) := overEqLift (R1Impl y1Impl) (by
    rw [← Matrix.mul_assoc, ← t3Impl, Matrix.mul_assoc, ← kroneckerMapEqTrace, ← Matrix.mul_assoc, ja, Matrix.mul_assoc, t3Impl, ← Matrix.mul_assoc, kroneckerMapEqTrace, Matrix.mul_assoc])
  have p := h.pull (R1Impl y1Impl)
  have b : castAddInProof_2 ((R K)ᵀ * Q * R K) (R C) (-R C) := by
    rw [t2, castAddInProof_2, ← mul_assoc, (mulBoundInProof.isPullbackSpec toSubringInProof).R, matrixCastNegEq, mul_assoc, mul_assoc, cm.neg_right.eq]
  have ArithmeticActionSpanBoundCondition : (4 : ℝ) ≤ T := by exact_mod_cast (by omega : 4 ≤ T)
  have expLeNorm : T ≤ (T + 2) ^ (c + (ringHomEqSupport a + 2)) := (Nat.le_add_right T 2).trans (Nat.le_self_pow (by omega) _)
  refine ⟨K, Y, s, addSubgroupInProof_43 ((isUnit_iff_isUnit_det ψ).2 u.isUnit) x.s y1Impl (y2 l) (subRightInProof.mono expLeNorm) (derivationMvPolynomial.mono (Nat.pow_le_pow_right (by omega) (by omega)))
    (fun i i' => ?_) (l2Impl.trans expLeNorm), toSubringInProof, cm, t3Impl, univPiFinset⟩
  have := subIffAsIdeal.existsNeZeroInjective p b (by linarith) t (RangeIsAlgClosedCondition.topEqAlg (subIffAsIdeal.zMemSubmodule p b cm t1).1 t1).existsCharZeroIsAlgClosed zero_le_one (E := T) (by
    rw [existsNeZeroInjective (_ * R K), pull, mvPolynomialInProof, ← pull]
    exact w1Impl.trans (by rw [Fintype.card_sum, Fintype.card_fin]; exact_mod_cast (by omega : (g + g) * 4 ≤ T))) i i'
  rw [t2, mul_assoc, mul_neg, t1, neg_neg, mul_one] at this
  have f : (1 + 1) * ((T : ℝ) ^ ringHomEqSupport a * T) ≤ ((T + 2) ^ (c + (ringHomEqSupport a + 2)) : ℕ) := by
    push_cast
    calc _ ≤ (T + 2 : ℝ) * ((T + 2) ^ ringHomEqSupport a * (T + 2)) := by gcongr <;> linarith
      _ = (T + 2 : ℝ) ^ (ringHomEqSupport a + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact_mod_cast (show |(((Kᵀ * ψ * K) i i' : ℚ) : ℝ)| ≤ _ from this.trans f)

theorem unfoldMatrixEq_3 {C : Matrix (Fin d) (Fin d) ℚ} (k : ℕ) : R (idealMvPowerSeries C k) = idealMvPowerSeries (R C) k := by unfold idealMvPowerSeries; split_ifs <;> simp
theorem unfoldExacts_3 {C : Matrix (Fin d) (Fin d) ℚ} (h : TrdegOverCondition 1 C) (k : ℕ) : TrdegOverCondition 1 (idealMvPowerSeries C k) := by
  unfold idealMvPowerSeries
  split_ifs
  exacts [h.pow k, subringIff_20.2 fun _ _ => zero_mem _]
theorem cardIdentity [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (subIsSymm : numberFieldInProof d c) (g2 : d = 2 * g) (modularFormDiscriminant_2 : TrdegOverCondition 1 C)
    (subIffAsIdeal : submoduleMatrix_23 (R C)) (h : RangeIsAlgClosedCondition G) (b : castAddInProof_2 G (R C) (-R C)) (t : -(R C * R C).trace ≤ T) (l1 : d * 4 ≤ T) (l2Impl : d.factorial ≤ T)
    (u : Matrix (Fin d) (Fin d) ℝ) (e : Commute u (R C) ∧ u * u = -1) : ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ)
      (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ), addSubgroupInProof (((((T ^ d) ^ 7) ^ (2 * d + 2) + 2) ^ (c + 1)) ^ (6 * d + 8))
      (-J (Fin g) ℚ) 1 σ σ' ∧ RangeIsAlgClosedCondition (-(J (Fin g) ℝ * (R σ * u * R σ'))) ∧ ∀ k, castAddInProof_2 (J (Fin g) ℚ) (σ * idealMvPowerSeries C k * σ') (-(σ * idealMvPowerSeries C k * σ')) := by
  have d0 := NeZero.pos d
  obtain ⟨z, z1Impl, z2Impl⟩ := subIffAsIdeal.addNotMemInsert h b (by exact_mod_cast (by omega : 1 ≤ T)) t (by exact_mod_cast (by omega : 2 ≤ T))
    (by exact_mod_cast (by omega : d ≤ T)) e.1 e.2
  obtain ⟨h, b⟩ := subIffAsIdeal.aevalMemSubmodule_2 h b
  have r1 : R (aevalMemSubmodule_2 C) = aevalMemSubmodule_2 (R C) := Matrix.ext fun k l => (traceIdentity_17 (a := (-C) ^ k.1 * C ^ l.1)).symm.trans (by simp [aevalMemSubmodule_2])
  have r2 : R (∑ k : Fin d, (z k : ℚ) • idealMvPowerSeries C k) = ∑ k : Fin d, (z k : ℝ) • idealMvPowerSeries (R C) k :=
    (map_sum (Rat.castHom ℝ).mapMatrix _ _).trans (sum_congr rfl fun k _ => (matrixCastMulEq_3 _).trans (by simp [unfoldMatrixEq_3]))
  have h' : (aevalMemSubmodule_2 C)ᵀ = aevalMemSubmodule_2 C := xEqY_34 (by simpa [r1] using h.1)
  have b' : castAddInProof_2 (aevalMemSubmodule_2 C) C (-C) := xEqY_34 (by simpa [r1, castAddInProof_2] using b)
  have cm : Commute C (∑ k : Fin d, (z k : ℚ) • idealMvPowerSeries C k) := Commute.sum_right _ _ _ fun k _ => (commuteInProof_27 (Commute.refl C) k).smul_right _
  have k : (aevalMemSubmodule_2 C * ∑ k : Fin d, (z k : ℚ) • idealMvPowerSeries C k)ᵀ = -(aevalMemSubmodule_2 C * ∑ k : Fin d, (z k : ℚ) • idealMvPowerSeries C k) := by
    rw [transpose_mul, h', castAddInProof_2.mprInProof fun k : Fin d => (unfoldExacts_5 b' k).smul (z k : ℚ)]; simp
  have s : castAddInProof_2 (aevalMemSubmodule_2 C * ∑ k : Fin d, (z k : ℚ) • idealMvPowerSeries C k) C (-C) := by rw [castAddInProof_2, ← mul_assoc, b', mul_assoc, mul_assoc, cm.neg_left.eq]
  have hMulEqDetIff : TrdegOverCondition 1 (aevalMemSubmodule_2 C * ∑ k : Fin d, (z k : ℚ) • idealMvPowerSeries C k) := TrdegOverCondition.mul (T := 1) (T' := 1)
    (subringIff_20.2 fun k l => sum_mem (t := univ) fun i _ => subringIff_20.1 ((modularFormDiscriminant_2.existsCharZeroIsAlgClosed.pow k).mul (modularFormDiscriminant_2.pow l)) i i) (subringIff_20.2 fun i j => by
      rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (intCast_mem _ _) (subringIff_20.1 (unfoldExacts_3 modularFormDiscriminant_2 k) i j))
  rw [← r1, ← r2, ← mulMemAdd_3] at z1Impl z2Impl
  generalize aevalMemSubmodule_2 C * ∑ k : Fin d, (z k : ℚ) • idealMvPowerSeries C k = Ω at *
  have u0 : Ω.det ≠ 0 := fun z => (posDefIff.2 z1Impl).det_pos.ne' (by
    rw [← mul_neg, det_mul, show (R Ω).det = (Ω.det : ℚ) from ((Rat.castHom ℝ).map_det Ω).symm, z, Rat.cast_zero, zero_mul])
  have expLeNorm : T ≤ (T ^ d) ^ 7 := (Nat.le_self_pow d0.ne' T).trans (Nat.le_self_pow (by omega) _)
  have powMemAddSubmonoid : ∀ i j, |Ω i j| ≤ ((T ^ d) ^ 7 : ℕ) := fun i j => by exact_mod_cast (show |((Ω i j : ℚ) : ℝ)| ≤ _ from z2Impl i j)
  have i := ((hMulEqDetIff.mono (by omega)).fderivIdentity (mul_nonsing_inv Ω u0.isUnit) powMemAddSubmonoid (by simpa using l2Impl.trans expLeNorm)).1
  rw [Fintype.card_fin] at i
  have logLeMul := Nat.le_self_pow (n := 2 * d + 2) (by omega) ((T ^ d) ^ 7)
  generalize ((T ^ d) ^ 7) ^ (2 * d + 2) = B at *
  have addBound_3 := Nat.le_self_pow (n := c + 1) (by omega) (B + 2)
  obtain ⟨σ, σ', s1, s2, s3Impl, s4Impl, -⟩ := subIsSymm Ω 1 g B k u0 (hMulEqDetIff.mono (by omega)) i (matrixInProof_243.mono (by omega)) (mul_one 1) castAddInProof_2.ackMembership (by simpa using g2)
  refine ⟨σ, σ', addSubgroupInProof_43 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).neg castAddInProof_2.ackMembership s2 s1 ((map_J (Fin g) (algebraMap ℤ ℚ) ▸ algebraMapInProof_47 (J (Fin g) ℤ) : TrdegOverCondition 1 (J (Fin g) ℚ)).existsCharZeroIsAlgClosed.mono (by omega))
    (s4Impl.mono (Nat.pow_le_pow_right (by omega) (by omega))) (fun i j => ?_) (by omega), ?_, fun k => s3Impl ▸ (unfoldExacts_5 s k).isPullbackSpec (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s2, one_mul])⟩
  · rw [show σᵀ * -J (Fin g) ℚ * σ = -Ω by
      rw [← s3Impl, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, s2]; simp,
      Matrix.neg_apply, abs_neg]
    exact (powMemAddSubmonoid i j).trans (Nat.cast_le.2 (by omega))
  · convert z1Impl.pull (R1Impl s1) using 1
    simp only [← mapJCastHomEq, ← s3Impl, mulMemAdd_3, matrixCastMulEq_2, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), R1Impl s2, Matrix.one_mul]
end PureShimura.FixedLocusForms.CommuteTraceTheory
