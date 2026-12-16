import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.PostCarrier
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.CommuteTraceTheory
open Matrix Finset Polynomial

def PbImpl (f : ℕ → ℕ) : Prop := ∃ c, ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
theorem PbImpl.const (n : ℕ) : PbImpl fun _ => n := ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem PbImpl.idImpl : PbImpl fun Y => Y := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem PbImpl.mul {f g : ℕ → ℕ} : PbImpl f → PbImpl g → PbImpl fun Y => f Y * g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
  ⟨a + b, fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)⟩
theorem PbImpl.add {f g : ℕ → ℕ} : PbImpl f → PbImpl g → PbImpl fun Y => f Y + g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega⟩
theorem PbImpl.pow {f : ℕ → ℕ} (n : ℕ) : PbImpl f → PbImpl fun Y => f Y ^ n := fun ⟨a, ha⟩ => ⟨a * n, fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n⟩

theorem oneLtLog {a b c d e : ℕ} (h : a + b + (c + d) ≤ e) : a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e := by omega
def ZsImpl {g d : ℕ} (V : ℕ) (C : Matrix (Fin d) (Fin d) ℚ) (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ) (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ) :
    Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := {A | ∃ (N : ℕ) (l : Fin d), N ≤ V * V ∧ A.map (algebraMap ℤ ℚ) = (N : ℚ) • (σ * idealMvPowerSeries C l * σ')}
theorem pMemZeroLocus {g d T V : ℕ} [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G u : Matrix (Fin d) (Fin d) ℝ} {σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ}
    {σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ} (modularFormDiscriminant_2 : TrdegOverCondition 1 C) (subIffAsIdeal : submoduleMatrix_23 (R C)) (hG : RangeIsAlgClosedCondition G) (b : castAddInProof_2 G (R C) (-R C)) (t : -(R C * R C).trace ≤ T)
    (T1 : 1 ≤ T) (Vright : 2 ≤ V) (mvPolynomialInProof_44 : d ≤ V) (IsCMConditionUniformBoundsCondition : T ^ d ≤ V) (hp : Commute u (R C) ∧ u * u = -1) (y : addSubgroupInProof V (-J (Fin g) ℚ) 1 σ σ')
    (prodEqMul : RangeIsAlgClosedCondition (-(J (Fin g) ℝ * (R σ * u * R σ')))) (maxLeMaxRightMap : ∀ k, castAddInProof_2 (J (Fin g) ℚ) (σ * idealMvPowerSeries C k * σ') (-(σ * idealMvPowerSeries C k * σ'))) :
    (R σ * u * R σ' * (R σ * u * R σ') = -1 ∧ RangeIsAlgClosedCondition (-(J (Fin g) ℝ * (R σ * u * R σ')))) ∧
      R σ * u * R σ' ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' ZsImpl V C σ σ') ∧ ∀ A ∈ ZsImpl V C σ σ',
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ V ^ 8 ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ ZsImpl V C σ σ', A * A' = A' * A := by
  obtain ⟨-, w, hw⟩ := subIffAsIdeal.zMemSubmodule hG b hp.1 hp.2
  have s := hp.2
  have mm : ∀ A B : Matrix (Fin d) (Fin d) ℚ, σ * A * σ' * (σ * B * σ') = σ * (A * B) * σ' := fun A B => by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc σ' σ, y.elimAddCases_2, Matrix.one_mul]
  refine ⟨⟨by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), R1Impl y.elimAddCases_2, Matrix.one_mul, ← Matrix.mul_assoc u, s]
              simp [R1Impl y.grpOverEqSpan], prodEqMul⟩, ?_, ?_⟩
  · rw [hw, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun l _ => ?_
    obtain ⟨N, n0, n1, n2Impl⟩ := ((y.derivationMvPolynomial.mul (unfoldExacts_3 modularFormDiscriminant_2 l)).mul y.valueEqZero_14).submoduleMemSubring
    obtain ⟨A, hA⟩ := n2Impl.int
    have : R σ * w l • idealMvPowerSeries (R C) l * R σ' = (w l / N) • A.map (Int.cast : ℤ → ℝ) := by
      rw [show A.map (Int.cast : ℤ → ℝ) = R (A.map (algebraMap ℤ ℚ)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, hA]
      simp [unfoldMatrixEq_3, smul_smul, n0.ne']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, ⟨N, l, by rwa [mul_one] at n1, hA⟩, rfl⟩)
  rintro A ⟨N, l, n1, hA⟩
  have inj := Matrix.map_injective (m := Fin g ⊕ Fin g) (n := Fin g ⊕ Fin g) (algebraMap ℤ ℚ).injective_int
  have evalFderiv : Aᵀ * J (Fin g) ℤ = J (Fin g) ℤ * -A := inj (by
    simpa only [Matrix.map_mul, map_J, transpose_map, Matrix.map_neg _ (map_neg (algebraMap ℤ ℚ)), hA, smul_neg, castAddInProof_2] using (maxLeMaxRightMap l).smul (N : ℚ))
  refine ⟨?_, by rw [evalFderiv, mul_neg, neg_add_cancel], ?_⟩
  · have z := submoduleInProof_514 hG b (by exact_mod_cast (by omega : 1 ≤ T)) t l
    have z' := (neg_le_abs _).trans (hG.singleEqProdIdentity (z.mul z (by positivity)))
    have e : (((A * A).trace : ℤ) : ℚ) = N * N * (idealMvPowerSeries C l * idealMvPowerSeries C l).trace := by
      rw [show (((A * A).trace : ℤ) : ℚ) = ((A * A).map (algebraMap ℤ ℚ)).trace by simp [trace], Matrix.map_mul, hA, smul_mul_smul_comm, mm,
        trace_smul, trace_mul_cycle, y.elimAddCases_2, one_mul]; rfl
    rw [← unfoldMatrixEq_3, ← mulMemAdd_3, traceIdentity_17, Fintype.card_fin] at z'
    rw [mul_assoc _ Aᵀ, evalFderiv, ← mul_assoc, J_squared, neg_mul_neg, one_mul]
    have l1 : N * N * (d * (1 + T ^ d * T ^ d)) ≤ V ^ 8 := by
      calc _ ≤ V * V * (V * V) * (V * (V * V + V * V)) := by gcongr <;> first | omega | nlinarith
        _ = 2 * V ^ 7 := by ring
        _ ≤ _ := by rw [pow_succ' V 7]; gcongr
    have l2Impl : -(idealMvPowerSeries C l * idealMvPowerSeries C l).trace ≤ (d * (1 + T ^ d * T ^ d) : ℕ) := by exact_mod_cast z'
    have expLeNorm : (-((A * A).trace : ℤ) : ℚ) ≤ (V ^ 8 : ℕ) := by
      rw [e, ← mul_neg]; exact (mul_le_mul_of_nonneg_left l2Impl (by positivity)).trans (by exact_mod_cast l1)
    exact_mod_cast expLeNorm
  · rintro A' ⟨N', l', -, hA'⟩
    exact inj (by simp only [Matrix.map_mul, hA, hA', smul_mul_smul_comm, mm, mul_comm (N : ℚ), (commuteInProof_27 (commuteInProof_27 (Commute.refl C) l).symm l').eq])

theorem existsMatrixDet (subIsSymm : ∀ m, ∃ c, numberFieldInProof m c) (m d : ℕ) : ∃ c₀, ∀ c ≥ c₀, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    ringHomEqSupport a = d → ψᵀ = -ψ → ψ.det ≠ 0 → castAddInProof_2 ψ a (-a) → Irreducible (minpoly ℚ a) → TrdegOverCondition X ψ → TrdegOverCondition X ψ⁻¹ → TrdegOverCondition 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, RangeIsAlgClosedCondition Q ∧ castAddInProof_2 Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ RangeIsAlgClosedCondition (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), RangeIsAlgClosedCondition Q → j * R a = R a * j → castAddInProof_2 (R ψ) j (-j) → (∀ i, idealMvPolynomial_6 ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + ringHomEqSupport a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        PostCarrier ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  obtain ⟨c₁, s1⟩ := subIsSymm d
  obtain ⟨c₂, s2⟩ := subIsSymm m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : PbImpl t := ht ▸ (PbImpl.const _).mul (PbImpl.idImpl.mul PbImpl.idImpl)
  obtain ⟨k, hk⟩ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (c₁ + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (c₂ + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => oneLtLog (hk Y h)
  refine ⟨k * 5 * 4, ?_⟩
  rintro c hc ψ a X u rfl hψ u0 mulBoundInProof ir subRightInProof commuteInProof_60 uniformPointsSucc ta hu ⟨Q₀, q0, q1Impl⟩
  have d0 : 0 < ringHomEqSupport a := ir.natDegree_pos
  have : NeZero (ringHomEqSupport a) := ⟨d0.ne'⟩
  have zilberPinkConjectureEqToL : ringHomEqSupport a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have pairIdentity := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have differentiableOnGtEval := Nat.factorial_le zilberPinkConjectureEqToL
  obtain ⟨C, modularFormDiscriminant_2, toSubringInProof⟩ := comp ir uniformPointsSucc
  obtain ⟨Y₀, y0Impl, -⟩ := mulIdentity_41 ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have kroneckerMapEqTrace : R a * R (matrixInProof_383 a 1) = R (matrixInProof_383 a 1) * R C := by simpa using congrArg R (toSubringInProof 1)
  have subIffAsIdeal : submoduleMatrix_23 (R C) := fun l => by
    have e : ∀ l : Fin (ringHomEqSupport a), R (matrixInProof_383 a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← succPowSucc_5]; simp [R, matrixInProof_383, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← R1Impl y0Impl, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (matrixInProof_383 a 1) = R (matrixInProof_383 a 1) * R C ^ l.1 by
        simpa using heightConjectureIffRoot kroneckerMapEqTrace (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      R1Impl y0Impl, Matrix.one_mul]
  have hG := q0.pull (R1Impl y0Impl)
  have b := q1Impl.isPullbackSpec kroneckerMapEqTrace
  have o : submoduleInProof_28 ((R (matrixInProof_383 a 1))ᵀ * Q₀ * R (matrixInProof_383 a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← kroneckerMapEqTrace, ← mulVec_mulVec]
    exact (q0.mvPowerSeriesDvdDiagonal q1Impl).2.mono q0 (by rw [neg_mul, trace_neg, ← mulMemAdd_3, traceIdentity_17]; exact_mod_cast ta) _
  have algebraMapIdentity_3 : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.singleEqProdIdentity (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ zilberPinkConjectureEqToL).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have isUnitDet_3 : ∀ i, u i * R (matrixInProof_383 a 1) = R (matrixInProof_383 a 1) * aeval (R C) (P i) := fun i => hP i ▸ heightConjectureIffRoot kroneckerMapEqTrace _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨heightConjectureIffRoot rfl _, overEqLift (R1Impl y0Impl) (by
    rw [← Matrix.mul_assoc, ← isUnitDet_3, Matrix.mul_assoc, ← isUnitDet_3, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (ringHomEqSupport a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, t3Impl⟩ := tb _ le_rfl
  have mvPolynomialInProof := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 prodEqMul maxLeMaxRightMap using cardIdentity s1 (g2.trans (two_mul g).symm) modularFormDiscriminant_2 subIffAsIdeal hG b (algebraMapIdentity_3 _ t3Impl) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))), 
    fun i => ZsImpl ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (pMemZeroLocus modularFormDiscriminant_2 subIffAsIdeal hG b (algebraMapIdentity_3 _ t3Impl) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (prodEqMul _ (hp i))
      (maxLeMaxRightMap _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10⟩ := tb (X + B + 2) (by omega)
  have k1Impl := (hk (X + B + 2) (by omega)).2.2.2
  have k2Impl := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have submoduleIffSubalgebra : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) ltOfLeOfNeSubAddCancel
  obtain ⟨φ, φ', a1, a2, a3, a4Impl, ackBound_2⟩ := sMemEval (W := (X + B + 2) ^ k) (T := t (X + B + 2)) subIffAsIdeal hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans k2Impl))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans k2Impl)) (by simp; omega) (le_trans (by nlinarith) ltOfLeOfNeSubAddCancel) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := aevalNeIdeal s2 ir uniformPointsSucc hψ u0 mulBoundInProof (g2.trans (two_mul g).symm) toSubringInProof subIffAsIdeal (algebraMapIdentity_3 _ (powBoundInProof_10.trans submoduleIffSubalgebra)) (subRightInProof.mono (t8.trans submoduleIffSubalgebra))
        (commuteInProof_60.mono (t8.trans submoduleIffSubalgebra)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [overEqLift (R1Impl y0Impl) ((isUnitDet_3 0).symm.trans (z.1 ▸ isUnitDet_3 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, a4Impl, ackBound_2.trans (Nat.cast_le.2 l)⟩
end PureShimura.FixedLocusForms.CommuteTraceTheory
