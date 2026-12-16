import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.UniformPoints2
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.Matrix
import P.PureShimuraBounds.ZariskiClosureBounds.Range
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory
def valuationLePow {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
end PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory
namespace PureShimura.InvariantKernel
open Matrix
theorem _root_.PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory.addGt_96 (m : ℕ) : PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory.valuationLePow (fun h : SubmoduleMvPolynomialCondition_2 => h m) (2 * m + 3) := by
  intro ψ e g B hψ hd hAlgebraMapIdentity_18 heeInProof_3 heB he2Impl heψ hr
  obtain ⟨q1Impl, hq1Impl, hHee_5, hCardBoundTable⟩ := hAlgebraMapIdentity_18
  obtain ⟨q2Impl, hq2Impl, hPowEqMulNonneg_8, hNatDegreeEqNatDegreeCMul⟩ := heeInProof_3
  obtain ⟨ofRealIdentity_5, hqe, hHee_7, hHee_6⟩ := heB
  have h1 : ∀ i j, HeeCondition q1Impl (ψ i j) := fun i j => numDen_7 (hCardBoundTable i j)
  have h2 : ∀ i j, HeeCondition q2Impl (ψ⁻¹ i j) := fun i j => numDen_7 (hNatDegreeEqNatDegreeCMul i j)
  have he : ∀ i j, HeeCondition ofRealIdentity_5 (e i j) := fun i j => numDen_7 (hHee_6 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, hyyImpl, hxy, hex, hValueNonneg_46, hsum⟩ :=
    powEqMatrix_9 ψ q1Impl q2Impl hq1Impl hq2Impl hψ hd h1 h2 m e ofRealIdentity_5 hqe hrm he2Impl heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have h11Impl : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, sumIdentity_414, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [hyyImpl]
    · rw [subIdentity_172 hψ, neg_neg, hxy]; simp [eq_comm]
  have memComplSingletonIff_2 : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, matrixInProof_526, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have famCondition_2 : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have hJImpl : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [hJImpl]
    ext a b
    rw [mulIdentity_770]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using hyyImpl l l'
    · rw [subIdentity_172 hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [h11Impl, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [h11Impl, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← memComplSingletonIff_2]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have addBound : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [memComplSingletonIff_2]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have hCastPosIdentity : 0 < ofRealIdentity_5 * (q1Impl * q2Impl) ^ m * q2Impl * q1Impl := by positivity
  have coeffInProof_55 : ofRealIdentity_5 * (q1Impl * q2Impl) ^ m * q2Impl * q1Impl ≤ (B + 2) ^ (2 * m + 3) := by
    calc ofRealIdentity_5 * (q1Impl * q2Impl) ^ m * q2Impl * q1Impl ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', h11Impl, memComplSingletonIff_2, famCondition_2, ⟨_, hCastPosIdentity, coeffInProof_55, fun a j => ?_⟩, ⟨_, hCastPosIdentity, coeffInProof_55, fun i a => ?_⟩⟩
  · apply denDvdQ_3 hCastPosIdentity
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact heeCondition ⟨ofRealIdentity_5 * (q1Impl * q2Impl) ^ m * q2Impl, by ring⟩ (matrixVecMul (x l) ψ (hxi l) h1 j)
    · exact mulNeg (matrixVecMul (y l) ψ (hyi l) h1 j)
  · apply denDvdQ_3 hCastPosIdentity
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact heeCondition ⟨q1Impl, rfl⟩ (hyi l i)
    · exact heeCondition (one_dvd _) (hxi l i)
end PureShimura.InvariantKernel
namespace PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory
open PureShimura PureShimura.FixedLocusForms PureShimura.FixedLocusForms.CommuteTraceTheory Matrix Finset Polynomial
def idealInProof_3 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
section
variable {f g : ℕ → ℕ} {a b : ℕ}
theorem idealInProof_3.const (n : ℕ) : idealInProof_3 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem idealInProof_3.idImpl : idealInProof_3 1 fun Y => Y := fun _ _ => (pow_one _).ge
theorem idealInProof_3.mul (ha : idealInProof_3 a f) (hb : idealInProof_3 b g) : idealInProof_3 (a + b) fun Y => f Y * g Y := fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)
theorem idealInProof_3.add (ha : idealInProof_3 a f) (hb : idealInProof_3 b g) : idealInProof_3 (a + b + 1) fun Y => f Y + g Y := fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega
theorem idealInProof_3.pow (n : ℕ) (ha : idealInProof_3 a f) : idealInProof_3 (a * n) fun Y => f Y ^ n := fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n
end
def kkImpl (m d : ℕ) : ℕ := ((m.factorial + 4 * m + (1 + 1)) * d * 7 * (2 * d + 2) + 2 + 1) * (2 * d + 3 + 1) * (6 * d + 8) +
  (m.factorial + 4 * m + (1 + 1)) * d + 1 + ((((m.factorial + 4 * m + (1 + 1)) * 2 + 2) * m + 2 + 1) * (2 * m + 3 + (d + 2)) * (6 * d + 8) +
    (m.factorial + 4 * m + (1 + 1)) + 1) + 1

end PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory
namespace PureShimura.FixedLocusForms.CommuteTraceTheory
open PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory Matrix Finset Polynomial
theorem _root_.PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory.matrixMemSubmodule_6 (m d : ℕ) : ∀ c ≥ kkImpl m d * 5 * 4, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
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
  have s1 : numberFieldInProof d (2 * d + 3) := addGt_96 d
  have s2 : numberFieldInProof m (2 * m + 3) := addGt_96 m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : idealInProof_3 (m.factorial + 4 * m + (1 + 1)) t := ht ▸ (idealInProof_3.const _).mul (idealInProof_3.idImpl.mul idealInProof_3.idImpl)
  have hk : idealInProof_3 (kkImpl m d) _ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (2 * d + 3 + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (2 * m + 3 + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => oneLtLog (hk Y h)
  generalize kkImpl m d = k, 2 * d + 3 = c₁, 2 * m + 3 = c₂ at *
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
namespace PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory
open PureShimura PureShimura.FixedLocusForms PureShimura.FixedLocusForms.CommuteTraceTheory Matrix
theorem mulGt_46 (m : ℕ) : valuationLePow (fun h : UniformUniformBoundsCondition => h m) (kkImpl m m * 5 * 4) := fun ψ a X u h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl ⟨Q₀, q0, q1Impl⟩ => by
  have l : ringHomEqSupport a ≤ m := (Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq
    ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))
  obtain ⟨g, idealIdentity, U, Z, z, k⟩ := matrixMemSubmodule_6 m (ringHomEqSupport a) (kkImpl m m * 5 * 4) (by unfold kkImpl; gcongr) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 h6Impl h7 h8Impl h9Impl ⟨Q₀, posDefIff.1 q0, q1Impl.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ SiegelModularVarieties.pNeEval g, SiegelModularVarieties.ofRealIdentity τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := existsSubmoduleDual (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (posDefIff.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, idealIdentity, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 p3Impl primrecGtPair primrecGt mulVecAddMulVecSmul baseInProof => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, a4Impl, ackBound_2⟩ := k Q j e B (posDefIff.1 p1) p2 ((eq_neg_of_add_eq_zero_left p3Impl).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := primrecGtPair i; ⟨a, b, c, d, f, g, h⟩) primrecGt mulVecAddMulVecSmul baseInProof
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact a4Impl, by exact_mod_cast ackBound_2⟩

section
open AckLeAckLtAckRightTheory
variable {j S a b : ℕ}
def subringInProof (j S a : ℕ) : Prop := a ≤ finrankEqSubmodule^[j] S
theorem subringInProof.at (h : a ≤ S) : subringInProof j S a := h.trans (xLePow_2 j S)
theorem subringInProof.mul (h : subringInProof j S a) (k : subringInProof j S b) : subringInProof (j + 1) S (a * b) := (mulLeMax h k).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem subringInProof.add (h : subringInProof j S a) (k : subringInProof j S b) : subringInProof (j + 1) S (a + b) :=
  (le_trans (by unfold subringInProof at h k; nlinarith) (AckLeAckLtAckRightTheory.idealLeValuationBound _)).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem subringInProof.cardEqAlgebraMap (h : a ≤ S) : subringInProof (j + 1) S a.factorial := ((isUnitFactorial a).trans (monotoneInProof h)).trans (xLePow_2 j _)
theorem mulBoundInProof_266 {m : ℕ} (b : ContainsSpecialLinearImpl S) (l : m ≤ S) : kkImpl m m * 5 * 4 ≤ A 1 S := by
  refine le_trans (?_ : subringInProof 30 S _) (powBoundUnfold b)
  unfold kkImpl
  unfold ContainsSpecialLinearImpl at b
  repeat' first | exact subringInProof.at (by omega) | exact subringInProof.cardEqAlgebraMap l | apply subringInProof.mul | apply subringInProof.add
theorem uniformPoints_10 (m S : ℕ) (b : ContainsSpecialLinearImpl S) (l : m ≤ S) : ∃ c ≤ A 1 S, valuationLePow (fun h : UniformUniformBoundsCondition => h m) c := ⟨_, mulBoundInProof_266 b l, mulGt_46 m⟩
end
end PureShimuraBounds.IsUnitDetJNotOddIffEvenTheory
