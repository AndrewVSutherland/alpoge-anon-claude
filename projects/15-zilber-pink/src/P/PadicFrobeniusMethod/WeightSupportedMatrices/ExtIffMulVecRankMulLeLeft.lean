import P.PadicFrobeniusMethod.WeightSupportedMatrices.PowerSeriesMvPowerSeries
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPolynomialPolynomial
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix Complex PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.L
variable {D : Dt} {s : submoduleInProof_7} {E : frameInProof s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q q' : FlipCondition s.s.N ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ}
  {c z : MatrixMvPolynomialCondition s.s.N ℂ}

variable (s) in
theorem valuationLtOne : TwoFamGenSymData s.H s.μ ℂ := (⟨s.hH.1.isKillingDistinct.isUnit, by norm_num, fun i => by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ : TwoFamGenSymData s.H s.μ ℚ).map (Rat.castHom ℂ)
variable (s) in
def coeffEqF : MatrixMvPolynomialCondition s.s.N ℂ := I • (valuationLtOne s).h
theorem matrixIdentity_497 : MvPolynomialValuationCondition s.H.L (coeffEqF s) ∧ noncommRing (homogeneousComponentEqBind s.H.L (coeffEqF s)) = matrixInProof_40 s.H (-s.μ) ℂ ∧ noncommRing_2 (homogeneousComponentEqBind s.H.L (coeffEqF s)) = matrixInProof_40 s.H s.μ ℂ := by
  have t : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1 := fun i => by
    have := abs_le.1 ((valuationLtOne s).w i); omega
  rw [MvPolynomialValuationCondition, homogeneousComponentEqBind, coeffEqF, matrixMapSmulEq, TwoFamGenSymData.submoduleMvPolynomialEq, smul_smul, I_mul_I, neg_one_smul]
  simp only [noncommRing, noncommRing_2, arithmeticInProof_3, matrixInProof_40, diagonal_neg, diagonal_mul_diagonal, diagonal_sub, diagonal_add, ← diagonal_smul]
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg diagonal (funext fun i => ?_) <;> rcases t i with h | h | h <;>
    norm_num [h, dotProduct_neg]
theorem countableLeIntermediateField {n : ℕ} (L : LieLattice n) (c : MatrixMvPolynomialCondition n ℂ) : (noncommRing (homogeneousComponentEqBind L c))ᵀ * isKillingDistinct L ℂ = isKillingDistinct L ℂ * noncommRing_2 (homogeneousComponentEqBind L c) := by
  have a : (homogeneousComponentEqBind L c)ᵀ * isKillingDistinct L ℂ = -(isKillingDistinct L ℂ * homogeneousComponentEqBind L c) := by
    rw [homogeneousComponentEqBind, transpose_smul, smul_mul_assoc, mulIdentity_13, mul_smul_comm, smul_neg]
  rw [noncommRing, noncommRing_2, transpose_smul, smul_mul_assoc, mul_smul_comm, transpose_sub, transpose_mul]
  exact congrArg _ (by linear_combination (norm := noncomm_ring) (homogeneousComponentEqBind L c)ᵀ * a - a * homogeneousComponentEqBind L c - a)
theorem cardLeMinpoly : mvPolynomialInProof_6 s.H.L (coeffEqF s) z ↔ matrixInProof_40 s.H (-s.μ) ℂ *ᵥ z = z := by rw [mvPolynomialInProof_6, matrixIdentity_497.2.1]
theorem mulIff_30 {c' : MatrixMvPolynomialCondition s.s.N ℂ} : noncommRing (homogeneousComponentEqBind s.H.L c') * noncommRing (homogeneousComponentEqBind s.H.L c) = noncommRing (homogeneousComponentEqBind s.H.L c) ↔
    noncommRing_2 (homogeneousComponentEqBind s.H.L c) * noncommRing_2 (homogeneousComponentEqBind s.H.L c') = noncommRing_2 (homogeneousComponentEqBind s.H.L c) := by
  simpa only [one_mul, mul_one] using evalIdentity_3 (g := 1) (g' := 1) (valuationLtOne s).k (countableLeIntermediateField _ c) (countableLeIntermediateField _ c') (by simp)
theorem lamIff (cbImpl : MvPolynomialValuationCondition s.H.L c) : mvPolynomialInProof_6 s.H.L (coeffEqF s) (coeffEqF s - c) ↔ matrixInProof_40 s.H (-s.μ) ℂ * noncommRing (homogeneousComponentEqBind s.H.L c) = noncommRing (homogeneousComponentEqBind s.H.L c) ∧
    matrixInProof_40 s.H s.μ ℂ * noncommRing_2 (homogeneousComponentEqBind s.H.L c) = matrixInProof_40 s.H s.μ ℂ := by
  have pp : ∀ {c}, MvPolynomialValuationCondition s.H.L c → ∀ v, mvPolynomialInProof_6 s.H.L c (noncommRing (homogeneousComponentEqBind s.H.L c) *ᵥ v) := fun {c} h v => by
    rw [mvPolynomialInProof_6, mulVec_mulVec]
    refine congrArg (· *ᵥ v) ?_
    unfold MvPolynomialValuationCondition at h
    simp only [noncommRing, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ← mul_assoc, h]
    module
  rw [← matrixIdentity_497.2.1, ← matrixIdentity_497.2.2]
  refine ⟨fun u => ⟨ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.statement_eq_proof_type matrixIdentity_497.1 cbImpl _).2 (pp cbImpl v)),
    mulIff_30.1 (ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.statement_eq_proof_type matrixIdentity_497.1 cbImpl _).1 (pp matrixIdentity_497.1 v)))⟩,
    fun ⟨a, b⟩ => ?_⟩
  have a' := mulIff_30.1 a
  have b' := mulIff_30.2 b
  have e : ad s.H.L ℂ (I • (coeffEqF s - c)) = noncommRing_2 (homogeneousComponentEqBind s.H.L (coeffEqF s)) - noncommRing_2 (homogeneousComponentEqBind s.H.L c) + (noncommRing (homogeneousComponentEqBind s.H.L c) - noncommRing (homogeneousComponentEqBind s.H.L (coeffEqF s))) := by
    rw [matrixMapSmulEq, subIdentity, smul_sub, ← homogeneousComponentEqBind, ← homogeneousComponentEqBind]
    simp only [noncommRing, noncommRing_2]
    module
  rw [matrixIdentity_497.2.1] at a b' e
  rw [matrixIdentity_497.2.2] at a' b e
  have w := fun i => abs_le.1 ((valuationLtOne s).w i)
  suffices k : submoduleAddSubmonoid s.H {v | 1 ≤ v ⬝ᵥ s.μ} (ad s.H.L ℂ (I • (coeffEqF s - c))) from cardLeMinpoly.2 (matrixEqZ (Λ := ⊤) fun i n => ⟨by
    have : 1 ≤ s.H.wt i ⬝ᵥ s.μ := (valuationLtOne s).mvPolynomialInProof_9 k i (mul_ne_zero I_ne_zero n)
    have := w i
    rw [dotProduct_neg]; omega, trivial⟩)
  rw [e]
  refine submoduleAddSubmonoid.add (fun i j n => ?_) fun i j n => ?_
  · have h1 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans (congrArg₂ (· - ·) weightProjectionIdempotent a')) i j
    have h2 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans ((congrArg₂ (· - ·) weightProjectionIdempotent b).trans (sub_self _))) i j
    generalize matrixInProof_40 s.H s.μ ℂ - noncommRing_2 (homogeneousComponentEqBind s.H.L c) = X at n h1 h2
    simp only [matrixInProof_40, mul_diagonal, diagonal_mul, Matrix.zero_apply] at h1 h2
    have := w i
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
  · have h1 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans (congrArg₂ (· - ·) a weightProjectionIdempotent)) i j
    have h2 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans ((congrArg₂ (· - ·) b' weightProjectionIdempotent).trans (sub_self _))) i j
    generalize noncommRing (homogeneousComponentEqBind s.H.L c) - matrixInProof_40 s.H (-s.μ) ℂ = X at n h1 h2
    simp only [matrixInProof_40, mul_diagonal, diagonal_mul, Matrix.zero_apply, dotProduct_neg] at h1 h2
    have := w j
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
theorem mvPolynomialIff_10 (a : MvPolynomialIsHomogeneousCondition s.H.L q) (e : q * q' = 1) : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q ↔ mvPolynomialInProof_6 s.H.L (coeffEqF s) (coeffEqF s - q *ᵥ coeffEqF s) := by
  have e' := mul_eq_one_comm.1 e
  rw [lamIff (a.cbImpl e matrixIdentity_497.1), a.homogeneousComponentEqBind e, mulIdentity_119 e', mulIdentity_148 e', matrixIdentity_497.2.1, matrixIdentity_497.2.2, (valuationLtOne s).matrixIff_14]
  exact ⟨fun ⟨h, k⟩ => ⟨by rw [← mul_assoc, k], by rw [← mul_assoc, ← mul_assoc, h, mul_assoc, e, mul_one]⟩, fun ⟨h, k⟩ =>
    ⟨by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) k,
      by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) h⟩⟩

variable (E S) in
structure mvPowerSeries_2 : Prop where
  mvPolynomialSubring : ∀ z, E *ᵥ S *ᵥ z = z
  singleIdentity : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v
  as : ∀ a z, ad D.L ℂ a *ᵥ S *ᵥ z = S *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z
  ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ v = 0
theorem vEqZero_5 {v : MatrixMvPolynomialCondition D.n ℂ} (k : ∀ z, z ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (detNeZero D.mem)
  (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
theorem existsMatrixMulVecMulVec (u : Function.Surjective E.mulVec) (singleIdentity : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v)
    (ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ v = 0) : ∃ S, mvPowerSeries_2 E S := by
  obtain ⟨T, t⟩ : ∃ T : Matrix (Fin D.n) (Fin s.s.N) ℂ, ∀ v z, v ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ T *ᵥ z = (E *ᵥ v) ⬝ᵥ isKillingDistinct s.H.L ℂ *ᵥ z :=
    ⟨(isKillingDistinct D.L ℂ)⁻¹ * (Eᵀ * isKillingDistinct s.H.L ℂ), fun v z => by
      rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (detNeZero D.mem).isUnit, ← mulVec_mulVec, dotProduct_mulVec v,
        vecMul_transpose]⟩
  have as : ∀ a z, ad D.L ℂ a *ᵥ T *ᵥ z = T *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z := fun a z => sub_eq_zero.1 (vEqZero_5 fun v => by
    rw [mulVec_sub, dotProduct_sub, t, ← neg_neg (v ⬝ᵥ _), ← vecMulTransposeDotProductMulVecEq, t, singleIdentity, vecMulTransposeDotProductMulVecEq, neg_neg, sub_self])
  obtain ⟨R, r⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (E * T).mulVecLin).2 fun z e =>
    (valuationLtOne s).matrixInProof_78 fun y => by
      obtain ⟨v, rfl⟩ := u y
      rw [mulVecLin_apply, ← mulVec_mulVec] at e
      refine (t v z).symm.trans ((traceIdentity _ _).trans (isNilpotent_trace_of_isNilpotent
        ⟨2, ext_iff_mulVec.2 fun w => ?_⟩).eq_zero)
      rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq _ w, as, mulVec_neg, as, mulVec_neg, as, e, valueEqZero]
      simp)).exists_right_inv
  have l : ∀ z, R *ᵥ E *ᵥ T *ᵥ z = z := fun z => by
    rw [mulVec_mulVec z, mulVec_mulVec, mul_eq_one_comm.1 r, one_mulVec]
  have r' : ∀ z, E *ᵥ T *ᵥ R *ᵥ z = z := fun z => by rw [mulVec_mulVec _ E, mulVec_mulVec, r, one_mulVec]
  exact ⟨T * R, fun z => by rw [← mulVec_mulVec, r'], singleIdentity, fun a z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, as, ← l (_ *ᵥ R *ᵥ z), ← as, singleIdentity, r'], ker⟩
namespace mvPowerSeries_2
variable (h : mvPowerSeries_2 E S)
include h
theorem mulBoundInProof (z : MatrixMvPolynomialCondition s.s.N ℂ) (v : MatrixMvPolynomialCondition D.n ℂ) : ad D.L ℂ (S *ᵥ z) *ᵥ v = S *ᵥ ad s.H.L ℂ z *ᵥ E *ᵥ v := by
  rw [mulVecDotProductEq, h.as, mulVecDotProductEq, mulVec_neg, neg_neg]
theorem starIdentity_2 (m : y ∈ D.X) : S *ᵥ E *ᵥ comapIdentity y = comapIdentity y := sub_eq_zero.1 (vEqZero_5 fun z => by
  rw [traceIdentity, subIdentity, (ext_iff_mulVec.2 fun v => by
    rw [h.mulBoundInProof, ← h.as, eq_comm, ← sub_eq_zero, ← mulVec_sub]
    exact (h.ker _).1 (by rw [mulVec_sub, h.mvPolynomialSubring, sub_self]) y m : ad D.L ℂ (S *ᵥ E *ᵥ comapIdentity y) = ad D.L ℂ (comapIdentity y)), sub_self,
    mul_zero, trace_zero])
theorem ofRealIdentity_18 (a v : MatrixMvPolynomialCondition D.n ℂ) : E *ᵥ noncommRing (homogeneousComponentEqBind D.L a) *ᵥ v = noncommRing (homogeneousComponentEqBind s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v ∧
    E *ᵥ noncommRing_2 (homogeneousComponentEqBind D.L a) *ᵥ v = noncommRing_2 (homogeneousComponentEqBind s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v := by
  simp only [noncommRing, noncommRing_2, homogeneousComponentEqBind, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.singleIdentity, and_self]
theorem comapIdentityIdentity_46 (y : MatrixMvPolynomialCondition D.n ℝ) : noncommRing (homogeneousComponentEqBind s.H.L (E *ᵥ comapIdentity y)) * E = E * D.natDegreeNeEval_2 y ∧ noncommRing_2 (homogeneousComponentEqBind s.H.L (E *ᵥ comapIdentity y)) * E = E * D.pm y := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec, comapIdentityIdentity_2, comapIdentityIdentity_5, h.ofRealIdentity_18, implies_true, and_self]
theorem smulMulVecSubMulVecEq (a : MatrixMvPolynomialCondition D.n ℂ) (z : MatrixMvPolynomialCondition s.s.N ℂ) : noncommRing (homogeneousComponentEqBind D.L a) *ᵥ S *ᵥ z = S *ᵥ noncommRing (homogeneousComponentEqBind s.H.L (E *ᵥ a)) *ᵥ z ∧
    noncommRing_2 (homogeneousComponentEqBind D.L a) *ᵥ S *ᵥ z = S *ᵥ noncommRing_2 (homogeneousComponentEqBind s.H.L (E *ᵥ a)) *ᵥ z := by
  simp only [noncommRing, noncommRing_2, homogeneousComponentEqBind, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.as, and_self]
theorem cbImpl (m : y ∈ D.X) : MvPolynomialValuationCondition s.H.L (E *ᵥ comapIdentity y) := ext_iff_mulVec.2 fun z => by
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (comapIdentity_5 (connectedComponentIn_subset _ _ m) : MvPolynomialValuationCondition D.L (comapIdentity y))
  simpa only [homogeneousComponentEqBind, smul_mulVec, ← mulVec_mulVec, mulVec_smul, h.singleIdentity, h.mvPolynomialSubring] using this
theorem subgroupEquiv_2 (a : MvPolynomialIsHomogeneousCondition s.H.L q) (e : q * q' = 1) : mvPowerSeries_2 (q * E) (S * q') := by
  refine ⟨fun z => ?_, fun b v => ?_, fun b z => ?_, fun v => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, h.mvPolynomialSubring, mulVec_mulVec, e, one_mulVec]
  · simp only [← mulVec_mulVec, h.singleIdentity, a.colIdentity]
  · simp only [← mulVec_mulVec, h.as, (a.fderivIdentity e).colIdentity]
    rw [mulVec_mulVec _ q', mul_eq_one_comm.1 e, one_mulVec]
  · rw [← h.ker, ← mulVec_mulVec]
    exact map_eq_zero_iff q.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
end mvPowerSeries_2
theorem matrixIffMvPolynomial (m : y ∈ D.X) : matrixInProof_3.Frame s.s y E ↔ (∃ S, mvPowerSeries_2 E S) ∧ mvPolynomialInProof_6 s.H.L (coeffEqF s) (coeffEqF s - E *ᵥ comapIdentity y) := by
  have w2Impl : ∀ a, s.H.wt a ⬝ᵥ -s.μ = -1 ↔ s.s.w a = 2 := fun a => by
    have := s.hH.2.2 a; rw [dotProduct_neg, Fin.ext_iff, Fin.val_two]; omega
  have finsuppStrictBound : ∀ a, s.H.wt a ⬝ᵥ s.μ = -1 ↔ s.s.w a = 0 := fun a => by
    have := s.hH.2.2 a; rw [Fin.ext_iff, Fin.val_zero]; omega
  have k : ∀ S, mvPowerSeries_2 E S → (mvPolynomialInProof_6 s.H.L (coeffEqF s) (coeffEqF s - E *ᵥ comapIdentity y) ↔
      ∀ a, (s.s.w a ≠ 2 → E a ᵥ* D.natDegreeNeEval_2 y = 0) ∧ (s.s.w a = 0 → E a ᵥ* D.pm y = E a)) := fun S h => by
    have c : ∀ P Q : FlipCondition s.s.N ℂ, P * E = Q * E ↔ P = Q := fun P Q => ⟨fun e => ext_iff_mulVec.2 fun z => by
      rw [← h.mvPolynomialSubring z, mulVec_mulVec (S *ᵥ z), e, mulVec_mulVec (S *ᵥ z)], fun e => by rw [e]⟩
    rw [lamIff (h.cbImpl m), ← c (_ * noncommRing _), ← c (_ * noncommRing_2 _), Matrix.mul_assoc, Matrix.mul_assoc, (h.comapIdentityIdentity_46 y).1, (h.comapIdentityIdentity_46 y).2,
      forall_and]
    refine and_congr ?_ ?_ <;> simp only [← Matrix.ext_iff, matrixInProof_40, diagonal_mul, w2Impl, finsuppStrictBound] <;>
      refine forall_congr' fun a => ?_ <;> split_ifs with b <;> simp [b, funext_iff, mul_apply', vecMul, eq_comm]
  rw [matrixInProof_3.Frame, ← s.hH.2.1]
  refine ⟨fun ⟨a, b, c, _, d⟩ => ?_, fun ⟨⟨S, h⟩, u⟩ => ?_⟩
  · obtain ⟨S, h⟩ := existsMatrixMulVecMulVec (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin)
      (a.trans (Module.finrank_fin_fun ℂ).symm))) (fun a v => by rw [mulVec_mulVec, b, mulVec_mulVec]) c
    exact ⟨⟨S, h⟩, (k S h).2 d⟩
  have r : ∀ P : FlipCondition s.s.N ℂ, (P * E).rank = P.rank := fun P => (rank_mul_le_left _ _).antisymm ((congrArg rank
    (ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, ← mulVec_mulVec, h.mvPolynomialSubring])).trans_le (rank_mul_le_left _ S))
  refine ⟨by rw [← Matrix.one_mul E, r, rank_one, Fintype.card_fin], fun a => ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, h.singleIdentity, mulVec_mulVec], h.ker, ?_, (k S h).1 u⟩
  obtain ⟨a, b⟩ := (lamIff (h.cbImpl m)).1 u
  rw [← matrixIdentity_497.2.2, ← mulIff_30, matrixIdentity_497.2.1] at b
  rw [← (h.comapIdentityIdentity_46 y).1, r, ((congrArg rank a.symm).trans_le (rank_mul_le_left _ _)).antisymm
      ((congrArg rank b.symm).trans_le (rank_mul_le_left _ _)), ← rank_transpose,
    ← rank_mul_eq_left_of_isUnit_det _ _ (valuationLtOne s).k, matrixIdentity_273, rank_mul_eq_right_of_isUnit_det _ _ (valuationLtOne s).k, matrixInProof_40, rank_diagonal]
  exact (Fintype.card_congr (s.s.low.trans (Equiv.subtypeEquivRight fun a => by simp [finsuppStrictBound])).symm).trans (Fintype.card_fin _)

variable (E S) in
def lift (q : FlipCondition s.s.N ℂ) : FlipCondition D.n ℂ := S * q * E + (1 - S * E)
theorem mvPolynomialEqF (v : MatrixMvPolynomialCondition D.n ℂ) : lift E S q *ᵥ v = S *ᵥ q *ᵥ E *ᵥ v + (v - S *ᵥ E *ᵥ v) := by
  simp only [lift, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]
theorem liftEqOne : lift E S 1 = 1 := by rw [lift, Matrix.mul_one, add_sub_cancel]
theorem mvPowerSeries_2.subtypeEqP (h : mvPowerSeries_2 E S) (v : MatrixMvPolynomialCondition D.n ℂ) : E *ᵥ lift E S q *ᵥ v = q *ᵥ E *ᵥ v := by
  simp only [mvPolynomialEqF, mulVec_add, mulVec_sub, h.mvPolynomialSubring, sub_self, add_zero]
theorem mvPowerSeries_2.liftIdentity_2 (h : mvPowerSeries_2 E S) : lift E S q * lift E S q' = lift E S (q * q') := ext_iff_mulVec.2 fun v => by
  rw [← mulVec_mulVec, mvPolynomialEqF, h.subtypeEqP, mvPolynomialEqF, mvPolynomialEqF, ← mulVec_mulVec, add_sub_cancel_left]
theorem mvPowerSeries_2.liftInProof_20 (h : mvPowerSeries_2 E S) (a : MvPolynomialIsHomogeneousCondition s.H.L q) : MvPolynomialIsHomogeneousCondition D.L (lift E S q) := fun b => ext_iff_mulVec.2 fun v => by
  simp only [← mulVec_mulVec, mvPolynomialEqF, addIdentity_2, subIdentity, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, h.as, h.mulBoundInProof, h.singleIdentity,
    h.mvPolynomialSubring, a.colIdentity]
  abel
theorem mvPowerSeries_2.expOfReal (h : mvPowerSeries_2 E S) (f : mvPolynomialInProof_6 s.H.L (coeffEqF s) (coeffEqF s - E *ᵥ comapIdentity y)) (m : y ∈ D.X) (a : MvPolynomialIsHomogeneousCondition s.H.L q) (e : q * q' = 1) :
    x ∈ D.X ∧ matrixInProof_3.Frame s.s x (q' * E) ↔ N.ComapIdentitySubmoduleCondition D (lift E S q) y x := and_congr_right fun k => by
  have e' := mul_eq_one_comm.1 e
  have h' := h.subgroupEquiv_2 (a.fderivIdentity e) e'
  have c : ∀ z, q *ᵥ q' *ᵥ z = z := fun z => by rw [mulVec_mulVec, e, one_mulVec]
  rw [matrixIffMvPolynomial k, and_iff_right ⟨_, h'⟩, comapIdentityIdentity_2]
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have := congrArg (S *ᵥ ·) (a.up e ((u.statement_eq_proof_type matrixIdentity_497.1 (h'.cbImpl k) _).1 (f.intermediateFieldGt u)))
    simp only [← mulVec_mulVec, c, ← (h.smulMulVecSubMulVecEq _ _).1, sub_sub_sub_cancel_left] at this
    rwa [mulVec_sub q, c, mulVec_sub S, h.starIdentity_2 k, ← add_zero (S *ᵥ _), ← sub_self (comapIdentity y), ← congrArg (comapIdentity y - ·) (h.starIdentity_2 m),
      ← mvPolynomialEqF] at this
  · have := (a.fderivIdentity e).up e' ((h.ofRealIdentity_18 _ _).1.symm.trans (congrArg (E *ᵥ ·) u))
    rw [mulVec_sub, h.subtypeEqP, mulVec_sub, mulVec_mulVec _ q' q, e', one_mulVec, mulVec_mulVec] at this
    simpa only [sub_sub_sub_eq, add_sub_add_right_eq_sub, sub_add_cancel, sub_sub, add_sub_cancel] using
      f.intermediateFieldGt ((f.statement_eq_proof_type matrixIdentity_497.1 (h.cbImpl m) _).2 ((this.statement_eq_proof_type (h'.cbImpl k) (h.cbImpl m) _).1 this))

end PureShimura.PowerSeriesExpansions.Q
