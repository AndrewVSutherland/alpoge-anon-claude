import P.PureShimuraVarieties.PolydiscPointCounting.ToFunInvFun
import P.PureShimuraVarieties.LieLattices.BallX

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset
variable {n : ℕ} {L : LieLattice n} {c c' : Fin n → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ}

variable (L) in
def homogeneousComponentEqBind (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := I • ad L ℂ c
variable (L) in
def MvPolynomialValuationCondition (c : Fin n → ℂ) : Prop := homogeneousComponentEqBind L c * homogeneousComponentEqBind L c * homogeneousComponentEqBind L c = homogeneousComponentEqBind L c
variable (L) in
def mvPolynomialInProof_6 (c v : Fin n → ℂ) : Prop := noncommRing (homogeneousComponentEqBind L c) *ᵥ v = v

theorem comapIdentity_5 {y : Fin n → ℝ} (h : y ∈ pts L) : MvPolynomialValuationCondition L (comapIdentity y) := by
  rw [MvPolynomialValuationCondition, ← pow_three', homogeneousComponentEqBind, smul_pow, comapIdentityIdentity h, I_pow_three, neg_smul_neg]
theorem mulEqPow_32 (c : Fin n → ℂ) : homogeneousComponentEqBind L c * homogeneousComponentEqBind L c = -ad L ℂ c ^ 2 := by
  rw [homogeneousComponentEqBind, smul_mul_smul_comm, I_mul_I, neg_one_smul, pow_two]
theorem comapIdentityIdentity_5 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : D.pm y = noncommRing_2 (homogeneousComponentEqBind D.L (comapIdentity y)) := by
  rw [noncommRing_2, mulEqPow_32, ← sub_eq_add_neg]; rfl
theorem comapIdentityIdentity_2 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : D.natDegreeNeEval_2 y = noncommRing (homogeneousComponentEqBind D.L (comapIdentity y)) := by
  rw [noncommRing, mulEqPow_32, ← neg_add', smul_neg, add_comm]; rfl
theorem sEqStep (D : Dt) (v : FlipCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : D.DifferentiableOnIccCondition v y ↔ intermediateFieldAlgebraicClosure (homogeneousComponentEqBind D.L (comapIdentity y)) v := by
  rw [Dt.DifferentiableOnIccCondition, comapIdentityIdentity_5, comapIdentityIdentity_2]; rfl
theorem mulIdentity_152 (c w : Fin n → ℂ) : ad L ℂ (homogeneousComponentEqBind L c *ᵥ w) = homogeneousComponentEqBind L c * ad L ℂ w - ad L ℂ w * homogeneousComponentEqBind L c := by
  rw [homogeneousComponentEqBind, smul_mulVec, matrixMapSmulEq, mulIdentity_3, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem mvPolynomialInProof_6.wt (h : MvPolynomialValuationCondition L c) {v : Fin n → ℂ} (u : mvPolynomialInProof_6 L c v) : homogeneousComponentEqBind L c *ᵥ v = -v := by
  conv_lhs => rw [← u, mulVec_mulVec, mulIdentity_385 h, neg_mulVec, u]
theorem mvPolynomialInProof_6.add {v w : Fin n → ℂ} (u : mvPolynomialInProof_6 L c v) (u' : mvPolynomialInProof_6 L c w) : mvPolynomialInProof_6 L c (v + w) := by rw [mvPolynomialInProof_6, mulVec_add, u, u']
theorem mvPolynomialInProof_6.intermediateFieldGt {v w : Fin n → ℂ} (u : mvPolynomialInProof_6 L c v) (u' : mvPolynomialInProof_6 L c w) : mvPolynomialInProof_6 L c (v - w) := by rw [mvPolynomialInProof_6, mulVec_sub, u, u']
theorem mvPolynomialInProof_6.rel (h : MvPolynomialValuationCondition L c) (u : mvPolynomialInProof_6 L c (c - c')) : homogeneousComponentEqBind L c * homogeneousComponentEqBind L c' - homogeneousComponentEqBind L c' * homogeneousComponentEqBind L c = homogeneousComponentEqBind L c - homogeneousComponentEqBind L c' := by
  have e := mulIdentity_152 (L := L) c (c - c')
  rw [u.wt h, matrixMapNegEq, subIdentity] at e
  simp only [homogeneousComponentEqBind] at e ⊢
  linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) I • e
theorem mvPolynomialInProof_6.statement_eq_proof_type (h : MvPolynomialValuationCondition L c) (h' : MvPolynomialValuationCondition L c') (u : mvPolynomialInProof_6 L c (c - c')) (v : Fin n → ℂ) : mvPolynomialInProof_6 L c v ↔ mvPolynomialInProof_6 L c' v :=
  ⟨fun k => by rw [mvPolynomialInProof_6, ← k, mulVec_mulVec, (linearMapIff h (u.rel h)).2],
    fun k => by rw [mvPolynomialInProof_6, ← k, mulVec_mulVec, (linearMapIff h' (equivPerm (u.rel h))).2]⟩
theorem MvPolynomialIsHomogeneousCondition.homogeneousComponentEqBind (a : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) (c : Fin n → ℂ) : homogeneousComponentEqBind L (g *ᵥ c) = g * homogeneousComponentEqBind L c * g' := by
  rw [PureShimura.L.homogeneousComponentEqBind, a.singleIdentity_3 e, PureShimura.L.homogeneousComponentEqBind, mul_smul_comm, smul_mul_assoc]
theorem MvPolynomialIsHomogeneousCondition.cbImpl (a : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) (h : MvPolynomialValuationCondition L c) : MvPolynomialValuationCondition L (g *ᵥ c) := by
  rw [MvPolynomialValuationCondition, a.homogeneousComponentEqBind e]; exact mulIdentity_499 (mul_eq_one_comm.1 e) h
theorem MvPolynomialIsHomogeneousCondition.up (a : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) {v : Fin n → ℂ} (u : mvPolynomialInProof_6 L c v) : mvPolynomialInProof_6 L (g *ᵥ c) (g *ᵥ v) := by
  rw [mvPolynomialInProof_6, a.homogeneousComponentEqBind e, mulIdentity_119 (mul_eq_one_comm.1 e), mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 e, mul_one, ← mulVec_mulVec, u]
theorem powThreeMulVecMulVec {Z : Fin n → ℂ} (h : ad L ℂ Z ^ 3 = 0) : MvPolynomialIsHomogeneousCondition L (toFunInvFun_2 (ad L ℂ Z)) := fun x => by
  have a := congrArg (fun M => ad L ℂ (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, zero_mulVec, valueEqZero, mulIdentity_3] at a
  rw [mulEqAdd_54 h a]
  simp only [toFunInvFun_2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, addIdentity_2, matrixMapSmulEq, mulIdentity_3]
theorem valueEqZero_298 {y d : Fin n → ℝ} (h : homogeneousComponentEqBind L (comapIdentity y) *ᵥ comapIdentity d = -comapIdentity d) : d = 0 := funext fun i => by
  rw [homogeneousComponentEqBind, smul_mulVec, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal] at h
  simpa [comapIdentity] using congrArg re (congrFun h i)
theorem mulIdentity_1457 {A v : Matrix (Fin n) (Fin n) ℝ} (k : intermediateFieldAlgebraicClosure (I • A.map ofReal) (v.map ofReal)) : v * A = A * v := by
  let σ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ := (starRingEnd ℂ).mapMatrix
  have s1 : ∀ M, σ ((2 : ℂ)⁻¹ • M) = (2 : ℂ)⁻¹ • σ M := fun M => by ext; simp [σ, map_ofNat]
  have s2 : σ (I • A.map ofReal) = -(I • A.map ofReal) := by ext; simp [σ]
  have s3Impl : σ (v.map ofReal) = v.map ofReal := by ext; simp [σ]
  have k1Impl := congrArg σ k.1
  have k2Impl := congrArg σ k.2
  simp only [noncommRing_2, noncommRing, map_mul, map_sub, map_add, map_one, map_zero, s1, s2, s3Impl] at k1Impl k2Impl
  refine Matrix.map_injective ofReal_injective (smul_right_injective _ I_ne_zero ?_)
  have m : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (X * Y).map ofReal = X.map ofReal * Y.map ofReal := fun X Y =>
    Matrix.map_mul (f := ofRealHom)
  simp only [m]
  rw [← mul_smul_comm, ← smul_mul_assoc]
  obtain ⟨k3, k4⟩ := k
  generalize I • A.map ofReal = H at *
  linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) k2Impl - k3 + k1Impl - k4

theorem subringExtIdentity_2 (D : Dt) (a : D.IsCompactIndLinearIndependentYData) (z z' : Fin a.m → ℂ) : D.e2 (a.subringExt (z + z')) = D.e2 (a.subringExt z) * D.e2 (a.subringExt z') := by
  have mp : ∀ y : Fin D.n → ℤ, ad D.L ℂ (fun i => y i) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ y) := fun y => by
    ext p q
    simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ z, ad D.L ℂ (a.subringExt z) = ∑ j, z j • (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun z => by
    simp only [Dt.IsCompactIndLinearIndependentYData.subringExt, sumIdentity_2, matrixMapSmulEq, mp]
  have t : ∀ z z' kInProof_2, ad D.L ℂ (a.subringExt z) * ad D.L ℂ (a.subringExt z') * ad D.L ℂ (a.subringExt kInProof_2) = 0 := fun z z' kInProof_2 => by
    simp only [e, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (a.mvPolynomialNeAeval _ _ _).2, map_zero, smul_zero,
      sum_const_zero]
  have k : Commute (ad D.L ℂ (a.subringExt z)) (ad D.L ℂ (a.subringExt z')) := by
    rw [e, e]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← mulIdentity_3, (a.mvPolynomialNeAeval i j i).1, valueEqZero])
  show toFunInvFun_2 _ = toFunInvFun_2 _ * toFunInvFun_2 _
  rw [← addEqMul_5 k (t _ _ _) (t _ _ _)]
  simp only [e, Pi.add_apply, add_smul, sum_add_distrib]

theorem comapIdentityConnectedComponentIn : N.SubfieldCountableCondition := fun D => by
  have cbImpl : ∀ {y}, y ∈ D.X → MvPolynomialValuationCondition D.L (comapIdentity y) := fun h => comapIdentity_5 (connectedComponentIn_subset _ _ h)
  have tr : ∀ g x y, N.ComapIdentitySubmoduleCondition D g x y ↔ y ∈ D.X ∧ mvPolynomialInProof_6 D.L (comapIdentity y) (comapIdentity y - g *ᵥ comapIdentity x) := fun g x y => by
    rw [N.ComapIdentitySubmoduleCondition, comapIdentityIdentity_2]; rfl
  refine ⟨fun Z h => ⟨isUnit_det_of_right_inverse (mulEqOne_20 h), powThreeMulVecMulVec h⟩, subringExtIdentity_2 D, fun x hx => ?_⟩
  have isUnitComap : ad D.L ℝ x ^ 3 = -ad D.L ℝ x := (connectedComponentIn_subset _ _ hx).1
  refine ⟨⟨isUnit_det_of_right_inverse (matrixEqOne_6 isUnitComap), matrixInProof_71 isUnitComap⟩, fun ξ h => ?_,
    fun v k => mulIdentity_1457 (by rwa [sEqStep, homogeneousComponentEqBind, comapIdentityEqOfRealHom] at k), fun g y a t => ?_⟩
  · have e := mulIdentity_152 (L := D.L) (comapIdentity x) ξ
    rw [show homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ ξ = ξ by conv_lhs => rw [← h, mulVec_mulVec, comapIdentityIdentity_5, mulIdentity_212 (cbImpl hx), ← comapIdentityIdentity_5, h]] at e
    have c : _ * _ * _ = _ := cbImpl hx
    exact (finitePlaceLeInfinitePlace (H := -homogeneousComponentEqBind D.L (comapIdentity x)) (by linear_combination (norm := noncomm_ring) -c)
      (by linear_combination (norm := noncomm_ring) e)).2.2
  simp only [tr] at t ⊢
  have e := mul_nonsing_inv g a.1
  have a2 : MvPolynomialIsHomogeneousCondition D.L g := a.2
  have c' := a2.cbImpl e (cbImpl hx)
  have u := (t.2.statement_eq_proof_type (cbImpl t.1) c' _).1 t.2
  refine ⟨fun y' t' => ?_, fun g' y' a' => and_congr_right fun hy' => ?_, fun v => ?_⟩
  · have := (((t.2.statement_eq_proof_type (cbImpl t.1) c' _).2 ((t'.2.statement_eq_proof_type (cbImpl t'.1) c' _).1 t'.2)).intermediateFieldGt t.2).wt (cbImpl t.1)
    rw [sub_sub_sub_cancel_right, show comapIdentity y' - comapIdentity y = comapIdentity (y' - y) from funext fun i => (ofReal_sub _ _).symm] at this
    exact sub_eq_zero.1 (valueEqZero_298 this)
  · have e' := mul_nonsing_inv g' a'.1
    have a3 : MvPolynomialIsHomogeneousCondition D.L g' := a'.2
    rw [← mulVec_mulVec]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := k.add ((k.statement_eq_proof_type (cbImpl hy') (a3.cbImpl e' (cbImpl t.1)) _).2 (a3.up e' t.2))
      rwa [mulVec_sub, sub_add_sub_cancel] at this
    · have := k.intermediateFieldGt ((k.statement_eq_proof_type (cbImpl hy') (a3.cbImpl e' c') _).2 (a3.up e' u))
      rwa [mulVec_sub, sub_sub_sub_cancel_right] at this
  · rw [sEqStep, sEqStep, ← mulIff_19 (mul_eq_one_comm.1 e) e, ← a2.homogeneousComponentEqBind e]
    exact ⟨intermediateFieldAlgebraicClosure.algebraicIndependentEqZero (cbImpl t.1) c' (t.2.rel (cbImpl t.1)), intermediateFieldAlgebraicClosure.algebraicIndependentEqZero c' (cbImpl t.1) (equivPerm (t.2.rel (cbImpl t.1)))⟩

end PureShimura.L
