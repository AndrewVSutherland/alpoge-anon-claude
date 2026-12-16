import P.IntegralShimuraModels.IntegralAffineCharts.IsUnitIffExistsSubEqIffEqAdd

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix PureShimura.matrixInProof_3
open L (mulVecDotProductEq matrixIdentity_12 matrixIdentity_8 mulIdentity_4)
namespace injectiveNeSubmatrix
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {d M N n : ℕ} {α β β' : FlipCondition D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' x x' : MatrixMvPolynomialCondition D.n ℝ} {u v : ℕ → FlipCondition D.n ℤ}
def r (N : ℕ) : FlipCondition n ℤ →+* FlipCondition n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
def zMod_7 (N : ℕ) (a : MatrixMvPolynomialCondition n ℤ) : MatrixMvPolynomialCondition n (ZMod N) := fun i => a i
theorem expSymIffCastRingHom {A B : FlipCondition n ℤ} : expSym N A B ↔ r N A = r N B :=
  (forall₂_congr fun _ _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans Matrix.ext_iff
theorem subIffZMod {a b : MatrixMvPolynomialCondition n ℤ} : (∀ i, (N : ℤ) ∣ (a - b) i) ↔ zMod_7 N a = zMod_7 N b :=
  (forall_congr' fun _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans funext_iff.symm
theorem submatrixIdentity_7 (A : FlipCondition n ℤ) (a : MatrixMvPolynomialCondition n ℤ) : zMod_7 N (A *ᵥ a) = r N A *ᵥ zMod_7 N a := funext fun i => (Int.castRingHom _).map_mulVec A a i
theorem aEqZero_28 {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h (a.natAbs + 1) (Nat.succ_pos _)) (by rw [Int.natAbs_natCast]; omega)
theorem aEqB_39 {A B : FlipCondition n ℤ} (h : ∀ N, 0 < N → r N A = r N B) : A = B :=
  Matrix.ext fun i j => sub_eq_zero.1 (aEqZero_28 fun N p => expSymIffCastRingHom.2 (h N p) i j)
theorem fderivIdentity (m : C.SrcTgtCoreConditionToRData σ y y' u) : ∃ u', C.SrcTgtCoreConditionToRData σ.symm y' y u' ∧ ∀ N, 0 < N → r N (u' N) * r N (u N) = 1 ∧ r N (u N) * r N (u' N) = 1 :=
  (C.inv _ _ _ _ m).imp fun _ h => ⟨h.1, fun N p => by
    have := expSymIffCastRingHom.1 (h.2 N p)
    rw [map_mul, map_one] at this
    exact ⟨this, mul_eq_one_comm.1 this⟩⟩
theorem aEqB_49 (m : C.SrcTgtCoreConditionToRData σ y y' u) (p : 0 < N) {A B : FlipCondition D.n (ZMod N)} (h : A * r N (u N) = B * r N (u N)) : A = B := by
  obtain ⟨u', -, i⟩ := fderivIdentity m
  rw [← mul_one A, ← (i N p).2, ← mul_assoc, h, mul_assoc, (i N p).2, mul_one]
theorem transitionMapImpl {τ} (m : C.SrcTgtCoreConditionToRData σ y y' u) (m' : C.SrcTgtCoreConditionToRData τ x x' v) (p : 0 < N) (l : M ∣ N) (c : expSym N (u N) (v N)) : expSym M (u M) (v M) :=
  expSym_2 (expSym_10 m p l) (expSym_2 (expSym_4 l c) (isSymmInProof (expSym_10 m' p l)))
theorem mvPolynomialGtBit {e : ℕ} {A A₀ : FlipCondition D.n ℤ} (a : isAlgebraicIff A = (d : ℚ) • α) (a₀ : isAlgebraicIff A₀ = (e : ℚ) • α) : (e : ℤ) • A = (d : ℤ) • A₀ :=
  injectiveInProof_5 (by rw [matrixCastMulEq_4, matrixCastMulEq_4, a, a₀, smul_comm])
variable (m : C.SrcTgtCoreConditionToRData σ y y' u) {A B : FlipCondition D.n ℤ}
include m
theorem existsConstSubgroupZMod (l : SrcSubMembershipConstSrcData u v α β) (a : isAlgebraicIff A = (d : ℚ) • α) : ∃ B, isAlgebraicIff B = (d : ℚ) • β := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  obtain ⟨X, h⟩ := expSymIffAdd.1 (expSymIffCastRingHom.2 (aEqB_49 m p (A := r e ((d : ℤ) • B₀)) (B := r e 0) (by
    rw [← map_mul, smul_mul_assoc, map_zsmul, ← expSymIffCastRingHom.1 (l e p), ← map_zsmul, ← mul_smul_comm, ← mvPolynomialGtBit a a₀, mul_smul_comm, ← map_mul,
      zero_mul]
    exact expSymIffCastRingHom.1 (expSymIffAdd.2 ⟨_, (zero_add _).symm⟩))))
  exact ⟨X, overEqLift (K := ℚ) p (by rw [← matrixCastMulEq_4, ← zero_add ((e : ℤ) • X), ← h, matrixCastMulEq_4, show isAlgebraicIff B₀ = _ from b₀, smul_comm])⟩
theorem mulIdentity_456 (m' : C.SrcTgtCoreConditionToRData σ x x' v) (l : SrcSubMembershipConstSrcData u v α β) (a : isAlgebraicIff A = (d : ℚ) • α) (b : isAlgebraicIff B = (d : ℚ) • β) (M : ℕ) (q : 0 < M) :
    r M (v M) * r M A = r M B * r M (u M) := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  have t := mul_pos q p
  have k : expSym (M * e) ((e : ℤ) • (v (M * e) * A)) ((e : ℤ) • (B * u (M * e))) := expSymIffCastRingHom.2 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, mvPolynomialGtBit a a₀, mvPolynomialGtBit b b₀, mul_smul_comm, smul_mul_assoc, map_zsmul, map_zsmul, expSymIffCastRingHom.1 (l _ t)])
  rw [expSymIffCastRingHom.1 (expSym_10 m t (dvd_mul_right M e)), expSymIffCastRingHom.1 (expSym_10 m' t (dvd_mul_right M e)), ← map_mul, ← map_mul]
  refine expSymIffCastRingHom.1 fun i j => Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 p.ne') ?_
  have := k i j
  rwa [← smul_sub, Nat.cast_mul, mul_comm] at this
theorem existsExpSym_4 (fn : YUCondition) (h : DenEqvCondition D D d α) (m' : C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) x' v) : ∃ β, DenEqvCondition D D d β ∧ SrcSubMembershipConstSrcData u v α β ∧ x' = algebraicIndependentEqZero β y' := by
  obtain ⟨p, -, -, hi, ⟨A, a⟩, A', a'⟩ := addIff_2.1 h
  obtain ⟨β, b1Impl, l, e⟩ := fn D D C C σ α y y' x' u v h.2.1 m m'
  obtain ⟨β', b2Impl, l', -⟩ := fn D D C C σ α⁻¹ _ x' y' v u hi m' (show C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α⁻¹ (algebraicIndependentEqZero α y)) y' u by rwa [← mulIdentity_6, mulEqOne_2 h, adjoinIff])
  obtain ⟨B, b⟩ := existsConstSubgroupZMod m l a
  obtain ⟨B', b'⟩ := existsConstSubgroupZMod m' l' a'
  have k : A' * A = (d : ℤ) • (d : ℤ) • 1 := injectiveInProof_5 (by rw [mulIdentity_7, matrixCastMulEq_4, matrixCastMulEq_4, a, a', smul_mul_assoc, mul_smul_comm, mulEqOne_2 h, matrixEqOne_5])
  have i : β' * β = 1 := overEqLift (K := ℚ) p (overEqLift (K := ℚ) p (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← b, ← b', ← mulIdentity_7, ← matrixEqOne_5, ← matrixCastMulEq_4, ← matrixCastMulEq_4]
    refine congrArg _ (aEqB_39 fun N q => aEqB_49 m q ?_)
    rw [map_mul, mul_assoc, ← mulIdentity_456 m m' l a b N q, ← mul_assoc, ← mulIdentity_456 m' m l' a' b' N q, mul_assoc, ← map_mul, k]
    simp only [map_zsmul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]))
  exact ⟨β, ⟨p, b1Impl, β', b2Impl, i, mul_eq_one_comm.1 i, fun i j => ⟨isIntegralIffPolynomial.2 ⟨B, b⟩ i j, isIntegralIffPolynomial.2 ⟨B', b'⟩ j i⟩⟩, l, e⟩
omit m
theorem existsValuationSubringAlgebraMap (h : DenEqvCondition D D d α) {a : MatrixMvPolynomialCondition D.n ℚ} (c : ∀ x ∈ D.X, AdelicGaloisAction.HdImpl D x a) : ∀ x ∈ D.X, AdelicGaloisAction.HdImpl D x (α *ᵥ a) := fun x m => by
  have e : x = matrixInProof_4 α *ᵥ algebraicIndependentEqZero α⁻¹ x := show x = algebraicIndependentEqZero α (algebraicIndependentEqZero α⁻¹ x) by rw [← mulIdentity_6, mulEqOne_3 h, adjoinIff]
  have k := c _ (memPtsSubMembershipMem (addIff h) m)
  rw [AdelicGaloisAction.HdImpl, mulVecDotProductEq, matrixIdentity_12, neg_eq_zero] at k ⊢
  rw [e, mulVec_mulVec, ← mulIdentity_4, ← h.2.1.1, mulIdentity_4, ← mulVec_mulVec, k, mulVec_zero]
theorem subgroupZMod_83 (c : ℚ) {a : MatrixMvPolynomialCondition D.n ℚ} (h : AdelicGaloisAction.HdImpl D x a) : AdelicGaloisAction.HdImpl D x (c • a) := by
  rw [AdelicGaloisAction.HdImpl, show isAdicCompleteIdeal (c • a) = (c : ℝ) • isAdicCompleteIdeal a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, h, smul_zero]
theorem castInProof (A : FlipCondition n ℤ) (a : MatrixMvPolynomialCondition n ℤ) : zeroLocusGt (A *ᵥ a) = isAlgebraicIff A *ᵥ zeroLocusGt a := funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem den {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℚ) : ∃ e : ℕ, 0 < e ∧ ∃ A : Matrix ι κ ℤ, ∀ i j, (A i j : ℚ) = e * a i j :=
  ⟨a.den, Nat.pos_of_ne_zero a.den_ne_zero, a.num, fun i j => by
    rw [← a.num_div_den i j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 a.den_ne_zero)]⟩
end injectiveNeSubmatrix
open injectiveNeSubmatrix
theorem matrixEqExp (fn : YUCondition) : PtsCardCarrierCondition := fun D C σ d α y y' u h m => by
  obtain ⟨A, a⟩ := (addIff_2.1 h).2.2.2.2.1
  refine ⟨fun _ _ => existsExpSym_4 m fn h, fun y'' y₁ v β m' l => ?_, fun β A B w M h' a b l c3Impl c => ?_⟩
  · obtain ⟨B, b⟩ := existsConstSubgroupZMod m l a
    have k := mulIdentity_456 m m' l a b
    refine ⟨fun β' l' => ?_, fun x c => ?_, fun p j M e _ q c c' => ?_, fun A B a b M q => expSymIffCastRingHom.2 (by
      rw [map_mul, map_mul, mulIdentity_456 m m' l a b M q])⟩
    · obtain ⟨B', b'⟩ := existsConstSubgroupZMod m l' a
      exact overEqLift (K := ℚ) h.1 (by rw [← b, ← b', aEqB_39 fun N q => aEqB_49 m q ((k N q).symm.trans (mulIdentity_456 m m' l' a b' N q))])
    · obtain ⟨e, p, X, hx⟩ := den (of fun _ : Unit => x)
      have hx : zeroLocusGt (X ()) = (e : ℚ) • x := funext (hx ())
      have : B *ᵥ X () = A *ᵥ X () := funext fun i => sub_eq_zero.1 (aEqZero_28 fun N q => subIffZMod.2 ?_ i)
      · refine overEqLift (K := ℚ) p (overEqLift (K := ℚ) h.1 ?_)
        rw [← mulVec_smul β, ← mulVec_smul α, ← smul_mulVec, ← smul_mulVec, ← hx, ← a, ← b, ← castInProof, ← castInProof, this]
      have k1Impl := subIffZMod.1 (((C.wf _ _ _ _ m).2.2.2.2 N q (X ())).2 fun z t => hx ▸ subgroupZMod_83 e (c z t))
      have k2Impl := subIffZMod.1 (((C.wf _ _ _ _ m').2.2.2.2 N q (A *ᵥ X ())).2 fun z t => by
        rw [castInProof, a, hx, smul_mulVec, mulVec_smul]
        exact subgroupZMod_83 _ (subgroupZMod_83 _ (existsValuationSubringAlgebraMap h c z t)))
      rw [← k2Impl, submatrixIdentity_7, submatrixIdentity_7, submatrixIdentity_7, mulVec_mulVec, k N q, ← mulVec_mulVec, ← submatrixIdentity_7 (u N), k1Impl]
    · have := k M q
      rw [expSymIffCastRingHom.1 c, expSymIffCastRingHom.1 c', map_one, one_mul, mul_one] at this
      obtain ⟨X, t⟩ := expSymIffAdd.1 (expSymIffCastRingHom.2 this.symm)
      exact ⟨j, X, by rw [← Nat.cast_pow, ← e, smul_sub, ← a, ← b, t, addIdentity_75, matrixCastMulEq_4, add_sub_cancel_left]⟩
  · obtain ⟨x', v, m', -⟩ := existsExpSym m three_pos dvd_rfl (memPtsSubMembershipMem h (C.wf _ _ _ _ m).1)
    obtain ⟨β₁, h₁, l₁, rfl⟩ := existsExpSym_4 m fn h m'
    obtain ⟨B₁, b₁⟩ := existsConstSubgroupZMod m l₁ a
    obtain ⟨v', mv, i⟩ := fderivIdentity m'
    have t := mul_pos l.1 (pow_pos h.1 2)
    obtain ⟨G, g, cG⟩ := adjoinRootMaximalIdeal (M := M) (W := w * v' (M * d ^ 2)) h₁ b b₁ (expSymIffCastRingHom.2 (aEqB_49 m t (by
      rw [← map_mul, ← expSymIffCastRingHom.1 c, map_mul, map_mul, map_mul, mul_assoc, ← mulIdentity_456 m m' l₁ a b₁ _ t, mul_assoc, ← mul_assoc (r _ (v' _)),
        (i _ t).1, one_mul])))
    obtain ⟨γ, continuousLinearMapInProof, rfl⟩ := ratLog (M := 3) (mulApplyOfRealAdd h' (addIff h₁)) g (expSym_2 (expSym_4 l.2 cG) (one_mul (1 : FlipCondition D.n ℤ) ▸ expSym_8 c3Impl
      (expSym_2 (isSymmInProof (expSym_10 mv t (l.2.mul_right _))) (C.wf _ _ _ _ mv).2.2.1)))
    have e : isAlgebraicIff γ.1 * β₁ = β := by rw [g, mul_assoc, mulEqOne_2 h₁, mul_one]
    refine ⟨fun N => γ.1 * v N, ?_, ⟨d, A, B, h.1, a, b, fun N q => expSymIffCastRingHom.2 ?_⟩, expSymIffCastRingHom.2 ?_⟩
    · rw [← e, mulIdentity_6, arithmeticActionMulIdentity]
      exact arithmeticActionGtMul_2 m' continuousLinearMapInProof
    · rw [map_mul, map_mul, mul_assoc, mulIdentity_456 m m' l₁ a b₁ N q, ← mul_assoc, ← map_mul, ← map_mul,
        show γ.1 * B₁ = B from injectiveInProof_5 (by rw [mulIdentity_7, b₁, b, mul_smul_comm, e])]
    · rw [map_mul, expSymIffCastRingHom.1 cG, map_mul, ← expSymIffCastRingHom.1 (expSym_10 mv t (dvd_mul_right _ _)), mul_assoc, (i M l.1).1, mul_one]
end PureShimura.IntegralAffineCharts
