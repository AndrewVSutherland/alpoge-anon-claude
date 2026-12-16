module
public import P.EllipticGaloisImages.TorsionQExpansions.StatementEqProofType

@[expose] public section

open Corollaries UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace LargeGaloisImage.H
variable {P Q : frameInProof} {σ ρ : ℂ ≃+* ℂ} {p N : ℕ} {O : ValuationSubring ℂ} {X Y Z : subringInProof_33} {τ : ℍ}

theorem nIdentity_9 (hp : p.Prime) {a n : ℕ} (h : X.det = (p ^ a * n : ℕ)) (hn : ¬p ∣ n) : ringHomEqSupport p X = n := by
  rw [ringHomEqSupport, h, Int.natAbs_natCast, Nat.ordCompl_pow_mul_of_not_dvd a hp hn]

theorem intermediateFieldIdentity_4 (p : ℕ) (h : 0 < X.det) : X.det = (p ^ X.det.natAbs.factorization p * ringHomEqSupport p X : ℕ) := by
  rw [ringHomEqSupport, Nat.ordProj_mul_ordCompl_eq_self, Int.natAbs_of_nonneg h.le]

theorem starIdentity (hp : p.Prime) (c : CardFilterCondition p τ) {t : Fin 3 → ℍ} (ht : ∀ k, ∃ σ : ℂ ≃+* ℂ, σ (modularFormDiscriminant τ) = modularFormDiscriminant (t k))
    (a : SubgroupCondition X) (b : SubgroupCondition Y) (hX : NullCondition X (t 0) (t 1)) (hY : NullCondition Y (t 1) (t 2)) (e : Y.det = X.det)
    (k : ¬(p : ℤ) ∣ X.det ∨ ¬(p : ℤ) ^ 2 ∣ X.det ∧ polynomialIdentity p (Y * X) = 0) :
    ∃ g : SL(2, ℤ), Y * X = X.det • g.1 ∧ t 2 = g • t 0 := by
  have m := nullCondition_3 hY hX
  obtain ⟨l, Z, analyticAtInProof, pr, z⟩ := coeffEqOne m.1.ne'
  have hZImpl := (nullConditionIff analyticAtInProof).1 (z ▸ m)
  have d := congrArg det z
  rw [det_mul, e, det_smul, Fintype.card_fin] at d
  have q := (c t X Y Z ht a b pr hX hY hZImpl).2
  rw [show ringHomEqSupport p Y = ringHomEqSupport p X by rw [ringHomEqSupport, ringHomEqSupport, e], Nat.gcd_self, sq, mul_eq_right₀ (mul_self_ne_zero.2
    (show ringHomEqSupport p X ≠ 0 from (Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 hX.1.ne')).ne'))] at q
  have pi := Nat.prime_iff_prime_int.1 hp
  have z1Impl : Z.det = 1 := by
    have f := intermediateFieldIdentity_4 p hZImpl.1
    rw [q, mul_one] at f
    by_contra n
    have natDegreeBound : (p : ℤ) ∣ Z.det := f ▸ Int.natCast_dvd_natCast.2 (dvd_pow_self p fun z => n (by simpa [z] using f))
    have derivationRatFunc_2 := (pi.dvd_or_dvd (d ▸ natDegreeBound.mul_left _)).elim id id
    obtain ⟨k1Impl, k2Impl⟩ := k.resolve_left (not_not.2 derivationRatFunc_2)
    have := Fact.mk hp
    rw [z, polynomialIdentityEqResidue, smul_eq_zero] at k2Impl
    rcases k2Impl with k2Impl | k2Impl
    · obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 k2Impl
      obtain ⟨x, hx⟩ := derivationRatFunc_2
      rw [hx] at d k1Impl
      have : x * x = l ^ 2 * Z.det := mul_left_cancel₀ (pow_ne_zero 2 pi.ne_zero) (by linear_combination d)
      exact k1Impl (sq (p : ℤ) ▸ mul_dvd_mul_left _ ((pi.dvd_or_dvd (this ▸ natDegreeBound.mul_left _)).elim id id))
    · exact pi.not_unit (pr p (Z.map (· / (p : ℤ))) (Matrix.ext fun i j => (Int.mul_ediv_cancel'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (congrFun k2Impl i) j))).symm))
  rw [z1Impl, mul_one, sq] at d
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g.1 = Z := ⟨⟨Z, z1Impl⟩, rfl⟩
  have := upperHalfPlaneMulLeftCancelEq hZImpl (nullCondition_4 g _)
  rcases mul_self_eq_mul_self_iff.1 d with d | d
  · exact ⟨g, d ▸ z, this⟩
  · exact ⟨-g, by rw [d, z, SpecialLinearGroup.coe_neg, neg_smul_neg], by rwa [ModularGroup.SL_neg_smul]⟩

theorem pNeNatDegree_2 (n : 1 < N) {M : matrixZMod_2 N} (h : ValuationSubmonoidCondition σ P Q N M) {g : SL(2, ℤ)} (e : Q.τ = g • τ) :
    ∃ R : frameInProof, R.τ = τ ∧ R.c₄ = Q.c₄ ∧ R.c₆ = Q.c₆ ∧ ∀ N M, 1 < N → ValuationSubmonoidCondition σ P Q N M → ValuationSubmonoidCondition σ P R N (polynomialIdentity N g.1.adjugate * M) := by
  obtain ⟨R, a, b⟩ := existsAlgebraMapRange g⁻¹ Q
  exact ⟨R, by rw [a, e, inv_smul_smul], (b N n).1.symm, (b N n).2.1.symm, fun N M n h => detMulMulVecMulVec_2 h (b N n)⟩

variable (S : SubmoduleLiftCondition) (C : ClosedConditionDimCondition_2) (I : FrameSubringCondition) (hp : p.Prime) (c : CardFilterCondition p P.τ) (cm : WithoutComplexMultiplicationImpl P.τ) (pr : SubgroupCondition X)
  (hX : NullCondition X P.τ Q.τ) (d : ¬(p : ℤ) ∣ X.det)
include C I hp c cm pr hX d

theorem isPullbackSpec_2 (h4 : σ P.c₄ = Q.c₄) (h6Impl : σ P.c₆ = Q.c₆) : ∃ R : frameInProof, R.τ = P.τ ∧ ∀ N M, 1 < N → IsUnit (X.det : ZMod N) →
    ValuationSubmonoidCondition σ P Q N M → ∃ B, ValuationSubmonoidCondition (σ.trans σ) P R N B ∧ ((polynomialIdentity N X.adjugate * M) ^ 2 = (X.det : ZMod N) • B ∨
      (polynomialIdentity N X.adjugate * M) ^ 2 = -((X.det : ZMod N) • B)) := by
  obtain ⟨Q', q4Impl, q6⟩ := (C σ Q).1
  have j : σ (modularFormDiscriminant P.τ) = modularFormDiscriminant Q.τ := by rw [algebraMapEqLam, algebraMapEqLam, map_pow, h4]
  have j' : σ (modularFormDiscriminant Q.τ) = modularFormDiscriminant Q'.τ := by rw [algebraMapEqLam, algebraMapEqLam, map_pow, q4Impl]
  obtain ⟨Y, hY, e, pYImpl, k⟩ := I σ P Q Q Q' X cm hX j j'
  obtain ⟨g, g1, g2⟩ := starIdentity hp c (t := ![P.τ, Q.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨.refl _, rfl⟩,
    Fin.forall_fin_two.2 ⟨⟨σ, j⟩, σ.trans σ, (congrArg σ j).trans j'⟩⟩) pr (pYImpl pr) hX hY e (.inl d)
  obtain ⟨R, a, b⟩ := existsAlgebraMapRange g⁻¹ Q'
  refine ⟨R, by rw [a, show Q'.τ = g • P.τ from g2, inv_smul_smul], fun N M n u h => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨M', h', -⟩ := ((C σ Q).2 Q' ((C σ P).2 Q cm h4 h6Impl).1 q4Impl q6).2 N n
  refine ⟨polynomialIdentity N (g⁻¹).1 * (M' * M), (detMulMulVecMulVec_2 (detMulMulVecMulVec_2 h h') (b N n) :), ?_⟩
  have a1 : (polynomialIdentity N X).adjugate * (polynomialIdentity N Y).adjugate = (X.det : ZMod N) • polynomialIdentity N (g⁻¹).1 := by
    rw [← adjugate_mul_distrib, ← polynomialIdentityIdentity, g1, polynomialIdentityEqResidue, adjugate_smul, ← polynomialIdentityIdentity_9]; simp
  have a2 : (X.det : ZMod N) • (polynomialIdentity N X.adjugate * M) ^ 2 =
      (X.det : ZMod N) • (polynomialIdentity N (g⁻¹).1 * (polynomialIdentity N Y * M) * (polynomialIdentity N X).adjugate * M) := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← a1, mul_assoc _ _ (_ * M), ← mul_assoc _ _ M,
      adjugate_mul, polynomialIdentityEqDet, e, polynomialIdentityIdentity_9, sq]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
  rw [u.smul_left_cancel] at a2
  refine (k N M M' n h h').imp (fun k => ?_) fun k => ?_ <;>
    simp only [a2, k, mul_neg, neg_mul, mul_assoc, ← mul_assoc (polynomialIdentity N X), mul_adjugate, polynomialIdentityEqDet, smul_mul_assoc,
      mul_smul_comm, one_mul]

include S

theorem adjugateEqDet [Fact p.Prime] {q : ℕ} [Fact q.Prime] (q2Impl : (2 : ZMod q) ≠ 0) (p2 : (2 : ZMod p) ≠ 0)
    (hq : X.det = 1 ∨ ¬IsSquare (X.det : ZMod q)) (o : (6 * (p * q : ℕ) : ℂ)⁻¹ ∈ O) (op : (6 * p : ℂ)⁻¹ ∈ O)
    (co : P.c₄ ∈ O) {M : matrixZMod_2 p} {M' : matrixZMod_2 (p * q)} (h : ValuationSubmonoidCondition σ P Q p M) (h' : ValuationSubmonoidCondition σ P Q _ M') (m : M'.det = 1)
    (i1Impl : NonunitsCondition O σ P p) (i2Impl : NonunitsCondition O (σ.trans σ) P p) (i3Impl : NonunitsCondition O (σ.trans σ) P (p * q))
    (ne : (Q.c₄, Q.c₆) ≠ (P.c₄, P.c₆)) :
    (polynomialIdentity p X.adjugate * M) ^ 24 = (X.det : ZMod p) ^ 12 • 1 ∧ ∀ k : ZMod p, polynomialIdentity p X.adjugate * M ≠ k • 1 := by
  have p1 := hp.one_lt
  have q0 := (Fact.out : q.Prime)
  have n1 : 1 < p * q := one_lt_mul'' p1 q0.one_lt
  have u : (X.det : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 d
  obtain ⟨R, r, k⟩ := isPullbackSpec_2 C I hp c cm pr hX d h.1 h.2.1
  obtain ⟨B, b1Impl, b2Impl⟩ := k p M p1 u.isUnit h
  obtain ⟨s1, s2⟩ := statement_eq_proof_type S p1 op co r b1Impl i2Impl
  have mm := outPrimeEq_3 S p1 h (zModCastHom_2 hp.pos q0.pos h')
  have minpolyIdentity : M.det = 1 := by
    have := (ZMod.castHom (dvd_mul_right p q) (ZMod p)).map_det M'
    rw [m, map_one] at this
    rcases mm with e | e <;> rw [e] <;> simpa [det_neg] using this.symm
  refine ⟨?_, fun t e => ?_⟩
  · have : B ^ 12 = 1 := by rw [show 12 = 6 * 2 from rfl, pow_mul]; rcases s1 with e | e <;> simp [e]
    rw [show 24 = 2 * 12 from rfl, pow_mul]
    rcases b2Impl with e | e <;> simp only [e, Even.neg_pow (n := 12) (by decide), smul_pow, this]
  have t2 : (X.det : ZMod p) = t ^ 2 := by simpa [polynomialIdentityIdentity_9, polynomialIdentityEqDet, minpolyIdentity, det_adjugate] using congrArg det e
  rcases hq with hq | hq
  · obtain ⟨R, a, b, f, g⟩ := pNeNatDegree_2 p1 h (upperHalfPlaneMulLeftCancelEq hX (nullCondition_4 ⟨X, hq⟩ _))
    rw [hq, Int.cast_one, eq_comm, sq_eq_one_iff] at t2
    obtain rfl := (statement_eq_proof_type S p1 op co a (g p M p1 h) i1Impl).2.2 (t2.imp (fun t => e.trans (by simp [t]))
      fun t => e.trans (by simp [t]))
    exact ne (Prod.ext b.symm f.symm)
  have e2 : (polynomialIdentity p X.adjugate * M) ^ 2 = (X.det : ZMod p) • 1 := by rw [e, smul_pow, one_pow, t2]
  obtain rfl := s2.2 (b2Impl.imp (fun b => (smul_right_injective _ u (e2.symm.trans b)).symm) fun b =>
    neg_eq_iff_eq_neg.1 (smul_right_injective _ u ((smul_neg _ _).trans (b.symm.trans e2))))
  have submoduleEqM : (X.det : ZMod q) ≠ 0 := fun z => hq (z ▸ IsSquare.zero)
  obtain ⟨B', c1, c2⟩ := k _ M' n1 ((ZMod.coe_int_isUnit_iff_isCoprime _ _).2 (by
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 d).mul_left
      ((Nat.prime_iff_prime_int.1 q0).coprime_iff_not_dvd.2 (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 submoduleEqM)))) h'
  have c3Impl := (statement_eq_proof_type S n1 o co rfl c1 i3Impl).2.1 rfl
  have mp : ∀ {r : ℕ} (f : ZMod (p * q) →+* ZMod r) (s : ℤ), (polynomialIdentity _ X.adjugate * M') ^ 2 = (s : ZMod (p * q)) • 1 →
      (polynomialIdentity r X.adjugate * M'.map f) ^ 2 = (s : ZMod r) • 1 := fun f s e => by
    have := congrArg f.mapMatrix e
    rw [map_pow, map_mul, Int.cast_smul_eq_zsmul, map_zsmul, map_one] at this
    rw [Int.cast_smul_eq_zsmul, ← this]
    congr 2; ext; simp
  have : (polynomialIdentity _ X.adjugate * M') ^ 2 = (X.det : ZMod (p * q)) • 1 ∨
      (polynomialIdentity _ X.adjugate * M') ^ 2 = ((-X.det : ℤ) : ZMod (p * q)) • 1 := by
    rcases c2 with a | a <;> rcases c3Impl with b | b <;> simp [a, b]
  rcases this with a | a
  · have a1 := mp (ZMod.castHom (dvd_mul_left q p) (ZMod q)) _ a
    have a2 : (polynomialIdentity q X.adjugate * M'.map (ZMod.castHom (dvd_mul_left q p) (ZMod q))).det = X.det := by
      have := (ZMod.castHom (dvd_mul_left q p) (ZMod q)).map_det M'
      rw [m, map_one, RingHom.mapMatrix_apply] at this
      simp [polynomialIdentityIdentity_9, polynomialIdentityEqDet, ← this, det_adjugate]
    generalize polynomialIdentity q X.adjugate * _ = A at a1 a2
    rw [det_fin_two] at a2
    simp [sq, existsNeZeroInjective, mul_apply] at a1
    exact hq ⟨(A 0 0 + A 1 1) / 2, by field_simp; linear_combination -a1.1 - a1.2.2.2 - 2 * a2⟩
  · have a1 := mp (ZMod.castHom (dvd_mul_right p q) (ZMod p)) _ a
    have : (X.det : ZMod p) • (1 : matrixZMod_2 p) = ((-X.det : ℤ) : ZMod p) • 1 := by
      rw [← a1, ← e2]; rcases mm with e | e <;> simp [e]
    have := (existsNeZeroInjective.1 this).1
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Int.cast_neg] at this
    exact mul_ne_zero p2 u (by linear_combination this)

end LargeGaloisImage.H
