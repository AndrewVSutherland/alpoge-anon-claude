module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.SubmoduleEquivMapOfInjective
public import P.EllipticGaloisImages.TorsionQExpansions.CardCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairNeZero

@[expose] public section

open Corollaries UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace LargeGaloisImage.D
open H
variable {X Y B : subringInProof_33} {s t s' t' : ℍ} {σ : ℂ ≃+* ℂ}

theorem fieldIdentity (t : ℍ) : ∃ P : frameInProof, P.τ = t :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (periodPair_5 t) (n := 6) (by norm_num); ⟨⟨t, u, h⟩, rfl⟩

theorem powIdentity_1129 (P : frameInProof) : P.c₄ ^ 3 = modularFormDiscriminant P.τ := by
  rw [← powNeZeroMulNeZero, periodPair_7, ← P.metricStrictBound, frameInProof.c₄]; ring

theorem powEqSub_3 (P : frameInProof) : P.c₆ ^ 2 = modularFormDiscriminant P.τ - 1728 := by
  have := periodPairNeZero P.τ
  rw [← powNeZeroMulNeZero, periodPair_7, frameInProof.c₆, div_pow, ← pow_mul, P.metricStrictBound, div_sub' this]
  rw [periodPair_5]; ring

theorem pNeNatDegree {a b : ℂ} {n : ℕ} (h : a ^ (n + 1) = b ^ (n + 1)) : ∃ w, w ^ (n + 1) = 1 ∧ a = b / w := by
  rcases eq_or_ne a 0 with rfl | z
  · exact ⟨1, by simp, by simp [pow_eq_zero_iff n.succ_ne_zero |>.1 (h.symm.trans (by simp))]⟩
  have z' := pow_ne_zero (n + 1) z
  have : b ≠ 0 := fun e => z' (by simp [h, e])
  exact ⟨b / a, by rw [div_pow, ← h, div_self z'], by field_simp⟩

theorem mulEqCard (P : frameInProof) (h : σ (modularFormDiscriminant P.τ) = modularFormDiscriminant t) : ∃ Q : frameInProof, Q.τ = t ∧ σ P.c₄ = Q.c₄ ∧ σ P.c₆ = Q.c₆ := by
  obtain ⟨Q, rfl⟩ := fieldIdentity t
  obtain ⟨w, w1Impl, w2Impl⟩ := pNeNatDegree (n := 2) (a := σ P.c₄) (b := Q.c₄) (by rw [← map_pow, powIdentity_1129, powIdentity_1129, h])
  obtain ⟨e, e1, e2⟩ := pNeNatDegree (n := 1) (a := σ P.c₆) (b := Q.c₆) (by
    rw [← map_pow, powEqSub_3, powEqSub_3, map_sub, h, map_ofNat])
  refine ⟨⟨Q.τ, Q.u * (e * w ^ 2), ?_⟩, rfl, w2Impl.trans ?_, e2.trans ?_⟩
  · rw [← Q.metricStrictBound]; grind
  · rw [frameInProof.c₄, frameInProof.c₄, div_div]; grind
  · rw [frameInProof.c₆, frameInProof.c₆, div_div]; grind

theorem evalDistinct (s : ℍ) (h : 0 < X.det) : ∃ t, NullCondition X s t := by
  have z : (X 1 0 : ℂ) * s + X 1 1 ≠ 0 := fun z => by
    have a : X 1 0 = 0 := by simpa [s.im_ne_zero] using congrArg Complex.im z
    have b : X 1 1 = 0 := by simpa [a] using z
    simp [det_fin_two, a, b] at h
  refine ⟨⟨(X 0 0 * s + X 0 1) / (X 1 0 * s + X 1 1), ?_⟩, h, (mul_div_cancel₀ _ z).symm⟩
  rw [Complex.div_im, ← sub_div]
  refine div_pos ((mul_pos (Int.cast_pos.2 h : (0 : ℝ) < _) s.im_pos).trans_eq ?_) (Complex.normSq_pos.2 z)
  simp [det_fin_two]; ring

theorem algebraMapEqLam (h : NullCondition X s t) (e : X.det = 1) : modularFormDiscriminant s = modularFormDiscriminant t :=
  (surjectiveInProof.2 _ _).2 ⟨⟨X, e⟩, upperHalfPlaneMulLeftCancelEq (NcardVolumeCondition.nullConditionMatrix_2 ⟨X, e⟩ s) h⟩

theorem _root_.Corollaries.NullCondition.aevalIdentity_5 (h : NullCondition X t t') (h' : NullCondition Y s t) : NullCondition (X * Y) s t' :=
  NcardVolumeCondition.NullCondition.mul h h'

theorem detIdentity_64 (k : ℤ) (X : subringInProof_33) : (k • X).det = k ^ 2 * X.det := by rw [det_smul, Fintype.card_fin]

theorem singleInProof_5 (s : ℍ) : NullCondition 1 s s := ⟨by simp, by simp⟩

theorem withoutComplexMultiplication_2 (c : WithoutComplexMultiplicationImpl s) (h : NullCondition X s t) : WithoutComplexMultiplicationImpl t := fun Y y => by
  obtain ⟨k, e⟩ := c _ ((nullConditionAdjugate h).aevalIdentity_5 (y.aevalIdentity_5 h))
  have e2 : X.det ^ 2 • Y = (X.det * k) • (1 : subringInProof_33) := by
    have := congrArg (fun Z => X * Z * X.adjugate) e
    simp only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul] at this
    rw [sq, this, mul_comm]
  have d := pow_ne_zero 2 h.1.ne'
  have a := congrFun (congrFun e2 0) 0
  exact ⟨Y 0 0, smul_right_injective _ d (by
    simp only [Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one] at a
    simp only [e2, smul_smul, a])⟩

theorem yEqDet (c : WithoutComplexMultiplicationImpl s) (pr : SubgroupCondition X) (h : NullCondition X s t) (h' : NullCondition Y s t) :
    ∃ k : ℤ, Y = k • X ∧ Y.det = k ^ 2 * X.det :=
  let ⟨k, _, e⟩ := kDistinct c pr h h'; ⟨k, e, e ▸ detIdentity_64 _ _⟩

theorem matrixDvdDelta (c : WithoutComplexMultiplicationImpl s) (pr : SubgroupCondition X) (h : NullCondition X s t) (h' : NullCondition Y s t) : X.det ∣ Y.det :=
  let ⟨_, _, e⟩ := yEqDet c pr h h'; e ▸ dvd_mul_left _ _

theorem iccBound (c : WithoutComplexMultiplicationImpl s) (pr : SubgroupCondition X) (h : NullCondition X s t) (h' : NullCondition Y s t) (d : Y.det = X.det) :
    Y = X ∨ Y = -X := by
  obtain ⟨k, e, f⟩ := yEqDet c pr h h'
  rw [d, eq_comm, mul_eq_right₀ h.1.ne', sq_eq_one_iff] at f
  exact f.imp (by simp [e, ·]) (by simp [e, ·])

theorem existsSubgroupConditionNullCondition (h : NullCondition X s t) : ∃ Y, SubgroupCondition Y ∧ NullCondition Y s t := by
  obtain ⟨k, Y, a, b, rfl⟩ := coeffEqOne h.1.ne'
  exact ⟨Y, b, (nullConditionIff a).1 h⟩

theorem adjugateEqA {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate.adjugate = A := by
  simp [adjugate_adjugate']

theorem adjugateEqDet_2 : X.adjugate.det = X.det := by simp [det_adjugate]

theorem subgroupConditionAdjugate (h : SubgroupCondition X) : SubgroupCondition X.adjugate := fun k Y e =>
  h k Y.adjugate (by rw [← adjugateEqA X, e, adjugate_smul]; simp)

theorem subgroupCondition_2 (h : Squarefree X.det) : SubgroupCondition X := fun k Y e => h k ⟨Y.det, by rw [e, detIdentity_64, sq]⟩

theorem withoutComplexMultiplication (hC : ClosedConditionDimCondition_2) (c : WithoutComplexMultiplicationImpl s) (h : σ (modularFormDiscriminant s) = modularFormDiscriminant t) : WithoutComplexMultiplicationImpl t := by
  obtain ⟨P, rfl⟩ := fieldIdentity s
  obtain ⟨Q, rfl, a, b⟩ := mulEqCard P h
  exact ((hC σ P).2 Q c a b).1

theorem move (hI : FrameSubringCondition) (c : WithoutComplexMultiplicationImpl s) (h : NullCondition X s t) (a : σ (modularFormDiscriminant s) = modularFormDiscriminant s') (b : σ (modularFormDiscriminant t) = modularFormDiscriminant t') :
    ∃ Y, NullCondition Y s' t' ∧ Y.det = X.det ∧ (SubgroupCondition X → SubgroupCondition Y) := by
  obtain ⟨P, rfl⟩ := fieldIdentity s
  obtain ⟨Q, rfl⟩ := fieldIdentity t
  obtain ⟨P', rfl⟩ := fieldIdentity s'
  obtain ⟨Q', rfl⟩ := fieldIdentity t'
  exact (hI σ P Q P' Q' X c h a b).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem powIdentityMapPowEq {P P' : frameInProof} {N : ℕ} {M : matrixZMod_2 N} (h : ValuationSubmonoidCondition σ P P' N M) : σ (modularFormDiscriminant P.τ) = modularFormDiscriminant P'.τ := by
  rw [← powIdentity_1129, map_pow, h.1, powIdentity_1129]

variable {l : ℕ} [Fact l.Prime]

theorem statement_eq_proof_type {A U V : matrixZMod_2 l} (a : A ≠ 0) (u : U * A = 0) (v : V * A = 0) : U * V.adjugate = 0 := by
  obtain ⟨i, j, n⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! z
    exact a (ext z)
  have u0 := congrFun (congrFun u 0) j
  have u1 := congrFun (congrFun u 1) j
  have v0 := congrFun (congrFun v 0) j
  have v1 := congrFun (congrFun v 1) j
  simp only [mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at u0 u1 v0 v1
  ext x y
  refine (mul_eq_zero_iff_left n).1 ?_
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [adjugate_fin_two, mul_apply, -mul_eq_zero] <;> grind

theorem polynomialIdentityEqZero : polynomialIdentity l X = 0 ↔ ∃ W, X = (l : ℤ) • W :=
  ⟨fun h => ⟨fun i j => X i j / l, ext fun i j => (Int.mul_ediv_cancel'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun (congrFun h i) j))).symm⟩,
    by rintro ⟨W, rfl⟩; rw [polynomialIdentityEqResidue]; simp⟩

theorem mvPolynomialPolynomial (l : ℕ) [h : Fact l.Prime] : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 h.out

theorem zeroDivNormZeroNe (h : SubgroupCondition X) : polynomialIdentity l X ≠ 0 := fun z => let ⟨W, e⟩ := polynomialIdentityEqZero.1 z; (mvPolynomialPolynomial l).not_isUnit (h _ W e)

theorem adjoinRootMaximalIdeal (h : NullCondition X s t) (z : polynomialIdentity l X = 0) :
    ∃ W, NullCondition W s t ∧ X = (l : ℤ) • W ∧ X.det = l ^ 2 * W.det := by
  obtain ⟨W, rfl⟩ := polynomialIdentityEqZero.1 z
  exact ⟨W, (nullConditionIff (mvPolynomialPolynomial l).ne_zero).1 h, rfl, detIdentity_64 _ _⟩

theorem polynomialIdentityEqZero_6 (h : (l : ℤ) ∣ X.det) : polynomialIdentity l X * (polynomialIdentity l X).adjugate = 0 := by
  rw [mul_adjugate, polynomialIdentityEqDet, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 h, zero_smul]

theorem polynomialIdentity_2 {A : matrixZMod_2 l} (h : A.det = 0) : ∃ B : subringInProof_33, B.det = l ∧ polynomialIdentity l B 0 = 0 ∧ polynomialIdentity l B * A = 0 := by
  obtain ⟨w, n, e⟩ := exists_vecMul_eq_zero_iff.2 h
  have e := congrFun e
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e
  by_cases z : w 1 = 0
  · have : w 0 ≠ 0 := fun y => n (by ext i; fin_cases i <;> assumption)
    refine ⟨!![0, -l; 1, 0], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp_all [mul_apply]
  · refine ⟨!![l, 0; (w 0 / w 1).val, 1], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp [mul_apply]
    grind

theorem onePointZMod_15 (hC : ClosedConditionDimCondition_2) (hI : FrameSubringCondition) {P P' : frameInProof} {M : matrixZMod_2 l} (c : WithoutComplexMultiplicationImpl P.τ) (h : NullCondition X P.τ t)
    (r : ValuationSubmonoidCondition σ P P' l M) (e : σ (modularFormDiscriminant t) = modularFormDiscriminant t') : ∃ (Q Q' : frameInProof) (M' : matrixZMod_2 l) (Y : subringInProof_33) (k : ZMod l), Q.τ = t ∧
      Q'.τ = t' ∧ ValuationSubmonoidCondition σ Q Q' l M' ∧ NullCondition Y P'.τ t' ∧ Y.det = X.det ∧ k ≠ 0 ∧ M' * polynomialIdentity l X = k • (polynomialIdentity l Y * M) := by
  obtain ⟨Q, rfl⟩ := fieldIdentity t
  obtain ⟨Q', rfl, a, b⟩ := mulEqCard Q e
  obtain ⟨M', r', -⟩ := ((hC σ Q).2 Q' (withoutComplexMultiplication_2 c h) a b).2 l Fact.out
  obtain ⟨Y, y, d, -, f⟩ := hI σ P Q P' Q' X c h (powIdentityMapPowEq r) e
  rcases f l M M' Fact.out r r' with f | f
  · exact ⟨Q, Q', M', Y, 1, rfl, rfl, r', y, d, by simp, by simp [f]⟩
  · exact ⟨Q, Q', M', Y, -1, rfl, rfl, r', y, d, by simp, by simp [f]⟩

theorem polynomialIdentityIdentity_36 (hC : ClosedConditionDimCondition_2) (hI : FrameSubringCondition) {P P' : frameInProof} {M : matrixZMod_2 l} (c : WithoutComplexMultiplicationImpl P.τ) (h : NullCondition X P.τ t)
    (pr : SubgroupCondition X) (u : P'.τ = P.τ) (r : ValuationSubmonoidCondition σ P P' l M) (e : σ (modularFormDiscriminant t) = modularFormDiscriminant t) :
    ∃ (Q Q' : frameInProof) (M' : matrixZMod_2 l) (k : ZMod l), Q.τ = t ∧ Q'.τ = t ∧ ValuationSubmonoidCondition σ Q Q' l M' ∧
      M' * polynomialIdentity l X = k • (polynomialIdentity l X * M) := by
  obtain ⟨Q, Q', M', Y, k, a, b, r', y, -, -, f⟩ := onePointZMod_15 hC hI c h r e
  obtain ⟨n, -, rfl⟩ := kDistinct c pr h (u ▸ y)
  exact ⟨Q, Q', M', k * n, a, b, r', by rw [f, polynomialIdentityEqResidue, Matrix.smul_mul, smul_smul]⟩

end LargeGaloisImage.D
