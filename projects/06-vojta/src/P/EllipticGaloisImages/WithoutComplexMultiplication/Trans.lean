module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.StatementEqProofType
public import P.EllipticGaloisImages.WithoutComplexMultiplication.SumIdentityLog

@[expose] public section

open Corollaries UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace LargeGaloisImage.D
open H
variable {Y B B' E : subringInProof_33} {x x' z z' s t : ℍ} {σ : ℂ ≃+* ℂ} {l p : ℕ}

def numberFieldHeight (x s : ℍ) : Prop := ∃ σ : ℂ ≃+* ℂ, σ (modularFormDiscriminant x) = modularFormDiscriminant s
def TotalDegreeTopCondition (x : ℍ) (n : ℤ) : Prop := ∃ y Y, numberFieldHeight x y ∧ SubgroupCondition Y ∧ NullCondition Y x y ∧ Y.det = n
def ValuationCondition (l : ℕ) (x : ℍ) (B : subringInProof_33) : Prop :=
  ∀ y Y, numberFieldHeight x y → SubgroupCondition Y → NullCondition Y x y → (l : ℤ) ∣ Y.det → polynomialIdentity l B * (polynomialIdentity l Y).adjugate = 0

theorem numberFieldHeight.symm (h : numberFieldHeight s t) : numberFieldHeight t s := let ⟨σ, e⟩ := h; ⟨σ.symm, σ.symm_apply_eq.2 e.symm⟩
theorem numberFieldHeight.trans (h : numberFieldHeight x s) (h' : numberFieldHeight s t) : numberFieldHeight x t :=
  let ⟨σ, e⟩ := h; let ⟨σ', e'⟩ := h'; ⟨σ.trans σ', by simp [e, e']⟩
theorem gEqInl (σ : ℂ ≃+* ℂ) (s : ℍ) : ∃ t, σ (modularFormDiscriminant s) = modularFormDiscriminant t := (surjectiveInProof.1 _).imp fun _ => Eq.symm

theorem gcdEqMul {a b c k : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (h : a * b = k ^ 2 * c) :
    c * a.gcd b ^ 2 = a * b := by
  have mvPolynomialInProof : k ≠ 0 := fun z => mul_ne_zero ha.ne_zero hb.ne_zero (by simp [h, z])
  rw [h, mul_comm, Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha.ne_zero) mvPolynomialInProof fun q => ?_]
  have := congrArg (·.factorization q) h
  simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Nat.factorization_mul (pow_ne_zero 2 mvPolynomialInProof) hc.ne_zero,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  have := ha.natFactorization_le_one q
  have := hb.natFactorization_le_one q
  have := hc.natFactorization_le_one q
  rw [Nat.factorization_gcd ha.ne_zero hb.ne_zero, Finsupp.inf_apply]
  omega

theorem squarefreeOrdCompl (h : CardFilterCondition p x) {n : ℤ} (d : TotalDegreeTopCondition x n) : Squarefree (ordCompl[p] n.natAbs) := by
  obtain ⟨y, Y, a, b, c, rfl⟩ := d
  exact (h ![x, y, y] Y 1 Y (fun k => by
    fin_cases k
    exacts [⟨.refl _, rfl⟩, a, a]) b (subgroupCondition_2 (by simp)) b c (singleInProof_5 _) c).1

theorem polynomialIdentityIdentity_73 [Fact l.Prime] (c : WithoutComplexMultiplicationImpl x) (g : ValuationCondition l x B) (g' : ValuationCondition l x' B') (j : numberFieldHeight x x') (b : NullCondition B x z)
    (b' : NullCondition B' x' z') (d : B.det = l) (d' : B'.det = l) (pr : SubgroupCondition E) (e : NullCondition E x x') {n : ℤ}
    (w : TotalDegreeTopCondition x n) (w' : (l : ℤ) ∣ n) : ∃ W, NullCondition W z z' ∧ W.det = E.det ∧ ((l : ℤ) ^ 2 ∣ E.det → polynomialIdentity l W = 0) := by
  have analyticAtInProof := (mvPolynomialPolynomial l).ne_zero
  by_cases u : (l : ℤ) ∣ E.det
  · obtain ⟨Z, a, f, h⟩ := adjoinRootMaximalIdeal (l := l) (e.aevalIdentity_5 (nullConditionAdjugate b)) (by
      simpa [polynomialIdentityIdentity, polynomialIdentityIdentity_9, adjugate_mul_distrib, adjugateEqA] using congrArg adjugate (g _ _ j pr e u))
    obtain rfl : E = Z * B := smul_right_injective _ analyticAtInProof (by
      simp only [← Matrix.smul_mul, ← f, Matrix.mul_assoc, adjugate_mul, d, Matrix.mul_smul, Matrix.mul_one])
    refine ⟨_, b'.aevalIdentity_5 a, by rw [det_mul, det_mul, d, d', mul_comm], fun v => ?_⟩
    rw [det_mul, d, sq, mul_dvd_mul_iff_right analyticAtInProof, ← adjugateEqDet_2] at v
    have := g' _ _ j.symm (subgroupConditionAdjugate pr) (nullConditionAdjugate e) (by rwa [adjugateEqDet_2])
    rw [polynomialIdentityIdentity_9, adjugateEqA] at this
    have k := polynomialIdentityEqZero_6 v
    rw [polynomialIdentityIdentity_9, adjugateEqA] at k
    rw [polynomialIdentityIdentity, ← adjugateEqA (polynomialIdentity l Z)]
    exact statement_eq_proof_type (zeroDivNormZeroNe pr) this (by rw [polynomialIdentityIdentity, ← Matrix.mul_assoc, k, Matrix.zero_mul])
  · obtain ⟨y, Y, a, pYImpl, ratFunc_6, rfl⟩ := w
    obtain ⟨Y', pY', hInlEqMem⟩ := existsSubgroupConditionNullCondition (ratFunc_6.aevalIdentity_5 (nullConditionAdjugate e))
    obtain ⟨k, f, h⟩ := yEqDet c pYImpl ratFunc_6 (hInlEqMem.aevalIdentity_5 e)
    have := statement_eq_proof_type (V := polynomialIdentity l B * (polynomialIdentity l E).adjugate) (polynomialIdentityIdentity_9 l Y' ▸ zeroDivNormZeroNe (subgroupConditionAdjugate pY')) (g' _ _ (j.symm.trans a)
      pY' hInlEqMem (((mvPolynomialPolynomial l).dvd_or_dvd (by rw [← det_mul, h]; exact w'.mul_left _)).resolve_right u)) (by
        rw [Matrix.mul_assoc, ← adjugate_mul_distrib, ← polynomialIdentityIdentity, f, polynomialIdentityEqResidue, adjugate_smul, Matrix.mul_smul,
          g _ _ a pYImpl ratFunc_6 w', smul_zero])
    obtain ⟨W, a, -, h⟩ := adjoinRootMaximalIdeal (l := l) (b'.aevalIdentity_5 (e.aevalIdentity_5 (nullConditionAdjugate b))) (by
      rwa [polynomialIdentityIdentity, polynomialIdentityIdentity, polynomialIdentityIdentity_9, ← adjugateEqA (polynomialIdentity l E), ← adjugate_mul_distrib])
    rw [det_mul, det_mul, adjugateEqDet_2, d, d'] at h
    exact ⟨W, a, mul_left_cancel₀ (pow_ne_zero 2 analyticAtInProof) (by rw [← h]; ring),
      fun v => absurd ((dvd_pow_self _ two_ne_zero).trans v) u⟩

variable (hC : ClosedConditionDimCondition_2) (hI : FrameSubringCondition)
include hC hI

theorem rangeEqDetIdentity (c : WithoutComplexMultiplicationImpl x) (a : numberFieldHeight x s) (b : numberFieldHeight x t) (pr : SubgroupCondition Y) (h : NullCondition Y s t) : TotalDegreeTopCondition x Y.det := by
  obtain ⟨σ, e⟩ := a.symm
  obtain ⟨y, f⟩ := gEqInl σ t
  obtain ⟨Z, u, v, w⟩ := move hI (withoutComplexMultiplication hC c a.choose_spec) h e f
  exact ⟨y, Z, b.trans ⟨σ, f⟩, w pr, u, v⟩

theorem matrixAevalIdentity_2 (c : WithoutComplexMultiplicationImpl x) (h : ∀ n, TotalDegreeTopCondition x n → Squarefree (ordCompl[p] n.natAbs)) : CardFilterCondition p x :=
  fun t X Y Z j pXImpl pYImpl completionInProof_5 mvPolynomialBound_4 ratFunc_6 matrixInProof_81 => by
    have a := h _ (rangeEqDetIdentity hC hI c (j 0) (j 1) pXImpl mvPolynomialBound_4)
    obtain ⟨k, -, e⟩ := yEqDet (withoutComplexMultiplication hC c (j 0).choose_spec) completionInProof_5 matrixInProof_81 (ratFunc_6.aevalIdentity_5 mvPolynomialBound_4)
    refine ⟨a, gcdEqMul (k := ordCompl[p] k.natAbs) a (h _ (rangeEqDetIdentity hC hI c (j 1) (j 2) pYImpl ratFunc_6))
      (h _ (rangeEqDetIdentity hC hI c (j 0) (j 2) completionInProof_5 matrixInProof_81)) ?_⟩
    simp only [ringHomEqSupport, sq, ← Nat.ordCompl_mul, ← Int.natAbs_mul]
    rw [← sq, ← e, det_mul, mul_comm]

theorem jLeFinrank [Fact l.Prime] (c : WithoutComplexMultiplicationImpl x) {N : ℕ} (inlInr_2 : N ≠ 0) (hN : ∀ n, TotalDegreeTopCondition x n → n ∣ N) {n : ℤ} (w : TotalDegreeTopCondition x n)
    (w' : (l : ℤ) ∣ n) : ∃ B : subringInProof_33, B.det = l ∧ ValuationCondition l x B := by
  obtain ⟨a, ⟨_, ⟨y, Y, j, pr, ratFunc_6, rfl⟩, u⟩, v⟩ : ∃ a, (∃ n, TotalDegreeTopCondition x n ∧ (l : ℤ) ^ (a + 1) ∣ n) ∧
      ¬∃ n, TotalDegreeTopCondition x n ∧ (l : ℤ) ^ (a + 1 + 1) ∣ n := by
    by_contra! k
    obtain ⟨m, a, b⟩ : ∃ n, TotalDegreeTopCondition x n ∧ (l : ℤ) ^ (N + 1) ∣ n := N.rec ⟨n, w, by simpa⟩ k
    have := Nat.le_of_dvd inlInr_2.bot_lt (by exact_mod_cast b.trans (hN m a) : l ^ (N + 1) ∣ N)
    have := Nat.lt_pow_self (n := N + 1) (Fact.out : l.Prime).one_lt
    omega
  obtain ⟨B, d, -, e⟩ := polynomialIdentity_2 (A := (polynomialIdentity l Y).adjugate) (by
    rw [← polynomialIdentityIdentity_9, polynomialIdentityEqDet, adjugateEqDet_2, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact (dvd_pow_self _ a.succ_ne_zero).trans u)
  refine ⟨B, d, fun y' Y' j' pderivCMul hInlEqMem u' => statement_eq_proof_type (polynomialIdentityIdentity_9 l Y ▸ zeroDivNormZeroNe (subgroupConditionAdjugate pr)) e (by_contra fun f => v ?_)⟩
  have h := hInlEqMem.aevalIdentity_5 (nullConditionAdjugate ratFunc_6)
  obtain ⟨R, powBoundInProof_76, matrixInProof_11⟩ := existsSubgroupConditionNullCondition h
  obtain ⟨k, k1Impl, k2Impl⟩ := yEqDet (withoutComplexMultiplication_2 c ratFunc_6) powBoundInProof_76 matrixInProof_11 h
  refine ⟨_, rangeEqDetIdentity hC hI c j j' powBoundInProof_76 matrixInProof_11, (mvPolynomialPolynomial l).pow_dvd_of_dvd_mul_left _ (a := k ^ 2) (fun z => f ?_) ?_⟩
  · rw [← polynomialIdentityIdentity_9, ← polynomialIdentityIdentity, k1Impl, polynomialIdentityEqResidue, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 ((mvPolynomialPolynomial l).dvd_of_dvd_pow z),
      zero_smul]
  · rw [← k2Impl, det_mul, adjugateEqDet_2, pow_succ']
    exact mul_dvd_mul u' u

theorem nullConditionEqValuationCondition [Fact l.Prime] (c : WithoutComplexMultiplicationImpl x) (g : ValuationCondition l x B) (b : NullCondition B x z) (d : B.det = l)
    (e : σ (modularFormDiscriminant x) = modularFormDiscriminant x') (f : σ (modularFormDiscriminant z) = modularFormDiscriminant z') : ∃ B', NullCondition B' x' z' ∧ B'.det = l ∧ ValuationCondition l x' B' := by
  obtain ⟨B', b', d', -⟩ := move hI c b e f
  rw [d] at d'
  refine ⟨B', b', d', fun y' Y' j pr hInlEqMem u => ?_⟩
  obtain ⟨y, h⟩ := gEqInl σ.symm y'
  have c' := withoutComplexMultiplication hC c e
  obtain ⟨Y, ratFunc_6, detLaw, pYImpl⟩ := move hI c' hInlEqMem (σ.symm_apply_eq.2 e.symm) h
  obtain ⟨W, cW, -, weierstrassCurve_3⟩ := adjoinRootMaximalIdeal (l := l) (b.aevalIdentity_5 (nullConditionAdjugate ratFunc_6)) (by
    rw [polynomialIdentityIdentity, polynomialIdentityIdentity_9, g y Y ((numberFieldHeight.trans ⟨σ, e⟩ j).trans ⟨_, h⟩) (pYImpl pr) ratFunc_6 (detLaw ▸ u)])
  obtain ⟨W', hContinuousAtEqDeriv_2, hMoveRatFunc, -⟩ := move hI (withoutComplexMultiplication_2 c ratFunc_6) cW (σ.symm_apply_eq.1 h).symm f
  rw [det_mul, adjugateEqDet_2, d, sq, mul_assoc, mul_right_inj' (mvPolynomialPolynomial l).ne_zero] at weierstrassCurve_3
  have k : polynomialIdentity l (B' * (B'.adjugate * W')) = 0 :=
    polynomialIdentityEqZero.2 ⟨W', by rw [← Matrix.mul_assoc, mul_adjugate, d', smul_one_mul]⟩
  rw [← polynomialIdentityIdentity_9, ← polynomialIdentityIdentity]
  rcases iccBound (withoutComplexMultiplication_2 c' hInlEqMem) (subgroupConditionAdjugate pr) (nullConditionAdjugate hInlEqMem) ((nullConditionAdjugate b').aevalIdentity_5 hContinuousAtEqDeriv_2) (by
    rw [det_mul, adjugateEqDet_2, adjugateEqDet_2, d', hMoveRatFunc, ← weierstrassCurve_3, detLaw]) with r | r
  · rwa [← r]
  · rwa [r, Matrix.mul_neg, ← neg_one_smul ℤ, polynomialIdentityEqResidue, smul_eq_zero_iff_right (by simp)] at k

variable [Fact p.Prime] {K : Type} [Field K] {ι : K →+* ℂ} {φ : matrixZMod_2 p}

theorem detIdentity_103 (N : ℕ) (inlInr_2 : N ≠ 0) (hN : ∀ n, TotalDegreeTopCondition x n → n ∣ N) (S : AddBoundPderivGtSubmoduleAndData ι x φ) :
    ∃ (τ' : ℍ) (φ' : matrixZMod_2 p), AddBoundPderivGtSubmoduleAndData ι τ' φ' ∧ φ'.det = φ.det ∧ CardFilterCondition p τ' := by
  induction N using Nat.strong_induction_on generalizing x φ with | _ N ih => ?_
  by_cases q : ∀ n, TotalDegreeTopCondition x n → Squarefree (ordCompl[p] n.natAbs)
  · exact ⟨x, φ, S, rfl, matrixAevalIdentity_2 hC hI S.cm q⟩
  simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at q
  obtain ⟨n, w, l, hl, q⟩ := q
  have := Fact.mk hl
  have w2Impl : (l : ℤ) * l ∣ n := by exact_mod_cast Int.natCast_dvd.2 (q.trans (Nat.ordCompl_dvd _ _))
  have w1Impl := dvd_of_mul_left_dvd w2Impl
  have hNMembership_2 := w2Impl.trans (hN n w)
  have framePowBound : (l : ZMod p) ≠ 0 := fun z => Nat.not_dvd_ordCompl Fact.out
    (Int.natAbs_ne_zero.2 (ne_zero_of_dvd_ne_zero (by simpa) (hN n w)))
    (((ZMod.natCast_eq_zero_iff _ _).1 z).trans (dvd_of_mul_left_dvd q))
  obtain ⟨B, d, g⟩ := jLeFinrank hC hI S.cm inlInr_2 hN w w1Impl
  obtain ⟨z, b⟩ := evalDistinct (X := B) x (by rw [d]; exact_mod_cast hl.pos)
  obtain ⟨N, rfl⟩ : l ∣ N := by exact_mod_cast dvd_of_mul_left_dvd hNMembership_2
  rw [Nat.cast_mul, mul_dvd_mul_iff_left (mvPolynomialPolynomial l).ne_zero] at hNMembership_2
  have u : IsUnit (polynomialIdentity p B).det := by rw [polynomialIdentityEqDet, d]; simpa
  have submoduleMatrix := right_ne_zero_of_mul inlInr_2
  have zeroLocusGt := withoutComplexMultiplication_2 S.cm b
  have U := (isUnit_iff_isUnit_det _).2 u
  rw [← det_conj U φ]
  refine ih N (lt_mul_of_one_lt_left submoduleMatrix.bot_lt hl.one_lt) (x := z) submoduleMatrix ?_ ⟨zeroLocusGt, fun e => S.ne ?_, ?_, fun σ h => ?_⟩
  · rintro _ ⟨z', R, ⟨σ, f⟩, powBoundInProof_76, matrixInProof_11, rfl⟩
    obtain ⟨x', e⟩ := gEqInl σ x
    obtain ⟨B', b', d', g'⟩ := nullConditionEqValuationCondition hC hI S.cm g b d e f
    obtain ⟨E, pE, subalgebraMatrixOfReal⟩ := existsSubgroupConditionNullCondition ((nullConditionAdjugate b').aevalIdentity_5 (matrixInProof_11.aevalIdentity_5 b))
    obtain ⟨W, cW, weierstrassCurve_3, k⟩ := polynomialIdentityIdentity_73 S.cm g g' ⟨σ, e⟩ b b' d d' pE subalgebraMatrixOfReal w w1Impl
    have h := hN _ ⟨x', E, ⟨σ, e⟩, pE, subalgebraMatrixOfReal, rfl⟩
    rw [Nat.cast_mul] at h
    by_cases v : (l : ℤ) ^ 2 ∣ E.det
    · obtain ⟨V, cVImpl, -, mvPolynomialInProof_44⟩ := adjoinRootMaximalIdeal cW (k v)
      rw [← weierstrassCurve_3, mvPolynomialInProof_44, sq, mul_assoc, mul_dvd_mul_iff_left (mvPolynomialPolynomial l).ne_zero] at h
      exact (matrixDvdDelta zeroLocusGt powBoundInProof_76 matrixInProof_11 cVImpl).trans (dvd_of_mul_left_dvd h)
    refine (matrixDvdDelta zeroLocusGt powBoundInProof_76 matrixInProof_11 cW).trans (weierstrassCurve_3 ▸ ?_)
    by_cases v' : (l : ℤ) ∣ E.det
    · obtain ⟨m, hm⟩ := v'
      rw [hm, sq, mul_dvd_mul_iff_left (mvPolynomialPolynomial l).ne_zero] at v
      rw [hm, mul_dvd_mul_iff_left (mvPolynomialPolynomial l).ne_zero] at h
      exact hm ▸ ((mvPolynomialPolynomial l).coprime_iff_not_dvd.2 v).mul_dvd hNMembership_2 h
    · exact ((mvPolynomialPolynomial l).coprime_iff_not_dvd.2 v').symm.dvd_of_dvd_mul_left h
  · rw [← U.mul_right_eq_zero, ← nonsing_inv_mul_cancel_right _ (polynomialIdentity p B * φ) u, e, Matrix.zero_mul]
  · rw [trace_mul_cycle, nonsing_inv_mul _ u, Matrix.one_mul, S.tr]
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    have e := a ▸ powIdentityMapPowEq r
    obtain ⟨z', f⟩ := gEqInl σ z
    obtain ⟨B', b', d', g'⟩ := nullConditionEqValuationCondition hC hI S.cm g b d e f
    obtain ⟨W, cW, weierstrassCurve_3, -⟩ := polynomialIdentityIdentity_73 S.cm g g' ⟨σ, e⟩ b b' d d' (subgroupCondition_2 (by simp)) (singleInProof_5 _) w w1Impl
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := polynomialIdentityIdentity_36 hC hI S.cm b (subgroupCondition_2 (d ▸ (mvPolynomialPolynomial l).squarefree)) a r
      (f.trans (algebraMapEqLam cW (by simp [weierstrassCurve_3])).symm)
    refine ⟨Q, Q', M', c, a1, a2, r', U.mul_right_cancel ?_⟩
    simp only [Matrix.smul_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one, o, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u]
    rw [← Matrix.mul_assoc, o, Matrix.smul_mul, Matrix.mul_assoc, k, Matrix.mul_smul, smul_comm]

omit [Fact p.Prime] in
theorem valuationLtOne_4 (hE : Ext) : AlgebraMapCondition_3 := fun p _ K _ _ ι x φ _ S => by
  obtain ⟨j, hj⟩ := (hE K ι).2 (modularFormDiscriminant x) fun σ h => by
    obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
    rw [powIdentityMapPowEq r, a]
  have f : {n | TotalDegreeTopCondition x n}.Finite := (Set.finite_iUnion (f := fun ι' : K →+* ℂ =>
    {n | ∃ y Y, ι' j = modularFormDiscriminant y ∧ SubgroupCondition Y ∧ NullCondition Y x y ∧ Y.det = n}) fun ι' => Set.Subsingleton.finite (by
      rintro _ ⟨y, Y, a, b, c, rfl⟩ _ ⟨y', Y', a', b', c', rfl⟩
      obtain ⟨Z, u, v, w⟩ := move (σ := .refl _) hI S.cm c rfl (a.symm.trans a')
      exact v ▸ Int.dvd_antisymm u.1.le c'.1.le (matrixDvdDelta S.cm (w b) u c') (matrixDvdDelta S.cm b' c' u))).subset
    fun n ⟨y, Y, ⟨σ, a⟩, b⟩ => Set.mem_iUnion.2 ⟨σ.toRingHom.comp ι, y, Y, by simp [hj, a], b⟩
  refine detIdentity_103 hC hI (∏ n ∈ f.toFinset, n).natAbs (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun n h => ?_))
    (fun n h => Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 h))) S
  obtain ⟨_, _, _, _, c, rfl⟩ := f.mem_toFinset.1 h
  exact c.1.ne'

omit [Fact p.Prime] in
theorem evalIdentity_3 : Dual := fun p hp K _ _ ι x φ _ S d0 ce => by
  obtain ⟨B, d, b0Impl, mvPolynomialInProof⟩ := polynomialIdentity_2 d0
  obtain ⟨z, b⟩ := evalDistinct (X := B) x (by rw [d]; exact_mod_cast hp.out.pos)
  have zeroLocusGt := withoutComplexMultiplication_2 S.cm b
  have pB := subgroupCondition_2 (d ▸ (mvPolynomialPolynomial p).squarefree)
  refine ⟨z, !![0, 0; 1, 0], B, ⟨zeroLocusGt, fun e => by simpa using congrFun (congrFun e 1) 0, by simp, fun σ h => ?_⟩,
    by simp, matrixAevalIdentity_2 hC hI zeroLocusGt ?_, b, d⟩
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    obtain ⟨z', f⟩ := gEqInl σ z
    obtain ⟨-, -, M', Y, m, -, -, -, y, detLaw, m0, o⟩ := onePointZMod_15 hC hI S.cm b r f
    have U := (isUnit_iff_isUnit_det _).2 r.2.2.1
    obtain ⟨W, cW, -, weierstrassCurve_3⟩ := adjoinRootMaximalIdeal (l := p) (y.aevalIdentity_5 (a ▸ nullConditionAdjugate b)) (by
      rw [polynomialIdentityIdentity, polynomialIdentityIdentity_9]
      refine statement_eq_proof_type (mt U.mul_right_eq_zero.1 S.ne) ?_ ?_
      · rw [← smul_eq_zero_iff_right m0, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← o, Matrix.mul_assoc, mvPolynomialInProof,
          Matrix.mul_zero]
      · rw [k, Matrix.mul_smul, ← Matrix.mul_assoc, mvPolynomialInProof, Matrix.zero_mul, smul_zero])
    rw [det_mul, adjugateEqDet_2, detLaw, d, ← sq, left_eq_mul₀ (pow_ne_zero 2 (mvPolynomialPolynomial p).ne_zero)] at weierstrassCurve_3
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := polynomialIdentityIdentity_36 hC hI S.cm b pB a r (f.trans (algebraMapEqLam cW weierstrassCurve_3).symm)
    have e : M' 0 1 = 0 := by_contra fun e => zeroDivNormZeroNe (l := p) pB (ext fun i j => by
      have := congrFun (congrFun o 0) j
      simp only [mul_apply, Matrix.smul_apply, Fin.sum_univ_two, b0Impl, Pi.zero_apply, mul_zero, zero_mul, zero_add, smul_zero,
        mul_eq_zero_iff_left e] at this
      fin_cases i
      exacts [congrFun b0Impl j, this])
    have n : M' 0 0 ≠ 0 := fun n => r'.2.2.1.ne_zero (by simp [det_fin_two, e, n])
    refine ⟨Q, Q', M', M' 1 1 / M' 0 0, a1, a2, r', ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [mul_apply, vecMul, dotProduct, e, n]
  · rintro _ ⟨z', R, ⟨σ, f⟩, powBoundInProof_76, matrixInProof_11, rfl⟩
    obtain ⟨x', e⟩ := gEqInl σ x
    obtain ⟨B', b', d', -⟩ := move hI S.cm b e f
    obtain ⟨E, pE, subalgebraMatrixOfReal⟩ := existsSubgroupConditionNullCondition ((nullConditionAdjugate b').aevalIdentity_5 (matrixInProof_11.aevalIdentity_5 b))
    refine (squarefreeOrdCompl ce ⟨x', E, ⟨σ, e⟩, pE, subalgebraMatrixOfReal, rfl⟩).squarefree_of_dvd ((Nat.ordCompl_dvd_ordCompl_of_dvd
      (Int.natAbs_dvd_natAbs.2 (matrixDvdDelta zeroLocusGt powBoundInProof_76 matrixInProof_11 (b'.aevalIdentity_5 (subalgebraMatrixOfReal.aevalIdentity_5 (nullConditionAdjugate b))))) p).trans (dvd_of_eq ?_))
    rw [det_mul, det_mul, adjugateEqDet_2, d', d, Int.natAbs_mul, Int.natAbs_mul, Nat.ordCompl_mul, Nat.ordCompl_mul]
    simp [hp.out.factorization_self, Nat.div_self hp.out.pos]

end LargeGaloisImage.D
