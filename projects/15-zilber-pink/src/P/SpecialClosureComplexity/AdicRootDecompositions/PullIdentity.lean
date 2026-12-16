import P.SpecialClosureComplexity.AdicRootDecompositions.ToValMulVecMulVec

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
open Matrix Polynomial
open L (MvPolynomialIsHomogeneousCondition)
open E (snocLast)
open InvariantKernel (matrixInProof_8)

theorem commuteRefl {D D' : Dt} {i : subalgebraInProof D D'} {c q : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} (τ : periodPair_4 s) :
    ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).commuteInProof ρ → ValuationAlgebraMapCondition (s.L ⊓ i.F) ρ (.refl ℂ) → ValuationAlgebraMapCondition s.L ρ (.refl ℂ) := by
  intro l m ρ supportEqUpdate elimMono z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ supportEqUpdate) (matrixReflEq s.fl.2.2.1 elimMono) (matrixReflEq s.fl.2.2.2.2.1 elimMono)
    fun x => ⟨fun h => by simpa [Function.comp_def] using integralBoundBound ρ.symm h, integralBoundBound ρ⟩
  obtain ⟨j, valueNeZero_6⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.rtImpl.1.grImpl c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have subringInProof_19 : star z ∈ s.L := (s.rtImpl.1.pt.2.2.2.2 starRingAut z hz).1
  have re (y) (m : y ∈ s.L) (e : star y = y) : ρ y = y := elimMono y ⟨m, s.fl.2.1 y m e⟩
  have h1 := re _ (add_mem hz subringInProof_19) (by rw [star_add, star_star, add_comm])
  have h2 := re _ (mul_mem (sub_mem hz subringInProof_19) (mem j)) (by rw [star_mul', st, star_sub, star_star]; ring)
  rw [map_mul, k, mul_left_inj' valueNeZero_6, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

theorem pullIdentity (hE : PtsMatrixCondition) : CharZeroIsAlgClosedCondition_3 := by
  refine fun c₁ => ⟨3, fun D D' D₁ i c q q₁ s τ b δ w δ₀ natDegreeBound hc torZMod hPoly co l m β hβ => ?_⟩
  have sp := commuteRefl τ l m
  refine ⟨fun ρ d g => sp ρ d fun z m => g z m.2, ?_⟩
  obtain ⟨nd, a0, -⟩ := τ.pl l m
  generalize τ.v l = v at sp
  have T := τ.evalEqSuccAbove.ty
  have M := τ.evalEqSuccAbove.mem
  have K := s.detBound.1
  have hε := K.fa.2.2.1
  have q0 := b.toAffinePoint.2.1
  have pd := s.pd v.toVal (by
    rw [← Nat.cast_mul, ← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 nd))
  have ev {y} (h : i.e *ᵥ y = y) : s.ε *ᵥ y = y := by rw [← h, mulVec_mulVec, K.fa.2.1]
  have ex : s.ε *ᵥ τ.x = τ.x := M.2.2.2.2.elim (fun h => by
    rw [eq_add_of_sub_eq h]; simp only [mulVec_add, mulVec_sub, mulVec_mulVec, K.fa.2.1, K.mu.2.1]) ev
  obtain ⟨e₁, t⟩ : ∃ e₁, MvPolynomialTotalDegreeCondition b v e₁ := mulEqZero_21 b b.jjImpl.2.2.1 b.rat.2.1
  obtain ⟨e, r, he⟩ := mulEqZero_21 b (v := v) (A₀ := i.e * b.J') (by rw [← Matrix.mul_assoc, K.fa.2.1])
    (sumMemMulMem (fun x y => (s.fl.2.2.1 x y).2) b.rat.2.1)
  replace he := t.mulEqZero_17.2 he
  replace r : subalgebraInProof_9 b v e i.e := r
  have natDegreeEqQ {y₀} (p : s.ε *ᵥ y₀ = y₀) (g : ∀ j, y₀ j ∈ s.L) : ∃ y, polynomialMvPolynomial b v y = y₀ ∧ e₁ *ᵥ y = y :=
    (artinLSeries_25 b p fun ρ d a => funext fun j => sp ρ d (fun z m => a z m.2) _ (g j)).imp fun y h => ⟨h.1, t.valueEqZero_400.2 h.2⟩
  have algebraMapEqSingle {y} (h : y ∈ Set.range s.R.z) (j) : y j ∈ s.L := by obtain ⟨k, rfl⟩ := h; exact (s.rtImpl.1.pr k).2.2.2.1 j
  obtain ⟨st, hL⟩ := s.rtImpl.1.grImpl c _ M.1 T.cardIdentityEqZero.1
  obtain ⟨h, h1, h2⟩ := natDegreeEqQ (ev T.mem.1) hL
  obtain ⟨x, x1, x2Impl⟩ := natDegreeEqQ ex (s.rtImpl.1.grImpl 2 _ M.2.1 T.cardIdentityEqZero.2.1).2
  obtain ⟨E, E1Impl, E2⟩ := natDegreeEqQ (ev T.mem.2.1) (algebraMapEqSingle M.2.2.1)
  obtain ⟨E', hcoordEach, NumberFieldLamCondition⟩ := natDegreeEqQ (ev T.mem.2.2.1) (algebraMapEqSingle M.2.2.2.1)
  obtain ⟨h', H⟩ := lift b (v := v) (s.L ⊓ i.F) (fun σ => ¬ subringInProof_3 v i.F σ ∧ subringInProof_3 v (s.L ⊓ i.F) σ) inf_le_right s.fl.2.2.2.1
    (fun _ _ g => and_congr (subringIff_12 g).not (subringIff_12 fun z m => g z m.2)) (fun _ _ d => and_congr (subringIff_19 d).not (subringIff_19 d))
    (fun _ => And.right) (ev T.mem.1) fun ρ d a => funext fun j => sp ρ d a _ (hL j)
  have j' : numberFieldHeight b v h' τ.h (s.L ⊓ i.F) := fun σ => (em _).symm.imp (H σ).2 fun a =>
    a.2.imp fun ρ p => ⟨p.1, p.2, (H σ).1 a ρ p.1 p.2⟩
  have j : numberFieldHeight b v h τ.h (s.L ⊓ i.F) := h1 ▸ t.cjImpl h2 inf_le_right
  have Y := t.idealSpan_4 hε (c' := c₁) (h := h) (x := x) (E := E) (E' := E') (by rwa [h1, x1, E1Impl, hcoordEach]) (by omega) r K.fa.2.1 he h2 x2Impl E2 NumberFieldLamCondition
  obtain ⟨t₀, t1, t2, t3Impl⟩ := tor Y.cardIdentityEqZero.2.1 (pow_ne_zero (τ.a l) (Nat.cast_ne_zero.2 l.2.ne_zero : ((l.1 : ℕ) : ℚ_[l]) ≠ 0))
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have b1Impl : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ l1
  have b3Impl {z : ℝ} (h : z ≤ l.1 ^ q₁.factorization l * (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l)) : z ≤ l.1 ^ β := by
    rw [← pow_add, ← pow_add] at h; exact h.trans (pow_le_pow_right₀ l1 (by omega))
  have mulSumProdUnivTwo : (v.ν q)⁻¹ ≤ l.1 ^ q₁.factorization l := by
    rw [← map_natCast v.κ, v.nm, ← instValuationSubringMax q0, ← Int.cast_natCast q]
    exact (normLeHouse (Int.natCast_dvd_natCast.2 ((mul_assoc q _ _ ▸ dvd_mul_right q _).trans natDegreeBound)) q0).2
  have traceEnd {a c'} (p : a ∈ integralBound i.𝔱) (z : Zd D.L c' a) : subringInProof v.toVal (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l) a := fun k =>
    (containsSpecialLinearLeTrans s.R pd.ok.1 pd.valuationLePow.2.2.1 p z k).trans (mul_self_le_mul_self (inv_nonneg.2 (v.ν.nonneg _)) mulSumProdUnivTwo)
  have rangeInProof_5 : matrixInProof_25 v.toVal (l.1 ^ q₁.factorization l) b.J' := matrixToVal v q0 b.rat.2.2.2.1 (.refl ℂ)
  have e11 := t.mulEqZero_17.2 t.2
  have subgroupEquiv_13 : existsCastSubmatrix l δ ∈ G D₁.L ℚ_[l] := generalLinearGroupMembership _ hPoly.1
  have subInProof_6 : existsCastSubmatrix l w ∈ G D₁.L ℚ_[l] := generalLinearGroupMembership _ torZMod.1
  have u0 : s.u ≠ 0 := left_ne_zero_of_mul_eq_one s.un.2.1
  obtain ⟨P, hP⟩ := univGtPow T.cardIdentityEqZero.1 co (injectiveCastRingHom u0 s.un.2.2.2) Int.cast
  obtain ⟨Q, hQ⟩ := univGtPow T.cardIdentityEqZero.1 (fun _ _ => iffEndMemEigenspaceIff.1) Int.cast_injective.injOn (s.u ^ ·)
  have fx' {y} (p : numberFieldHeight b v y τ.h (s.L ⊓ i.F)) {k} (g : k ∈ G D₁.L ℚ_[l]) (c : k ∈ comapIffValuation_2 {(existsCastSubmatrix l δ).1}) : k ∈ rangeIdentity_2 y :=
    aIdentity_7.2 (p.aevalEqU T.mem.2.2.2.2.1 (fun x y => ⟨mul_mem (hL x) (hL y), s.fl.2.1 _ (mul_mem (hL x) (hL y)) (by
      rw [star_mul', show star (τ.h x) = -τ.h x from congrFun st x, show star (τ.h y) = -τ.h y from congrFun st y, neg_mul_neg])⟩) hPoly
      (mulEqSubring T.cardIdentityEqZero.1 fun i _ y m => (hP i y m).trans (iffEndMemEigenspaceIff.1 m).symm) g (mulIff_3.1 c))
  refine ⟨t₀, ⟨e₁, e, h, h', x, E, E', t₀, ⟨⟨by have := pd.ok.1.1; omega, ?_⟩, a0⟩, ⟨Y, j'.cardIdentityEqZero hε (topUniqueBiSupMono T.cardIdentityEqZero.1 (by omega))⟩,
    ⟨fun y p k => b3Impl ?_, fun x y => b3Impl (t.valGt he (by positivity) ?_ x y), fun x y => b3Impl (t.valGt e11 (by positivity) ?_ x y), ?_⟩,
    ⟨t.distBound_5 hε, e11, he, x2Impl, (t.mulIdentityMatrixEq (y := 0) (((H (.refl ℂ)).2 fun a => a.1 ⟨_, commuteRefl_2, reflSymmApplyEq⟩).trans valueEqZero_423.symm)).trans (mulVec_zero _)⟩,
    ⟨⟨t1, mulIff_2.2 ?_⟩, fun _ => rfl, fun i y p => by rw [t2 i y p, _root_.zpow_mul, zpow_natCast]⟩,
    subInProof_6, t.aEqB_32 (by rw [← mul_assoc, (iffSubmoduleMemIInf.1 subInProof_6).2 _ (t.distBound_5 hε), mul_assoc, he]) he ((subalgebraInProof_105 torZMod).mul r) r K.ww.2.1, fun k g =>
      ⟨fun o f => mulIff_3.2 (t.mulIdentity_365 hε hPoly (P := Q) (h1 ▸ mulEqSubring T.cardIdentityEqZero.1 fun i _ y m => (hQ i y m).trans (co i y m).symm) g o (aIdentity_7.1 f)),
        fun c => ⟨fx' j g c, fx' j' g c⟩, fun _ c => ?_⟩⟩, rfl, ⟨t.1, r, h1, x1⟩, fun σ n =>
    ⟨t.2 σ n, fun a => (H σ).1 ⟨n, _, commuteRefl_2, fun z m => a z m.1⟩ _ commuteRefl_2 fun z m => a z m.1, j' σ⟩⟩
  · obtain ⟨p, p'⟩ := normLeHouse (l := l) (a := (2 * c₁).factorial * (isKillingDistinct D₁.L ℤ).det) (Int.natAbs_dvd_natAbs.1 (by
      rw [Int.natAbs_mul]; exact (mul_assoc q _ _ ▸ dvd_mul_left _ q).trans natDegreeBound)) q0
    rw [instValuationSubringMax q0] at p'
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_det] at p p'
    exact (inv_le_iff_one_le_mul₀ p).1 (p'.trans (pow_le_pow_right₀ l1 (by omega)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at p
    rcases p with rfl | rfl | rfl
    exacts [j.mvPolynomialInProof_3 (by positivity) (traceEnd M.1 T.cardIdentityEqZero.1) k, j'.mvPolynomialInProof_3 (by positivity) (traceEnd M.1 T.cardIdentityEqZero.1) k,
      (t.cjImpl x2Impl le_rfl).mvPolynomialInProof_3 (by positivity) (x1 ▸ traceEnd M.2.1 T.cardIdentityEqZero.2.1) k]
  · rw [r]; exact matrixInProof_25.mul (fun x y => (pd.valuationLePow.1 x y).trans mulSumProdUnivTwo) rangeInProof_5 (by positivity) (by positivity)
  · rw [t.1]; exact fun x y => (rangeInProof_5 x y).trans (le_mul_of_one_le_left (by positivity) b1Impl)
  · rw [inv_mul_cancel]
    exact ⟨fun x y => (matrixMatrix_2 x y).trans (one_le_pow₀ l1), fun x y => (matrixMatrix_2 x y).trans (one_le_pow₀ l1)⟩
  · rintro _ (rfl | rfl) <;> apply t3Impl
    · rw [(iffSubmoduleMemIInf.1 subgroupEquiv_13).1, t.aevalEqU hε subgroupEquiv_13 (subalgebraInProof_105 hPoly) x2Impl (by rw [x1, co 0 _ T.cardIdentityEqZero.2.2.1, zpow_zero, one_smul])]
    · rw [(iffSubmoduleMemIInf.1 subInProof_6).1, t.aevalEqU hε subInProof_6 (subalgebraInProof_105 torZMod) x2Impl (by rw [x1, aIdentity_7.1 (K.ww.2.2.1 _ M.2.1)])]
  · obtain ⟨k₀, g₀, a1, a2⟩ := (hE _ _ _ _ _ b hε).2.2 (.refl ℂ) _ (generalLinearGroupMembership v.κ g)
    replace a1 : subalgebraInProof_9 b v k.1 k₀.1 := a1
    have := (K.ww.2.2.2.2.2.2.2 k₀ g₀).2 _ T.mem.2.2.2.2.1 T.mem.1 ⟨mulIff_3.2 (mulIdentity_410 ((iffSubmoduleMemIInf.1 g₀).2 _ hε)
      ((iffSubmoduleMemIInf.1 K.ww.1).2 _ hε) a2 (.inr (((subalgebraInProof_105 torZMod).mul a1).aevalIdentity (mulIff_3.1 c.1 ▸ a1.mul (subalgebraInProof_105 torZMod))))),
      aIdentity_7.2 (by rw [← h1, ← a1.inlIdentity, aIdentity_7.1 c.2])⟩
    exact mulIff_3.2 (t.aEqB_32 (by rw [← mul_assoc, he]) (by rw [← mul_assoc, (iffSubmoduleMemIInf.1 g).2 _ (t.distBound_5 hε), mul_assoc, he]) (r.mul a1)
      (a1.mul r) (mulIff_3.1 this))
end PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
