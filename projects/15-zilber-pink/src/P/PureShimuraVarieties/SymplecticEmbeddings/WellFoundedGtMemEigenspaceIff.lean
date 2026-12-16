import P.SpecialClosureComplexity.Eigenspaces.KerEqMaximalIdealIsKilling

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.W
open Matrix Module PureShimura.L
open Lie (Sub)
variable {n : ℕ} {L : LieLattice n} {K F : Type} [Field K] [Field F] [CharZero K] {O : ValuationSubring K} {J : MatrixMvPolynomialCondition n ℝ}

variable (L) in
abbrev valuationLtOne_3 (v : MatrixMvPolynomialCondition n K) : subringInProof_5 n K := LinearMap.ker ((dotProductBilin K K).flip (isKillingDistinct L K *ᵥ v))
theorem vEqZero_19 (hJImpl : J ∈ pts L) {v : MatrixMvPolynomialCondition n K} (h : ⊤ ≤ valuationLtOne_3 L v) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (detNeZero hJImpl) (funext fun i => (single_one_dotProduct i _).symm.trans (h trivial))
omit [CharZero K] in
theorem traceIdentityTraceMulCommEq (x y : MatrixMvPolynomialCondition n K) : x ⬝ᵥ isKillingDistinct L K *ᵥ y = y ⬝ᵥ isKillingDistinct L K *ᵥ x := by rw [traceIdentity, traceIdentity, trace_mul_comm]

theorem neIffZeroApplyEq (hJImpl : J ∈ pts L) {U : subringInProof_5 n K} (s : Sub L U) (u : ∀ x ∈ U, IsNilpotent (ad L K x)) {A : Set (MatrixMvPolynomialCondition n K)}
    (hA : ∀ z ∈ A, ∀ x ∈ U, ad L K z *ᵥ x ∈ U) (f : ∀ h (N : subringInProof_5 n K), (∀ z ∈ A, ∀ w ∈ (K ∙ h) ⊔ N, ad L K z *ᵥ w ∈ N) →
      ∃ h', h - h' ∈ N ∧ ∀ x ∈ U, ad L K h' *ᵥ x = 0) : U ≤ ⊥ := by
  obtain ⟨N, ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩, valuationBound⟩ := (wellFounded_gt (α := subringInProof_5 n K)).has_min {N | U ≤ N ∧ Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z ∈ A, ∀ x ∈ N, ad L K z *ᵥ x ∈ N} ⟨U, le_rfl, s, u, hA⟩
  obtain ⟨m, e⟩ := submoduleEqBot_2 n2Impl toNNRealSubmodule
  obtain ⟨o, oneMemPow, powBoundInProof⟩ := submoduleEqV (K := K) hJImpl
  obtain ⟨Q, q1Impl, q2Impl⟩ := lieIff_4 L N
  have l1 : N ≤ Q := fun x a => (q2Impl x).2 (n2Impl x a)
  have l2Impl : N ≤ o Q := fun x a => (oneMemPow _ x).2 fun z b => (traceIdentity _ _).trans (traceEqZero_5 (fun k => (submoduleInProof_235 L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact submoduleMembership_64 ((q2Impl z).1 b) (fun _ _ => Submodule.mem_top) _ _ (submoduleMembership_14 k x a v c))
  have expLeNorm : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (oneMemPow _ _).2 fun w c =>
    neg_eq_zero.1 ((vecMulTransposeDotProductMulVecEq z w x).symm.trans ((oneMemPow _ x).1 b _ (q1Impl z a w c)))
  have logLeMul : Q ⊓ o Q = N := ((le_inf l1 l2Impl).eq_of_not_lt (valuationBound _ ⟨n1.trans (le_inf l1 l2Impl), fun x a z b =>
    ⟨q1Impl x a.1 z b.1, expLeNorm x a.1 z b.2⟩, fun x a => isNilpotentInProof_3 hJImpl ((q2Impl x).1 a.1) fun w c => (oneMemPow _ x).1 a.2 w ((q2Impl w).2 c),
    fun z a x b => ⟨q1Impl z ((q2Impl z).2 (powBoundInProof_3 z a)) x b.1, expLeNorm z ((q2Impl z).2 (powBoundInProof_3 z a)) x b.2⟩⟩)).symm
  have addBound_3 : ∀ k, (submoduleInProof_235 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => logLeMul.le ⟨(q2Impl v).2 fun x b => mulVecDotProductEq v x ▸ neg_mem (c (submoduleMembership_14 k x b v a)),
        antitoneGtSubmodule (fun x b => expLeNorm x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := endIdentity_2 hJImpl (e N) (fun x a z b => (oneMemPow _ z).1 (l2Impl b) x (l1 a)) fun z c =>
    (q2Impl z).1 ((powBoundInProof Q).le ((oneMemPow _ z).2 fun x a => c x (addBound_3 m ((e _).trans_le bot_le) a)))
  have killingFormEqZero : ∀ {i j : K} {y}, i + j ≠ 0 → ad L K h *ᵥ y = j • y → End.eigenspace (ad L K h).mulVecLin i ≤ valuationLtOne_3 L y :=
    fun {i j y} d b x a => by
      have := vecMulTransposeDotProductMulVecEq (L := L) h x y
      rw [b, show ad L K h *ᵥ x = _ from End.mem_eigenspace_iff.1 a, mulVec_smul, dotProduct_smul, smul_dotProduct,
        eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero_iff_right d] at this
      exact this
  have up : ∀ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k ≤ N := fun k p => h2 ▸ le_iSup₂_of_le k p le_rfl
  have hN : N ≤ N.comap (ad L K h).mulVecLin := h2.trans_le (iSup₂_le fun k p x a =>
    (congrArg (· ∈ N) (End.mem_eigenspace_iff.1 a)).mpr (N.smul_mem _ (up k p a)))
  have hQ : Q ≤ N.comap (ad L K h).mulVecLin := (Q.eq_iSup_inf_genEigenspace (f := (ad L K h).mulVecLin) 1
    (q1Impl h ((q2Impl h).2 hN)) (top_le_iff.1 (h1.ge.trans (iSup_le fun k => le_iSup_of_le (k : K) le_rfl)))).trans_le
      (iSup_le fun μ x a => by
        have b := End.mem_eigenspace_iff.1 a.2
        refine (congrArg (· ∈ N) b).mpr (by_contra fun d => d (vEqZero_19 hJImpl (v := x) (h1.ge.trans (iSup_le fun k => ?_)) ▸ by simp))
        obtain p | p := lt_or_ge 0 k
        · exact fun y c => (traceIdentityTraceMulCommEq y x).trans ((oneMemPow _ y).1 (l2Impl (up k p c)) x a.1)
        refine killingFormEqZero (fun z => d ?_) b
        obtain rfl := neg_eq_of_add_eq_zero_right z
        exact p.eq_or_lt.elim (by simp [·]) fun p => N.smul_mem _ (up (-k) (neg_pos.2 p) (Int.cast_neg (R := K) k ▸ a.2)))
  have inj : ∀ x ∈ N, ad L K h *ᵥ x = 0 → x = 0 := fun x a b => vEqZero_19 hJImpl (h1.ge.trans (iSup_le fun k =>
    (eq_or_ne k 0).elim (fun z y c => (traceIdentityTraceMulCommEq y x).trans (h2.trans_le (iSup₂_le fun j p => killingFormEqZero (by simpa [z] using p.ne')
      (End.mem_eigenspace_iff.1 c)) a)) fun z => killingFormEqZero (j := 0) (by simpa using z) (b.trans (zero_smul K x).symm)))
  obtain ⟨h', a, b⟩ := f h N fun z a => show _ ≤ N.comap (ad L K z).mulVecLin from sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((congrArg (· ∈ N) (mulVecDotProductEq z h)).mpr (neg_mem (hQ ((q2Impl z).2 (powBoundInProof_3 z a))))))
      (powBoundInProof_3 z a)
  refine fun x p => e N ▸ m.rec (n1 p) fun k ih => ?_
  have le := antitoneGtSubmodule n2Impl (k + 1).zero_le
  obtain ⟨y, t⟩ := LinearMap.surjective_of_injective (f := (ad L K h).mulVecLin.restrict (submoduleMembership_64 hN hN (k + 1)))
    ((injective_iff_map_eq_zero _).2 fun y t => Subtype.ext (inj _ (le y.2) (congrArg Subtype.val t))) ⟨_, submoduleMembership_14 k _ a x ih⟩
  refine sub_eq_zero.1 (inj _ (sub_mem (le y.2) (n1 p)) ?_) ▸ y.2
  rw [mulVec_sub, show ad L K h *ᵥ y.1 = _ from congrArg Subtype.val t]
  simp [subIdentity, sub_mulVec, b x p]

variable [CharZero F] {φ : O →+* F} {hs : Function.Surjective φ} (hQ : ∀ q : ℚ, (q : K) ∈ O) {Z S U : subringInProof_5 n K}
  (s : Sub L S) (h : submoduleSubgroup_2 L (polynomialIdentity φ hs S)) (it : Z ≤ Submodule.span K {z ∈ Z | subalgebraInProof O z ∧ ∃ c, Zd c (ad L K z)})
include hQ s h it
theorem avImpl (zeroLocusGt : ∀ a ∈ Z, CommuteIsHomogeneousCondition L a (Z ⊔ S)) {P Q : subringInProof_5 n F} (l : Q ≤ P)
    (p : ∀ x ∈ (polynomialIdentity φ hs Z ∪ polynomialIdentity φ hs S : Set _), ∀ w ∈ P, ad L F x *ᵥ w ∈ Q) {m} (a : m ∈ P) :
    ∃ c : MatrixMvPolynomialCondition n O, m - φ ∘ c ∈ Q ∧ CommuteIsHomogeneousCondition L (O.subtype ∘ c) (Z ⊔ S) := by
  obtain ⟨T, ⟨t1, t2, c, g⟩, valuationBound⟩ := (wellFounded_gt (α := subringInProof_5 n K)).has_min {T | S ≤ T ∧ T ≤ Z ⊔ S ∧ ∃ c : MatrixMvPolynomialCondition n O,
      m - φ ∘ c ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ c) = 0} ⟨S, le_rfl, le_sup_right, by
    obtain ⟨z, z1Impl, z2Impl⟩ := h.subMemQ_2 l (fun x a => p x (.inr a)) a
    obtain ⟨c, rfl, e⟩ := lift s h z1Impl
    exact ⟨c, z2Impl, e⟩⟩
  refine ⟨c, g.1, fun b q => (mulVecDotProductEq _ b).trans (neg_eq_zero.2 (g.2 b (sup_le (it.trans (Submodule.span_le.2
    fun z ⟨z1Impl, z2Impl, k, powMemAddSubmonoid⟩ => ?_)) t1 q)))⟩
  obtain ⟨b, rfl⟩ : ∃ b : MatrixMvPolynomialCondition n O, z = O.subtype ∘ b := ⟨fun i => ⟨_, z2Impl i⟩, rfl⟩
  have key : ∀ t : Finset ℤ, 0 ∉ t → ∃ d : MatrixMvPolynomialCondition n O, (m - φ ∘ d ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ d) = 0) ∧ ∃ u : K,
      O.subtype ∘ d = u • Polynomial.aeval (ad L K (O.subtype ∘ b)) (∏ i ∈ t, (Polynomial.X - Polynomial.C i)) *ᵥ
        (O.subtype ∘ c) := Finset.induction (fun _ => ⟨c, g, 1, by simp⟩) fun i t subringInProof_24 ih i0 => by
    obtain ⟨d, ⟨d1, d2⟩, u, e⟩ := ih (mt Finset.mem_insert_of_mem i0)
    have r : O.subtype ∘ (d - (⟨_, hQ (i : ℚ)⁻¹⟩ : O) • ad L O b *ᵥ d) =
        O.subtype ∘ d - (i : K)⁻¹ • ad L K (O.subtype ∘ b) *ᵥ (O.subtype ∘ d) := by
      rw [← colIdentityEqAlgebraMap]; ext; simp
    refine ⟨_, ⟨?_, fun x a => ?_⟩, -(i : K)⁻¹ * u, r.trans ?_⟩
    · convert add_mem d1 (Q.smul_mem (φ ⟨_, hQ (i : ℚ)⁻¹⟩) (p _ (.inl ⟨b, z1Impl, rfl⟩) (φ ∘ d) (by simpa using sub_mem a (l d1))))
        using 1
      rw [← colIdentityEqAlgebraMap]; ext; simp [sub_add]
    · rw [r, mulVec_sub, mulVec_smul, arithmeticEqMvPolynomial, d2 x a, mulVecDotProductEq x, show ad L K _ *ᵥ x = 0 from zeroLocusGt _ z1Impl x (t2 a)]
      simp [valueEqZero]
    · rw [Finset.prod_insert subringInProof_24, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← mulVec_mulVec, mul_smul,
        ← mulVec_smul _ u, ← e, sub_mulVec, eq_intCast, intCast_mulVec, neg_smul, smul_sub, neg_sub,
        inv_smul_smul₀ (Int.cast_ne_zero.2 fun z => i0 (z ▸ Finset.mem_insert_self i t))]
  obtain ⟨d, g', u, e⟩ := key _ ((Finset.Icc (-k : ℤ) k).notMem_erase 0)
  refine (le_sup_left.eq_of_not_lt (valuationBound (T ⊔ K ∙ _) ⟨le_sup_of_le_left t1, sup_le t2 ((Submodule.span_singleton_le_iff_mem
    _ _).2 (Submodule.mem_sup_left z1Impl)), d, g'.1, show _ ≤ LinearMap.ker ((mulVecBilin K K).flip _ ∘ₗ matrixInProof_14 L K) from sup_le
      g'.2 ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  rw [Zd, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul, map_zero, sub_zero, Polynomial.aeval_X] at powMemAddSubmonoid
  change ad L K _ *ᵥ _ = 0
  rw [e, mulVec_smul, mulVec_mulVec, powMemAddSubmonoid, zero_mulVec, smul_zero]

theorem algebIdentity (hJImpl : J ∈ pts L) (hU : submoduleSubgroup_2 L U) (l : S ≤ U) (zeroLocusGt : ∀ a ∈ Z, CommuteIsHomogeneousCondition L a (Z ⊔ U))
    (fx : ∀ a, CommuteIsHomogeneousCondition L a (Z ⊔ S) → CommuteIsHomogeneousCondition L a U) : submonoidInProof_5 L O 1 U := submonoidInProof_22 (φ := φ) (hs := hs) fun x m a => by
  obtain ⟨o, oneMemPow, -⟩ := submoduleEqV (K := F) hJImpl
  have u := polynomialIdentityMembership (φ := φ) (hs := hs) hU.1
  have le : polynomialIdentity φ hs S ≤ polynomialIdentity φ hs U := fun _ a => a.imp fun _ b => ⟨l b.1, b.2⟩
  have z : ∀ a ∈ polynomialIdentity φ hs Z, ∀ b ∈ polynomialIdentity φ hs U, ad L F a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact polynomialIdentityEqZero (zeroLocusGt _ p _ (Submodule.mem_sup_right q))
  have v := @avImpl _ _ _ _ _ _ _ _ _ _ _ hQ _ _ s h it fun a p b q => zeroLocusGt a p b (sup_le_sup_left l Z q)
  have r : ∀ a ∈ polynomialIdentity φ hs U, ∀ b ∈ polynomialIdentity φ hs U ⊓ o (polynomialIdentity φ hs U), ad L F a *ᵥ b ∈ polynomialIdentity φ hs U ⊓ o (polynomialIdentity φ hs U) :=
    fun a p b q => ⟨u a p b q.1, (oneMemPow _ _).2 fun w c =>
      neg_eq_zero.1 ((vecMulTransposeDotProductMulVecEq a w b).symm.trans ((oneMemPow _ b).1 q.2 _ (u a p w c)))⟩
  have r1 := fun a p => (iBound.2 r (x := a) p).1
  have r2 := fun a p => submoduleMembership_64 (u a p) (r a p) 1
  have c := iBound.1 (neIffZeroApplyEq hJImpl (fun a p => r2 a (r1 a p)) (fun a p => isNilpotentInProof_3 hJImpl (u a (r1 a p)) fun w t =>
    (traceIdentityTraceMulCommEq _ _).trans ((iBound (V := polynomialIdentity φ hs U ⊓ o (polynomialIdentity φ hs U)) (Q := valuationLtOne_3 L w)).2 (fun a p b q => (vecMulTransposeDotProductMulVecEq a b w).trans (neg_eq_zero.2 ((traceIdentityTraceMulCommEq _ _).trans
      ((oneMemPow _ b).1 q.2 _ (mulVecDotProductEq a w ▸ neg_mem (t a p)))))) p)) (A := polynomialIdentity φ hs Z ∪ polynomialIdentity φ hs S)
    (fun a p b q => p.elim (fun p => z a p b (r1 b q) ▸ zero_mem _) fun p => r2 a (le p) b q) fun g N p => by
      obtain ⟨c, c1, c2⟩ := v le_sup_right p (Submodule.mem_sup_left (Submodule.mem_span_singleton_self g))
      exact ⟨_, c1, fun y q => (r1 y q).elim fun b t => t.2 ▸ polynomialIdentityEqZero (fx _ c2 _ t.1)⟩)
  refine vEqZero_19 hJImpl fun y _ => ?_
  obtain ⟨d, d1, d2⟩ := v (Q := valuationLtOne_3 L x) le_top (fun b p w _ => (vecMulTransposeDotProductMulVecEq b w x).trans (by
    rw [p.elim (z b · x m) fun p => c b (le p) x ⟨m, (oneMemPow _ x).2 fun w t => (traceIdentityTraceMulCommEq _ _).trans (a w t)⟩, mulVec_zero,
      dotProduct_zero, neg_zero])) (m := y) trivial
  obtain ⟨x, m, rfl⟩ := m
  have k : x ⬝ᵥ isKillingDistinct L O *ᵥ d = 0 := Subtype.ext ((mapMatrixIdentity_6 O.subtype x d).trans (hU.perfectFieldResidueField (Q := valuationLtOne_3 L (O.subtype ∘ d))
    (fun a p b _ => (vecMulTransposeDotProductMulVecEq a b _).trans (by
      rw [mulVecDotProductEq a, show ad L K _ *ᵥ a = 0 from fx _ d2 a p, neg_zero, mulVec_zero, dotProduct_zero, neg_zero])) m :))
  exact (Submodule.sub_mem_iff_left _ (show φ ∘ d ∈ valuationLtOne_3 L (φ ∘ x) from (traceIdentityTraceMulCommEq _ _).trans
    ((mapMatrixIdentity_6 φ x d).symm.trans (k ▸ map_zero φ)))).1 d1

end PureShimura.BinaryPolynomialImpl.W
