import P.PureShimuraVarieties.SymplecticEmbeddings.Submodule

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {N V Q : Submodule K (MatrixMvPolynomialCondition n K)} {z : MatrixMvPolynomialCondition n K}

theorem iBound : submoduleInProof_235 L N V ≤ Q ↔ ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ Q :=
  Submodule.span_le.trans ⟨fun h x a v b => h ⟨x, a, v, b, rfl⟩, fun h _ ⟨x, a, v, b, e⟩ => e ▸ h x a v b⟩
theorem submoduleMembership_14 (k : ℕ) : ∀ x ∈ N, ∀ v ∈ (submoduleInProof_235 L N)^[k] V, ad L K x *ᵥ v ∈ (submoduleInProof_235 L N)^[k + 1] V :=
  iBound.1 (Function.iterate_succ_apply' _ k V).ge
theorem submoduleMembership_64 (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ v ∈ V, ad L K z *ᵥ v ∈ V) (k : ℕ) :
    ∀ v ∈ (submoduleInProof_235 L N)^[k] V, ad L K z *ᵥ v ∈ (submoduleInProof_235 L N)^[k] V := by
  induction k with
  | zero => exact h'
  | succ k ih =>
    exact fun v c => (iBound (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a w b => (congrArg (· ∈ _)
      (arithmeticEqMvPolynomial z x w)).mpr (add_mem (submoduleMembership_14 k _ (h x a) w b) (submoduleMembership_14 k x a _ (ih w b))))
      ((Function.iterate_succ_apply' _ k V).le c)
theorem antitoneGtSubmodule (h : ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ V) : Antitone fun k => (submoduleInProof_235 L N)^[k] V :=
  Monotone.antitone_iterate_of_map_le (fun _ _ l => iBound.2 fun x a v b => iBound.1 le_rfl x a v (l b)) (iBound.2 h)

section
variable {R : Type} [Field R] [Algebra K R]
theorem algebraMapIdentity_49 (φ : R →ₗ[K] K) (A : FlipCondition n K) (w : MatrixMvPolynomialCondition n R) : φ ∘ (A.map (algebraMap K R) *ᵥ w) = A *ᵥ (φ ∘ w) :=
  funext fun i => by simp [mulVec, dotProduct, ← Algebra.smul_def]
theorem algebraMapIdentity_123 (x : MatrixMvPolynomialCondition n K) : ad L R (algebraMap K R ∘ x) = (ad L K x).map (algebraMap K R) :=
  Matrix.ext fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
theorem ackMembershipMembership {y : MatrixMvPolynomialCondition n R} (h : y ∈ Submodule.span R ((algebraMap K R ∘ ·) '' (N : Set (MatrixMvPolynomialCondition n K)))) :
    ∀ φ : R →ₗ[K] K, φ ∘ y ∈ N := by
  induction h using Submodule.span_induction with
  | mem y h =>
    obtain ⟨x, h, rfl⟩ := h
    exact fun φ => (congrArg (· ∈ N) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
      (congrArg φ (Algebra.algebraMap_eq_smul_one _).symm))).mp (N.smul_mem (φ 1) h)
  | zero => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_zero)).mpr N.zero_mem
  | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_add _ _)).mpr (N.add_mem (hy φ) (hz φ))
  | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft K c)
end

variable [CharZero K] {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L)
include hJImpl
theorem isNilpotentInProof_3 (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ w, (∀ x ∈ N, ad L K w *ᵥ x ∈ N) → w ⬝ᵥ isKillingDistinct L K *ᵥ z = 0) :
    IsNilpotent (ad L K z) := by
  obtain ⟨R, _, _, _, _⟩ : ∃ (R : Type) (_ : Field R) (_ : Algebra K R), IsAlgClosed R ∧ CharZero R :=
    ⟨AlgebraicClosure K, _, inferInstance, inferInstance, inferInstance⟩
  refine (IsNilpotent.map_iff (f := (algebraMap K R).mapMatrix) (map_injective (algebraMap K R).injective)).1
    ((congrArg IsNilpotent (algebraMapIdentity_123 z)).mp (isNilpotentInProof_12 _ ((Submodule.span R ((algebraMap K R ∘ ·) ''
      (N : Set (MatrixMvPolynomialCondition n K)))).map (matrixInProof_14 L R)) ?_ fun y k => ?_))
  · rintro _ ⟨x, a, rfl⟩
    refine ⟨_, ?_, mulIdentity_3 _ x⟩
    rw [SetLike.mem_coe, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ a
    rintro _ ⟨x', a', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, algebraMapIdentity_123]
    exact Submodule.subset_span ⟨_, h x' a', funext fun i => (algebraMap K R).map_mulVec _ x' i⟩
  obtain ⟨w, w1Impl, w2Impl⟩ := traceIdentity_54 hJImpl y
  rw [← w1Impl]
  refine (forall_dual_apply_eq_zero_iff K _).1 fun φ => Eq.trans ?_ ((traceIdentityTraceMulCommEq _ _).trans (h' (φ ∘ w) fun x a => ?_))
  · rw [← algebraMapIdentity_49, show isKillingDistinct L R = (isKillingDistinct L K).map (algebraMap K R) from Matrix.ext fun i j => by simp [isKillingDistinct]]
    simp [dotProduct, ← Algebra.smul_def]
  · obtain ⟨v, v1, v2⟩ := k _ ⟨_, Submodule.subset_span ⟨x, a, rfl⟩, rfl⟩
    rw [mulVecDotProductEq, neg_mem_iff, ← algebraMapIdentity_49, ← algebraMapIdentity_123, mulVecDotProductEq, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (detNeZero (R := R) hJImpl).isUnit) (dotProduct_eq _ _ fun u => (dotProduct_comm _ _).trans ((w2Impl _ u).trans
        ((congrArg (fun A => (A * ad L R u).trace) v2.symm).trans (((traceIdentityTraceMulCommEq u v).trans (traceIdentity v u)).symm.trans
          (dotProduct_comm _ _)))))]
    exact ackMembershipMembership (neg_mem v1) φ

theorem endIdentity_2 {m : ℕ} (e : (submoduleInProof_235 L N)^[m] N = ⊥) (h : ∀ x ∈ N, ∀ z ∈ N, x ⬝ᵥ isKillingDistinct L K *ᵥ z = 0)
    (h' : ∀ z, (∀ x ∈ N, x ⬝ᵥ isKillingDistinct L K *ᵥ z = 0) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N) : ∃ h : MatrixMvPolynomialCondition n K,
    ⨆ k : ℤ, End.eigenspace (ad L K h).mulVecLin k = ⊤ ∧ N = ⨆ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k := by
  obtain ⟨o, oneMemPow, powBoundInProof⟩ := submoduleEqV (K := K) hJImpl
  obtain ⟨G, g1, g2⟩ : ∃ G : ℤ → Submodule K (MatrixMvPolynomialCondition n K), (∀ k : ℕ, G (k + 1) = (submoduleInProof_235 L N)^[k] N) ∧
      ∀ k : ℕ, G (-k) = o ((submoduleInProof_235 L N)^[k] N) :=
    ⟨fun j => if 0 < j then (submoduleInProof_235 L N)^[(j - 1).toNat] N else o ((submoduleInProof_235 L N)^[(-j).toNat] N), fun k => by
      simp [show (0 : ℤ) < k + 1 by omega], fun k => by simp⟩
  have cs : ∀ j : ℤ, (∃ k : ℕ, j = k + 1) ∨ j = -(0 : ℕ) ∨ ∃ k : ℕ, j = -(k + 1 : ℕ) := fun j => by
    rcases lt_trichotomy j 0 with c | c | c
    exacts [.inr (.inr ⟨(-j - 1).toNat, by omega⟩), .inr (.inl c), .inl ⟨(j - 1).toNat, by omega⟩]
  have continuousLinearMapInProof : ∀ k : ℕ, G (-(k + 1 : ℕ) + 1) = o ((submoduleInProof_235 L N)^[k] N) := fun k => (congrArg G (by omega)).trans (g2 k)
  have subgroupInProof_2 : ∀ k : ℕ, G (k + 1 + 1) = (submoduleInProof_235 L N)^[k + 1] N := fun k => g1 (k + 1)
  have decayLog : G (-(0 : ℕ) + 1) = N := g1 0
  have d : ∀ i, G (i + 1) = o (G (-i)) := fun i => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [(subgroupInProof_2 k).trans ((congrArg o (g2 (k + 1))).trans (powBoundInProof _)).symm, decayLog.trans ((congrArg o (g2 0)).trans (powBoundInProof _)).symm,
      (continuousLinearMapInProof k).trans (congrArg o ((congrArg G (by omega)).trans (g1 k)).symm)]
  have analyticAtGtPolynomial := antitoneGtSubmodule fun z a => h' z fun x b => h x b z a
  have a : Antitone G := antitone_int_of_succ_le fun j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [subgroupInProof_2, g1]
      exact analyticAtGtPolynomial k.le_succ
    · rw [decayLog, g2]
      exact fun z a => (oneMemPow _ z).2 fun x b => h x b z a
    · rw [continuousLinearMapInProof, g2]
      exact fun z a => (oneMemPow _ z).2 fun x b => (oneMemPow _ z).1 a x (analyticAtGtPolynomial k.le_succ b)
  have s : ∀ x ∈ N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + 1) := fun x a j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [subgroupInProof_2, g1]
      exact submoduleMembership_14 k x a
    · rw [decayLog, g2]
      exact fun z b => mulVecDotProductEq x z ▸ neg_mem (h' z ((oneMemPow _ z).1 b) x a)
    · rw [continuousLinearMapInProof, g2]
      exact fun z b => (oneMemPow _ _).2 fun v c => neg_eq_zero.1 ((vecMulTransposeDotProductMulVecEq x v z).symm.trans ((oneMemPow _ z).1 b _ (submoduleMembership_14 k x a v c)))
  have p : ∀ k : ℕ, ∀ x ∈ (submoduleInProof_235 L N)^[k] N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + (k + 1)) := fun k => by
    induction k with
    | zero => exact s
    | succ k ih =>
      intro x c j z t
      rw [mulVecDotProductEq, neg_mem_iff]
      refine (iBound (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a v b => ?_)
        ((Function.iterate_succ_apply' _ k N).le c)
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecDotProductEq, neg_mem_iff, eq_sub_of_add_eq (arithmeticEqMvPolynomial x v z).symm]
      exact sub_mem ((congrArg G (by omega)).le (s x a _ _ (ih v b j z t)))
        ((congrArg G (by omega)).le (ih v b _ _ (s x a j z t)))
  replace p : ∀ i, 0 < i → ∀ x ∈ G i, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + i) := fun i c => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [g1 k ▸ p k, by omega, by omega]
  have t : G (-m) = ⊤ := (g2 m).trans (eq_top_iff.2 fun z _ => (oneMemPow _ z).2 fun x a =>
    (congrArg (· ⬝ᵥ _) (e.le a)).trans (zero_dotProduct _))
  obtain ⟨y, hy⟩ := addEqEnd_2 hJImpl G m a t ((g1 m).trans e) (fun i j x b z c => by
    rcases lt_or_ge 0 i with k | k
    · exact add_comm j i ▸ p i k x b j z c
    rcases lt_or_ge 0 j with k' | k'
    · exact mulVecDotProductEq x z ▸ neg_mem (p j k' z c i x b)
    rw [← sub_add_cancel (i + j) 1, d, oneMemPow]
    intro u v
    rw [← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, neg_dotProduct, neg_eq_zero]
    exact (oneMemPow _ z).1 ((d (j - 1)).le ((congrArg G (by omega)).le c)) _ ((congrArg G (by omega)).le
      (p _ (by omega) u v i x b))) fun i z c => (d i).ge ((oneMemPow _ z).2 c)
  exact ⟨y, eq_top_iff.2 (((t.symm.trans (congrArg G (by omega))).trans (hy (-m - 1))).trans_le
    (iSup₂_le_iSup _ _)), (g1 0).symm.trans (hy 0)⟩

omit hJImpl
theorem lieInProof_59 : Lie.SubringContainsSpecialLinear_3 := by
  rintro n L K _ _ ⟨J, hJImpl⟩ U s - u
  obtain ⟨N, ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩, valuationBound⟩ := (wellFounded_gt (α := Submodule K (MatrixMvPolynomialCondition n K))).has_min {N | U ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ g, Lie.IsUnitCondition L g → U.map (mulVecLin g) = U → N.map (mulVecLin g) = N}
    ⟨U, le_rfl, s, u, fun _ _ => id⟩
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
    fun g a b => by
      obtain ⟨g', e'⟩ := a.1.exists_right_inv
      have i : Function.Injective (mulVecLin g) := mulVec_injective_iff_isUnit.2 a.1
      have k : ∀ V : Submodule K (MatrixMvPolynomialCondition n K), (∀ x ∈ V, g *ᵥ x ∈ V) → V.map (mulVecLin g) = V := fun V c =>
        Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 c)
          (Submodule.equivMapOfInjective _ i V).finrank_eq.symm
      have k1Impl := k Q fun z c => (q2Impl _).2 fun x t => by
        obtain ⟨x', t', rfl⟩ := (powBoundInProof_3 g a b).ge t
        exact (powBoundInProof_3 g a b).le ⟨_, (q2Impl z).1 c x' t', MvPolynomialIsHomogeneousCondition.colIdentity a.2 z x'⟩
      rw [Submodule.map_inf _ i, k1Impl, k _ fun x c => (oneMemPow _ _).2 fun z t => ?_]
      obtain ⟨z', t', rfl⟩ := k1Impl.ge t
      rw [mulVecLin_apply, ← vecMul_transpose g z', ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, MvPolynomialIsHomogeneousCondition.isKillingDistinct a.2 e']
      exact (oneMemPow _ x).1 c z' t'⟩)).symm
  have addBound_3 : ∀ k, (submoduleInProof_235 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => logLeMul.le ⟨(q2Impl v).2 fun x b => mulVecDotProductEq v x ▸ neg_mem (c (submoduleMembership_14 k x b v a)),
        antitoneGtSubmodule (fun x b => expLeNorm x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := endIdentity_2 hJImpl (e N) (fun x a z b => (oneMemPow _ z).1 (l2Impl b) x (l1 a)) fun z c =>
    (q2Impl z).1 ((powBoundInProof Q).le ((oneMemPow _ z).2 fun x a => c x (addBound_3 m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun g a b => h2 ▸ powBoundInProof_3 g a b⟩

end PureShimura.L
