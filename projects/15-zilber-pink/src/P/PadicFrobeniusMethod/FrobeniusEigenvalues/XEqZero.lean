import P.PadicFrobeniusMethod.FrobeniusEigenvalues.LowerTriple
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix PureShimura.L PureShimura.ChevalleyGroups.Jm Polynomial
open IsNilpotent (exp)
variable {K : Type} [Field K] [CharZero K]
theorem isNilpotentInProof_15 {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A] {H F : A} (h : H * F = F * H - (2 : K) • F) :
    IsNilpotent F := by
  have k : ∀ m : ℕ, H * F ^ m - F ^ m * H = (-2 * m : K) • F ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, eq_add_of_sub_eq ih, add_mul, mul_assoc _ H, h, mul_sub, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
      push_cast
      module
  by_contra a
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (-2 * m : K)) (fun i j e => by simpa using e) (fun m => ?_)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (k m), fun e => a ⟨m, e⟩⟩
theorem vEqZero_33 {V : Type} [AddCommGroup V] [Module K V] {E F H : Module.End K V} (h1 : ∀ v, E (F v) = F (E v) + H v)
    (h2 : ∀ v, E (H v) = H (E v) - (2 : K) • E v) (h3 : ∀ v, H (F v) = F (H v) - (2 : K) • F v) (n : IsNilpotent F) {W : Set V}
    (w : ∀ v ∈ W, ∀ i : ℕ, H v - (i : K) • v ∈ W ∧ (H v = (i : K) • v → v = 0)) : ∀ v ∈ W, E v = 0 → v = 0 := by
  have a : ∀ (i : ℕ) v, H ((F ^ i) v) = (F ^ i) (H v) - (2 * i : K) • (F ^ i) v := fun i v => by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ', Module.End.mul_apply, h3, ih, map_sub, map_smul]
      push_cast
      module
  have b : ∀ (i : ℕ) v, E v = 0 → E ((F ^ (i + 1)) v) = (i + 1 : K) • (F ^ i) (H v - (i : K) • v) := fun i v e => by
    induction i with
    | zero => simp [h1, e]
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, h1, ih, a]
      simp only [pow_succ', Module.End.mul_apply, map_sub, map_smul]
      push_cast
      module
  have c : ∀ m : ℕ, ∀ v ∈ W, E v = 0 → (F ^ m) v = 0 → v = 0 := fun m => by
    induction m with
    | zero => exact fun _ _ _ e => e
    | succ m ih =>
      refine fun v s e f => (w v s m).2 (sub_eq_zero.1 (ih _ (w v s m).1 (by simp [h2, e]) ?_))
      have := b m v e
      rw [f, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_add_one_ne_zero m)
  obtain ⟨m, hm⟩ := n
  exact fun v s e => c m v s e (by rw [hm]; rfl)
variable {n : ℕ} {L : LieLattice n}
omit [CharZero K] in
theorem minpolyIdentity_13 (g : FlipCondition n K) : minpoly K (toLinAlgEquiv' g) = minpoly K g := minpoly.algEquiv_eq toLinAlgEquiv' g
theorem endIff {g : FlipCondition n K} : SSImpl g ↔ Module.End.IsSemisimple (toLinAlgEquiv' g) :=
  ⟨fun h => Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.squarefree (minpolyIdentity_13 g ▸ minpoly.aeval _ _),
    fun h => PerfectField.separable_iff_squarefree.2 (minpolyIdentity_13 g ▸ h.minpoly_squarefree)⟩
theorem SSImpl.sNeMass {g : FlipCondition n K} (h : SSImpl g) (c : K) {N : FlipCondition n K} (nlImpl : IsNilpotent N) (k : Commute g N) {v : MatrixMvPolynomialCondition n K}
    (e : g *ᵥ v - c • v = N *ᵥ v) : g *ᵥ v = c • v :=
  sub_eq_zero.1 (evalInProof (D := toLinAlgEquiv' g - algebraMap K _ c) (M := toLinAlgEquiv' N)
    (Module.End.isSemisimple_sub_algebraMap_iff.2 (endIff.1 h)) (nlImpl.map toLinAlgEquiv')
    ((k.map toLinAlgEquiv').sub_left (Algebra.commutes c _)) (β := v) (by simpa using e) :)
theorem SSImpl.starIdentity {g : FlipCondition n K} (h : SSImpl g) (c : K) {v : MatrixMvPolynomialCondition n K} (e : g *ᵥ (g *ᵥ v - c • v) = c • (g *ᵥ v - c • v)) :
    g *ᵥ v = c • v := by
  obtain ⟨q, a, b, d⟩ := vIdentity_18 (endIff.1 h) (toLinAlgEquiv' g - algebraMap K (Module.End K (MatrixMvPolynomialCondition n K)) c :) fun v e => by
    simpa [mulVec_sub, mulVec_smul] using congrArg (g *ᵥ ·) e
  obtain ⟨w, m, k⟩ := d v
  refine sub_eq_zero.1 (b (g *ᵥ v - c • v) ?_ (by simpa [sub_eq_zero, -map_sub] using e))
  exact (show _ = g *ᵥ v - c • v from k) ▸ q.sub_mem (a w m) (q.smul_mem c m)
theorem existsIsNilpotentCommute (u : (isKillingDistinct L K).det ≠ 0) (h : MatrixMvPolynomialCondition n K) : ∃ (s : MatrixMvPolynomialCondition n K) (N : FlipCondition n K), SSImpl (ad L K s) ∧ IsNilpotent N ∧
    ad L K h = ad L K s + N ∧ ∀ x, Commute x (ad L K h) → Commute x N := by
  obtain ⟨m, m1, s, -, prodEqMul, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K h))
  obtain ⟨N, rfl⟩ := toLinAlgEquiv'.surjective m
  obtain ⟨S, rfl⟩ := toLinAlgEquiv'.surjective s
  have c : ∀ x, Commute x (ad L K h) → Commute x N := fun x a => toLinAlgEquiv'.injective (by
    rw [map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute m1 (a.map toLinAlgEquiv'))
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq, add_comm] at e
  have n : IsNilpotent N := (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 prodEqMul
  have k : Commute S N := by
    rw [eq_sub_of_add_eq e.symm]
    exact (c _ (Commute.refl _)).sub_left (Commute.refl N)
  have q := (endIff.2 s2).squarefree
  have z := minpoly.aeval K S
  obtain ⟨s, rfl⟩ := valuationBound_6 u (δ := S) fun x => by
    have := evalInProof (D := endInProof_4 S + matrixInProof_60 S - matrixInProof_89 S) (M := matrixInProof_89 N - (endInProof_4 N + matrixInProof_60 N)) (β := matrixInProof_14 L K)
      (Module.End.IsSemisimple.sub_of_commute ((commuteMatrix_4 S S).add_right (commuteMatrix_2 S S)).symm
        (Module.End.IsSemisimple.add_of_commute (commuteMatrix S S) (fromBlocksInProof_2.ssImpl q z) (mulOneEnd.ssImpl q z)) (germInProof.ssImpl q z))
      (((commuteMatrix_4 N N).add_right (commuteMatrix_2 N N)).isNilpotent_sub (germInProof.aevalEqZero_2 n) ((commuteMatrix N N).isNilpotent_add (fromBlocksInProof_2.aevalEqZero_2 n) (mulOneEnd.aevalEqZero_2 n)))
      ((((commuteMatrix_4 N S).symm.sub_right ((fromBlocksInProof_2.specIdentity_2 k).add_right (commuteMatrix S N))).add_left
        ((commuteMatrix_2 N S).symm.sub_right ((commuteMatrix N S).symm.add_right (mulOneEnd.specIdentity_2 k)))).sub_left
        ((germInProof.specIdentity_2 k).sub_right ((commuteMatrix_4 S N).add_right (commuteMatrix_2 S N)))) (LinearMap.ext fun x => by
        have := mulIdentity_3 (L := L) h x
        rw [e, add_mulVec, addIdentity_2] at this
        simp only [LinearMap.sub_apply, LinearMap.add_apply, matrixEqMul_15, toLin'ApplyEndEq, matrixEqMul_11, ← matrixIdentity_13]
        rw [eq_sub_of_add_eq this]
        noncomm_ring)
    have := LinearMap.congr_fun this x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, matrixEqMul_15, toLin'ApplyEndEq, matrixEqMul_11, ← matrixIdentity_13, LinearMap.zero_apply] at this
    exact eq_sub_of_add_eq (sub_eq_zero.1 this)
  exact ⟨s, N, endIff.2 s2, n, e, c⟩
theorem commuteInProof_41 {A : Type} [Ring A] [Algebra ℚ A] {x y : A} (a : IsNilpotent x) (k : Commute y (exp x)) : Commute y x := by
  obtain ⟨m, hm⟩ := a.isNilpotent_exp_sub_one
  obtain ⟨N, n1, n2Impl, toNNRealSubmodule⟩ := isNilpotentExp m (exp x - 1) (by rw [pow_succ, hm, zero_mul])
  have c := toNNRealSubmodule x ((isNilpotentIdentity_2 (Commute.refl x)).sub_right (Commute.one_right x))
  have z := c.neg_left.isNilpotent_add a.neg n1
  obtain ⟨d, d1, d2⟩ := cardGtSum z
  rw [IsNilpotent.exp_add_of_commute c.neg_left a.neg n1, n2Impl, add_sub_cancel, IsNilpotent.exp_neg_mul_exp_self a, add_assoc,
    left_eq_add, mul_assoc, ← mul_one_add, ((d2 _ (Commute.refl _)).isNilpotent_mul_right z).isUnit_one_add.mul_left_eq_zero,
    neg_add_eq_zero] at d1
  exact d1 ▸ toNNRealSubmodule y (k.sub_right (Commute.one_right y))
theorem aevalEqZero_16 {S : FlipCondition n K} (h : ∀ v, (∀ i : ℤ, ∃ w, v = S *ᵥ w - (i : K) • w) → v = 0) :
    ∃ s : Finset ℤ, aeval S (∏ i ∈ s, (X - C i : ℤ[X])) = 0 := by
  classical
  have f := (Module.End.finite_hasEigenvalue (toLinAlgEquiv' S)).preimage (f := Int.cast) Int.cast_injective.injOn
  refine ⟨f.toFinset, mulVec_injective (funext fun v => (h _ fun i => ?_).trans (zero_mulVec v).symm)⟩
  by_cases m : i ∈ f.toFinset
  · refine ⟨aeval S (∏ j ∈ f.toFinset.erase i, (X - C j : ℤ[X])) *ᵥ v, ?_⟩
    rw [← Finset.mul_prod_erase _ _ m, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  · obtain ⟨w, e⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero
      (toLinAlgEquiv' S - algebraMap K (Module.End K (MatrixMvPolynomialCondition n K)) i :)).2 fun w e => by_contra fun z => m (f.mem_toFinset.2
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 e), z⟩))) _
    exact ⟨w, e.symm⟩
theorem detNeZero_4 (u : (isKillingDistinct L ℚ).det ≠ 0) : (isKillingDistinct L K).det ≠ 0 := by
  rw [show isKillingDistinct L K = (Rat.castHom K).mapMatrix (isKillingDistinct L ℚ) from Matrix.ext fun i j => by simp [isKillingDistinct], ← RingHom.map_det]
  exact (_root_.map_ne_zero _).2 u
theorem xEqZero_19 (u : (isKillingDistinct L ℚ).det ≠ 0) {g : FlipCondition n K} (a : Lie.IsUnitCondition L g) : ∃ (s : FlipCondition n K) (e h : MatrixMvPolynomialCondition n K),
    (∃ t : Finset ℤ, aeval (ad L K h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) ∧ ad L K h *ᵥ e = (2 : K) • e ∧ IsNilpotent (ad L K e) ∧
    g = s * exp (ad L K e) ∧ Commute s (ad L K h) ∧ Commute s (ad L K e) ∧ (e = 0 → SSImpl g) ∧
    (∀ x, Commute x g → Commute x (ad L K e)) ∧
    ∀ x (k : ℤ), k < 0 → Commute x (ad L K e) → ad L K h * x - x * ad L K h = (k : K) • x → x = 0 := by
  obtain ⟨s, e, h, f, s1, s2, s3Impl, nlImpl, e1, e2, e3Impl, b1Impl, b2Impl, b3Impl⟩ := ChevalleyGroups.Jm.detCastDet_2 _ L K u g a
  obtain ⟨h', N, t1, t2, t3Impl, univPiFinset⟩ := existsIsNilpotentCommute (detNeZero_4 u) h
  simp only [Lie.colIdentity] at b1Impl b2Impl b3Impl
  have cN : Commute (ad L K h') N := by
    rw [eq_sub_of_add_eq t3Impl.symm]
    exact (univPiFinset _ (Commute.refl _)).sub_left (Commute.refl N)
  have sq : ∀ (c : K) v, ad L K h *ᵥ v = c • v → ad L K h' *ᵥ v = c • v := fun c v e => t1.sNeMass c t2.neg cN.neg_right (by
    rw [← e, t3Impl, add_mulVec, neg_mulVec, sub_add_cancel_left])
  have r1 : ad L K e * ad L K f = ad L K f * ad L K e + ad L K h := by rw [← b1Impl, mulIdentity_3, add_sub_cancel]
  have r2 : ∀ {h}, ad L K h *ᵥ e = (2 : K) • e → ad L K e * ad L K h = ad L K h * ad L K e - (2 : K) • ad L K e := fun b => by
    rw [← matrixMapSmulEq, ← b, mulIdentity_3, sub_sub_cancel]
  have addBound : ad L K h * ad L K f = ad L K f * ad L K h - (2 : K) • ad L K f := by
    rw [← matrixMapSmulEq, sub_eq_add_neg, ← matrixMapNegEq, ← b3Impl, mulIdentity_3, add_sub_cancel]
  have cs : ∀ {x}, s *ᵥ x = x → Commute s (ad L K x) := fun {x} b => (s1.2 x).trans (by rw [b])
  have ch : Commute s (ad L K h) := cs (by rw [← b1Impl, MvPolynomialIsHomogeneousCondition.colIdentity s1.2, e2, e3Impl])
  have cH : Commute (ad L K h') (ad L K h) := t3Impl ▸ (Commute.refl _).add_right cN
  refine ⟨s, e, h', aevalEqZero_16 fun v w => ?_, sq _ _ b2Impl, nlImpl, e1, ?_, cs e2, fun z => ?_, fun x c => commuteInProof_41 nlImpl ?_, fun x k mvPolynomialInProof c d => ?_⟩
  · let W := {v | ∀ i : ℤ, ∃ w, v = ad L K h' *ᵥ w - (i : K) • w}
    have p := vEqZero_33 (W := W) (E := toLin' (ad L K e)) (F := toLin' (ad L K f)) (H := toLin' (ad L K h))
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, r1, add_mulVec])
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, r2 b2Impl, sub_mulVec, smul_mulVec])
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, addBound, sub_mulVec, smul_mulVec]) ((isNilpotentInProof_15 addBound).map toLinAlgEquiv')
      fun v m i => ⟨fun j => (m j).elim fun w b => ⟨ad L K h *ᵥ w - (i : K) • w, by
        simp only [b, toLin'_apply, mulVec_sub, mulVec_smul, mulVec_mulVec, cH.eq]
        module⟩, fun b => by
        obtain ⟨w, rfl⟩ := m i
        exact sub_eq_zero.2 (t1.starIdentity _ (by simpa using sq _ _ b))⟩
    obtain ⟨m, hm⟩ := nlImpl
    suffices ∀ m : ℕ, ∀ v ∈ W, ad L K e ^ m *ᵥ v = 0 → v = 0 from this m v w (by rw [hm, zero_mulVec])
    intro m
    induction m with
    | zero => exact fun v _ b => by simpa using b
    | succ m ih =>
      refine fun v w b => p v w (ih _ (fun i => (w (i - 2)).elim fun w b => ⟨ad L K e *ᵥ w, ?_⟩)
        (by rwa [toLin'_apply, mulVec_mulVec, ← pow_succ]))
      simp only [b, toLin'_apply, mulVec_sub, mulVec_smul, mulVec_mulVec, r2 (sq _ _ b2Impl), sub_mulVec, smul_mulVec]
      push_cast
      module
  · rw [eq_sub_of_add_eq t3Impl.symm]
    exact ch.sub_right (univPiFinset s ch)
  · rw [e1, z, valueEqZero, IsNilpotent.exp_zero, mul_one]
    exact endIff.2 s2
  · obtain ⟨s, rfl⟩ := s1.1
    rw [← Units.inv_mul_eq_iff_eq_mul] at e1
    exact e1 ▸ (Algebra.commute_of_mem_adjoin_singleton_of_commute s3Impl c).units_inv_right.mul_right c
  · let A : FlipCondition n K → Module.End K (FlipCondition n K) := fun y => LinearMap.mulLeft K y - LinearMap.mulRight K y
    have A1 : ∀ y z, A y z = y * z - z * y := fun _ _ => rfl
    have subringInProof_2 : ∀ {y}, IsNilpotent y → IsNilpotent (A y) := fun {y} b => (LinearMap.commute_mulLeft_right y y).isNilpotent_sub
      ((LinearMap.isNilpotent_mulLeft_iff K y).2 b) ((LinearMap.isNilpotent_mulRight_iff K y).2 b)
    have A2 : ∀ {a b c : FlipCondition n K}, a * b = b * a + c → ∀ v, A a (A b v) = A b (A a v) + A c v := fun {a b c} r v => by
      simp only [A1, eq_sub_of_add_eq' r.symm]
      noncomm_ring
    have BallEncardCondition : ∀ {a b c : FlipCondition n K}, a * b = b * a - (2 : K) • c → ∀ v, A a (A b v) = A b (A a v) - (2 : K) • A c v :=
      fun {a b c} r v => by
        rw [A2 (r.trans (sub_eq_add_neg _ _)), A1 (-_), A1 c, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_sub]
        abel
    refine vEqZero_33 (W := {x | A (ad L K h') x = (k : K) • x}) (A2 r1) (BallEncardCondition (r2 b2Impl)) (BallEncardCondition addBound) (subringInProof_2 (isNilpotentInProof_15 addBound))
      (fun v (m : _ = _) i => ⟨?_, fun b => ?_⟩) x d (sub_eq_zero.2 c.eq.symm)
    · show _ = _
      rw [map_sub, A2 (c := 0) (cH.eq.trans (add_zero _).symm), m, map_smul, map_smul, m, A1 0]
      simp only [zero_mul, mul_zero, sub_zero, add_zero]
      module
    · have := evalInProof (D := algebraMap K _ ((i : K) - k)) (M := A N) (β := v) (Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id) (subringInProof_2 t2)
        (Algebra.commutes _ _) (by
          rw [Module.algebraMap_end_apply, sub_smul, ← b, ← m, t3Impl, A1, A1, A1]
          noncomm_ring)
      exact (smul_eq_zero.1 (show ((i : K) - k) • v = 0 from this)).resolve_left (sub_ne_zero.2 fun z => by
        have : (i : ℤ) = k := by exact_mod_cast z
        omega)

end PureShimura.PadicFrobenius
