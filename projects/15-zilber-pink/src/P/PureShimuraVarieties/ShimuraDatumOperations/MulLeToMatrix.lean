import P.PureShimuraVarieties.AdelicGaloisAction.DenMapMulVec

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AdelicGaloisAction
open Matrix Module PureShimura.L
variable {n m : ℕ} {U U' V : CoeffConstantZeroCondition n}

def mvPolynomialBound_2 (U : CoeffConstantZeroCondition n) : Submodule AdImpl (MatrixMvPolynomialCondition n AdImpl) where
  carrier := {y | ∀ φ : AdImpl →ₗ[ℚ] ℚ, φ ∘ y ∈ U}
  zero_mem' φ := (congrArg (· ∈ U) (funext fun _ => φ.map_zero)).mpr U.zero_mem
  add_mem' a b φ := (congrArg (· ∈ U) (funext fun _ => φ.map_add _ _)).mpr (U.add_mem (a φ) (b φ))
  smul_mem' c _ h φ := h (φ ∘ₗ LinearMap.mulLeft ℚ c)
theorem expBound_6 : ∃ φ : AdImpl →ₗ[ℚ] ℚ, ∀ q, φ (algebraMap ℚ AdImpl q) = q :=
  ((Algebra.linearMap ℚ AdImpl).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ AdImpl).injective)).imp
    fun _ h q => LinearMap.congr_fun h q
theorem matrixIdentity_929 (φ : AdImpl →ₗ[ℚ] ℚ) (x : MatrixMvPolynomialCondition n ℚ) : φ ∘ matrixInProof_10 x = φ 1 • x := funext fun i => by
  show φ (algebraMap ℚ AdImpl (x i)) = φ 1 * x i
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
theorem idealSpanIdentity_7 (φ : AdImpl →ₗ[ℚ] ℚ) (α : PrimrecConstCondition m n ℚ) (y : MatrixMvPolynomialCondition n AdImpl) : φ ∘ (idealSpan_2 α *ᵥ y) = α *ᵥ (φ ∘ y) := funext fun i => by
  show φ (∑ j, algebraMap ℚ AdImpl (α i j) * y j) = ∑ j, α i j * φ (y j)
  simp only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem totalDegreeEqAeval_2 {y z : MatrixMvPolynomialCondition n AdImpl} (h : ∀ φ : AdImpl →ₗ[ℚ] ℚ, φ ∘ y = φ ∘ z) : y = z := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by rw [map_sub, sub_eq_zero]; exact congrFun (h φ) i)
theorem matrixIff_10 {x : MatrixMvPolynomialCondition n ℚ} : matrixInProof_10 x ∈ mvPolynomialBound_2 U ↔ x ∈ U :=
  ⟨fun h => let ⟨φ, e⟩ := expBound_6; (congrArg (· ∈ U) (funext fun i => e (x i))).mp (h φ), fun h φ => matrixIdentity_929 φ x ▸ U.smul_mem _ h⟩
theorem mapZeroLe (h : U ≤ V) : mvPolynomialBound_2 U ≤ mvPolynomialBound_2 V := fun _ a φ => h (a φ)
theorem yMemTop (y : MatrixMvPolynomialCondition n AdImpl) : y ∈ mvPolynomialBound_2 ⊤ := fun _ => trivial
theorem yEqZero_23 {y : MatrixMvPolynomialCondition n AdImpl} (h : y ∈ mvPolynomialBound_2 ⊥) : y = 0 := totalDegreeEqAeval_2 fun φ => (h φ).trans (funext fun _ => φ.map_zero.symm)
theorem yMembership_20 {y : MatrixMvPolynomialCondition n AdImpl} (a : y ∈ mvPolynomialBound_2 U) (b : y ∈ mvPolynomialBound_2 V) : y ∈ mvPolynomialBound_2 (U ⊓ V) := fun φ => ⟨a φ, b φ⟩
theorem idealSpanMembership {α : PrimrecConstCondition m n ℚ} {W : CoeffConstantZeroCondition m} (h : ∀ x ∈ U, α *ᵥ x ∈ W) {y : MatrixMvPolynomialCondition n AdImpl} (a : y ∈ mvPolynomialBound_2 U) : idealSpan_2 α *ᵥ y ∈ mvPolynomialBound_2 W :=
  fun φ => idealSpanIdentity_7 φ α y ▸ h _ (a φ)
theorem valueEqZero_524 {α : PrimrecConstCondition m n ℚ} {y : MatrixMvPolynomialCondition n AdImpl} (h : idealSpan_2 α *ᵥ y = 0) (φ : AdImpl →ₗ[ℚ] ℚ) : α *ᵥ (φ ∘ y) = 0 := by
  rw [← idealSpanIdentity_7, h]; exact funext fun _ => φ.map_zero
theorem proj (U : CoeffConstantZeroCondition n) : ∃ P : FlipCondition n ℚ, (∀ x, P *ᵥ x ∈ U) ∧ ∀ x ∈ U, P *ᵥ x = x := by
  obtain ⟨f, h⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (U.subtype ∘ₗ f), fun x => ?_, fun x a => ?_⟩ <;> rw [← toLin'_apply, toLin'_toMatrix']
  exacts [(f x).2, congrArg Subtype.val (LinearMap.congr_fun h ⟨x, a⟩)]
theorem wBound_8 {W : Submodule AdImpl (MatrixMvPolynomialCondition n AdImpl)} (h : ∀ x ∈ U, matrixInProof_10 x ∈ W) : mvPolynomialBound_2 U ≤ W := fun y a => by
  obtain ⟨P, p, q⟩ := proj U
  have e : idealSpan_2 P *ᵥ y = y := totalDegreeEqAeval_2 fun φ => (idealSpanIdentity_7 φ P y).trans (q _ (a φ))
  rw [← e, pi_eq_sum_univ' y, mulVec_sum]
  refine sum_mem fun j _ => ?_
  rw [mulVec_smul, ← matrixEqSingle, idealSpanEqMatrix]
  exact W.smul_mem _ (h _ (p _))
theorem iffSmulMemIffCastNeZero {M : Type} [AddCommGroup M] [Module ℚ M] {W : Submodule ℚ M} {d : ℕ} (p : 0 < d) {x : M} :
    (d : ℚ) • x ∈ W ↔ x ∈ W := W.smul_mem_iff (Nat.cast_ne_zero.2 p.ne')
theorem natAbsIsNonarchimedean {W : CoeffConstantZeroCondition n} (h : ∀ a, zeroLocusGt a ∈ U → zeroLocusGt a ∈ W) : U ≤ W := fun x a => by
  obtain ⟨d, A, _, p, e, -⟩ := existsElimInl x x
  exact (iffSmulMemIffCastNeZero p).1 (e ▸ h A (e ▸ U.smul_mem _ a))
theorem mulLeMax {g : PrimrecConstCondition m n AdImpl} {W : Submodule AdImpl (MatrixMvPolynomialCondition m AdImpl)} (h : ∀ x ∈ U, g *ᵥ matrixInProof_10 x ∈ W) : ∀ y ∈ mvPolynomialBound_2 U, g *ᵥ y ∈ W :=
  wBound_8 (W := W.comap g.mulVecLin) h
theorem mul_le' {g : PrimrecConstCondition m n AdImpl} {W : Submodule AdImpl (MatrixMvPolynomialCondition m AdImpl)} (h : ∀ a, zeroLocusGt a ∈ U → g *ᵥ matrixInProof_10 (zeroLocusGt a) ∈ W) :
    ∀ y ∈ mvPolynomialBound_2 U, g *ᵥ y ∈ W := mulLeMax (natAbsIsNonarchimedean (W := ((W.comap g.mulVecLin).restrictScalars ℚ).comap matrixInProof_10) h)
theorem wEqCastRingHom (U : CoeffConstantZeroCondition n) : ∃ (d : ℕ) (Q : FlipCondition n ℤ), 0 < d ∧ (∀ x ∈ U, isAlgebraicIff Q *ᵥ x = 0) ∧ ∀ x, (d : ℚ) • x - isAlgebraicIff Q *ᵥ x ∈ U := by
  obtain ⟨P, p, q⟩ := proj U
  obtain ⟨d, Q, _, a, e, -⟩ := existsElimInl_2 (1 - P) 1
  refine ⟨d, Q, a, fun x b => ?_, fun x => ?_⟩ <;> rw [e, smul_mulVec, sub_mulVec, one_mulVec]
  · rw [q x b, sub_self, smul_zero]
  · rw [← smul_sub, sub_sub_cancel]; exact U.smul_mem _ (p x)
theorem injectiveMatrixCastMem {b : ℕ → MatrixMvPolynomialCondition n ℤ} (h : ∀ N, zeroLocusGt (b N) ∈ U) : hvImpl b ∈ mvPolynomialBound_2 U := fun φ => by
  obtain ⟨d, Q, p, q, r⟩ := wEqCastRingHom U
  have e : (fun N => Q *ᵥ b N) = fun _ => 0 := funext fun N => injectiveMatrix (by rw [castInProof, q _ (h N), aevalIff_16])
  have := r (φ ∘ hvImpl b)
  rwa [valueEqZero_524 (by rw [← ofRealHomInProof, ← mulMemMapMul, e, matrixIdentity_435, aevalIff_16, map_zero]), sub_zero, iffSmulMemIffCastNeZero p] at this

variable {u u' : ℕ → FlipCondition n ℤ} {v : ℕ → FlipCondition m ℤ}
theorem iffMulLeExacts (c : ExpSymMatrixCondition u) : SupportMonomialCondition u U U' ↔ ∀ y ∈ mvPolynomialBound_2 U, mvPolynomialIsHomogeneous_2 u *ᵥ y ∈ mvPolynomialBound_2 U' := by
  refine ⟨fun h => mul_le' fun a b => ?_, fun h N p a b => ?_⟩
  · have : ∀ N : ℕ, ∃ z, zeroLocusGt z ∈ U' ∧ (0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - z) i) := fun N => by
      by_cases p : 0 < N
      exacts [(h N p a b).imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨0, by rw [aevalIff_16]; exact U'.zero_mem, fun e => absurd e p⟩]
    choose z e e' using this
    rw [← matrixIdentity_435, ← mulMemMapMul, subEqZeroMapSubEq e']
    exact injectiveMatrixCastMem e
  · obtain ⟨d, Q, p', q, r⟩ := wEqCastRingHom U'
    have t := Nat.mul_pos p' p
    have := (gamEqZero_5 ((ExpSymMatrixCondition.const Q).mul c) (a := a)).2 (by
      rw [mulEqSurjective, ofRealHomInProof, ← mulVec_mulVec]; exact yEqZero_23 (idealSpanMembership q (h _ (matrixIff_10.2 b)))) _ t
    choose z e using this
    refine ⟨u (d * N) *ᵥ a - (N : ℤ) • z, (iffSmulMemIffCastNeZero p').1 ((congrArg (· ∈ U') (funext fun i => ?_)).mp (r (zeroLocusGt (u (d * N) *ᵥ a)))),
      fun i => ?_⟩
    · rw [← castInProof, mulVec_mulVec]
      simp only [zeroLocusGt, Pi.sub_apply, Pi.smul_apply, e, smul_eq_mul]
      push_cast; ring
    · rw [← sub_add]
      exact dvd_add (subDivisibility (c N _ t (Dvd.intro_left _ rfl)) a i) (Dvd.intro _ rfl)
theorem torZModMapMul (c : ExpSymMatrixCondition u) (h : ∀ x ∈ U, mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 x ∈ mvPolynomialBound_2 U') : SupportMonomialCondition u U U' := (iffMulLeExacts c).2 (mulLeMax h)
theorem matrixIff_6 (c : ExpSymMatrixCondition u) {a a' : MatrixMvPolynomialCondition n ℚ} : SubmoduleParSubalgebraMatrixBindData u a a' ↔ mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 a = matrixInProof_10 a' :=
  ⟨fun ⟨d, A, A', p, e, e', h⟩ => by rwa [subIffMatrix c, e, e', map_smul, map_smul, mulVec_smul, overEqLift p] at h, fun h => by
    obtain ⟨d, A, A', p, e, e'⟩ := existsElimInl a a'
    exact ⟨d, A, A', p, e, e', by rwa [subIffMatrix c, e, e', map_smul, map_smul, mulVec_smul, overEqLift p]⟩⟩
theorem expSymIffIdealSpan (c : ExpSymMatrixCondition u) (c' : ExpSymMatrixCondition v) {A B : PrimrecConstCondition m n ℤ} :
    (∀ N, 0 < N → expSym N (v N * A) (B * u N)) ↔ mvPolynomialIsHomogeneous_2 v * idealSpan_2 (isAlgebraicIff A) = idealSpan_2 (isAlgebraicIff B) * mvPolynomialIsHomogeneous_2 u :=
  (subalgebraIffIdeal (c'.mul (.const A)) ((ExpSymMatrixCondition.const B).mul c)).trans (by rw [mulEqSurjective, mulEqSurjective, ofRealHomInProof, ofRealHomInProof])
theorem idealSpanIff (c : ExpSymMatrixCondition u) (c' : ExpSymMatrixCondition v) {α β : PrimrecConstCondition m n ℚ} : SrcSubMembershipConstSrcData u v α β ↔ mvPolynomialIsHomogeneous_2 v * idealSpan_2 α = idealSpan_2 β * mvPolynomialIsHomogeneous_2 u :=
  ⟨fun ⟨d, A, B, p, e, e', h⟩ => by
    rwa [expSymIffIdealSpan c c', isAlgebraicIff, isAlgebraicIff, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, overEqLift p] at h, fun h => by
    obtain ⟨d, A, B, p, e, e'⟩ := existsElimInl_2 α β
    exact ⟨d, A, B, p, e, e', by rwa [expSymIffIdealSpan c c', e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, overEqLift p]⟩⟩
theorem idealSpanIff_2 (c : ExpSymMatrixCondition u) (c' : ExpSymMatrixCondition v) {α β : PrimrecConstCondition m n ℚ} :
    MatrixCastCondition_2 u v U α β ↔ ∀ y ∈ mvPolynomialBound_2 U, mvPolynomialIsHomogeneous_2 v *ᵥ idealSpan_2 α *ᵥ y = idealSpan_2 β *ᵥ mvPolynomialIsHomogeneous_2 u *ᵥ y := by
  have k : ∀ (d : ℕ) (A B : PrimrecConstCondition m n ℤ), 0 < d → isAlgebraicIff A = (d : ℚ) • α → isAlgebraicIff B = (d : ℚ) • β → ∀ y,
      mvPolynomialIsHomogeneous_2 (fun N => v N * A - B * u N) *ᵥ y = 0 ↔ mvPolynomialIsHomogeneous_2 v *ᵥ idealSpan_2 α *ᵥ y = idealSpan_2 β *ᵥ mvPolynomialIsHomogeneous_2 u *ᵥ y := fun d A B p e e' y => by
    rw [subIdentity_53, mulEqSurjective, mulEqSurjective, ofRealHomInProof, ofRealHomInProof, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, sub_mulVec,
      sub_eq_zero, smul_mulVec, smul_mulVec, overEqLift p, mulVec_mulVec, mulVec_mulVec]
  have w := fun A B : PrimrecConstCondition m n ℤ => (c'.mul (.const A)).intermediateFieldGt ((ExpSymMatrixCondition.const B).mul c)
  refine ⟨fun ⟨d, A, B, p, e, e', h⟩ y a => (k d A B p e e' y).1
    (mul_le' (W := ⊥) (fun z b => (gamEqZero_5 (w A B)).1 fun N q => h N q z b) y a), fun h => ?_⟩
  obtain ⟨d, A, B, p, e, e'⟩ := existsElimInl_2 α β
  exact ⟨d, A, B, p, e, e', fun N q z b => (gamEqZero_5 (w A B)).2 ((k d A B p e e' _).2 (h _ (matrixIff_10.2 b))) N q⟩

theorem yMemW_4 {w w' : FlipCondition n AdImpl} (e : w * w' = 1) {W : Submodule AdImpl (MatrixMvPolynomialCondition n AdImpl)} (h : ∀ y ∈ W, w *ᵥ y ∈ W) {y : MatrixMvPolynomialCondition n AdImpl}
    (a : w *ᵥ y ∈ W) : y ∈ W := by
  have := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W w.mulVecLin h) fun z => by
    obtain ⟨z, rfl⟩ := W.mkQ_surjective z
    exact ⟨W.mkQ (w' *ᵥ z), congrArg W.mkQ (show w *ᵥ w' *ᵥ z = z by rw [mulVec_mulVec, e, one_mulVec])⟩
  exact (Submodule.Quotient.mk_eq_zero W).1 (this (((Submodule.Quotient.mk_eq_zero W).2 a).trans (map_zero _).symm))
theorem pNeNatDegree_2 {g g' : FlipCondition n AdImpl} (e : g * g' = 1) (h : ∀ y ∈ mvPolynomialBound_2 U, g *ᵥ y ∈ mvPolynomialBound_2 U') (r : finrank ℚ U' ≤ finrank ℚ U) :
    (∀ y ∈ mvPolynomialBound_2 U', g' *ᵥ y ∈ mvPolynomialBound_2 U) ∧ finrank ℚ U ≤ finrank ℚ U' := by
  obtain ⟨f, i⟩ := finrank_le_iff_exists_linearMap.1 r
  obtain ⟨T, t⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective (U.subtype ∘ₗ f) (U.injective_subtype.comp i))
  have a : ∀ (S : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition n ℚ) x, LinearMap.toMatrix' S *ᵥ x = S x := fun S x => by rw [← toLin'_apply, toLin'_toMatrix']
  have b : ∀ x ∈ U', LinearMap.toMatrix' T.toLinearMap *ᵥ x ∈ U := fun x c => by
    rw [a]; exact (congrArg (· ∈ U) (t ⟨x, c⟩)).mp (f ⟨x, c⟩).2
  have k : ∀ y, idealSpan_2 (LinearMap.toMatrix' T.toLinearMap) *ᵥ y ∈ mvPolynomialBound_2 U → g' *ᵥ y ∈ mvPolynomialBound_2 U := fun y c =>
    yMemW_4 (w := idealSpan_2 (LinearMap.toMatrix' T.toLinearMap) * g) (w' := g' * idealSpan_2 (LinearMap.toMatrix' T.symm.toLinearMap))
      (by rw [mul_assoc, ← mul_assoc g, e, one_mul, ← idealSpanIdentity, ← LinearMap.toMatrix'_comp, T.comp_symm, LinearMap.toMatrix'_id, idealSpanEqOne])
      (fun z d => by rw [← mulVec_mulVec]; exact idealSpanMembership b (h z d)) (by rwa [mulVec_mulVec, mul_assoc, e, mul_one])
  refine ⟨fun y c => k y (idealSpanMembership b c), (T.symm.finrank_map_eq U).symm.trans_le (Submodule.finrank_mono ?_)⟩
  rintro _ ⟨x, c, rfl⟩
  have := h _ (k (matrixInProof_10 (T.symm x)) (by rw [idealSpanEqMatrix, a, matrixIff_10]; simpa using c))
  rwa [mulVec_mulVec, e, one_mulVec, matrixIff_10] at this
theorem rankLeAdjoin {g g' : FlipCondition n AdImpl} (e : g * g' = 1) (h : ∀ y ∈ mvPolynomialBound_2 U, g *ᵥ y ∈ mvPolynomialBound_2 U') : finrank ℚ U ≤ finrank ℚ U' :=
  (le_total _ _).elim id fun r => (pNeNatDegree_2 e h r).2

theorem mapMatrixIdentity_8 {R S : Type} [CommRing R] [CommRing S] (L : LieLattice n) (φ : R →+* S) (x : MatrixMvPolynomialCondition n R) :
    (ad L R x).map φ = ad L S (φ ∘ x) := by ext i j; simp [ad, Matrix.sum_apply]
theorem matrixEqIdealSpan (L : LieLattice n) (x : MatrixMvPolynomialCondition n ℚ) : ad L AdImpl (matrixInProof_10 x) = idealSpan_2 (ad L ℚ x) := (mapMatrixIdentity_8 L (algebraMap ℚ AdImpl) x).symm
theorem ofApplyMatrixGt (L : LieLattice n) (x : ℕ → MatrixMvPolynomialCondition n ℤ) : mvPolynomialIsHomogeneous_2 (fun N => ad L ℤ (x N)) = ad L AdImpl (hvImpl x) := by
  rw [hvImpl, ← mapMatrixIdentity_8, mvPolynomialIsHomogeneous_2]; congr 1; ext i j N
  simp only [ad, of_apply, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul]; rfl
theorem idealSpanIdentity_6 (L : LieLattice n) : isKillingDistinct L AdImpl = idealSpan_2 (isKillingDistinct L ℚ) := Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ AdImpl) _).symm
theorem aevalInProof_4 {L : LieLattice n} {L' : LieLattice m} {g : PrimrecConstCondition m n AdImpl}
    (h : ∀ a, g * ad L AdImpl (matrixInProof_10 (zeroLocusGt a)) = ad L' AdImpl (g *ᵥ matrixInProof_10 (zeroLocusGt a)) * g) (x : MatrixMvPolynomialCondition n AdImpl) : g * ad L AdImpl x = ad L' AdImpl (g *ᵥ x) * g := by
  have e := fun i => h (Pi.single i 1)
  simp only [matrixEqSingle, matrixIdentity_13] at e
  rw [matrixIdentity_13, matrixIdentity_13, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
namespace Wf
variable {D : Dt} {u u' : ℕ → FlipCondition D.n ℤ} (w : Wf D u u')
include w
theorem symm : Wf D u' u := ⟨fun N N' p d => (w.zModIdentity N N' p d).symm, fun N p a => (w.colIdentity N p a).symm, fun N p => (w.inv N p).symm⟩
theorem c : ExpSymMatrixCondition u := fun N N' p d => (w.zModIdentity N N' p d).1
theorem i : mvPolynomialIsHomogeneous_2 u * mvPolynomialIsHomogeneous_2 u' = 1 := by rw [← mulEqSurjective, ← submonoidDepCondition]; exact mapMatrixEqMul fun N p => (w.inv N p).2
theorem lieLeNorm (y : MatrixMvPolynomialCondition D.n AdImpl) : mvPolynomialIsHomogeneous_2 u *ᵥ mvPolynomialIsHomogeneous_2 u' *ᵥ y = y := by rw [mulVec_mulVec, w.i, one_mulVec]
theorem h : MvPolynomialIsHomogeneousCondition D.L (mvPolynomialIsHomogeneous_2 u) := aevalInProof_4 fun a => by
  rw [← matrixIdentity_435, ← mulMemMapMul, ← ofApplyMatrixGt, ← ofApplyMatrixGt, ← mulEqSurjective, ← mulEqSurjective]; exact mapMatrixEqMul fun N p => (w.colIdentity N p a).1
theorem k (y z : MatrixMvPolynomialCondition D.n AdImpl) : lamNeZero_2 D (mvPolynomialIsHomogeneous_2 u *ᵥ y) (mvPolynomialIsHomogeneous_2 u *ᵥ z) = lamNeZero_2 D y z := by
  rw [lamNeZero_2, lamNeZero_2, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w.h.isKillingDistinct w.i]
end Wf

end PureShimura.AdelicGaloisAction
