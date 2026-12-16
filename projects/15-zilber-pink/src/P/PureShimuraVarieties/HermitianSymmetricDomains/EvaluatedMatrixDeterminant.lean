import P.PureShimuraVarieties.HermitianSymmetricDomains.AlgebraicIndependentIffTranscendentalMemSpanFiniteOfMemSpan

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeWronskians.P
open Matrix Complex MvPolynomial SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.H
open PureShimura.AdelicGaloisAction (pderivDivisibility SL SubringPderivDivisibilityCondition MinpolyIdentityPderivDivisibility expSym_2 isSymmInProof expSym_3)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (evalMemCard)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory (detEqFromCols detEqMatrix_3)
open SiegelModularVarieties.F (AlgebraicNumbersImpl totalDegreeEqAeval)

section
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : elimCard A N) {ψ : A →ₐ[ℂ] A} {T T' P : FlipCondition N ℂ}
def toAffinePoint (P : FlipCondition N ℂ) : elimCard A N := ⟨fun a => ∑ b, P b a • R.d b, R.ev⟩
theorem sumIdentity_568 (P : FlipCondition N ℂ) (a : Fin N) (x : A) : (toAffinePoint R P).d a x = ∑ b, P b a • R.d b x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := A) (M := A)) _ _) x).trans (Finset.sum_apply _ _ _)
def auxData (f : Fin (N + 1) → A) : FlipCondition (N + 1) ℂ := (R.matrixMvPolynomial f).map R.ev
theorem detIdentity_23 (f : Fin (N + 1) → A) : R.ev (R.matrixMvPolynomial f).det = (auxData R f).det := R.ev.map_det _
theorem algebraMapIdentity_356 (P : FlipCondition N ℂ) (f : Fin (N + 1) → A) : (toAffinePoint R P).matrixMvPolynomial f = R.matrixMvPolynomial f * (detEqFromCols 1 0 P).map (algebraMap ℂ A) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [elimCard.matrixMvPolynomial, detEqFromCols, sumIdentity_568, Algebra.smul_def, mul_comm]
theorem detIdentity_38 (P : FlipCondition N ℂ) (f : Fin (N + 1) → A) : ((toAffinePoint R P).matrixMvPolynomial f).det = P.det • (R.matrixMvPolynomial f).det := by
  rw [algebraMapIdentity_356, det_mul, ← (algebraMap ℂ A).mapMatrix_apply, ← RingHom.map_det, detEqMatrix_3, one_mul, Algebra.smul_def, mul_comm]
theorem aEqZero_8 (P : FlipCondition N ℂ) (f : Fin (N + 1) → A) : auxData (toAffinePoint R P) f = auxData R f * detEqFromCols 1 0 P := by
  rw [auxData, algebraMapIdentity_356, Matrix.map_mul, Matrix.map_map]
  exact congrArg _ (Matrix.ext fun _ _ => R.ev.commutes _)
theorem matrixMapSmulGt (z : ℂ) (f : Fin (N + 1) → A) : (R.matrixMvPolynomial fun i => z • f i) = z • R.matrixMvPolynomial f :=
  Matrix.ext fun i j => Fin.cases rfl (fun a => (R.d a).map_smul z (f i)) j
theorem detEqUpdate (f : Fin (N + 1) → A) (g : A) : (R.matrixMvPolynomial f).det * g = ∑ r, (R.matrixMvPolynomial (Function.update f r g)).det * f r ∧
    ∀ a, (R.matrixMvPolynomial f).det * R.d a g = ∑ r, (R.matrixMvPolynomial (Function.update f r g)).det * R.d a (f r) := by
  have := fun j => congrFun (mulVec_cramer (R.matrixMvPolynomial f)ᵀ (Fin.cons g fun p => R.d p g)) j
  simp only [mulVec, dotProduct, cramer_transpose_apply, det_transpose, Pi.smul_apply, smul_eq_mul, transpose_apply,
    show ∀ r, (R.matrixMvPolynomial f).updateRow r (Fin.cons g fun p => R.d p g) = R.matrixMvPolynomial (Function.update f r g) from fun r =>
      (Function.comp_update (fun g => (Fin.cons g fun p => R.d p g : Fin (N + 1) → A)) f r g).symm, mul_comm (R.matrixMvPolynomial f _ _)] at this
  exact ⟨(this 0).symm, fun a => (this a.succ).symm⟩
theorem symMapSmulEq (z : ℂ) : ∀ w x, R.supportMemIdeal w (z • x) = z * R.supportMemIdeal w x
  | [], x => map_smul R.ev z x
  | a :: w, x => (congrArg (R.supportMemIdeal w) ((R.d a).map_smul z x)).trans (symMapSmulEq z w _)
variable {R}
theorem subInProof_164 (h : R.Sub ψ T) (e : T * P = P * T') : (toAffinePoint R P).Sub ψ T' := fun x => ⟨(h x).1, fun a => by
  simp only [sumIdentity_568, (h x).2, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b l => (T' b a * P l b) • ψ (R.d l x))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  exact congrArg (· • _) (by simpa only [mul_apply, mul_comm] using congrFun₂ e l a)⟩
theorem mulIdentity_397 (h : R.Sub ψ T) (f : Fin (N + 1) → A) : (auxData R fun i => ψ (f i)) = auxData R f * detEqFromCols 1 0 T := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [auxData, elimCard.matrixMvPolynomial, detEqFromCols, (h _).1, (h _).2, mul_comm]
theorem prodIdentity_44 {Λ : Fin N → ℂ} (h : R.Sub ψ (diagonal Λ)) : ∀ w x, R.supportMemIdeal w (ψ x) = (w.map Λ).prod * R.supportMemIdeal w x
  | [], x => (h x).1.trans (one_mul _).symm
  | a :: w, x => by
    rw [elimCard.supportMemIdeal, elimCard.supportMemIdeal, (h x).2, Finset.sum_eq_single a (fun b _ n => by rw [diagonal_apply_ne _ n, zero_smul]) (by simp),
      symMapSmulEq, prodIdentity_44 h w, diagonal_apply_eq, List.map_cons, List.prod_cons, mul_assoc]
theorem aevalIdentity_41 {A' σ : Type} [CommRing A'] [Algebra ℂ A'] (φ : A →ₐ[ℂ] A') (f : σ → A) (p : MvPolynomial σ ℂ) :
    φ (aeval f p) = aeval (fun i => φ (f i)) p := by
  induction p using MvPolynomial.induction_on <;> simp [*]
end

theorem proj (κ : Type) {n : ℂ} (n0 : n ≠ 0) : ∃ (l : ℂ → ℂ) (Λ : MvPolynomial κ ℂ → MvPolynomial κ AlgebraicNumbersImpl), l n = 1 ∧
    (∀ x a, IsAlgebraicSubringCondition a → l (x * a) = l x * a) ∧ ∀ P, (∀ e, P.IsHomogeneous e → (map AlgebraicNumbersImpl.subtype (Λ P)).IsHomogeneous e) ∧
      ∀ v : κ → ℂ, (∀ i, IsAlgebraicSubringCondition (v i)) → eval v (map AlgebraicNumbersImpl.subtype (Λ P)) = l (eval v P) := by
  classical
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton AlgebraicNumbersImpl ℂ n).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton AlgebraicNumbersImpl n0)
  have m : ∀ x a, IsAlgebraicSubringCondition a → (l (x * a) : ℂ) = l x * a := fun x a h => by
    rw [mul_comm, mul_comm _ a]; exact congrArg Subtype.val (l.map_smul ⟨a, algebraicNumbersIffIsAlgebraic.2 h⟩ x)
  refine ⟨fun x => l x, fun P => ∑ ν ∈ P.support, monomial ν (l (P.coeff ν)),
    congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l n = 1), m, fun P => ⟨fun e h => .map (.sum _ _ _ fun ν a =>
      isHomogeneous_monomial _ (h.degree_eq_sum_deg_support a).symm) _, fun v h => ?_⟩⟩
  beta_reduce
  rw [eval_eq v P, map_sum, map_sum, map_sum l, AddSubmonoidClass.coe_finset_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_monomial, eval_monomial, m _ _ (algebraicNumbersIffIsAlgebraic.1 (prod_mem fun i _ => _root_.pow_mem (algebraicNumbersIffIsAlgebraic.2 (h i)) _))]
  rfl

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} (c : MatrixIsOpenConvexIsConnectedData D) {k k' M : ℕ} {α : FlipCondition D.n ℚ} {x y : MatrixMvPolynomialCondition D.n ℝ} {ζ z : ℂ}
  (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (cn : BasisAevalIdentityCondition) (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (lieClosure : PureShimura.F.LieClosureCondition) (mkHu : PureShimura.F.CardMvPolynomialCondition)
  (wo : MonodromyFramework.SubringMatrixCondition) (wz : MinpolyIdentityPderivDivisibility) (disjointCen : SubringPderivDivisibilityCondition) (sl : SL) (pc : AdelicGaloisAction.submoduleInProof_14) (hk : AdelicGaloisAction.YPairCondition)
include lieClosure
include c addBound_3 in
theorem den {f d : MatrixMvPolynomialCondition D.n ℝ → ℂ} (a : f ∈ subalgebraInProof_6 D) (b : d ∈ subalgebraInProof_6 D) (hy : y ∈ D.X) (n : d y ≠ 0)
    (h : ∀ p, D.FiniteDimensionalStarCondition p → d p ≠ 0 → f p = 0) : ∀ x ∈ D.X, f x = 0 :=
  (vanishingIdealEqIdeal addBound_3 f a d b fun _ hx => Set.EqOn.of_subset_closure (s := {x | D.FiniteDimensionalStarCondition x}) (g := fun _ => 0)
    (fun p q => mul_eq_zero.2 (or_iff_not_imp_right.2 (h p q))) (continuousOnGtFderiv c (mul_mem a b).1) continuousOn_const
    (fun _ q => q.1) (fun x hx => closure_mono (fun _ => And.right)
      ((lieClosure D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, L.yMemSubmodule⟩)) hx).resolve_right fun q => n (q y hy)
include a2 mkHu pc hk
theorem addBoundLieClosure (p : 0 < M) (d : 3 ∣ M) (h : D.FiniteDimensionalStarCondition x) (a : D.subsemiringDep D α) (Ψ : FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → ℂ) (H : ∀ σ x' u β M',
    (∀ a, IsAlgebraicSubringCondition a → σ a = a) → C.SrcTgtCoreConditionToRData σ x x' u → expSym M (u M) 1 → D.subsemiringDep D β → 0 < M' →
    (∀ y y', C.CoreConditionGeneralPosition σ u M' y y' → ∃ v, C.SrcTgtCoreConditionToRData σ (valuationStrictBound D α y) (valuationStrictBound D β y') v) → σ (Ψ α x) = Ψ β x') : IsAlgebraicSubringCondition (Ψ α x) := by
  haveI : Countable (FlipCondition D.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℚ))
  refine isAlgebraicAlgebraMap ((a2 AlgebraicNumbersImpl algebraicNumbersCountable).2.1 _ (((Set.countable_univ.prod (lieClosure D).1).image fun q => Ψ q.1 q.2).mono ?_))
  rintro _ ⟨σ, e, rfl⟩
  obtain ⟨x', u, m, g⟩ := (C.ex M σ p d (e _ (algebraicNumbersIffIsAlgebraic.2 (C.base M p d).2))).1 x h.1
  obtain ⟨x'', v, m', -⟩ := (AdelicGaloisAction.linExpSym C).tot M _ _ _ _ p d m _ (shiftBoundSubtype a h.1)
  obtain ⟨β, b, -, -, U⟩ := hk D D (AdelicGaloisAction.linExpSym C) (AdelicGaloisAction.linExpSym C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨M', p', U⟩ := U 3 three_pos
  exact ⟨(β, x'), ⟨trivial, (mkHu D C σ x x' u m h).1⟩, (H σ x' u β M' (fun a q => e a (algebraicNumbersIffIsAlgebraic.2 q)) m g b p'
    fun y y' r => (U y y' r).imp fun _ => And.left).symm⟩
theorem castPosDenPos (p : 0 < M) (d : 3 ∣ M) (h : D.FiniteDimensionalStarCondition x) (a : D.subsemiringDep D α) (i j : Fin (C.r M)) : IsAlgebraicSubringCondition (totalDegreeEqAeval (C.θ M) i x j) :=
  addBoundLieClosure (C := C) a2 lieClosure mkHu pc hk p d h a (fun _ x => totalDegreeEqAeval (C.θ M) i x j) fun σ x' u _ _ e m g _ _ _ => by
    obtain ⟨-, -, s, s0, hs⟩ := (C.ex M σ p d (e _ (C.base M p d).2)).2 x x' u m g
    simp only [totalDegreeEqAeval, hs, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0]

include lv addBound_3 wo wz disjointCen in
theorem mvPolynomialEqEval_3 (p : 0 < M) (d : 3 ∣ M) (w : mvPolynomialInProof_2.submoduleInProof_3 D M (C.θ M) k) : ∃ a : ℂ, a ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous ((c.N + 1) * k + 1) ∧ (∀ ν, IsAlgebraicSubringCondition (Q.coeff ν)) ∧
      ∀ y ∈ D.X, pderivDivisibility c (fun i x => C.θ M x (I i)) y ^ k = a * eval (C.θ M y) Q := by
  obtain ⟨ζ, z, i1Impl, -, z0, H⟩ := mvPolynomialNeZero_3 C c a2 addBound_3 wo wz disjointCen p d w
  obtain ⟨l, Λ, l1, l2Impl, expLeNorm⟩ := proj (Fin (C.r M)) (inv_ne_zero z0)
  have o := (lv D 1).2 1 (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (D.subMembership 1).one_mem)
  refine ⟨z⁻¹, inv_ne_zero z0, fun I => ?_⟩
  have submoduleInProof_37 := subringGtPow_2 (subringPderivDivisibility c wo (F := matrixGtEval C M ∘ I) fun _ => subringGt w _) k
  obtain ⟨R, r1, r2⟩ := (w.2 _ _).1 submoduleInProof_37
  obtain ⟨i, hi⟩ : ∃ i, matrixGtEval C M i D.y₀ ≠ 0 := Function.ne_iff.1 ((C.base M p d).1.model.ne _ mvPolynomialEqSum)
  refine ⟨_, (expLeNorm R).1 _ r1, fun ν => by rw [coeff_map]; exact algebraicNumbersIffIsAlgebraic.1 (Subtype.prop _), fun y hy => sub_eq_zero.1
    (den c addBound_3 lieClosure (f := fun x => pderivDivisibility c (matrixGtEval C M ∘ I) x ^ k - z⁻¹ * eval (C.θ M x) (map AlgebraicNumbersImpl.subtype (Λ R))) (d := matrixGtEval C M i)
      (sub_mem submoduleInProof_37.1 ((subalgebraInProof_6 D).smul_mem (evalMemCard (C.base M p d).1.differentiableAtGtTop _) z⁻¹)) (subringGt w i).1 mvPolynomialEqSum hi (fun x h n => ?_) y hy)⟩
  have al := addBoundLieClosure (C := C) a2 lieClosure mkHu pc hk p d h o (fun _ x => z * pderivDivisibility c (matrixGtEval C M ∘ I) x ^ k / matrixGtEval C M i x ^ ((c.N + 1) * k + 1))
    fun σ x' u _ _ e m g _ _ _ => by
      obtain ⟨s, r, q, q'⟩ := H σ x x' (e _ (i1Impl.isAlgebraic.extendScalars Int.cast_injective)) ⟨u, m, g⟩
      simp only [q.2.2.1, q.2.2.2, map_div₀, map_mul, map_pow, mul_pow]
      rw [← mul_assoc, q', mul_comm (σ z) (s ^ _), mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ q.1)]
  have e : C.θ M x = C.θ M x i • totalDegreeEqAeval (C.θ M) i x := funext fun j => (mul_div_cancel₀ _ n).symm
  have e1 : pderivDivisibility c (matrixGtEval C M ∘ I) x ^ k = _ := r2 x h.1
  refine sub_eq_zero.2 (e1.trans ?_)
  replace n : C.θ M x i ≠ 0 := n
  beta_reduce at al
  have hs := fun Q (q : IsHomogeneous Q ((c.N + 1) * k + 1)) => show eval (C.θ M x) Q = _ from
    (congrArg (eval · Q) e).trans (RelAevalAllRelData.mvPolynomialIdentity_2 q _ _)
  rw [e1, hs _ r1, mul_div_assoc, matrixGtEval, mul_div_cancel_left₀ _ (pow_ne_zero _ n)] at al
  have := l2Impl z⁻¹ _ al
  rw [inv_mul_cancel_left₀ z0] at this
  rw [hs _ r1, hs _ ((expLeNorm R).1 _ r1), (expLeNorm R).2 _ (castPosDenPos a2 lieClosure mkHu pc hk p d h o i), this, l1]
  field_simp

variable (C k) in
def prodMemF (α : FlipCondition D.n ℚ) : Fin (C.r 3) ⊕ Fin (C.r 3) → MatrixMvPolynomialCondition D.n ℝ → ℂ := Sum.elim (polynomialMvPolynomial C) fun i => sNeMass α k (polynomialMvPolynomial C i)
variable (C k M) in
def primrecGtUnpair_2 (α : FlipCondition D.n ℚ) (p : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) (x : MatrixMvPolynomialCondition D.n ℝ) : ℂ := matrixGtEval C M p.1 x * prodMemF C k α p.2 x
theorem isAlgebraicExtendScalars (g : EvalBallCondition C c k ζ z) (h : D.FiniteDimensionalStarCondition x) (a : D.subsemiringDep D α) (i : Fin (C.r 3)) : (∀ j, IsAlgebraicSubringCondition (prodMemF C k α j x / polynomialMvPolynomial C i x)) ∧
    ∀ j, IsAlgebraicSubringCondition (z * bbImpl C c k α j x / polynomialMvPolynomial C i x ^ ((c.N + 1) * k + 1)) := by
  have az : IsAlgebraicSubringCondition ζ := g.1.1.isAlgebraic.extendScalars Int.cast_injective
  refine ⟨fun j => addBoundLieClosure (C := C) a2 lieClosure mkHu pc hk three_pos dvd_rfl h a (fun α x => prodMemF C k α j x / polynomialMvPolynomial C i x) ?_, fun j =>
    addBoundLieClosure (C := C) a2 lieClosure mkHu pc hk three_pos dvd_rfl h a (fun α x => z * bbImpl C c k α j x / polynomialMvPolynomial C i x ^ ((c.N + 1) * k + 1)) ?_⟩ <;>
    intro σ x' u β M' e m _ b p U <;> obtain ⟨s, s0, t, t'⟩ := g.2.2 σ u α β M' (e _ az) a b p U x x' ⟨u, m, expSym_3⟩
  · have : prodMemF C k β j x' = s * σ (prodMemF C k α j x) := Sum.rec (fun j => (t j).1) (fun j => (t j).2) j
    simp only [this, (t i).1, map_div₀, mul_div_mul_left _ _ s0]
  · simp only [t', (t i).1, map_div₀, map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
omit lieClosure a2 mkHu pc hk in
include hc ce cn in
theorem pderivDivisibilityIdentity_3 (w : mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k) (w' : mvPolynomialInProof_2.submoduleInProof_3 D M (C.θ M) k') (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (hx : x ∈ D.X) :
    pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ fun r => (t, .inl (I r))) x = matrixGtEval C M t x ^ (c.N + 1) * pderivDivisibility c (matrixGtEval C 3 ∘ I) x :=
  matrixEqCard_2 c hc ce cn (F := matrixGtEval C 3 ∘ I) hx (subringGt w' t).1.1 fun _ => (subringGt w _).1.1
include hc ce cn lv wo wz disjointCen sl
theorem pderivDivisibilityGtInl (w : mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k) (p : 0 < M) (d : 3 ∣ M) (w' : mvPolynomialInProof_2.submoduleInProof_3 D M (C.θ M) k') (g : EvalBallCondition C c k ζ z) (h : D.FiniteDimensionalStarCondition x)
    (a : D.subsemiringDep D α) (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (J : Fin (c.N + 1) → _) :
    IsAlgebraicSubringCondition (pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ J) x / pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ fun r => (t, .inl (I r))) x) := by
  refine addBoundLieClosure (C := C) a2 lieClosure mkHu pc hk p d h a (fun α x => pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ J) x / pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ fun r => (t, .inl (I r))) x)
    fun σ x' u β M' e m g' b p' U => ?_
  have e' := e _ (C.base M p d).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := subringPos c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := subringPos c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * (M * M') := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * (M * M') := (d₁.mul_right _).mul_right _
  have rationalInProof_4 : M ∣ M₁ * M₂ * (M * M') := (dvd_mul_right _ _).mul_left _
  have f₀ := fun i => subringInProof_77 lv d₃ (subringGt w i)
  have E := disjointCen D C c σ x x' u _ (k' + k) _ (primrecGtUnpair_2 C k M α) (primrecGtUnpair_2 C k M β) p₃ d₃ m (fun q => ⟨subringGtMul (subringInProof_77 lv rationalInProof_4 (subringGt w' _))
    (Sum.rec (motive := fun j => D.subringInProof_4 _ k (prodMemF C k α j)) f₀ (fun i => subringInProof_77 lv ((dvd_mul_right M₁ M₂).mul_right _) (f₁ i)) q.2),
    subringGtMul (subringInProof_77 lv rationalInProof_4 (subringGt w' _)) (Sum.rec (motive := fun j => D.subringInProof_4 _ k (prodMemF C k β j)) f₀
      (fun i => subringInProof_77 lv ((dvd_mul_left M₂ M₁).mul_right _) (f₂ i)) q.2)⟩) fun y y' r => by
      have totalDegreeIffEval := ((AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym C) σ x x' u m).2.2.2 _ y y' p₃ d₃ r).1
      obtain ⟨v, m₁, g₁⟩ := totalDegreeIffEval M rationalInProof_4
      obtain ⟨s, r, q⟩ := aevalEqPolynomial_2 C c wz disjointCen p d w' e' ⟨v, m₁, expSym_2 g₁ g'⟩
      obtain ⟨s', s0, t, -⟩ := g.2.2 σ u α β M' (e _ (g.1.1.isAlgebraic.extendScalars Int.cast_injective)) a b p' U y y'
        (totalDegreeIffEval M' ((dvd_mul_left _ _).mul_left _))
      refine ⟨s * s', mul_ne_zero q.1 s0, funext fun j => ?_⟩
      have : prodMemF C k β j.2 y' = s' * σ (prodMemF C k α j.2 y) := Sum.rec (motive := fun j => prodMemF C k β j y' = s' * σ (prodMemF C k α j y))
        (fun j => (t j).1) (fun j => (t j).2) j.2
      rw [Pi.smul_apply, smul_eq_mul, primrecGtUnpair_2, primrecGtUnpair_2, this, q.2.2.1, map_mul, mul_mul_mul_comm]
  obtain ⟨s, -, s0, -, q, -⟩ := aevalEqPolynomial_2 C c wz disjointCen p d w' e' ⟨u, m, g'⟩
  obtain ⟨-, r, -, tendstoGtAtTop, -, q'⟩ := aevalEqPolynomial_2 C c wz disjointCen three_pos dvd_rfl w (e _ (C.base 3 three_pos dvd_rfl).2) ⟨u, m, (C.wf _ _ _ _ m).2.2.1⟩
  have e0 : pderivDivisibility c (primrecGtUnpair_2 C k M β ∘ fun r => (t, .inl (I r))) x' =
      s ^ (c.N + 1) * r * σ (pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ fun r => (t, .inl (I r))) x) := by
    rw [pderivDivisibilityIdentity_3 c hc ce cn w w' t I h.1, pderivDivisibilityIdentity_3 c hc ce cn w w' t I (C.wf _ _ _ _ m).2.1, q, q', map_mul, map_pow]; ring
  beta_reduce
  by_cases n : pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ fun r => (t, .inl (I r))) x = 0
  · rw [e0, n, map_zero, mul_zero, div_zero, div_zero, map_zero]
  · rw [matrixEqMul_12 E n e0 J, e0, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ s0) tendstoGtAtTop), map_div₀]

end PureShimura.HeckeWronskians.P
