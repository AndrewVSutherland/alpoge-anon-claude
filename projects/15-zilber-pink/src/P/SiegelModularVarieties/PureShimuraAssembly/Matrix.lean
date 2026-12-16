import P.PureShimuraVarieties.HermitianSymmetricDomains.EvaluatedMatrixDeterminant
import P.PureShimuraVarieties.HermitianSymmetricDomains.HasSubstOfConstantCoeffZeroLeOrderMul
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeWronskians.P
open Matrix Complex MvPolynomial SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.H PureShimura.N.LeOrderSmulMonomialOneEqTheory SiegelModularVarieties.IntegralClosureBounds
open PureShimura.AdelicGaloisAction (pderivDivisibility SL SubringPderivDivisibilityCondition MinpolyIdentityPderivDivisibility)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (evalMemCard)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory (detEqFromCols detEqMatrix_3)
open SiegelModularVarieties.F (AlgebraicNumbersImpl totalDegreeEqAeval)

theorem aevalInProof_7 {σ : Type} {P : MvPolynomial σ ℂ} {v : σ → ℂ} (h : ∀ ν, IsAlgebraicSubringCondition (P.coeff ν)) (h' : ∀ i, IsAlgebraicSubringCondition (v i)) : IsAlgebraicSubringCondition (aeval v P) := by
  rw [aeval_def, eval₂_eq]
  exact algebraicNumbersIffIsAlgebraic.1 (sum_mem fun ν _ => mul_mem (algebraicNumbersIffIsAlgebraic.2 (h ν)) (prod_mem fun i _ => _root_.pow_mem (algebraicNumbersIffIsAlgebraic.2 (h' i)) _))
theorem detInProof_16 {n : ℕ} {J W T : FlipCondition n ℂ} (j : ∀ a b, IsAlgebraicSubringCondition (J a b)) (w : ∀ a b, IsAlgebraicSubringCondition (W a b)) (d : W.det ≠ 0) (e : J * W = W * T) :
    IsAlgebraicSubringCondition W.det ∧ ∀ a b, IsAlgebraicSubringCondition (T a b) := by
  obtain ⟨J, rfl⟩ : ∃ J₀, AlgebraicNumbersImpl.subtype.mapMatrix J₀ = J := ⟨of fun a b => ⟨_, algebraicNumbersIffIsAlgebraic.2 (j a b)⟩, rfl⟩
  obtain ⟨W, rfl⟩ : ∃ W₀, AlgebraicNumbersImpl.subtype.mapMatrix W₀ = W := ⟨of fun a b => ⟨_, algebraicNumbersIffIsAlgebraic.2 (w a b)⟩, rfl⟩
  have := congrArg (adjugate (AlgebraicNumbersImpl.subtype.mapMatrix W) * ·) e
  simp only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at this
  rw [← RingHom.map_adjugate, ← map_mul, ← map_mul] at this
  rw [← RingHom.map_det] at this d ⊢
  exact ⟨algebraicNumbersIffIsAlgebraic.1 W.det.2, fun a b => algebraicNumbersIffIsAlgebraic.1 ((eq_div_of_mul_eq d ((mul_comm _ _).trans (congrFun₂ this a b).symm)).symm ▸
    div_mem (Subtype.prop _) W.det.2)⟩
theorem valueNeZero_21 : ∃ l : ℂ →+ ℂ, l 1 = 1 ∧ ∀ x, IsAlgebraicSubringCondition (l x) ∧ ∀ a, IsAlgebraicSubringCondition a → l (a * x) = a * l x := by
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton AlgebraicNumbersImpl ℂ 1).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton AlgebraicNumbersImpl one_ne_zero)
  exact ⟨AlgebraicNumbersImpl.subtype.toAddMonoidHom.comp l.toAddMonoidHom, congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l 1 = 1),
    fun x => ⟨algebraicNumbersIffIsAlgebraic.1 (l x).2, fun a h => congrArg Subtype.val (l.map_smul ⟨a, algebraicNumbersIffIsAlgebraic.2 h⟩ x)⟩⟩
theorem diagonalIdentity_12 {N : ℕ} (Λ : Fin N → ℂ) : detEqFromCols 1 0 (diagonal Λ) = diagonal (Fin.cons 1 Λ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [detEqFromCols, diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} (c : MatrixIsOpenConvexIsConnectedData D) {k : ℕ} {α : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {ζ z : ℂ}
theorem adjoinLeSubmodule (hy : y ∈ D.X) : ∃ m : ℕ, 0 < m ∧ ∀ (K : snocLast) q g, 0 < q → SubalgebraEndFilterRelData D q g → valuationStrictBound D g y = y → ∀ i j, mvPowerSeries_3 K (q * m) (g i j) := by
  obtain ⟨s, s0, hs⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.normBoundInProof_7 (TorCondition.posDefInProof hy)
  obtain ⟨m, hm⟩ := Finite.exists_le fun j => ⌈Pi.single j 1 ⬝ᵥ D.summableGtExp y *ᵥ Pi.single j 1 / s⌉₊
  refine ⟨m + 1, m.succ_pos, fun K q g p a e i j => ⟨SubfieldClass.ratCast_mem K _, ?_, fun τ => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := a.2 i j
    convert (isIntegralInProof_16 (r * (m + 1))).mul (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (g i j).num)) using 1
    rw [eq_intCast, ← Rat.cast_intCast, ← Rat.mul_den_eq_num]
    push_cast; ring
  have b := (aevalMemSubmodule a.1).1
  have h1 := hs (matrixInProof_4 g *ᵥ Pi.single j 1)
  have h2 := matrixIdentity_77 b y
  rw [show matrixInProof_4 g *ᵥ y = y from e] at h2
  rw [h2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, mulVec_mulVec _ _ (matrixInProof_4 g), nonsing_inv_mul _ b.1,
    one_mulVec, ← le_div_iff₀' s0] at h1
  have h3 := norm_le_pi_norm (matrixInProof_4 g *ᵥ Pi.single j 1) i
  have h4 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 p
  rw [show (matrixInProof_4 g *ᵥ Pi.single j 1) i = g i j from congrFun (mulVec_single_one _ j) i] at h3
  rw [map_ratCast, ← ofReal_ratCast, norm_real]
  push_cast
  nlinarith [Nat.ceil_le.1 (hm j), sq_nonneg (‖matrixInProof_4 g *ᵥ Pi.single j 1‖ - 1), norm_nonneg (matrixInProof_4 g *ᵥ Pi.single j 1), m.cast_nonneg (α := ℝ)]

variable {A : Type} [CommRing A] [Algebra ℂ A]
structure matrixInProof_7 (y : MatrixMvPolynomialCondition D.n ℝ) (R : elimCard A c.N) (τ : subalgebraInProof_6 D →ₐ[ℂ] A) (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ)
    (G : Matrix (Fin c.N) (Fin D.n) ℂ) (ν : ℂ) : Prop where
  dom : IsDomain A
  loc : R.Loc
  gb : G * B = 1 ∧ B * G = D.pm y
  ne : R.ev e ≠ 0 ∧ ν ≠ 0
  ev : ∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)
  wr : ∀ k (f : Fin (c.N + 1) → subalgebraInProof_6 D) (w : subalgebraInProof_6 D), w.1 = pderivDivisibility c (fun i => (f i).1) →
    ν • (e ^ ((c.N + 1) * k + 1) * τ w) = (R.matrixMvPolynomial fun i => e ^ k * τ (f i)).det
  sub : ∀ g, D.subsemiringDep D g → valuationStrictBound D g y = y → ∃ ψ, R.Sub ψ (G * idealEqFinrank g * B) ∧
    ∀ k (f f' : subalgebraInProof_6 D), f'.1 = sNeMass g k f.1 → e ^ k * τ f' = (G * idealEqFinrank g * B).det ^ k • ψ (e ^ k * τ f)
variable {c} {R : elimCard A c.N} {τ : subalgebraInProof_6 D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : matrixInProof_7 c y R τ e B G ν)
include X
theorem matrixInProof_7.toAffinePoint {P : FlipCondition c.N ℂ} (p : P.det ≠ 0) : matrixInProof_7 c y (toAffinePoint R P) τ e (B * P) (P⁻¹ * G) (P.det * ν) :=
  ⟨X.dom, X.loc, ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, X.gb.1, one_mul, nonsing_inv_mul _ p.isUnit],
    by rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ p.isUnit, X.gb.2]⟩, ⟨X.ne.1, mul_ne_zero p X.ne.2⟩, X.ev,
    fun k f w h => by rw [detIdentity_38, ← X.wr k f w h, mul_smul], fun g a b => by
      obtain ⟨ψ, s, t⟩ := X.sub g a b
      rw [show P⁻¹ * G * idealEqFinrank g * (B * P) = P⁻¹ * (G * idealEqFinrank g * B * P) by simp only [Matrix.mul_assoc], det_mul, det_mul,
        det_nonsing_inv, Ring.inverse_eq_inv, mul_comm _ P.det, inv_mul_cancel_left₀ p]
      exact ⟨ψ, subInProof_164 s (mul_nonsing_inv_cancel_left _ _ p.isUnit).symm, t⟩⟩
theorem matrixInProof_7.mapDomainEqDegree (a : D.subsemiringDep D α) (b : valuationStrictBound D α y = y) : D.pm y * B = B ∧ idealEqFinrank α * B = B * (G * idealEqFinrank α * B) ∧ G * idealEqFinrank α * B * G = G * idealEqFinrank α := by
  have := ofRealIdentity_15 (aevalMemSubmodule a).1 y
  rw [show matrixInProof_4 α *ᵥ y = y from b, matrixIdentity_303] at this
  have e : D.pm y * B = B := by rw [← X.gb.2, Matrix.mul_assoc, X.gb.1, Matrix.mul_one]
  exact ⟨e, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, X.gb.2, ← this, Matrix.mul_assoc, e], by
    rw [Matrix.mul_assoc, X.gb.2, Matrix.mul_assoc, this, ← Matrix.mul_assoc, ← X.gb.2, ← Matrix.mul_assoc, X.gb.1, Matrix.one_mul]⟩
theorem matrixInProof_7.derivMemW {n : ℂ} (he : e' = n • e ^ k) (f : Fin (c.N + 1) → subalgebraInProof_6 D) (w : subalgebraInProof_6 D) (h : w.1 = AdelicGaloisAction.pderivDivisibility c fun i => (f i).1) :
    (R.matrixMvPolynomial fun i => e' * τ (f i)).det = (n ^ (c.N + 1) * ν) • (e ^ ((c.N + 1) * k + 1) * τ w) := by
  simp only [he, smul_mul_assoc]
  rw [matrixMapSmulGt, det_smul_of_tower, ← X.wr k f w h, Fintype.card_fin, mul_smul]

variable (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (cn : BasisAevalIdentityCondition) (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (lieClosure : PureShimura.F.LieClosureCondition) (mkHu : PureShimura.F.CardMvPolynomialCondition)
  (wo : MonodromyFramework.SubringMatrixCondition) (wz : MinpolyIdentityPderivDivisibility) (disjointCen : SubringPderivDivisibilityCondition) (sl : SL) (pc : AdelicGaloisAction.submoduleInProof_14) (hk : AdelicGaloisAction.YPairCondition) (w : mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k) (g : EvalBallCondition C c k ζ z) (h : D.FiniteDimensionalStarCondition y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : polynomialMvPolynomial C i₀ y ≠ 0) (hI : pderivDivisibility c (matrixGtEval C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * polynomialMvPolynomial C i₀ y)⁻¹ • e ^ k)
include a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he
theorem aevalIdentity_588 (a : D.subsemiringDep D α) : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, IsAlgebraicSubringCondition (P.coeff ν) ∧ ∀ t r, IsAlgebraicSubringCondition ((Q t r).coeff ν)) ∧ (∀ t, IsAlgebraicSubringCondition (R.ev (Γ t))) ∧
    R.ev (aeval Γ P) = 1 ∧ (∀ j (f : subalgebraInProof_6 D), f.1 = prodMemF C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  haveI := X.dom
  obtain ⟨M, p, d, f₁, -⟩ := subringPos c lv wo sl w a
  have b0Impl := (C.base M p d).1
  obtain ⟨k', w'⟩ : ∃ k', mvPolynomialInProof_2.submoduleInProof_3 D M (C.θ M) k' := b0Impl.full
  obtain ⟨t₀, n0⟩ : ∃ t, matrixGtEval C M t y ≠ 0 := Function.ne_iff.1 (b0Impl.model.ne y h.1)
  have baseSuppIdentity : ∀ j, D.subringInProof_4 M k (prodMemF C k α j) := Sum.rec (fun i => subringInProof_77 lv d (subringGt w i)) f₁
  have submoduleInProof_37 := fun J => subringPderivDivisibility c wo (F := primrecGtUnpair_2 C k M α ∘ J) fun _ => subringGtMul (subringGt w' _) (baseSuppIdentity _)
  have submoduleInProof_24 := (pderivDivisibilityIdentity_3 c (α := α) hc ce cn w w' t₀ I h.1).trans_ne (mul_ne_zero (pow_ne_zero _ n0) hI)
  have al := fun x m => pderivDivisibilityGtInl c (x := x) a2 hc ce cn lv lieClosure mkHu wo wz disjointCen sl pc hk w p d w' g m a t₀ I
  have ar := fun x m => castPosDenPos (C := C) (x := x) a2 lieClosure mkHu pc hk p d m a t₀
  let m : _ → subalgebraInProof_6 D := fun t => ⟨matrixGtEval C M t, b0Impl.differentiableAtGtTop t⟩
  let η : _ → subalgebraInProof_6 D := fun j => ⟨prodMemF C k α j, (baseSuppIdentity j).1⟩
  let H : _ × _ → A := fun q => e ^ (k' + k) * τ (m q.1 * η q.2)
  have hD : ∀ J, (R.matrixMvPolynomial (H ∘ J)).det = ν • (e ^ ((c.N + 1) * (k' + k) + 1) * τ ⟨_, (submoduleInProof_37 J).1⟩) := fun J =>
    (X.wr (k' + k) (fun i => m (J i).1 * η (J i).2) _ rfl).symm
  generalize hb : (fun r => (t₀, Sum.inl (I r))) = b at submoduleInProof_24 al
  generalize (c.N + 1) * (k' + k) + 1 = j at submoduleInProof_37 hD
  choose Q q1Impl q2Impl using fun J => (w'.2 j fun x => pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ J) x * pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ b) x ^ (k' - 1)).1
    (by rw [mulEqAdd w'.1]; exact subringGtMul (submoduleInProof_37 J) (subringGtPow_2 (submoduleInProof_37 b) _))
  have hs : ∀ x, matrixGtEval C M t₀ x ≠ 0 → ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous j →
      eval (C.θ M x) Q = matrixGtEval C M t₀ x ^ j * eval (totalDegreeEqAeval (C.θ M) t₀ x) Q := fun x n Q q =>
    (congrArg (eval · Q) (funext fun j => (mul_div_cancel₀ _ n).symm)).trans (RelAevalAllRelData.mvPolynomialIdentity_2 q _ _)
  obtain ⟨l, Λ, l1, l2Impl, expLeNorm⟩ := proj (Fin (C.r M)) (right_ne_zero_of_mul ((hs y n0 _ (q1Impl b)).symm.trans_ne
    ((q2Impl b y h.1).symm.trans_ne (mul_ne_zero submoduleInProof_24 (pow_ne_zero _ submoduleInProof_24)))))
  have q3Impl := fun J => (expLeNorm _).1 _ (q1Impl J)
  have zModMatrix : ∀ Q x, (aeval m Q).1 x = eval (C.θ M x) Q := fun Q x => aevalIdentity_41 ((Pi.evalAlgHom ℂ _ x).comp (subalgebraInProof_6 D).val) m Q
  have rel : ∀ J, τ (aeval m (map AlgebraicNumbersImpl.subtype (Λ (Q b))) * ⟨_, (submoduleInProof_37 J).1⟩ - aeval m (map AlgebraicNumbersImpl.subtype (Λ (Q J))) * ⟨_, (submoduleInProof_37 b).1⟩) = 0 :=
    fun J => (X.ev _).2.2 (den c addBound_3 lieClosure (Subtype.prop _) (mul_mem (m t₀).2 (submoduleInProof_37 b).1) h.1 (mul_ne_zero n0 submoduleInProof_24) fun x o n => by
      obtain ⟨n1, n2Impl⟩ : matrixGtEval C M t₀ x ≠ 0 ∧ pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ b) x ≠ 0 := mul_ne_zero_iff.1 n
      have e : eval (totalDegreeEqAeval (C.θ M) t₀ x) (Q J) = eval (totalDegreeEqAeval (C.θ M) t₀ x) (Q b) *
          (pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ J) x / pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ b) x) := mul_left_cancel₀ (pow_ne_zero j n1) (by
        rw [← mul_assoc, ← hs x n1 _ (q1Impl J), ← hs x n1 _ (q1Impl b), ← q2Impl J x o.1, ← q2Impl b x o.1]
        field_simp)
      change (aeval m _).1 x * pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ J) x - (aeval m _).1 x * pderivDivisibility c (primrecGtUnpair_2 C k M α ∘ b) x = 0
      rw [zModMatrix, zModMatrix, hs x n1 _ (q3Impl b), hs x n1 _ (q3Impl J), (expLeNorm _).2 _ (ar x o), (expLeNorm _).2 _ (ar x o), e, l2Impl _ _ (al x o J)]
      field_simp
      ring)
  have e0 := X.ne.1
  obtain ⟨dimInProof_29, hω⟩ := (X.loc (e ^ k' * τ (m t₀)) (by
    rw [map_mul, map_pow, (X.ev _).1]; exact mul_ne_zero (pow_ne_zero _ e0) n0)).exists_left_inv
  obtain ⟨ω, hScIdentity_4⟩ : ∃ ω, ω = (R.ev e ^ k * polynomialMvPolynomial C i₀ y)⁻¹ • dimInProof_29 := ⟨_, rfl⟩
  have hEvalIdentity_16 : ∀ q, R.ev (ω * H q) = totalDegreeEqAeval (C.θ M) t₀ y q.1 * (prodMemF C k α q.2 y / polynomialMvPolynomial C i₀ y) := fun q => by
    have := congrArg R.ev hω
    rw [map_mul, map_one] at this
    simp only [hScIdentity_4, H, map_mul, map_pow, map_smul, eq_inv_of_mul_eq_one_left this, (X.ev _).1, smul_eq_mul]
    change _ * (_ * matrixGtEval C M t₀ y)⁻¹ * (_ * (matrixGtEval C M q.1 y * prodMemF C k α q.2 y)) = matrixGtEval C M q.1 y / matrixGtEval C M t₀ y * _
    field_simp
    ring
  let Q' := fun J => rename (fun t => (t, Sum.inl (β := Fin (C.r 3)) i₀)) (map AlgebraicNumbersImpl.subtype (Λ (Q J)))
  have avImpl : ∀ J, aeval (fun q => ω * H q) (Q' J) =
      τ (aeval m (map AlgebraicNumbersImpl.subtype (Λ (Q J)))) * (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j := fun J => by
    rw [aeval_rename, aevalIdentity_41, ← AutomorphicForms.IntermediateFieldAdjoinCondition.mvPolynomialIdentity_19 _ _ (q3Impl J)]
    exact congrArg (aeval · _) (funext fun t => by simp only [Function.comp, H, map_mul]; ring)
  have D0Impl : (R.matrixMvPolynomial (H ∘ b)).det ≠ 0 := fun q => by
    have := congrArg R.ev q
    rw [hD, map_smul, map_mul, map_pow, (X.ev _).1, map_zero] at this
    exact mul_ne_zero X.ne.2 (mul_ne_zero (pow_ne_zero _ e0) submoduleInProof_24) this
  have key : ∀ t (x : A) (y : _ → A), (R.matrixMvPolynomial (H ∘ b)).det * x = ∑ r, (R.matrixMvPolynomial (Function.update (H ∘ b) r (H t))).det * y r →
      aeval (fun q => ω * H q) (Q' b) * x = ∑ r, aeval (fun q => ω * H q) (Q' (Function.update b r t)) * y r :=
    fun t x y q => mul_left_cancel₀ D0Impl (by
      rw [mul_left_comm, q, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := rel (Function.update b r t)
      rw [map_sub, map_mul, map_mul] at this
      rw [← Function.comp_update, hD, hD, avImpl, avImpl, Algebra.smul_def, Algebra.smul_def]
      linear_combination (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j * algebraMap ℂ A ν * e ^ j * y r * this)
  have ac : ∀ J ν, IsAlgebraicSubringCondition ((Q' J).coeff ν) := fun J ν => by
    simp only [Q', ← map_rename, coeff_map]; exact algebraicNumbersIffIsAlgebraic.1 (Subtype.prop _)
  refine ⟨_, inferInstance, fun q => ω * H q, fun j => (t₀, j), Q' b, fun t r => Q' (Function.update b r t),
    fun ν => ⟨ac _ _, fun _ _ => ac _ _⟩, fun q => ?_, ?_, fun j f q => ?_, fun t => ?_⟩
  · exact (hEvalIdentity_16 q).symm ▸ (ar y h _).mul ((isAlgebraicExtendScalars c a2 lieClosure mkHu pc hk g h a i₀).1 _)
  · rw [aevalIdentity_41, aeval_rename, ← l1, ← (expLeNorm _).2 _ (ar y h)]
    exact congrArg (eval · _) (funext fun t => (hEvalIdentity_16 _).trans ((congrArg _ (div_self h0)).trans (mul_one _)))
  · obtain rfl : f = η j := Subtype.ext q
    simp only [H, he, hScIdentity_4, map_mul, smul_mul_assoc]
    exact congrArg _ (by linear_combination e ^ k * τ (η j) * hω)
  obtain ⟨c1, c2⟩ := detEqUpdate R (H ∘ b) (H t)
  subst hb
  refine ⟨key t _ _ ?_, fun a => key t _ _ ?_⟩
  · rw [mul_left_comm, c1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  · simp only [Derivation.leibniz, smul_eq_mul]
    rw [mul_add, mul_left_comm, ← mul_assoc _ (H t), c1, c2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [Function.comp]; ring

variable {t : Fin (C.r 3) → subalgebraInProof_6 D} (ht : ∀ i, (t i).1 = polynomialMvPolynomial C i) (a : D.subsemiringDep D α) (b : valuationStrictBound D α y = y)
include ht
omit a2 hc ce cn lv addBound_3 lieClosure mkHu wz disjointCen sl pc hk g h hI h0 in
theorem weierstrassCurve_3 : (auxData R ((fun i => e' * τ (t i)) ∘ I)).det = (R.ev e ^ k * polynomialMvPolynomial C i₀ y)⁻¹ ^ (c.N + 1) * ν *
    (R.ev e ^ ((c.N + 1) * k + 1) * pderivDivisibility c (matrixGtEval C 3 ∘ I) y) := by
  rw [← detIdentity_23, show (R.matrixMvPolynomial ((fun i => e' * τ (t i)) ∘ I)).det = _ from X.derivMemW he (t ∘ I) ⟨_, (subringPderivDivisibility c wo (F := matrixGtEval C 3 ∘ I)
    fun _ => subringGt w _).1⟩ (congrArg (pderivDivisibility c) (funext fun i => (ht (I i)).symm)), map_smul, map_mul, map_pow, (X.ev _).1]
  rfl
omit a2 hc ce cn lv addBound_3 lieClosure mkHu wz disjointCen sl pc hk g h in
theorem detNeZero_12 : (auxData R ((fun i => e' * τ (t i)) ∘ I)).det ≠ 0 := (weierstrassCurve_3 X wo w he ht).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _
  (inv_ne_zero (mul_ne_zero (pow_ne_zero _ X.ne.1) h0))) X.ne.2) (mul_ne_zero (pow_ne_zero _ X.ne.1) hI))
include a b
theorem mvPolynomialEqAeval_17 : ∃ ψ, R.Sub ψ (G * idealEqFinrank α * B) ∧ ∃ l, l = (G * idealEqFinrank α * B).det ^ k ∧ (∀ i (f : subalgebraInProof_6 D), f.1 = sNeMass α k (polynomialMvPolynomial C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ IsAlgebraicSubringCondition l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, IsAlgebraicSubringCondition (P.coeff ν) ∧ ∀ t r, IsAlgebraicSubringCondition ((Q t r).coeff ν)) ∧
    (∀ t, IsAlgebraicSubringCondition (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, IsAlgebraicSubringCondition (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * auxData R ((fun i => e' * τ (t i)) ∘ I) = auxData R ((fun i => e' * τ (t i)) ∘ I) * detEqFromCols 1 0 (G * idealEqFinrank α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := subringPos c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := aevalIdentity_588 X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he a
  generalize G * idealEqFinrank α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : subalgebraInProof_6 D), f.1 = sNeMass α k (polynomialMvPolynomial C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => primrecGtPair (.inl i) _ (ht i)
  have e3Impl := fun i => primrecGtPair (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have e4 := fun i => (e3Impl i).trans (e1 i _ rfl)
  have e5 : R.ev e' * polynomialMvPolynomial C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have e6 : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [e4, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, e5, smul_eq_mul, mul_one]
  have analyticAtInProof : T.det ^ k ≠ 0 := by
    rw [← e6, e3Impl, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one e5) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (matrixSubmodule_3 cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, e6 ▸ p2 _, analyticAtInProof, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, p3Impl, fun i => ⟨e2 i, e4 i⟩,
    fun a t => (primrecGt t).2 a, _, fun r s => ?_, (smul_inv_smul₀ analyticAtInProof _).symm, ?_⟩
  · exact (e6 ▸ p2 _ : IsAlgebraicSubringCondition _).inv.mul (by rw [of_apply, aevalIdentity_41]; exact aevalInProof_7 (fun ν => (p1 ν).2 _ _) p2)
  rw [smul_mul_assoc, inv_smul_eq_iff₀ analyticAtInProof, ← mulIdentity_397 s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (primrecGt (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), p3Impl, one_mul, map_sum, e2, e4, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((primrecGt (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), p3Impl, one_mul, map_sum, e2, e4, Derivation.map_smul, map_smul] at this
    exact this.symm

variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (gcdInProof_2 : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → idealEqFinrank α *ᵥ v = μ • v → O.valuation μ = γ)
include hγ
omit a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht in
theorem valuationIdentity_117 {ξ : Fin c.N → ℂ} {μ : ℂ} (n : ξ ≠ 0) (q : (G * idealEqFinrank α * B) *ᵥ ξ = μ • ξ) : O.valuation μ = γ :=
  hγ (B *ᵥ ξ) μ (fun z => n (by rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec, z, mulVec_zero]))
    (by rw [mulVec_mulVec, (X.mapDomainEqDegree a b).1]) (by rw [mulVec_mulVec, (X.mapDomainEqDegree a b).2.1, ← mulVec_mulVec, q, mulVec_smul])
include gcdInProof_2
theorem detNeDiagonal (condInr : MatrixDimCondition) (sp : ⨆ μ, Module.End.eigenspace (idealEqFinrank α).mulVecLin μ = ⊤) : ∃ (P : FlipCondition c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * idealEqFinrank α * (B * P) = diagonal Λ ∧ (∀ a, IsAlgebraicSubringCondition (Λ a)) ∧ ∀ i j, IsAlgebraicSubringCondition (auxData (toAffinePoint R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, primrecGtPair, -, J, j1Impl, -, j2Impl⟩ :=
    mvPolynomialEqAeval_17 X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht a b
  obtain ⟨P, Λ, p, q1Impl, q2Impl, q3Impl⟩ := condInr _ J _ _ j1Impl (fun i => by have := p2 (u (I i)); rwa [(primrecGtPair _).1] at this) (detNeZero_12 X wo w h0 hI he ht) j2Impl
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * idealEqFinrank α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.mapDomainEqDegree a b).2.2, ← mulVec_mulVec,
        show idealEqFinrank α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact gcdInProof_2.ne ((map_one _).symm.trans (valuationIdentity_117 X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← q1Impl]; simp only [Matrix.mul_assoc], q2Impl,
    (aEqZero_8 R P _).symm ▸ q3Impl⟩
theorem oneLePow_23 (li : MatrixConditionMvPolynomialCondition) {Λ : Fin c.N → ℂ} (d : G * idealEqFinrank α * B = diagonal Λ) (q2Impl : ∀ a, IsAlgebraicSubringCondition (Λ a))
    (q3Impl : ∀ i j, IsAlgebraicSubringCondition (auxData R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ (K : snocLast) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, N.TotalDegreeCondition K (R.matrixNeZero (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, analyticAtInProof, ι, _, Γ, u, u', P, Q, p1, p2, p3Impl, primrecGtPair, primrecGt, J, -, j1Impl, j2Impl⟩ :=
    mvPolynomialEqAeval_17 X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht a b
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => valuationIdentity_117 X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s j2Impl
  obtain ⟨K, m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ p1 l1 (fun i => ⟨q2Impl i, fun r => by
    rw [Function.comp_apply, (primrecGtPair _).1]; exact q3Impl r i.succ⟩) p2 p3Impl primrecGt (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (primrecGtPair _).1, (primrecGtPair _).2, symMapSmulEq, prodIdentity_44 s, mul_assoc]) fun w' n => by
    have valuationLePow_2 : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (auxData R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from j1Impl, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, j2Impl, smul_mul_assoc, one_mul, ← mul_one (_ • auxData R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, diagonalIdentity_12,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ analyticAtInProof) (mul_ne_zero (detNeZero_12 X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := valuationLePow_2.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ gcdInProof_2 (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => gcdInProof_2.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨K, m, f, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (primrecGtPair i).1.symm ▸ e⟩⟩⟩

omit X w g h h0 hI he ht a b gcdInProof_2 hγ in
theorem padicAlgCl_2 (ex : ElimCardSubalgebraCondition) (finrankEqProd : SubsemiringDepEndCondition) (condInr : MatrixDimCondition) (li : MatrixConditionMvPolynomialCondition) (sz : ElimCardSubCondition) : SubalgebraIsDomainCondition := fun D C c k w ζ z y g h => by
  classical
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6, powBoundAddBoundLe, mulLePow_7, powBoundInProof_43⟩ := ex D c y h.1
  have X₀ : matrixInProof_7 c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, x2Impl, ⟨powBoundInProof_2, powBoundInProof_8⟩, ⟨valuePos_6, one_ne_zero⟩, powBoundAddBoundLe, fun k f w q => (one_smul _ _).trans (mulLePow_7 k f w q), powBoundInProof_43⟩
  have b0Impl := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, polynomialMvPolynomial C i y ≠ 0 := Function.ne_iff.1 (b0Impl.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, pderivDivisibility c (matrixGtEval C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl b0Impl c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → subalgebraInProof_6 D, ∀ i, (t i).1 = polynomialMvPolynomial C i := ⟨fun i => ⟨polynomialMvPolynomial C i, b0Impl.differentiableAtGtTop i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * polynomialMvPolynomial C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨g₀, a₀, b₀, sp, O, γ, gcdInProof_2, hγ⟩ := finrankEqProd D y h
  obtain ⟨P, Λ, p, q1Impl, q2Impl, q3Impl⟩ := detNeDiagonal X₀ a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht a₀ b₀ gcdInProof_2 hγ condInr sp
  have X := X₀.toAffinePoint p
  replace he : e' = ((toAffinePoint R₀ P).ev e ^ k * polynomialMvPolynomial C i₀ y)⁻¹ • e ^ k := he
  generalize toAffinePoint R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he q1Impl q3Impl
  obtain ⟨K₁, c₁, f₁, H₁⟩ := oneLePow_23 X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht a₀ b₀ gcdInProof_2 hγ li q1Impl q2Impl q3Impl
  have submoduleInProof_24 := detNeZero_12 X wo w h0 hI he ht
  have e0 := X.ne.1
  have hValuePos_28 := X.ne.2
  have PD : ∀ α, D.subsemiringDep D α → valuationStrictBound D α y = y → ∃ ψ, R.Sub ψ (G * idealEqFinrank α * B) ∧ (∀ i (f : subalgebraInProof_6 D), f.1 = sNeMass α k (polynomialMvPolynomial C i) →
      e' * τ f = (G * idealEqFinrank α * B).det ^ k • ψ (e' * τ (t i))) ∧ ∀ r s, IsAlgebraicSubringCondition ((G * idealEqFinrank α * B) r s) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -, -, ι, _, Γ, u, u', P, Q, -, -, -, -, -, J, j1Impl, -, j2Impl⟩ :=
      mvPolynomialEqAeval_17 X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q, fun r s => (detInProof_16 j1Impl q3Impl submoduleInProof_24 j2Impl).2 r.succ s.succ⟩
  choose ψ s1 s2 s3Impl using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * polynomialMvPolynomial C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : IsAlgebraicSubringCondition z' := by
    have o := (D.subMembership 3).one_mem
    have := ((isAlgebraicExtendScalars c a2 lieClosure mkHu pc hk g h ((lv D 3).2 1 (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg o)) i₀).2 (I, 0, I 0)).mul
      ((detInProof_16 q3Impl q3Impl submoduleInProof_24 rfl).1.pow k).inv
    rw [bbImpl, pderivDivisibilityIdentity c (F' := polynomialMvPolynomial C ∘ I) (fun j x m => by
      rcases eq_or_ne j 0 with rfl | n
      · rw [Function.update_self, subringIdentity_13]; exact subringIdentity_5 cn (subringGt w _) o m
      · rw [Function.update_of_ne n]) h.1, ← pow_succ', Nat.sub_add_cancel w.1, weierstrassCurve_3 X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : pderivDivisibility c (polynomialMvPolynomial C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * pderivDivisibility c (polynomialMvPolynomial C ∘ I) y)) ^ k)⁻¹
    have valueNeZero_2 := mul_ne_zero (pow_ne_zero (c.N + 1) n0) hValuePos_28
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz valueNeZero_2 ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨l, l1, l2Impl⟩ := valueNeZero_21
  let E : Option (Fin c.N × Fin c.N × Fin D.n × Fin D.n) → ℂ := fun o => o.elim z' fun q => l (G q.1 q.2.2.1 * B q.2.2.2 q.2.1)
  haveI := IntermediateField.finiteDimensional_adjoin (S := Set.range E) (K := ℚ) (Set.forall_mem_range.2 fun o =>
    IsAlgebraic.isIntegral (Option.rec az (fun _ => (l2Impl _).1) o))
  let K := K₁ ⊔ IntermediateField.adjoin ℚ (Set.range E)
  obtain ⟨d₀, d1, d2⟩ := valuePos_62 (k := K) (Finset.univ.image E) fun a m => (le_sup_right : _ ≤ K)
    (IntermediateField.subset_adjoin _ _ (by simpa using m))
  replace d2 := fun o => d2 _ (Finset.mem_image_of_mem E (Finset.mem_univ o))
  obtain ⟨m, m0, hm⟩ := adjoinLeSubmodule h.1
  obtain ⟨c₂, H₂⟩ := sz K c.N k
  obtain ⟨c₀, H₀⟩ : PbImpl fun W => (W + (2 * W ^ c₁ + m * d₀ * (D.n * D.n + 1))) ^ c₂ := by pb
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, inferInstance, fun f => (X.ev f).2, ht,
    ⟨I, (detIdentity_23 R _).trans_ne submoduleInProof_24⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := powPos (H₁ (M + 1))
  have pp : 0 < d₁ * (q * (m * d₀ * (D.n * D.n + 1))) := by positivity
  obtain ⟨d, u1, primrecGtUnpair, wittVector⟩ := H₂ A R _ {α // SubalgebraEndFilterRelData D q α ∧ valuationStrictBound D α y = y} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2)
    (fun α => G * idealEqFinrank α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) (fun α => s1 _ _ _) (recCard pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact mvPowerSeries_3.up ⟨(le_sup_left : _ ≤ K) (j₁ x o).1, (j₁ x o).2⟩ (dvd_mul_right _ _) pp
      · exact (d2 none).up ⟨d₁ * q * m * (D.n * D.n + 1), by ring⟩ pp
      have := (l2Impl 1).2 _ (s3Impl _ α.2.1.1 α.2.2 r s)
      rw [l1, mul_one] at this
      rw [← this, show (G * idealEqFinrank α.1 * B) r s = ∑ o : Fin D.n × Fin D.n, α.1 o.2 o.1 * (G r o.2 * B o.1 s) by
        simp only [mul_apply, Fintype.sum_prod_type, Finset.sum_mul, map_apply, mul_comm (G _ _), mul_assoc], map_sum]
      refine (sumMembership_10 (D := q * m * d₀) (m := D.n * D.n + 1) (fun o _ => ?_) (by simp)).up ⟨d₁, by ring⟩ pp
      rw [(l2Impl _).2 _ (isAlgebraic_rat ℚ _)]
      exact (hm K q _ p α.2.1 α.2.2 _ _).mul (d2 (some (r, s, o.2, o.1)))))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, primrecGtUnpair.trans le, fun x o => (wittVector x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, oneMemPow, powBoundInProof, oneBound⟩, w', n', rfl⟩
  refine ⟨(⟨α, oneMemPow, powBoundInProof⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := subringPos c lv wo sl w oneMemPow.1
  have f₀ : ∀ i, D.subringInProof_4 M' k ((polynomialMvPolynomial C ∘ a.1) i) := fun i => subringInProof_77 lv d' (subringGt w (a.1 i))
  have tt : Subtype.val ∘ t = polynomialMvPolynomial C := funext ht
  let w₁ : subalgebraInProof_6 D := ⟨_, (subringPderivDivisibility c wo (valuationEqOne_6 _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : subalgebraInProof_6 D := ⟨_, (subringPderivDivisibility c wo f₀).1⟩
  have e1 := X.derivMemW he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (pderivDivisibility c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.derivMemW he (t ∘ a.1) w₂ (congrArg (pderivDivisibility c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext oneBound
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.matrixMvPolynomial F).det)
    ((congrArg (Function.update _ _) (s2 α oneMemPow.1 powBoundInProof a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, mulEqAdd w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) hValuePos_28)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)

end PureShimura.HeckeWronskians.P
