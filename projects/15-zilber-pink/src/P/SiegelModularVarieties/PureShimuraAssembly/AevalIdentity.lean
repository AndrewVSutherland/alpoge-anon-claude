import P.SiegelModularVarieties.PureShimuraAssembly.SynthInstanceTotalDegreeSmulLe
import P.SiegelModularVarieties.PureShimuraAssembly.Matrix
import P.SiegelThetaBounds.WronskianDivisibility.MapMvPolynomialEqEvalRestrict

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.HeckeWronskians.P
open Matrix Complex MvPolynomial SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.H PureShimura.N.LeOrderSmulMonomialOneEqTheory SiegelModularVarieties.IntegralClosureBounds
open PureShimura.AdelicGaloisAction (pderivDivisibility SL SubringPderivDivisibilityCondition MinpolyIdentityPderivDivisibility)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (evalMemCard)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory (detEqFromCols detEqMatrix_3)
open SiegelModularVarieties.F (AlgebraicNumbersImpl totalDegreeEqAeval)
open PureShimuraBounds.ValInvImpTheory (powIdentity_2 up factorialBound coeffEqSupport addIdentity_4 monotoneIterateOfIdLeLtAckRightLe coeffGtLePow)
open PureShimuraBounds.submoduleInProof_11 (aevalEqCoeff auImpl inrGtEqMatrix polynomialEqMatrix addLtR matrixInProof_44 finiteDimensionalNeIsIntegral aevalEqSupport polynomialInProof JzImpl FractionRingMvPolynomialCarrier MatrixLogIsOfFinAddOrderCondition addSubgroupInProof_6)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {c : MatrixIsOpenConvexIsConnectedData D} {k : ℕ} {α : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : elimCard A c.N} {τ : subalgebraInProof_6 D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : matrixInProof_7 c y R τ e B G ν)
  (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (cn : BasisAevalIdentityCondition) (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (lieClosure : PureShimura.F.LieClosureCondition) (mkHu : PureShimura.F.CardMvPolynomialCondition)
  (wo : MonodromyFramework.SubringMatrixCondition) (wz : MinpolyIdentityPderivDivisibility) (disjointCen : SubringPderivDivisibilityCondition) (sl : SL) (pc : AdelicGaloisAction.submoduleInProof_14) (hk : AdelicGaloisAction.YPairCondition) (w : mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k) (g : EvalBallCondition C c k ζ z) (h : D.FiniteDimensionalStarCondition y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : polynomialMvPolynomial C i₀ y ≠ 0) (hI : pderivDivisibility c (matrixGtEval C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * polynomialMvPolynomial C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he
theorem aevalIdentity_525 (a : D.subsemiringDep D α) {M k' : ℕ} (p : 0 < M) (d : 3 ∣ M) (f₁ : ∀ i, D.subringInProof_4 M k (sNeMass α k (polynomialMvPolynomial C i))) (w' : mvPolynomialInProof_2.submoduleInProof_3 D M (C.θ M) k')
    {t₀ : Fin (C.r M)} (n0 : matrixGtEval C M t₀ y ≠ 0) : ∃ (Γ : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3)) → A) (P : MvPolynomial _ ℂ)
    (Q : _ → Fin (c.N + 1) → MvPolynomial _ ℂ), (P.IsHomogeneous ((c.N + 1) * (k' + k) + 1) ∧
      ∀ t r, (Q t r).IsHomogeneous ((c.N + 1) * (k' + k) + 1)) ∧
    (∀ q, R.ev (Γ q) = totalDegreeEqAeval (C.θ M) t₀ y q.1 * (prodMemF C k α q.2 y / polynomialMvPolynomial C i₀ y)) ∧
    (∃ ω, ∀ q (f : subalgebraInProof_6 D), f.1 = primrecGtUnpair_2 C k M α q → Γ q = τ f * ω) ∧ R.ev (aeval Γ P) = 1 ∧
    (∀ j (f : subalgebraInProof_6 D), f.1 = prodMemF C k α j → Γ (t₀, j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (t₀, .inl (I r)) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (t₀, .inl (I r))) := by
  haveI := X.dom
  have b0Impl := (C.base M p d).1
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
  generalize (c.N + 1) * (k' + k) + 1 = j at submoduleInProof_37 hD ⊢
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
  refine ⟨fun q => ω * H q, Q' b, fun t r => Q' (Function.update b r t),
    ⟨(q3Impl _).rename_isHomogeneous, fun _ _ => (q3Impl _).rename_isHomogeneous⟩, hEvalIdentity_16, ⟨ω * e ^ (k' + k), fun q f o => ?_⟩, ?_, fun j f q => ?_, fun t => ?_⟩
  · obtain rfl : f = m q.1 * η q.2 := Subtype.ext o
    exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)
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

variable {t : Fin (C.r 3) → subalgebraInProof_6 D} (ht : ∀ i, (t i).1 = polynomialMvPolynomial C i) (a : D.subsemiringDep D α) (b : valuationStrictBound D α y = y) (ch : PureShimura.N.EqvSymCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition)
  (zilberPinkConjectureEqToL : F.SubringLinearIndependentCondition) (pd : PureShimuraBounds.submoduleInProof_11.MatrixConditionSubmoduleCondition) {submoduleInProof_30 : ℕ} (J₀ : JzImpl C c k submoduleInProof_30 ζ z y α)
include ht a b ch subringInProof_501 zilberPinkConjectureEqToL pd J₀
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem aevalIdentity_267 : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ PureShimuraBounds.A 2 submoduleInProof_30 ∧ PureShimuraBounds.matrixInProof_9 (PureShimuraBounds.A 70 submoduleInProof_30) P ∧ ∀ t r, PureShimuraBounds.matrixInProof_9 (PureShimuraBounds.A 70 submoduleInProof_30) (Q t r)) ∧
    (∀ t, PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 9 submoduleInProof_30) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ j (f : subalgebraInProof_6 D), f.1 = prodMemF C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  classical
  haveI := X.dom
  obtain ⟨M, k', p, d, w', sz, f₁, supportEqUpdate, ⟨n0, s, s0, mvPolynomialInProof_9⟩, hMvPolynomial_41, pyImpl⟩ := J₀.pyImpl
  obtain ⟨sd, cm, sα, n1⟩ := J₀.sd
  have factorialBoundIdentity := sd.1
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, connInProof⟩ : k ≤ submoduleInProof_30 ∧ k' ≤ submoduleInProof_30 ∧ C.r 3 ≤ submoduleInProof_30 ∧ C.r M ≤ submoduleInProof_30 ∧ c.N ≤ submoduleInProof_30 := by omega
  obtain ⟨t₀, n0⟩ : ∃ t, matrixGtEval C M t y ≠ 0 := Function.ne_iff.1 n0
  obtain ⟨Γ, P, Q, p0, p1, ⟨ω, p2⟩, p3Impl, primrecGtPair, primrecGt⟩ := aevalIdentity_525 X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he a p d f₁ w' n0
  obtain ⟨l, l1, l2Impl⟩ : ∃ l, PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 4 submoduleInProof_30) l ∧ ∀ i, sNeMass α k (polynomialMvPolynomial C i) y = l * polynomialMvPolynomial C i y := by
    obtain ⟨ψ, s1, s2⟩ := X.sub α a b
    refine ⟨(G * idealEqFinrank α * B).det ^ k, matrixInProof_44 factorialBoundIdentity ?_ (powIdentity_2 z1Impl), fun i => mul_left_cancel₀ (pow_ne_zero k X.ne.1) ?_⟩
    · rw [show G * idealEqFinrank α * B = 1 + G * ((idealEqFinrank α - 1) * B) by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, X.gb.1, Matrix.mul_assoc, add_sub_cancel], det_one_add_mul_comm,
        Matrix.mul_assoc, X.gb.2]
      exact PureShimuraBounds.submoduleInProof_11.detInProof_11 sd cm.2 sα
    have := congrArg R.ev (s2 k (t i) ⟨_, (f₁ i).1⟩ (by rw [ht]))
    rw [map_smul, (s1 _).1, map_mul, map_mul, map_pow, (X.ev _).1, (X.ev _).1, ht, smul_eq_mul] at this
    exact this.trans (mul_left_comm _ _ _)
  obtain ⟨t₁, P₀, t1, h1⟩ : ∃ (t₁ : ℂ) (P₀ : _ → MvPolynomial (Fin (C.r M)) ℂ), t₁ ≠ 0 ∧ ∀ j, (P₀ j).IsHomogeneous k ∧
      PureShimuraBounds.matrixInProof_9 (PureShimuraBounds.A 9 submoduleInProof_30) (P₀ j) ∧ ∀ x ∈ D.X, polynomialMvPolynomial C i₀ x ^ (k' - 1) * prodMemF C k α j x = t₁ * eval (C.θ M x) (P₀ j) := by
    obtain ⟨⟨t₁, P₁, t1, h1⟩, t₂, P₂, t2, h2⟩ := pyImpl i₀
    have q1Impl : ∀ j, PureShimuraBounds.matrixInProof_9 (PureShimuraBounds.A 0 submoduleInProof_30) (P₁ j) := fun j => ⟨(h1 j).1.totalDegree_le.trans z1Impl, (h1 j).2.1⟩
    have q2Impl : ∀ j, PureShimuraBounds.matrixInProof_9 (PureShimuraBounds.A 0 submoduleInProof_30) (P₂ j) := fun j => ⟨(h2 j).1.totalDegree_le.trans z1Impl, (h2 j).2.1⟩
    have countableMvPolynomial : Fintype.card (Fin (C.r M)) ≤ PureShimuraBounds.A 0 submoduleInProof_30 := (Fintype.card_fin _).trans_le finCasesExacts
    have e1 := (h1 i₀).2.2 y h.1
    have e2 := (h2 i₀).2.2 y h.1
    have e3Impl : eval (C.θ M y) (P₂ i₀) ≠ 0 := right_ne_zero_of_mul (e2.symm.trans_ne (mul_ne_zero (pow_ne_zero _ h0)
      (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (matrixSubmodule_3 cn a h.1)))))
    have : PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 6 submoduleInProof_30) (t₂ / t₁) := by
      convert addLtR factorialBoundIdentity (polynomialEqMatrix factorialBoundIdentity l1 (auImpl (aevalEqSupport factorialBoundIdentity countableMvPolynomial (v := s • C.θ M y) (q1Impl i₀) mvPolynomialInProof_9))) (auImpl (aevalEqSupport factorialBoundIdentity countableMvPolynomial (v := s • C.θ M y) (q2Impl i₀) mvPolynomialInProof_9)) using 1
      simp only [l2Impl] at e1 e2
      rw [RelAevalAllRelData.mvPolynomialIdentity_2 (h1 i₀).1, RelAevalAllRelData.mvPolynomialIdentity_2 (h2 i₀).1, div_eq_div_iff t1 (mul_ne_zero (pow_ne_zero _ s0) e3Impl)]
      linear_combination s ^ k * l * e1 - s ^ k * e2
    refine ⟨t₁, Sum.elim P₁ fun j => MvPolynomial.C (t₂ / t₁) * P₂ j, t1, Sum.rec (fun j => ⟨(h1 j).1, inrGtEqMatrix (q1Impl j), (h1 j).2.2⟩)
      fun j => ⟨(h2 j).1.C_mul _, inrGtEqMatrix (PureShimuraBounds.submoduleInProof_11.evalIdentity_12 factorialBoundIdentity this (inrGtEqMatrix (q2Impl j))), fun x m => ((h2 j).2.2 x m).trans ?_⟩⟩
    rw [Sum.elim_inr, map_mul, eval_C, ← mul_assoc, mul_div_cancel₀ _ t1]
  have v0 : ∀ q, PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 9 submoduleInProof_30) (R.ev (Γ q)) := fun q => by
    rw [p1]
    refine polynomialEqMatrix factorialBoundIdentity (auImpl (finiteDimensionalNeIsIntegral factorialBoundIdentity (x := C.θ M y) ⟨Function.ne_iff.2 ⟨t₀, n0⟩, s, s0, mvPolynomialInProof_9⟩ q.1 t₀)) ?_
    obtain ⟨_, i | i⟩ := q
    · exact auImpl (finiteDimensionalNeIsIntegral factorialBoundIdentity hMvPolynomial_41 i i₀)
    · change PureShimuraBounds.IsAlgebraicSubringCondition _ (sNeMass α k (polynomialMvPolynomial C i) y / _)
      rw [l2Impl, mul_div_assoc]
      exact auImpl (polynomialEqMatrix factorialBoundIdentity l1 (auImpl (finiteDimensionalNeIsIntegral factorialBoundIdentity hMvPolynomial_41 i i₀)))
  have baseSuppIdentity : ∀ q, D.subringInProof_4 M (k' + k) (primrecGtUnpair_2 C k M α q) := fun q => subringGtMul (subringGt w' _)
    (Sum.rec (motive := fun j => D.subringInProof_4 M k (prodMemF C k α j)) (fun i => subringInProof_77 lv d (subringGt w i)) f₁ q.2)
  let φ : _ → subalgebraInProof_6 D := fun q => ⟨_, (baseSuppIdentity q).1⟩
  have zModMatrix : ∀ {κ : Type} (u : κ → _) (f : MvPolynomial κ ℂ) x, (aeval (fun o => φ (u o)) f).1 x = eval (fun o => primrecGtUnpair_2 C k M α (u o) x) f :=
    fun u f x => aevalIdentity_41 ((Pi.evalAlgHom ℂ _ x).comp (subalgebraInProof_6 D).val) _ f
  have hSubringIdentityDistinct : ω ≠ 0 := fun o => by
    have := p1 (t₀, .inl i₀)
    rw [p2 _ (φ _) rfl, o, mul_zero, map_zero] at this
    exact mul_ne_zero (div_ne_zero n0 n0) (div_ne_zero h0 h0) this.symm
  have zzImpl : ∀ {κ : Type} (u : κ → _) e (f : MvPolynomial κ ℂ), f.IsHomogeneous e →
      (aeval (fun o => Γ (u o)) f = 0 ↔ ∀ x ∈ D.X, eval (fun o => primrecGtUnpair_2 C k M α (u o) x) f = 0) := fun u e f o => by
    rw [funext fun q => p2 (u q) (φ _) rfl, AutomorphicForms.IntermediateFieldAdjoinCondition.mvPolynomialIdentity_19 _ _ o, ← aevalIdentity_41, mul_eq_zero, or_iff_left (pow_ne_zero _ hSubringIdentityDistinct), (X.ev _).2]
    simp only [zModMatrix]
  have hContDiffEqContDiffFst : Fintype.card (Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) ≤ PureShimuraBounds.A 2 submoduleInProof_30 := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  have key := pd A _ R X.dom _ Γ (fun r => (t₀, .inl (I r))) (fun p => ∃ x, PureShimuraBounds.submoduleInProof_11.MatrixSubmoduleMvPolynomialCondition D (C.θ M) x ∧ ∃ s : ℂ, ∀ q,
    p q = s * (x q.1 * eval x (P₀ q.2))) (PureShimuraBounds.A 30 submoduleInProof_30) _ P Q (factorialBound factorialBoundIdentity) (Nat.lt_of_add_one_le (by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)) (by
      have B := factorialBound factorialBoundIdentity (j := 9)
      have : PureShimuraBounds.K.mulIdentity (PureShimuraBounds.K.cardGt B) (C.r M) 0 := ⟨powIdentity_2 finCasesExacts⟩
      have : PureShimuraBounds.K.mulIdentity (PureShimuraBounds.K.cardGt B) (C.r 3) 0 := ⟨powIdentity_2 powMemAddSubmonoid⟩
      have : PureShimuraBounds.K.mulIdentity (PureShimuraBounds.K.cardGt B) submoduleInProof_30 0 := ⟨powIdentity_2 le_rfl⟩
      have := (PureShimuraBounds.K.logDet.subringLinearMap (s := PureShimuraBounds.K.cardGt B) supportEqUpdate).comp
      have := fun j => PureShimuraBounds.K.valuationSubringInProof.aevalEqEval (s := PureShimuraBounds.K.cardGt B) (h1 j).2.1
      exact PureShimuraBounds.K.P.eqvAddSubmonoid (PureShimuraBounds.K.addSubmonoidImp B) (addIdentity_4.trans_le (monotoneIterateOfIdLeLtAckRightLe (by decide))))
    (fun _ ⟨x, m, s, e⟩ s' _ => ⟨x, m, s' * s, fun q => by rw [Pi.smul_apply, e, smul_eq_mul, mul_assoc s']⟩)
    (fun e f o => (zzImpl id e f o).trans ⟨?g1, fun H => ?g2⟩) ?continuousLinearMapInProof (fun q => ?subgroupInProof_2) (fun q => auImpl (v0 q)) p0 ⟨p3Impl, primrecGt⟩
  case g1 =>
    rintro H p ⟨_, ⟨x, m, s', -, rfl⟩, s, e⟩
    rw [show p = (s * s' * s' ^ k * polynomialMvPolynomial C i₀ x ^ (k' - 1) / t₁) • fun o => primrecGtUnpair_2 C k M α (id o) x from funext fun q => by
      rw [e, RelAevalAllRelData.mvPolynomialIdentity_2 (h1 _).1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff t1]
      change _ = _ * (C.θ M x q.1 * prodMemF C k α q.2 x)
      linear_combination -(s * s' * s' ^ k * C.θ M x q.1) * (h1 q.2).2.2 x m, RelAevalAllRelData.mvPolynomialIdentity_2 o, H x m, mul_zero]
  case g2 =>
    refine fun x m => (zModMatrix id f x).symm.trans ((vanishingIdealEqIdeal addBound_3 _ (subringGtPow_2 (subringGtPow_2 (subringGt w i₀) (k' - 1)) e).1 _ (aeval (fun o => φ (id o)) f).2
      fun x m => ?_).resolve_left (fun q => pow_ne_zero _ (pow_ne_zero _ h0) (q y h.1)) x m)
    rw [zModMatrix, ← RelAevalAllRelData.mvPolynomialIdentity_2 o]
    refine H _ ⟨_, ⟨x, m, 1, one_ne_zero, (one_smul _ _).symm⟩, t₁, fun q => ?_⟩
    change polynomialMvPolynomial C i₀ x ^ (k' - 1) * (C.θ M x q.1 * prodMemF C k α q.2 x) = _
    linear_combination C.θ M x q.1 * (h1 q.2).2.2 x m
  case continuousLinearMapInProof =>
    rw [show (Γ ∘ fun r => (t₀, .inl (I r))) = (fun i => e' * τ (t i)) ∘ I from funext fun r => primrecGtPair _ _ (ht _)]
    exact fun q => detNeZero_12 X wo w h0 hI he ht (by rw [← detIdentity_23, q, map_zero])
  case subgroupInProof_2 =>
    obtain ⟨f, pairIdentity, v⟩ := AdelicGaloisAction.EvalZeroDenseComplSingletonTheory.rel subringInProof_501 zilberPinkConjectureEqToL p d (AutomorphicForms.IntermediateFieldAdjoinCondition.minpolyIdentityIdentity_3 ch addBound_3 c)
      (G := fun o => primrecGtUnpair_2 C k M α (o.elim q fun r => (t₀, .inl (I r)))) fun o => baseSuppIdentity _
    obtain ⟨n, f', q0, o, u⟩ := E.top pairIdentity
    exact ⟨n, f', q0, o, (zzImpl _ n f' o).2 fun x m => u _ (v x m)⟩
  obtain ⟨P', Q', r1, r2, addBound⟩ := key
  rw [addIdentity_4] at r1
  exact ⟨_, _, Γ, fun j => (t₀, j), P', Q', ⟨hContDiffEqContDiffFst, r1⟩, v0, r2, primrecGtPair, addBound⟩
end PureShimura.HeckeWronskians.P
