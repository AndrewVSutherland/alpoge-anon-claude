import P.SiegelModularVarieties.PureShimuraAssembly.AevalIdentity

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
variable {t : Fin (C.r 3) → subalgebraInProof_6 D} (ht : ∀ i, (t i).1 = polynomialMvPolynomial C i) (a : D.subsemiringDep D α) (b : valuationStrictBound D α y = y) (ch : PureShimura.N.EqvSymCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition)
  (zilberPinkConjectureEqToL : F.SubringLinearIndependentCondition) (pd : PureShimuraBounds.submoduleInProof_11.MatrixConditionSubmoduleCondition) {submoduleInProof_30 : ℕ} (J₀ : JzImpl C c k submoduleInProof_30 ζ z y α)
include ht a b ch subringInProof_501 zilberPinkConjectureEqToL pd J₀
theorem mvPolynomialIdentity_440 : ∃ ψ, R.Sub ψ (G * idealEqFinrank α * B) ∧ ∃ l, l = (G * idealEqFinrank α * B).det ^ k ∧ (∀ i (f : subalgebraInProof_6 D), f.1 = sNeMass α k (polynomialMvPolynomial C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 9 submoduleInProof_30) l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ PureShimuraBounds.A 2 submoduleInProof_30 ∧ PureShimuraBounds.matrixInProof_9 (PureShimuraBounds.A 70 submoduleInProof_30) P ∧
      ∀ t r, PureShimuraBounds.matrixInProof_9 (PureShimuraBounds.A 70 submoduleInProof_30) (Q t r)) ∧
    (∀ t, PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 9 submoduleInProof_30) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 72 submoduleInProof_30) (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * auxData R ((fun i => e' * τ (t i)) ∘ I) = auxData R ((fun i => e' * τ (t i)) ∘ I) * detEqFromCols 1 0 (G * idealEqFinrank α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := subringPos c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := aevalIdentity_267 X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht a b ch subringInProof_501 zilberPinkConjectureEqToL pd J₀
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
  · exact polynomialEqMatrix J₀.sd.1.1 (auImpl (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (e6 ▸ p2 _ : PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 9 submoduleInProof_30) _))) (by
      rw [of_apply, aevalIdentity_41]; exact aevalEqSupport J₀.sd.1.1 (up p1.1) (p1.2.2 _ _) fun t => auImpl (p2 t))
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
include gcdInProof_2 hγ
theorem detNeDiagonal_3 (condInr : PureShimuraBounds.submoduleInProof_11.MatrixDimCondition) (sp : ⨆ μ, Module.End.eigenspace (idealEqFinrank α).mulVecLin μ = ⊤) : ∃ (P : FlipCondition c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * idealEqFinrank α * (B * P) = diagonal Λ ∧ (∀ a, PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 30 (PureShimuraBounds.A 72 submoduleInProof_30)) (Λ a)) ∧
      ∀ i j, PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 30 (PureShimuraBounds.A 72 submoduleInProof_30)) (auxData (toAffinePoint R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, primrecGtPair, -, J, j1Impl, -, j2Impl⟩ :=
    mvPolynomialIdentity_440 X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht a b ch subringInProof_501 zilberPinkConjectureEqToL pd J₀
  obtain ⟨P, Λ, p, q1Impl, q2Impl, q3Impl⟩ := condInr _ _ J _ _ (factorialBound J₀.sd.1.1) (powIdentity_2 (by have := J₀.sd.2.2.2; have := w.1; omega)) j1Impl
    (fun i => by have := auImpl (k := 72) (p2 (u (I i))); rwa [(primrecGtPair _).1] at this) (detNeZero_12 X wo w h0 hI he ht) j2Impl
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
theorem submoduleGtPow (li : PureShimuraBounds.submoduleInProof_11.MatrixConditionMvPolynomialCondition) (kf : PureShimuraBounds.submoduleInProof_11.ContainsSpecialLinearIsGalois) {Λ : Fin c.N → ℂ} (d : G * idealEqFinrank α * B = diagonal Λ) (q2Impl : ∀ a, PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 102 submoduleInProof_30) (Λ a))
    (q3Impl : ∀ i j, PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 102 submoduleInProof_30) (auxData R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ c ≤ PureShimuraBounds.A 160 submoduleInProof_30, ∀ M, N.TotalDegreeCondition (FractionRingMvPolynomialCarrier (PureShimuraBounds.A 110 submoduleInProof_30)) (R.matrixNeZero (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, analyticAtInProof, ι, _, Γ, u, u', P, Q, p1, p2, p3Impl, primrecGtPair, primrecGt, J, -, j1Impl, j2Impl⟩ :=
    mvPolynomialIdentity_440 X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht a b ch subringInProof_501 zilberPinkConjectureEqToL pd J₀
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => valuationIdentity_117 X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s j2Impl
  have factorialBoundIdentity := J₀.sd.1.1
  obtain ⟨k1Impl, -, k2Impl, -⟩ := kf _ (factorialBound factorialBoundIdentity (j := 110))
  have z1Impl := p1.1
  have z2Impl : c.N ≤ submoduleInProof_30 := by have := J₀.sd.2.2.2; omega
  obtain ⟨m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ _ (PureShimuraBounds.A 120 submoduleInProof_30) _ (factorialBound factorialBoundIdentity) (k1Impl.up (addIdentity_4.trans_le (monotoneIterateOfIdLeLtAckRightLe (by decide))))
    (by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
    (Nat.factorial_pos _) (PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity (monotoneIterateOfIdLeLtAckRightLe (by decide)) (coeffEqSupport factorialBoundIdentity (by decide)))) ⟨up p1.2.1.1, fun t r => up (p1.2.2 t r).1⟩
    (fun ν => ⟨k2Impl _ (auImpl (p1.2.1.2 ν)), fun t r => k2Impl _ (auImpl ((p1.2.2 t r).2 ν))⟩) (k2Impl _ (auImpl l1)) (fun i => ⟨k2Impl _ (auImpl (q2Impl i)), fun r => by
    rw [Function.comp_apply, (primrecGtPair _).1]; exact k2Impl _ (auImpl (q3Impl r i.succ))⟩) (fun t => k2Impl _ (auImpl (p2 t))) p3Impl primrecGt (fun w r => by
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
  exact ⟨m, f.trans_eq addIdentity_4, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (primrecGtPair i).1.symm ▸ e⟩⟩⟩
omit X w g h h0 hI he ht a b J₀ gcdInProof_2 hγ in
theorem submoduleInProof_454 (ex : ElimCardSubalgebraCondition) (condInr : PureShimuraBounds.submoduleInProof_11.MatrixDimCondition) (li : PureShimuraBounds.submoduleInProof_11.MatrixConditionMvPolynomialCondition) (sz : PureShimuraBounds.submoduleInProof_11.ElimCardSubCondition) (kf : PureShimuraBounds.submoduleInProof_11.ContainsSpecialLinearIsGalois) : PureShimuraBounds.submoduleInProof_11.SubalgebraIsDomainCondition :=
    fun D C c k w submoduleInProof_30 ζ z y g₀ J₀ => by
  classical
  have g := J₀.subInProof_6.1
  have h := J₀.sd.2.1.1
  have factorialBoundIdentity := J₀.sd.1.1
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid⟩ : c.N ≤ submoduleInProof_30 ∧ k ≤ submoduleInProof_30 ∧ C.r 3 ≤ submoduleInProof_30 := by have := J₀.sd.2.2.2; omega
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6, powBoundAddBoundLe, mulLePow_7, powBoundInProof_43⟩ := ex D c y h.1
  have X₀ : matrixInProof_7 c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, x2Impl, ⟨powBoundInProof_2, powBoundInProof_8⟩, ⟨valuePos_6, one_ne_zero⟩, powBoundAddBoundLe, fun k f w q => (one_smul _ _).trans (mulLePow_7 k f w q), powBoundInProof_43⟩
  have b0Impl := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, polynomialMvPolynomial C i y ≠ 0 := Function.ne_iff.1 (b0Impl.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, pderivDivisibility c (matrixGtEval C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl b0Impl c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → subalgebraInProof_6 D, ∀ i, (t i).1 = polynomialMvPolynomial C i := ⟨fun i => ⟨polynomialMvPolynomial C i, b0Impl.differentiableAtGtTop i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * polynomialMvPolynomial C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨a₀, b₀, sp, O, γ, gcdInProof_2, hγ⟩ := J₀.finrankEqProd
  obtain ⟨P, Λ, p, q1Impl, q2Impl, q3Impl⟩ := detNeDiagonal_3 X₀ a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht a₀ b₀ ch subringInProof_501 zilberPinkConjectureEqToL pd J₀ gcdInProof_2 hγ condInr sp
  rw [addIdentity_4] at q2Impl q3Impl
  have X := X₀.toAffinePoint p
  replace he : e' = ((toAffinePoint R₀ P).ev e ^ k * polynomialMvPolynomial C i₀ y)⁻¹ • e ^ k := he
  generalize toAffinePoint R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he q1Impl q3Impl
  obtain ⟨c₁, f₁, H₁⟩ := submoduleGtPow X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht a₀ b₀ ch subringInProof_501 zilberPinkConjectureEqToL pd J₀ gcdInProof_2 hγ li kf q1Impl q2Impl q3Impl
  have submoduleInProof_24 := detNeZero_12 X wo w h0 hI he ht
  have e0 := X.ne.1
  have hValuePos_28 := X.ne.2
  have PD : ∀ α, D.subsemiringDep D α → valuationStrictBound D α y = y → ∃ ψ, R.Sub ψ (G * idealEqFinrank α * B) ∧ ∀ i (f : subalgebraInProof_6 D), f.1 = sNeMass α k (polynomialMvPolynomial C i) →
      e' * τ f = (G * idealEqFinrank α * B).det ^ k • ψ (e' * τ (t i)) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -⟩ := mvPolynomialEqAeval_17 X a2 hc ce cn lv addBound_3 lieClosure mkHu wo wz disjointCen sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q⟩
  choose ψ s1 s2 using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * polynomialMvPolynomial C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 110 submoduleInProof_30) z' := by
    obtain ⟨Q, oneMemPow, powBoundInProof, oneBound⟩ := J₀.subInProof_6.2.2 I
    obtain ⟨M, k', -, -, -, -, -, -, -, hMvPolynomial_41, -⟩ := J₀.pyImpl
    have a1 : PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 9 submoduleInProof_30) (z * pderivDivisibility c (polynomialMvPolynomial C ∘ I) y ^ k / polynomialMvPolynomial C i₀ y ^ ((c.N + 1) * k + 1)) := by
      rw [oneBound y h.1, div_eq_inv_mul, ← inv_pow, ← RelAevalAllRelData.mvPolynomialIdentity_2 oneMemPow]
      exact aevalEqSupport factorialBoundIdentity ((Fintype.card_fin _).trans_le (powIdentity_2 powMemAddSubmonoid)) ⟨oneMemPow.totalDegree_le.trans (by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun ν => aevalEqCoeff (powBoundInProof ν)⟩
        fun i => auImpl (j := 1) (by have := finiteDimensionalNeIsIntegral factorialBoundIdentity hMvPolynomial_41 i i₀; rw [div_eq_inv_mul] at this; exact this)
    have := polynomialEqMatrix factorialBoundIdentity (auImpl (k := 109) a1) (auImpl (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (matrixInProof_44 factorialBoundIdentity (polynomialInProof factorialBoundIdentity ((Fintype.card_fin _).trans_le (by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)) q3Impl) (powIdentity_2 z2Impl))))
    rw [weierstrassCurve_3 X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : pderivDivisibility c (polynomialMvPolynomial C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * pderivDivisibility c (polynomialMvPolynomial C ∘ I) y)) ^ k)⁻¹
    have valueNeZero_2 := mul_ne_zero (pow_ne_zero (c.N + 1) n0) hValuePos_28
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz valueNeZero_2 ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨k1Impl, -, k2Impl, -⟩ := kf _ (factorialBound factorialBoundIdentity (j := 110))
  have k3 : FractionRingMvPolynomialCarrier submoduleInProof_30 ≤ FractionRingMvPolynomialCarrier (PureShimuraBounds.A 110 submoduleInProof_30) := PureShimuraBounds.submoduleInProof_11.existsEqOfNatOfZeroLeSumNonneg (powIdentity_2 le_rfl)
  replace k2Impl := k2Impl _ az
  have m0 := Nat.factorial_pos (PureShimuraBounds.A 110 submoduleInProof_30 + 1)
  have m1 : (PureShimuraBounds.A 110 submoduleInProof_30 + 1).factorial ≤ PureShimuraBounds.A 112 submoduleInProof_30 := PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity le_rfl (coeffEqSupport factorialBoundIdentity (by decide)))
  replace k1Impl : MatrixLogIsOfFinAddOrderCondition _ (PureShimuraBounds.A 250 submoduleInProof_30) := k1Impl.up (addIdentity_4.trans_le (monotoneIterateOfIdLeLtAckRightLe (by decide)))
  generalize (PureShimuraBounds.A 110 submoduleInProof_30 + 1).factorial = m, FractionRingMvPolynomialCarrier (PureShimuraBounds.A 110 submoduleInProof_30) = K at k1Impl k2Impl k3 m0 m1 H₁
  obtain ⟨c₂, f₂, H₂⟩ := sz submoduleInProof_30 K c.N k factorialBoundIdentity (by have := J₀.sd.2.2.2; omega)
  obtain ⟨c₀, f₀, H₀⟩ : ∃ c₀ ≤ PureShimuraBounds.A 250 submoduleInProof_30, addSubgroupInProof_6 c₀ fun W => (W + (2 * W ^ c₁ + m)) ^ c₂ :=
    ⟨(1 + (2 + 1 * c₁ + m + 1) + 1) * c₂, by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, (addSubgroupInProof_6.idImpl.add (((addSubgroupInProof_6.const 2).mul (addSubgroupInProof_6.idImpl.pow c₁)).add (.const m))).pow c₂⟩
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, ⟨k1Impl, f₀⟩, fun f => (X.ev f).2, ht,
    ⟨I, (detIdentity_23 R _).trans_ne submoduleInProof_24⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := powPos (H₁ (M + 1))
  have pp : 0 < d₁ * (q * m) := by positivity
  obtain ⟨d, u1, primrecGtUnpair, wittVector⟩ := H₂ A R _ {α // SubalgebraEndFilterRelData D q α ∧ valuationStrictBound D α y = y ∧ PureShimuraBounds.submoduleInProof_11.matrixInProof_16 (FractionRingMvPolynomialCarrier submoduleInProof_30) q g₀ α} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2.1)
    (fun α => G * idealEqFinrank α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m)) (fun α => s1 _ _ _) (recCard pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact (j₁ x o).up (dvd_mul_right _ _) pp
      · exact mvPowerSeries_3.up k2Impl ⟨d₁ * q, by ring⟩ pp
      obtain ⟨l, l1, l2Impl⟩ := α.2.2.2.up k3 (B *ᵥ Pi.single s 1) (Λ s) (by
        rw [mulVec_mulVec, (X.mapDomainEqDegree a₀ b₀).2.1, q1Impl, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul]; rfl)
      have : (G * idealEqFinrank α.1 * B) *ᵥ Pi.single s 1 = l • Pi.single s 1 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, l2Impl, mulVec_smul, mulVec_mulVec, X.gb.1, one_mulVec]
      rw [show (G * idealEqFinrank α.1 * B) r s = l * (Pi.single s 1 : _ → ℂ) r from (congrFun (mulVec_single_one _ s) r).symm.trans (congrFun this r),
        Pi.single_apply]
      split_ifs
      · exact (mul_one l).symm ▸ mvPowerSeries_3.up l1 ⟨d₁ * m, by ring⟩ pp
      · exact (mul_zero l).symm ▸ zeroLePosOfMulPosLeft))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m)) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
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
    ((congrArg (Function.update _ _) (s2 α oneMemPow.1 powBoundInProof.1 a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, mulEqAdd w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) hValuePos_28)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)
end PureShimura.HeckeWronskians.P
