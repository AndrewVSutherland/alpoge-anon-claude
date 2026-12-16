import P.MixedShimuraVarieties.DatumProducts.MonoDepGt

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open MvPolynomial PureShimura PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open Finsupp (mapDomain)
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.F (ClosedImpl isHomogeneousIdentity)
open OptimalSubvarieties.C (finsuppAntidiagIffDegree evalEqMul)
variable {A κ κ' ι : Type} {X W : Set A} {φ : A → κ → ℂ} {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ}

theorem lift (c : ClosedImpl X (isHomogeneousIdentity φ) W) (h : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) : ClosedImpl X (isHomogeneousIdentity φ') W := closedIffMvPolynomial.2 ⟨(closedIffMvPolynomial.1 c).1, fun p a b => by
  obtain ⟨n, P, hP, z, z0⟩ := (closedIffMvPolynomial.1 c).2 p a b
  obtain ⟨m, μ, m0, k⟩ := h p a
  choose Q hQ eQImpl using k
  have e : ∀ q ∈ X, eval (φ' q) (bind₁ Q P) = μ q ^ n * eval (φ q) P := fun q u => by
    rw [OptimalSubvarieties.evalIdentity_8, ← RelAevalAllRelData.mvPolynomialIdentity_2 hP]
    exact congrArg (eval · P) (funext fun i => eQImpl i q u)
  exact ⟨_, bind₁ Q P, hP.aeval _ hQ, fun q w => by rw [e q ((closedIffMvPolynomial.1 c).1 w), z q w, mul_zero],
    (e p a).trans_ne (mul_ne_zero (pow_ne_zero _ m0) z0)⟩⟩
theorem valuationLeFinrank (c : ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (φ p) (ψ p)) W) (h : ∀ p ∈ X, φ' p ≠ 0 ∧ ψ p ≠ 0 ∧ ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧
    ∀ i, ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) :
    ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (φ' p) (ψ p)) W := lift c fun p a => by
  obtain ⟨u, v, m, μ, m0, k⟩ := h p a
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  refine ⟨m + 1, fun q => ψ q j ^ m * φ' q i ^ 1 * μ q, mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) m0, fun t => ?_⟩
  obtain ⟨Q, hQ, eQImpl⟩ := k t.1
  obtain ⟨G, hG, e⟩ := mvPolynomialIdentity_6 {()} (fun _ => Q) (fun _ => MvPolynomial.X t.2) (fun _ _ => ⟨hQ, isHomogeneous_X _ _⟩) i j
  exact ⟨G, hG, fun q w => by rw [e, Finset.sum_singleton, eQImpl q w, eval_X, evalEqSuccAbove]; ring⟩
theorem closedGt_4 (c : ClosedImpl X (isHomogeneousIdentity φ) W) (h : ∀ p ∈ X, ψ p ≠ 0) : ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (φ p) (ψ p)) W := lift c fun p a =>
  let ⟨j, v⟩ := Function.ne_iff.1 (h p a)
  ⟨1, fun q => ψ q j, v, fun i => ⟨MvPolynomial.X (i, j), isHomogeneous_X _ _, fun _ _ => (eval_X _).trans (mul_comm _ _)⟩⟩
theorem closedInProof_8 {v : κ → ℂ} (c : ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove v (ψ p)) W) : ClosedImpl X (isHomogeneousIdentity ψ) W := lift c fun _ _ =>
  ⟨1, 1, one_ne_zero, fun i => ⟨C (v i.1) * MvPolynomial.X i.2, isHomogeneous_C_mul_X _ _, fun _ _ => by simp⟩⟩
theorem idealInclusion {v : κ → ℂ} (v0 : v ≠ 0) (h : ∀ p ∈ X, φ p ≠ 0) : ClosedImpl X (isHomogeneousIdentity φ) {p ∈ X | IdealIndRenameBindData v (φ p)} :=
  closedIffMvPolynomial.2 ⟨fun _ h => h.1, fun p a b => by_contra fun c => by
    obtain ⟨i, u⟩ := Function.ne_iff.1 v0
    have e : φ p = (φ p i / v i) • v := _root_.funext fun j => by_contra fun n => c ⟨1, C (v i) * MvPolynomial.X j - C (v j) * MvPolynomial.X i,
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun q ⟨_, s, _, w⟩ => by
        simp only [w, map_sub, map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]; ring, fun z => n (by
        simp only [map_sub, map_mul, eval_C, eval_X] at z
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff u]
        linear_combination z)⟩
    exact b ⟨a, _, fun z => h p a (by rw [e, z, zero_smul]), e⟩⟩
theorem qMemW (c : ClosedImpl X (isHomogeneousIdentity φ) W) {p q : A} (m : p ∈ W) (a : q ∈ X) (h : IdealIndRenameBindData (φ p) (φ q)) : q ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  exact ⟨a, fun f u => (OptimalSubvarieties.evalIff_2 (s u) h).2 (m.2 f u)⟩
theorem associatedInProof {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} (D : OptimalSubvarieties.distLeAdd g r M 𝔲) (t : A → Pt (g + r)) (h : ∀ p ∈ X, OptimalSubvarieties.co M (t p) ≠ 0 ∧ ψ p ≠ 0)
    (c : ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (D.θ (t p)) (ψ p)) W) : ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (OptimalSubvarieties.co M (t p)) (ψ p)) W :=
  let ⟨N, hN⟩ := OptimalSubvarieties.C.degreeEqN D
  valuationLeFinrank c fun p a => ⟨(h p a).1, (h p a).2, N, 1, one_ne_zero, fun i =>
    ⟨monomial (D.α i) 1, isHomogeneous_monomial _ (hN i), fun _ _ => evalEqMul _ _ _⟩⟩
variable (x : LieCanonicalHeightsAddBoundGraphData) {D E : Dt} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : SubgroupZModCondition_2 e) {M : ℕ} (maxLeMaxRightMap : 3 ∣ M)
include x h maxLeMaxRightMap
theorem subringGtInl {w : ℕ} {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ} (u : D.subringInProof_4 M w f) (u' : D.subringInProof_4 M w f') :
    E.subringInProof_4 M w fun z => f (fun i => z (e (.inl i))) * f' fun i => z (e (.inr i)) :=
  ⟨AutomorphicForms.P.powGtMem ((AutomorphicForms.P.subalgebraInProof_6 E).mul_mem (x := fun z => f fun i => z (e (.inl i))) (y := fun z => f' fun i => z (e (.inr i)))
    (inlMembership h x.ch u.1) (inrMembership h x.ch u'.1)) fun _ _ => rfl, fun γ g z b => by
    obtain ⟨α, a, β, a', rfl⟩ := (subMembershipIff_2 h x.lv maxLeMaxRightMap γ).1 g
    obtain ⟨y, y', rfl⟩ := uEqElimBound e z
    obtain ⟨c, c'⟩ := (elimBoundIff h y y').1 b
    dsimp only
    rw [arithmeticActionEqElimBound, elimBoundEqX, elimBoundIdentity, elimBoundEqX, elimBoundIdentity, castInProof_6, castGtIdentity_3 h x.ch c c', u.2 α a y c, u'.2 β a' y' c']
    ring⟩
theorem closedGtElimBound [Fintype κ] [Fintype κ'] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {Θ : MatrixMvPolynomialCondition E.n ℝ → κ' → ℂ} {𝒯 𝒮} (B : D.Base M θ 𝒯) (B₂ : E.Base M Θ 𝒮)
    (y y' : A → MatrixMvPolynomialCondition D.n ℝ) (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D.X ∧ ψ p ≠ 0)
    (c : ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (evalEqSuccAbove (θ (y p)) (θ (y' p))) (ψ p)) W) : ClosedImpl X (isHomogeneousIdentity fun p => evalEqSuccAbove (Θ (elimBound_2 e (y p) (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := closedIffMvPolynomial.1 c
  obtain ⟨k, -, primeInProof⟩ := B.full
  obtain ⟨l, analyticAtInProof, submoduleZMod⟩ := B₂.full
  have m := fun p a => (elimBoundIff h _ _).2 ⟨(hy p a).1, (hy p a).2.1⟩
  refine intermediateFieldGt (fun p => evalEqSuccAbove (θ (y p)) (θ (y' p))) s fun p a b => ?_
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  refine ⟨B₂.model.ne _ (m p a), (hy p a).2.2, (P ^ l).support, fun d => (P ^ l).coeff d, j * l, k * j, 1, one_ne_zero,
    fun d w => ⟨degreeEqN_2 (hP.pow _) w, ?_⟩, fun q w => by rw [← evalEqSupport_2, map_pow, z q w, zero_pow analyticAtInProof.ne'],
    by rw [← evalEqSupport_2, map_pow]; exact pow_ne_zero _ z0⟩
  have f : ∀ π : κ × κ → κ, D.subringInProof_4 M (k * (j * l)) fun u => finsuppAntidiagIffDegree (θ u) (mapDomain π (mapDomain Prod.fst d)) := fun π => (primeInProof _ _).2
    ⟨_, isHomogeneous_monomial 1 ((degreeIdentity _ _).trans ((degreeIdentity _ d).trans (degreeEqN_2 (hP.pow _) w))), fun _ _ => by rw [evalEqMul, one_mul]⟩
  have f := subringGtInl x h maxLeMaxRightMap (f Prod.fst) (f Prod.snd)
  rw [show k * (j * l) = l * (k * j) by ring] at f
  obtain ⟨Q, hQ, eQImpl⟩ := (submoduleZMod _ _).1 f
  exact ⟨Q, hQ, fun q w => by rw [← eQImpl _ (m q w), elimBoundEqX, elimBoundIdentity, mapDomainIdentity_4, Pi.one_apply, one_mul]⟩
end MixedShimura.T
