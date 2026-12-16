import P.MixedShimuraVarieties.MixedLieSubalgebras.Forms
import P.MixedShimuraVarieties.MixedLieSubalgebras.BallMembership
import P.MixedShimuraVarieties.MixedLieSubalgebras.Chart
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix Complex Filter Topology Metric MvPolynomial PureShimura PureShimura.N PureShimura.N.AddEqOfEqSubTransposePowTheory PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt MvPolynomialMetricCondition OpensDifferentiableAtToMulData)
open PureShimura.N.EventuallyNhdsIffBallGermTheory (subalgebraInProof_41 mvPolynomialEqAeval y0Impl)
open PureShimura.N.MatchScalarsInterMemTheory (prodMemF differentiableAtGtIntegral)
open PureShimura.SubmoduleCondition_4 (renameEqCoeff)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {ι σ : Type} [Fintype ι] [Fintype σ] {S : Set (ι ⊕ σ → ℂ)}
def submoduleInProof_49 (S : Set (ι ⊕ σ → ℂ)) (w : ι → ℂ) (s Δ : σ → ℂ) : Prop :=
  ∀ f ∈ subalgebraInProof_41 (ι ⊕ σ), (∀ u ∈ S, f u = 0) → deriv (fun e : ℂ => f (Sum.elim w (s + e • Δ))) 0 = 0
theorem finrankInProof_10 (ta : SiegelModularVarieties.MvPolynomialSubmoduleCondition) {a : ℕ} {w : ℂ → ι → ℂ} {s : ℂ → σ → ℂ} (h1 : OpensDifferentiableAtToMulData w) (h2 : OpensDifferentiableAtToMulData s) (h3 : MvPolynomialMetricCondition a w)
    (hS : ∀ t ∈ ball (0 : ℂ) 1, Sum.elim (w t) (s t) ∈ S) {U : Submodule ℂ (σ → ℂ)} (h4 : ∀ Δ, submoduleInProof_49 S (w 0) (s 0) Δ → Δ ∈ U) :
    MvPolynomialMetricCondition (a + Module.finrank ℂ U) s := by
  let e := Fintype.equivFin σ
  let φ := LinearEquiv.funCongrLeft ℂ ℂ e
  have := ta ι {P : MvPolynomial (ι ⊕ σ) ℂ // ∀ u ∈ S, eval u P = 0} _ a w (fun t => s t ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 _ (hS t ht))
    fun y hy => ⟨φ y, h4 _ fun f ⟨P, hP⟩ z => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, fun u m => (hP u).trans (z u m)⟩)
      rw [eval_rename, Sum.elim_comp_map, ← hP]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa using a.2 t ht⟩
theorem aevalNeIdeal (s Δ : σ → ℂ) : HasDerivAt (fun e : ℂ => s + e • Δ) Δ 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const Δ).const_add s
variable {w : ι → ℂ} {s Δ : σ → ℂ}
theorem submoduleInProof_558 {β : ℂ → σ → ℂ} (h : HasDerivAt β Δ 0) (m : ∀ᶠ t in 𝓝 0, Sum.elim w (β t) ∈ S) : submoduleInProof_49 S w (β 0) Δ := by
  rintro f ⟨P, hP⟩ z
  have c := fun β (h : HasDerivAt β Δ 0) => (OptimalSubvarieties.N.differentialEqAevalAeval (x := fun t => Sum.elim w (β t)) (y := Sum.elim 0 Δ)
    (Sum.rec (fun i => hasDerivAt_const _ (w i)) (hasDerivAt_pi.1 h)) P).deriv
  simp only [hP] at c
  rw [c _ (aevalNeIdeal _ _), zero_smul, add_zero, ← c β h, EventuallyEq.deriv_eq (f := fun _ => 0) (m.mono fun t u => z _ u), deriv_const]
omit [Fintype ι] [Fintype σ] in
theorem inrGt_9 : ElimSubmonoidCondition (subalgebraInProof_41 (ι ⊕ σ)) fun x j => x (.inr j) := fun j => subalgebraMembership_4 (Sum.inr j)
theorem subGt_51 {X κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {f : X → κ → ℂ} (h : ElimSubmonoidCondition 𝓡 f) (a : κ → ℂ) : ElimSubmonoidCondition 𝓡 fun x => f x - a :=
  fun j => sub_mem (h j) (ElimSubmonoidCondition.const a j)
omit [Fintype ι] in
theorem valueEqZero_1226 {κ : Type} (h : submoduleInProof_49 S w s Δ) (L : (σ → ℂ) →ₗ[ℂ] κ → ℂ) (z : ∀ u ∈ S, L (fun j => u (.inr j)) = 0) : L Δ = 0 :=
  funext fun k => by
    have : deriv (fun e : ℂ => L (s + e • Δ) k) 0 = 0 := h _ (piApplyEqSumUnivProdIdentityGt inrGt_9 L k) fun u m => congrFun (z u m) k
    simpa using this
end
theorem finrankBound_2 {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (φ : V →ₗ[ℂ] W) {T B : Submodule ℂ V} {A : Submodule ℂ W} (h : ∀ x ∈ T, φ x ∈ A ∧ (φ x = 0 → x ∈ B)) :
    Module.finrank ℂ T ≤ Module.finrank ℂ B + Module.finrank ℂ A := by
  rw [← (φ ∘ₗ T.subtype).finrank_range_add_finrank_ker, add_comm, ← Submodule.finrank_map_subtype_eq]
  exact add_le_add (Submodule.finrank_mono fun _ ⟨x, a, e⟩ => e ▸ (h _ x.2).2 a)
    (Submodule.finrank_mono fun _ ⟨x, e⟩ => e ▸ (h _ x.2).1)

section
variable {D : Dt} {y y' : MatrixMvPolynomialCondition D.n ℝ} {c : FlipCondition D.n ℂ} {ξ : MatrixMvPolynomialCondition D.n ℂ}
def psImpl (y : MatrixMvPolynomialCondition D.n ℝ) (c : FlipCondition D.n ℂ) (ξ w : MatrixMvPolynomialCondition D.n ℂ) : MatrixMvPolynomialCondition D.n ℂ := D.pm y *ᵥ (prodMemF (D.e2 ξ) *ᵥ (c *ᵥ w))
theorem submonoidConstGt_2 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → FlipCondition D.n ℂ} {ξ w : X → MatrixMvPolynomialCondition D.n ℂ} (h1 : submonoidInProof_3 𝓡 c) (h2 : ElimSubmonoidCondition 𝓡 ξ)
    (h3 : ElimSubmonoidCondition 𝓡 w) : ElimSubmonoidCondition 𝓡 fun x => psImpl y (c x) (ξ x) (w x) := (submonoidInProof_3.const _).valuationStrictBound ((submonoidGt h2.e2).valuationStrictBound (h1.valuationStrictBound h3))
theorem submonoidGt_6 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → FlipCondition D.n ℂ} (h : submonoidInProof_3 𝓡 c) (N : ℕ) : submonoidInProof_3 𝓡 fun x => renameEqCoeff N (c x) :=
  fun i j => sub_mem (submonoidInProof_3.const ((N : ℂ) • (1 : FlipCondition D.n ℂ)) i j) (h i j)
theorem matrixMvPolynomial_10 (auImpl : N.SubfieldCountableCondition) (z : y ∈ D.X) (u : IsUnitCondition D (D.e2 ξ)) (t : ComapIdentitySubmoduleCondition D (D.e2 ξ) y y') (k : D.DifferentiableOnIccCondition c y') (N : ℕ) :
    psImpl y (renameEqCoeff N c) ξ (D.e2 ξ *ᵥ comapIdentity y) = 0 := by
  have k5 := (SubmoduleCondition_4.submoduleComapIdentity y).pm (by ring)
  have k4 := congrArg (· *ᵥ comapIdentity y) ((((((auImpl D).2.2 _ z).2.2.2 _ _ u t).2.2 _).1 k).1)
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, k5, sub_zero, zero_mulVec, inv_eq_right_inv (differentiableAtGtIntegral u)] at k4
  rw [psImpl, renameEqCoeff, sub_mulVec, mulVec_sub, mulVec_sub, k4, sub_zero, smul_mulVec, one_mulVec, mulVec_smul, mulVec_mulVec (comapIdentity _),
    mul_eq_one_comm.1 (differentiableAtGtIntegral u), one_mulVec, mulVec_smul, k5, smul_zero]
theorem matrixDerivative (z : y ∈ D.X) (h1 : c * D.ofRealIdentity_2 y = D.ofRealIdentity_2 y * c) (h2 : c *ᵥ comapIdentity y = 0)
    (e : ∀ i, deriv (fun e : ℂ => psImpl y c (e • ξ) (D.e2 (e • ξ) *ᵥ comapIdentity y) i) 0 = 0) : c *ᵥ (D.pm y *ᵥ ξ) = 0 := by
  have i0 : ∀ a b : MatrixMvPolynomialCondition D.n ℂ, ElimSubmonoidCondition (subalgebraInProof_14 (0 : ℂ)) fun e => a + e • b := fun a b => subalgebraIffAnalyticAt.2 (by fun_prop)
  have analyticAtGtPolynomial := submonoidConstGt_2 (y := y) (submonoidInProof_3.const c) (i0 0 ξ) (i0 (ad D.L ℂ ξ *ᵥ comapIdentity y) ((2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ comapIdentity y)))
  have e0 : D.pm y *ᵥ (c *ᵥ (ad D.L ℂ ξ *ᵥ comapIdentity y)) = 0 := funext fun i => by
    have := ((hasDerivAt_id' (0 : ℂ)).fun_mul (AnalyticAt.differentiableAt (analyticAtGtPolynomial i)).hasDerivAt).deriv
    simp only [psImpl, zero_smul, IsNilpotentMulLeftMapNhdsEqOfEquivTheory.oneIdentity_126, MatchScalarsInterMemTheory.affineHeightEqLogHeight, one_mulVec, add_zero, zero_add, one_mul, zero_mul] at this
    refine this.symm.trans (Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (e i))
    simp only [psImpl, SubmoduleCondition_4.addIdentity_155, SubmoduleCondition_4.matrixMapSmulEq, smul_mulVec, mulVec_add, mulVec_smul, h2, zero_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [SubmoduleCondition_4.evalEqCoeff_2, mulVec_mulVec, ← show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec, mulVec_neg, mulVec_mulVec ξ, ← Dt.ofRealIdentity_2,
    (SubmoduleCondition_4.mulIdentity_354 z).2.1, smul_mulVec, neg_smul, neg_neg, mulVec_smul] at e0
  exact (smul_eq_zero.1 e0).resolve_left I_ne_zero
end

variable {g r : ℕ} {B : SubmoduleFinAttributeCandData g}
abbrev LstSubgroupCondition (B : SubmoduleFinAttributeCandData g) (r : ℕ) := OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n → ℂ
def matrixEqOne_4 : LstSubgroupCondition B r →ₗ[ℂ] Pt (g + r) := ⟨⟨fun Δ => of fun i j => Δ (.inl (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def prodEqMul : LstSubgroupCondition B r →ₗ[ℂ] MatrixMvPolynomialCondition B.D.n ℂ := LinearMap.funLeft ℂ ℂ .inr
def normedFieldEqNorm (n : Pt g →ₗ[ℂ] MatrixMvPolynomialCondition B.DsImpl.n ℂ) : LstSubgroupCondition B r →ₗ[ℂ] MatrixMvPolynomialCondition B.E.n ℂ := toFunElimBound ℂ B.e ∘ₗ (n ∘ₗ elimInrSumIdentity ∘ₗ matrixEqOne_4).prod prodEqMul
def intermediateFieldAlgebraicClosure (B : SubmoduleFinAttributeCandData g) (r : ℕ) : Set (toLexInProof B r ⊕ (OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n) → ℂ) :=
  {u | ∃ x ∈ B.X r, ∃ d, B.E.DifferentiableOnIccCondition (zModMatrix d) (B.filterInProof_4 x) ∧ u = Sum.elim d (contDiffAtEqFderiv x)}
def Tn (n : Pt g →ₗ[ℂ] MatrixMvPolynomialCondition B.DsImpl.n ℂ) (c : FlipCondition B.E.n ℂ) (p : B.P r) : Submodule ℂ (LstSubgroupCondition B r) :=
  LinearMap.eqLocus ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ matrixEqOne_4) matrixEqOne_4 ⊓ LinearMap.eqLocus ((B.D.pm B.D.y₀).mulVecLin ∘ₗ prodEqMul) prodEqMul ⊓
    LinearMap.ker (c.mulVecLin ∘ₗ (B.E.pm (B.filterInProof_4 p)).mulVecLin ∘ₗ normedFieldEqNorm n)
theorem isSymmIff {n : Pt g →ₗ[ℂ] MatrixMvPolynomialCondition B.DsImpl.n ℂ} {c : FlipCondition B.E.n ℂ} {p : B.P r} (Δ : LstSubgroupCondition B r) : Δ ∈ Tn n c p ↔ (matrixEqOne_4 Δ).IsSymm ∧
    B.D.pm B.D.y₀ *ᵥ prodEqMul Δ = prodEqMul Δ ∧ c *ᵥ (B.E.pm (B.filterInProof_4 p) *ᵥ normedFieldEqNorm n Δ) = 0 := and_assoc
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) {n : Pt g →ₗ[ℂ] MatrixMvPolynomialCondition B.DsImpl.n ℂ} (ν : ArithmeticSubmoduleMatrixCarrier B.DsImpl B.π n) {p x : B.P r} (hp : p ∈ B.X r) {Δ : LstSubgroupCondition B r}
include b hp
section
include ν
theorem centerInvariant (hx : x ∈ B.X r) :
    IsUnitCondition B.E (B.E.e2 (normedFieldEqNorm n (contDiffAtEqFderiv x - contDiffAtEqFderiv p))) ∧ ComapIdentitySubmoduleCondition B.E (B.E.e2 (normedFieldEqNorm n (contDiffAtEqFderiv x - contDiffAtEqFderiv p))) (B.filterInProof_4 p) (B.filterInProof_4 x) := by
  obtain ⟨k1Impl, k2Impl, k3⟩ := SubmoduleCondition_4.chartImpl b.ch b.aut y0Impl hp.2
  obtain ⟨l1, -, expLeNorm⟩ := SubmoduleCondition_4.chartImpl b.ch b.aut y0Impl hx.2
  have w : SubmoduleCondition_4.submoduleInProof_3 B.D.y₀ (-I) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) := by rw [SubmoduleCondition_4.submoduleInProof_3, mulVec_sub, k1Impl, l1, smul_sub]
  have u := (b.aut _).1 _ ((pow_three _).trans (SubmoduleCondition_4.triImpl y0Impl w w w))
  rw [show normedFieldEqNorm n (contDiffAtEqFderiv x - contDiffAtEqFderiv p) = elimBound_2 B.e (n (OptimalSubvarieties.rankLeMinpoly x.1 - OptimalSubvarieties.rankLeMinpoly p.1)) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) from rfl, elimBoundIdentity_7 B.prodIdentity_2]
  refine ⟨mapMulMkMulMk B.prodIdentity_2 ((b.aut _).1 _ (ν.nil _)) u, elimBound_8 B.prodIdentity_2 (ν.tr _ hp.1.2 _ hx.1.2)
    (((((b.aut _).2.2 _ y0Impl).2.2.2 _ _ k2Impl k3).2.1 _ _ u).2 ?_)⟩
  rwa [← SubmoduleCondition_4.addEqMul_10 y0Impl w k1Impl, sub_add_cancel]

theorem elimInrTransposeLinearEquivMem {N : ℕ} {d : toLexInProof B r → ℂ} (h1 : renameEqCoeff N (zModMatrix d) * B.E.ofRealIdentity_2 (B.filterInProof_4 p) = B.E.ofRealIdentity_2 (B.filterInProof_4 p) * renameEqCoeff N (zModMatrix d))
    (h2 : renameEqCoeff N (zModMatrix d) *ᵥ comapIdentity (B.filterInProof_4 p) = 0) (h : submoduleInProof_49 (intermediateFieldAlgebraicClosure B r) d (contDiffAtEqFderiv p) Δ) : Δ ∈ Tn n (renameEqCoeff N (zModMatrix d)) p := by
  have e1 := valueEqZero_1226 h (elimInr_21 ∘ₗ ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ matrixEqOne_4 - matrixEqOne_4)) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact funext fun e => show x.1 e.2 e.1 - x.1 e.1 e.2 = 0 from sub_eq_zero.2 (hx.1.1.apply _ _))
  have e2 := valueEqZero_1226 h ((B.D.pm B.D.y₀).mulVecLin ∘ₗ prodEqMul - prodEqMul) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact sub_eq_zero.2 (((b.ch _).1 _ y0Impl).2 _ hx.2).1)
  refine (isSymmIff _).2 ⟨IsSymm.ext fun i j => sub_eq_zero.1 (congrFun e1 (i, j)), sub_eq_zero.1 e2, matrixDerivative (filterMembership hp) h1 h2 fun i => ?_⟩
  have q : ElimSubmonoidCondition (subalgebraInProof_41 (toLexInProof B r ⊕ (OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n))) fun u => normedFieldEqNorm n ((fun j => u (.inr j)) - contDiffAtEqFderiv p) :=
    piApplyEqSumUnivProdIdentityGt (subGt_51 inrGt_9 (contDiffAtEqFderiv p)) (normedFieldEqNorm n)
  have q' : submonoidInProof_3 (subalgebraInProof_41 (toLexInProof B r ⊕ (OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n))) fun u => renameEqCoeff N (zModMatrix fun e => u (.inl e)) :=
    submonoidGt_6 (fun i j => subalgebraMembership_4 (Sum.inl (Sum.inr (i, j)))) N
  have := h _ (submonoidConstGt_2 (y := B.filterInProof_4 p) q' q (q.e2.valuationStrictBound (ElimSubmonoidCondition.const (comapIdentity (B.filterInProof_4 p)))) i) (by
    rintro _ ⟨x, hx, d, k, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr, matrixMvPolynomial_10 b.aut (filterMembership hp) (centerInvariant b ν hp hx).1 (centerInvariant b ν hp hx).2 k N, Pi.zero_apply])
  simpa only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left, map_smul] using this

include a in
theorem submoduleSubmoduleIdentity_10 (l2Impl : MinpolyIdentityIsOpenCondition) {U : CoeffConstantZeroCondition B.E.n} {N : ℕ} {v : toLexInProof B r → ℤ} (pj : B.E.AddSubmonoidFormIsHomogeneousData U N (zModMatrix v)) (hU : B.E.IntegralIdentityLogCondition U (B.filterInProof_4 p))
    {𝔭 : SiegelModularVarieties.Lie (g + r)} (h1 : ∀ A, A ∈ 𝔭 ↔ OptimalSubvarieties.LowLieCondition A) (h2 : OptimalSubvarieties.SubSubmoduleCondition 𝔭 p.1) (h3 : OptimalSubvarieties.submoduleSubmodule 𝔭 p.1 = OptimalSubvarieties.detEqUniv g r)
    (h : submoduleInProof_49 (intermediateFieldAlgebraicClosure B r) (fun e => v e) (contDiffAtEqFderiv p) Δ) : B.D.pm B.D.y₀ *ᵥ prodEqMul Δ = prodEqMul Δ ∧ Δ ∈ SubmoduleFinAttributeCandData.aevalNeElim (submoduleSubmodule (𝔭, U) p) p := by
  have instIsUltrametricDistMatrix := SubmoduleCondition_4.submoduleSubmoduleIdentity hU
  obtain ⟨-, -, -, -, -, -, s1, -, s2⟩ := b.addBound_3 _ U _ instIsUltrametricDistMatrix
  have t := fun Δ => elimInrTransposeLinearEquivMem b ν hp (Δ := Δ) (N := N) (d := fun e => v e) (SubmoduleCondition_4.castIdentity_10 b.aut hU.1 ((s2 N _ pj _ hU.1).2 instIsUltrametricDistMatrix))
    (SubmoduleCondition_4.castEqZero pj instIsUltrametricDistMatrix hU.2.2)
  refine ⟨((isSymmIff Δ).1 (t Δ h)).2.1, (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).ge (t Δ h)⟩
  · rintro Δ ⟨β, rfl, m, u⟩
    exact t Δ (submoduleInProof_558 u (m.mono fun s m => ⟨β s, ⟨m.1.1, ((B.prodIdentity_2.2.1 _ _).1 m.2.1).2⟩, fun e => v e,
      (s2 N _ pj _ m.2.1).2 ((b.dimInProof_3 _ U _ instIsUltrametricDistMatrix).1 _ m.2).1, rfl⟩))
  refine (finrankBound_2 ((B.E.pm (B.filterInProof_4 p)).mulVecLin ∘ₗ normedFieldEqNorm n) (A := B.E.slice U (B.filterInProof_4 p)) (B := SubmoduleFinAttributeCandData.aevalNeElim (submoduleSubmodule (𝔭, ⊥) p) p)
    fun Δ m => ⟨⟨SubmoduleCondition_4.integralBoundMembership_9 pj ((isSymmIff Δ).1 m).2.2, _, rfl⟩, fun e => ?_⟩).trans_eq ?_
  · change B.E.pm (elimBound_2 B.e _ _) *ᵥ elimBound_2 B.e (n (OptimalSubvarieties.rankLeMinpoly (matrixEqOne_4 Δ))) (prodEqMul Δ) = 0 at e
    rw [elimBoundIdentity_18 B.prodIdentity_2, elimBoundIdentity_3, ← elimBoundEqZero (e := B.e), elimBoundIff_2] at e
    obtain ⟨subIsSymm, smImpl, -⟩ := (isSymmIff Δ).1 m
    have e1 : elimInrSumIdentity (matrixEqOne_4 Δ) = 0 := ν.inj _ hp.1.2 _ (subIsSymm.submatrix _) e.1
    have e2 : prodEqMul Δ = 0 := eq_zero_of_mulVec_eq_zero (((b.ch _).1 _ y0Impl).2 _ hp.2).2.2.1 (by
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm B.D.y₀), one_mulVec, smImpl, e.2,
        sub_self, mulVec_zero, add_zero])
    have e3Impl : ∀ s : ℂ, OptimalSubvarieties.rankLeMinpoly (p.1 + s • matrixEqOne_4 Δ) = OptimalSubvarieties.rankLeMinpoly p.1 := fun s => show elimInrSumIdentity _ = elimInrSumIdentity _ by
      rw [map_add, map_smul, e1, smul_zero, add_zero]
    refine Submodule.subset_span ⟨fun s => (p.1 + s • matrixEqOne_4 Δ, p.2), by simp, Eventually.of_forall fun s =>
      ⟨h3.ge ⟨hp.1.1.add (subIsSymm.smul s), (e3Impl s).symm.subst (motive := (· ∈ SiegelModularVarieties.pNeEval g)) hp.1.2⟩, ?_⟩,
      (aevalNeIdeal (contDiffAtEqFderiv p) Δ).congr_of_eventuallyEq (Eventually.of_forall fun s => funext (Sum.rec (fun _ => rfl) fun i => ?_))⟩
    · simp only [filterInProof_4, e3Impl]
      exact ⟨hU.1, by rw [sub_self]; exact zero_mem _⟩
    · change contDiffAtEqFderiv p (.inr i) = contDiffAtEqFderiv p (.inr i) + s * prodEqMul Δ i
      rw [e2, Pi.zero_apply, mul_zero, add_zero]
  · refine Eq.trans ?_ (l2Impl g r B (𝔭, U) p ⟨h2, instIsUltrametricDistMatrix⟩).2.1.symm
    rw [(l2Impl g r B (𝔭, ⊥) p ⟨h2, TorCondition.submoduleMemBot hU.1⟩).2.1, s1, minpolyIdentity, minpolyIdentity, bot_inf_eq, (inf_eq_left (a := U)).2, Dt.minpolyIdentity.eq_1 B.E ⊥,
      show submoduleInProof_2 (⊥ : CoeffConstantZeroCondition B.E.n) = ⊥ from Submodule.span_eq_bot.2 (Set.forall_mem_image.2 fun x (e : x = 0) => by
        rw [e]; exact funext fun _ => Rat.cast_zero), bot_inf_eq, finrank_bot]
    · rfl
    exact fun x _ => Submodule.subset_span ⟨OptimalSubvarieties.analyticAtIdentity 0 _ 0 0, (h1 _).2 ((((a.l.extInProof_7 g r).2.1 ℚ _ 0).2 ⟨_, 0, 0, (B.singleIdentity_6.2.1 _).2 ⟨_, rfl⟩,
      isSymm_zero, rfl⟩).imp_right fun u => ⟨_, u⟩), ((a.l.extInProof_7 g r).1 ℚ 0 0 0 _ 0 0 0 0 0).2.2.1⟩
end

include a in
theorem submoduleSubmoduleMembership_8 {𝔩 : SiegelModularVarieties.Lie (g + r)} (h1 : OptimalSubvarieties.SubSubmoduleCondition 𝔩 p.1) (h2 : matrixEqOne_4 Δ ∈ OptimalSubvarieties.evalEqCoeff 𝔩 p.1) (h3 : B.D.pm B.D.y₀ *ᵥ prodEqMul Δ = prodEqMul Δ) :
    Δ ∈ SubmoduleFinAttributeCandData.aevalNeElim (submoduleSubmodule (𝔩, ⊤) p) p := by
  obtain ⟨Ω, Φ, Ξ, ⟨oneMemPow, -, powBoundInProof, oneBound, mulBoundInProof_4⟩, analyticAtGtPolynomial, -, -, ta, -⟩ := a.l.conjInProof_9 g r 𝔩 _ h1
  obtain ⟨w, hw⟩ := ((ta 0 powBoundInProof).2 _).1 (oneBound.symm ▸ h2)
  obtain ⟨c1, -, -, c2⟩ := ((b.ch _).1 _ y0Impl).2 _ hp.2
  have valuationLtOne_3 : ∀ y ∈ B.D.X, mvPolynomialEqAeval (B.D.e2 (B.D.co B.D.y₀ y)) B.D.y₀ = y := fun y m =>
    EventuallyNhdsIffBallGermTheory.wittVectorIdentity b.aut y0Impl (SubmoduleCondition_4.chartImpl b.ch b.aut y0Impl m).2.1 (SubmoduleCondition_4.chartImpl b.ch b.aut y0Impl m).2.2
  have l1 := aevalNeIdeal (B.D.co B.D.y₀ p.2) (prodEqMul Δ)
  have l2Impl := aevalNeIdeal 0 w
  have e1 : ∀ᶠ s : ℂ in 𝓝 0, B.D.co B.D.y₀ p.2 + s • prodEqMul Δ ∈ B.D.co B.D.y₀ '' B.D.X := (tendsto_nhdsWithin_iff.2
    ⟨by simpa using l1.continuousAt.tendsto, Eventually.of_forall fun s => by
      rw [Set.mem_setOf_eq, mulVec_add, mulVec_smul, c1, h3]⟩).eventually (c2 _ self_mem_nhdsWithin)
  have e2 : ∀ᶠ s : ℂ in 𝓝 0, 0 + s • w ∈ Ω := l2Impl.continuousAt.eventually_mem (oneMemPow.mem_nhds (by simpa using powBoundInProof))
  have d1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (submonoidInProof_3.analyticAtGtPolynomial (x := 0) (A := Φ) fun i j => analyticAtGtPolynomial i j 0 powBoundInProof).differentiableAt.hasFDerivAt
    l2Impl (by simp)
  refine Submodule.subset_span ⟨fun s => (Φ (0 + s • w), mvPolynomialEqAeval (B.D.e2 (B.D.co B.D.y₀ p.2 + s • prodEqMul Δ)) B.D.y₀),
    by simp only [zero_smul, add_zero, oneBound, valuationLtOne_3 _ hp.2], ?_, hasDerivAt_pi.2 (Sum.rec (fun i => ?_) (hasDerivAt_pi.1
      (l1.congr_of_eventuallyEq (e1.mono fun s ⟨y, m, e⟩ => show B.D.co _ (mvPolynomialEqAeval _ _) = _ by simp only [← e, valuationLtOne_3 y m]))))⟩
  · filter_upwards [e1, e2] with s ⟨y, m, e⟩ u
    have := mulBoundInProof_4.le ⟨_, u, rfl⟩
    exact ⟨this, filterMembership ⟨this.1, by rwa [← e, valuationLtOne_3 y m]⟩, L.yMemSubmodule⟩
  · rw [show Δ (.inl i) = _ from congrFun (congrFun hw i.1) i.2]
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i.1) i.2

omit hp in
include a in
theorem minpolyIdentityGt (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition) {l : B.L r} {Y v} (h : CardSubMembershipCondition l Y v) (hp : IntegralIdentityLogCondition l p) {x : ℂ → B.P r} {d : ℂ → toLexInProof B r → ℂ}
    (h1 : MetricBallCondition x) (h2 : OpensDifferentiableAtToMulData d) (h3 : d 0 = fun e => (v e : ℂ)) (h4 : MvPolynomialMetricCondition 1 d) (h5 : ∀ t ∈ ball (0 : ℂ) 1, subalgebraInProof_9 (idealMatrix_2 l p) (d t) (x t)) :
    x 0 ∈ submoduleSubmodule l p ∧ ∀ k, SubSubmoduleCondition k (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleSubmodule k (x 0)) → MvPolynomialMetricCondition (1 + minpolyIdentity (k ⊓ l) (x 0)) fun t => contDiffAtEqFderiv (x t) := by
  have hx : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h1.1.2 t m, h1.2.2.1 t m⟩
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have ad := (subalgebraIffMul a b h hp (hx 0 z0)).1 (h3 ▸ h5 0 z0)
  have nlImpl := (((l1 g r B).2 l _).1 ad).1
  refine ⟨((((l1 g r B).2 l p).1 hp).2 _).2 ad, fun k k1Impl k2Impl => ?_⟩
  obtain ⟨-, -, i1Impl, 𝒬, q1Impl, q2Impl⟩ := l2Impl g r B k _ k1Impl
  rw [← (l2Impl g r B _ _ ((((l1 g r B).2 k _).2 k1Impl).2.2.2 l nlImpl).1).2.1, i1Impl l nlImpl]
  refine finrankInProof_10 a.G.f.conjInProof_34 h2 (Sum.rec h1.1.1 h1.2.1) h4 (S := {u | ∃ t ∈ ball (0 : ℂ) 1, u = Sum.elim (d t) (contDiffAtEqFderiv (x t))})
    (fun t m => ⟨t, m, rfl⟩) fun Δ u => ⟨q2Impl Δ fun P m => u _ (evalMembership_3 inrGt_9 P) ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact q1Impl P m _ (k2Impl t ht)
  obtain ⟨n, ν⟩ := isUnitIffEval B.singleIdentity_6
  obtain ⟨N, pj⟩ := h.pj
  obtain ⟨𝔭, p1, p2⟩ := (a.l.extInProof_3 g r).2.1
  have p3Impl := (((a.l.extInProof_3 g r).2.2 _ ad.1.1).2.2.1 _ (p2 _ ad.1.1).1).1
  rw [h3] at u
  obtain ⟨s1, s2⟩ := submoduleSubmoduleIdentity_10 a b ν (hx 0 z0) l2Impl pj ad.2 p1 p3Impl (p2 _ ad.1.1).2.1 fun f m z => u f m (by
    rintro _ ⟨t, ht, rfl⟩
    exact z _ ⟨_, hx t ht, _, (h5 t ht).2, rfl⟩)
  rw [show l = (l.1, ⊤) ⊓ (𝔭, l.2) from Prod.ext (inf_eq_left.2 fun A m => (p1 A).2 (ad.1.2.1 A m)).symm (top_inf_eq _).symm,
    (l2Impl g r B (l.1, ⊤) _ ⟨nlImpl.1, ad.2.1, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩).2.2.1 (𝔭, l.2) ⟨p3Impl, nlImpl.2⟩]
  refine ⟨submoduleSubmoduleMembership_8 a b (hx 0 z0) nlImpl.1 (OptimalSubvarieties.N.submoduleBound_36 _ _ ?_) s1, s2⟩
  obtain ⟨L, _, R, hR⟩ := OptimalSubvarieties.N.valuationLePow_3 a.k (g + r) (idealMatrix_2 l p).1 (idealMatrix_2 l p).2 (SiegelModularVarieties.idealMvPowerSeries_2 (g + r) × SiegelModularVarieties.idealMvPowerSeries_2 (g + r))
  obtain ⟨k1Impl, -, k2Impl, k3⟩ := (a.l.conjInProof_24 g r).1 _ _ ad.1
  have q : ElimSubmonoidCondition (subalgebraInProof_41 (toLexInProof B r ⊕ (OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n))) fun u => Sum.elim (fun e => u (.inl (.inl e))) fun e =>
      u (.inr (.inl e)) := by
    rintro (e | e)
    exacts [subalgebraMembership_4 (Sum.inl (Sum.inl e)), subalgebraMembership_4 (Sum.inr (Sum.inl e))]
  have := (hR (fun e => v (.inl e)) (x 0).1).2
  rw [h.sp] at this
  replace := this (le_antisymm ((((a.l.conjInProof_24 g r).1 _ _ hp.1).1 _ ad.1.1).1 ad.1).1 ((k1Impl _ hp.1.1).1 hp.1).1) (matrixEqOne_4 Δ)
    (fun i => u _ (evalMembership_3 q (R i)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hR (fun e => d t (.inl e)) (x t).1).1.2 (h5 t ht).1 i)) _ ad.1.2.2 k2Impl
  rwa [k3, Submodule.smul_mem_iff _ (by simp)] at this
end MixedShimura.N
