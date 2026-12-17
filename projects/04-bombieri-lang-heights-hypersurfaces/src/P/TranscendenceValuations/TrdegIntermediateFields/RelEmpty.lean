import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.Rel
set_option autoImplicit false

noncomputable section
namespace UniformPoints.IsLocalHomRatFuncTheory.C
open IntermediateField Set Module Submodule UniformPoints.C
open UniformBounds (subringInProof_4 IntermediateFieldCharZeroCondition BoundedByJacobianPower SubalgebraDerivationCondition KillKillData IsTranscendenceBasisValuation IooCarrierCondition AdjoinDerivationCondition ht aevalIdentity_2 finrankBound)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem sMemEval (uniformPoints_38 : ValuationSubringInsertCondition_2) (finiteDimensionalEqFinrank : SubmoduleLamCondition) (uniformPoints_6 : ValuationSubringOverCondition_3) (uniformPoints_17 : ValuationSubringOverCondition_6) (hcnImpl : AlgebraMapMatrixCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (pderivGt : UniformBounds.MvPolynomialCardCondition) {k L S M S' σ τ : Type} [Field k] [Algebra AlgebraicClosureCarrier k]
    [Field L] [Field S] [Field M] [Field S'] [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M] [Algebra k S] [Algebra S S'] [Algebra k S']
    [IsScalarTower k S S'] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {O : ValuationSubring L} {φ : O →+* S} {O' : ValuationSubring M}
    {φ' : O' →+* S'} {X : M} {X' : S'} (c : ∀ c, rel φ (algebraMap k L c) (algebraMap k S c))
    (up : ∀ f r, rel φ f r → rel φ' (algebraMap L M f) (algebraMap S S' r)) (x : rel φ' X X') (injectiveIdentity : Function.Surjective φ') (l : IsLocalHom φ')
    (t : Transcendental L X) (a : adjoin L {X} = ⊤) (t' : Transcendental S X') (a' : adjoin S {X'} = ⊤) {u : σ → L} {i : σ}
    {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S} {Δ : τ → Derivation k S S} (f : subringInProof_4 (k := k) u E) (f' : subringInProof_4 (k := k) v Δ)
    (p : IooCarrierCondition O' (algebraMap L M (u i))) (h : ∀ j, rel φ (u j.1) (v (ε j))) {R : ℕ → Submodule k L} (hR : ∀ a, ∀ g ∈ R a, u i ^ a * g ∈ O)
    (cn : ∀ (y : M) D, adjoin L {y} = ⊤ → subringInProof_4 (k := k) (Option.elim · y (algebraMap L M ∘ u)) D → ∃ 𝒱 I, (∀ U ∈ insert I 𝒱, RelativeInequalityAtValuation_2 D (y ^ 2)⁻¹ U) ∧
      IooCarrierCondition I y⁻¹ ∧ ∀ c f, f ∈ span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap L M g * y ^ a} ↔ Le 𝒱 I y c f)
    {ι κ : Type} [Finite ι] [Finite κ] {b : ι → S} {g : κ → S} {w m : ℕ} (finsuppStrictBound : 0 < w) (m0 : 0 < m) (fg : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k) (b0Impl : b ≠ 0)
    (hb : ∀ j, b j ∈ finrankBound φ ((u i ^ w * ·) '' R w) ∧ SubalgebraDerivationCondition Δ w (b j)) (g1 : AdjoinDerivationCondition k (range b))
    (hc : ∃ c ≠ 0, c ∈ finrankBound φ ((u i ^ (w + 1) * ·) '' R (w + 1))) (hg : ∀ j, g j ∈ submoduleInProof_30 Δ (submoduleInProof_8 Δ w b) m) :
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ aevalIdentity_2 k g ^ J, c * p ∈ finrankBound φ ((u i ^ (a + m * J) * ·) '' R (a + m * J)) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier k).injective
  let _ : Algebra AlgebraicClosureCarrier M := ((algebraMap k M).comp (algebraMap AlgebraicClosureCarrier k)).toAlgebra
  let _ : Algebra AlgebraicClosureCarrier S' := ((algebraMap k S').comp (algebraMap AlgebraicClosureCarrier k)).toAlgebra
  have : IsScalarTower AlgebraicClosureCarrier k M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower AlgebraicClosureCarrier k S' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, hs⟩ := starIdentity_3 fg
  obtain ⟨D, D', u', E', Δ', ε', d, d', e', δ', natDegreeBound, hu, r, valuationSubringInProof_2⟩ := aMemIntermediateField c up x vEqZero pderivGt fg hs l t a t' a' ε f f' p h
  obtain ⟨𝒱, I, n1, n2Impl, toNNRealSubmodule⟩ := cn _ D (aevalEqPolynomial_2 t a ((map_ne_zero _).1 p.1)).2 d
  have xNeZeroIsHomogeneousXNotMem : X' ≠ 0 := fun e => t' (e ▸ isAlgebraic_zero)
  have powerSeries := inv_ne_zero (pow_ne_zero 2 xNeZeroIsHomogeneousXNotMem)
  have o : 1 ≤ I.valuation (algebraMap L M (u i) * X) := by
    have := n2Impl.2.1.le
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 fun e => n2Impl.1 (by rw [e, inv_zero]))] at this
  have lv : ∀ a, ∀ r ∈ finrankBound φ ((u i ^ a * ·) '' R a), ∃ f, Le 𝒱 I (algebraMap L M (u i) * X) a f ∧ rel φ' f (algebraMap S S' r * X' ^ a) := fun a r q => by
    obtain ⟨_, ⟨g, q, rfl⟩, q'⟩ := finrankBoundIffRel.1 q
    exact ⟨_, (toNNRealSubmodule a _).1 (subset_span ⟨a, le_rfl, g, q, rfl⟩), optionEquivLeftEqZero up x q'⟩
  have matrixInProof_23 : ∀ a, ∀ U ∈ insert I 𝒱, algebraMap k M a ∈ U := fun a U q => (n1 U q).1.2 a
  obtain ⟨c₀, c0, hc⟩ := hc
  obtain ⟨N, y, polynomialInProof⟩ := uniformPoints_17 k S' d'.fg _ _ D' d' ι κ _ _ _ m (uniformPoints_6 k S' d'.fg _ _ D' d' ι κ _ _ _ m m0 powerSeries
    ((hcnImpl k S S' τ v Δ X' D' f' a' d' w finsuppStrictBound).2 ι κ b g m m0 b0Impl (fun j => (hb j).2) hg))
  have constantCoeffEqAdd : ∀ c r, (∃ f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r) →
      r ∈ Subfield.closure {r | ∃ c f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r} := fun c r h => Subfield.subset_closure (by exact ⟨c, h⟩)
  have equivFinInProof := gen t' a' b0Impl g1 c0 (fun a => constantCoeffEqAdd 0 _ ⟨_, ⟨fun U q => matrixInProof_23 a U (Or.inr q), by
    rw [pow_zero]; exact (I.valuation_le_one_iff _).2 (matrixInProof_23 a I (Or.inl rfl))⟩, integralBound c up a⟩) (fun j => constantCoeffEqAdd w _ (lv w _ (hb j).1)) (constantCoeffEqAdd _ _ (lv _ _ hc))
  obtain ⟨e, q, ρ, z, rfl, ackBound_4, q1Impl, q2Impl⟩ := den (x := y) l o fun j => equivFinInProof _
  have θ : rel φ' (u' (.inr (some i)) * (algebraMap L M (u i) * ((algebraMap L M (u i) * X) ^ 2)⁻¹)) (X' ^ 2)⁻¹ := by
    have := p.1
    have := x.evalIffFilter xNeZeroIsHomogeneousXNotMem
    convert (x.pow 2).fderivIdentity l (pow_ne_zero 2 xNeZeroIsHomogeneousXNotMem) using 1
    rw [hu]
    field_simp
  obtain ⟨Ψ, ac, ψ⟩ := uniformPoints_38 M S' _ _ O' φ' u' _ E' ε' _ Δ' injectiveIdentity l (fun a => integralBound c up (algebraMap AlgebraicClosureCarrier k a)) e' natDegreeBound (by rw [hu]; exact p) r δ' 𝒱 I _ _ θ.1
    k (Fin N) z (fun U q => valuationSubringInProof_2 U _ (n1 U q).1 (n1 U q).2) n2Impl (θ.2.trans_ne powerSeries) (range_subset_iff.2 fun a => finrankBoundIffRel.2 ⟨_, matrixInProof_23 a, integralBound c up a⟩)
  rw [θ.2] at ac
  obtain ⟨δ, mapDomainEqDegree⟩ := finiteDimensionalEqFinrank k S' S' _ Empty _ _ Empty.elim _ D' Δ' hs d' δ' N (φ' ∘ z) Ψ ι κ _ 1 _ _ m w 0 1 ac powerSeries polynomialInProof (fun j => by
    obtain ⟨f, q, q'⟩ := lv w _ (hb j).1
    refine (ψ w 0).ge (finrankBoundIffRel.2 ⟨f, And.intro (fun U n => ?_) ?_, q'⟩)
    · rw [pow_zero]; exact (U.valuation_le_one_iff _).2 (q.1 U n)
    · rw [pow_zero, mul_one]; exact q.2) ⟨by simp, fun γ _ => by simpa using ac.one.1⟩
  have h1 : ∀ U : ValuationSubring M, U.valuation 1 ≤ ht (fun i => (z i : M)) U ^ δ := fun U => by
    rw [map_one]
    exact one_le_pow_of_one_le' (le_max_left _ _) δ
  obtain ⟨Q, k1Impl, -⟩ := mNePolynomial c up x hR ((toNNRealSubmodule _ _).2 (q2Impl 0 δ 1 (fun U _ => h1 U) (by rw [pow_zero, one_mul]; exact h1 I)))
  rw [mul_one] at k1Impl
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 fun n => pow_ne_zero δ ackBound_4 (((q1Impl.pow δ).submoduleEqM k1Impl).trans (by rw [n, map_zero])),
    Q.natDegree, fun J π n => ?_⟩
  have k2Impl := mapDomainEqDegree J (algebraMap S S' π * (X' ^ m) ^ J) (by rw [one_mul J]; exact finrankEqSubmodule (X' ^ m) n)
  simp only [one_pow, one_mul] at k2Impl
  obtain ⟨F, k3, k4⟩ := finrankBoundIffRel.1 ((ψ _ δ).le k2Impl)
  obtain ⟨P, k5, k6⟩ := mNePolynomial c up x hR ((toNNRealSubmodule _ _).2 (q2Impl _ δ F k3.1 k3.2))
  obtain ⟨G, frameInProof_6, frameInProof_7⟩ := k6 (Q.natDegree + m * J)
  rw [top t' (p := π) (m := m) (J := J) (k5.submoduleEqM (k1Impl.mul k4))]
  exact finrankBoundIffRel.2 ⟨_, ⟨G, frameInProof_6, rfl⟩, frameInProof_7⟩

theorem ext (uniformPoints_14 : UniformPoints.C.ValuationSubringSurjectiveCondition_2) (valueNeZero_48 : UniformPoints.C.ValuationSubringInsertCondition) (uniformPoints_38 : UniformPoints.C.ValuationSubringInsertCondition_2) (finiteDimensionalEqFinrank : UniformPoints.C.SubmoduleLamCondition) (uniformPoints_6 : UniformPoints.C.ValuationSubringOverCondition_3) (uniformPoints_17 : UniformPoints.C.ValuationSubringOverCondition_6) (hcnImpl : UniformPoints.C.AlgebraMapMatrixCondition)
    (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (pderivGt : UniformBounds.MvPolynomialCardCondition) (natDegreeBound : UniformBounds.UpdateSubringCondition) : UniformPoints.C.PtsMatrixCondition := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ injectiveIdentity l c f d p h f' μ ι κ _ _ b g w finsuppStrictBound m m0 fg z b0Impl hb g1 hc hg
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier k).injective
  obtain ⟨O', φ', hSurjectiveEqLinearMap, l', -, un, x, up⟩ := uniformPoints_14 L S O φ injectiveIdentity l
  obtain ⟨_, t, a⟩ := ratFuncEqTop k L
  obtain ⟨_, t', a'⟩ := ratFuncEqTop k S
  exact sMemEval uniformPoints_38 finiteDimensionalEqFinrank uniformPoints_6 uniformPoints_17 hcnImpl vEqZero pderivGt c (fun f r q => by obtain ⟨h, rfl⟩ := q; exact up ⟨f, h⟩) x hSurjectiveEqLinearMap l' t a t' a' ε f f' (un _ p) h (R := submoduleInProof_30 E μ)
    (fun a g q => idealMemAdjoin natDegreeBound f d p z (fun g n r _ => by exact n O r _ p) q) (fun y D s s' => valueNeZero_48 k L (RatFunc L) σ u E y D f s s' μ) finsuppStrictBound m0 fg b0Impl hb g1 hc hg
end UniformPoints.IsLocalHomRatFuncTheory.C
