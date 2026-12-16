import P.MixedShimuraVarieties.MixedSiegelBounds.CoeffWeightedHomogeneousComponentOfModuleFinite

set_option autoImplicit false

noncomputable section
namespace MixedSiegelBounds.P
open SiegelModularVarieties OptimalSubvarieties Matrix Complex MvPolynomial
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower Le)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht rtImpl sInfAlg submoduleField)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M R : ℕ}

def MvPolynomialSubmoduleCondition_9 (g r M b : ℕ) : Prop := ∀ c₀ : elimAddCases g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (elimAddCases g r M)) ℤ),
  (∀ f ∈ 𝓔, IntegralClosureBounds.submoduleInProof_10 f b (2 ^ b) ∧ ∀ T ∈ detEqUniv g r, OptimalSubvarieties.co M T c₀ ≠ 0 →
    aeval (fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (F.totalDegreeEqAeval (OptimalSubvarieties.co M) c₀ T)) f = 0) ∧
  ∀ x : elimAddCases g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) x) f = 0) → subalgebraMvPolynomial (univFilter_2 g M) x →
    ∃ T ∈ detEqUniv g r, OptimalSubvarieties.co M T c₀ ≠ 0 ∧ F.totalDegreeEqAeval (OptimalSubvarieties.co M) c₀ T = x

theorem powNeZeroDegreeIdentity {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) (i₀ : Fin D.n) {x y : elimAddCases g r M → ℂ} (h : IdealIndRenameBindData x y) :
    IdealIndRenameBindData (optionEquivLeftEqZero D.α x) (optionEquivLeftEqZero D.α y) := by
  obtain ⟨s, s0, rfl⟩ := h
  refine ⟨s ^ (D.α i₀).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  simp only [optionEquivLeftEqZero, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← (D.hom i i₀).1, Finsupp.degree_apply]

theorem parNeZero {κ : Type} {x y : κ → ℂ} (h : IdealIndRenameBindData x y) (i : κ) : y i ≠ 0 ↔ x i ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  simp [s0]

theorem chartImpl (eq : MvPolynomialSubmoduleCondition_9 g r M R) {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) (dg : ∀ i, (D.α i).degree + 1 ≤ R) {p : Pt (g + r)}
    (hp : p ∈ detEqUniv g r) (off : subalgebraMvPolynomial (univFilter_2 g M) (OptimalSubvarieties.co M p)) {c : elimAddCases g r M} (hc : OptimalSubvarieties.co M p c ≠ 0) {i₀ : Fin D.n}
    (hi : D.θ p i₀ ≠ 0) {σ : Type} {S ξ : σ → ℂ}
    (rel : ∀ f : MvPolynomial σ ℤ, IntegralClosureBounds.submoduleInProof_10 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0) (ne : ∀ i, S i ≠ 0 → ξ i ≠ 0)
    {isIntegralInProof : σ} {ixImpl : elimAddCases g r M → σ} {isIntegralZMod : Fin D.n → σ} (hz : S isIntegralInProof = ThetaGaloisOrbits.mvPolynomialInProof_7 M) (hz' : ξ isIntegralInProof = ThetaGaloisOrbits.mvPolynomialInProof_7 M)
    (hx : S ∘ ixImpl = F.totalDegreeEqAeval (OptimalSubvarieties.co M) c p) (hy : S ∘ isIntegralZMod = F.totalDegreeEqAeval D.θ i₀ p) :
    ∃ T ∈ detEqUniv g r, IdealIndRenameBindData (OptimalSubvarieties.co M T) (ξ ∘ ixImpl) ∧ D.θ T i₀ ≠ 0 ∧ F.totalDegreeEqAeval D.θ i₀ T = ξ ∘ isIntegralZMod := by
  obtain ⟨𝓔, e1, e2⟩ := eq c
  have p1 : IdealIndRenameBindData (OptimalSubvarieties.co M p) (S ∘ ixImpl) := hx ▸ invNeZeroDivEqInvMul hc
  have nz : ∀ k, OptimalSubvarieties.co M p k ≠ 0 → (ξ ∘ ixImpl) k ≠ 0 := fun k h => ne _ ((parNeZero p1 k).2 h)
  have el : ∀ t : σ → ℂ, (t ∘ fun o : Option (elimAddCases g r M) => o.elim isIntegralInProof ixImpl) = fun o => o.elim (t isIntegralInProof) (t ∘ ixImpl) :=
    fun t => funext fun o => by cases o <;> rfl
  obtain ⟨T, t1, t2, t3Impl⟩ := e2 (ξ ∘ ixImpl) (fun f hf => by
      have := rel _ (matrixRename (e1 f hf).1 fun o => o.elim isIntegralInProof ixImpl) (by
        rw [aeval_rename, el, hz, hx]; exact (e1 f hf).2 p hp hc)
      rwa [aeval_rename, el, hz'] at this)
    ⟨off.1.imp fun U h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun k hk => nz _ (Finset.prod_ne_zero_iff.1 h.2 k hk)⟩,
      fun o => (off.2 o).imp fun k => nz _⟩
  have p2 : IdealIndRenameBindData (OptimalSubvarieties.co M T) (ξ ∘ ixImpl) := t3Impl ▸ invNeZeroDivEqInvMul t2
  have m0 : optionEquivLeftEqZero D.α (ξ ∘ ixImpl) i₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (nz k fun z =>
    Finset.prod_ne_zero_iff.1 hi k hk (show OptimalSubvarieties.co M p k ^ _ = 0 by
      rw [z]; exact zero_pow (Finsupp.mem_support_iff.1 hk)))
  refine ⟨T, t1, p2, (parNeZero (powNeZeroDegreeIdentity D i₀ p2) i₀).1 m0, funext fun i => ?_⟩
  have ev : ∀ t : σ → ℂ, aeval t (X (isIntegralZMod i) * rename ixImpl (monomial (D.α i₀) (1 : ℤ)) - rename ixImpl (monomial (D.α i) 1)) =
      (t ∘ isIntegralZMod) i * optionEquivLeftEqZero D.α (t ∘ ixImpl) i₀ - optionEquivLeftEqZero D.α (t ∘ ixImpl) i := fun t => by
    simp only [map_sub, map_mul, aeval_X, aeval_rename, aeval_monomial, map_one, one_mul, optionEquivLeftEqZero, Function.comp_apply]
  have := rel _ (((((IntegralClosureBounds.submoduleInProof_10.X (isIntegralZMod i)).mul (matrixRename (submoduleMonomial (D.α i₀)) ixImpl)).mono (by have := dg i₀; omega) le_rfl).intermediateFieldGt
    ((matrixRename (submoduleMonomial (D.α i)) ixImpl).mono (by have := dg i; omega) le_rfl)).mono le_rfl (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by have := dg i; omega)
      linarith)) (by
    rw [ev, hy, sub_eq_zero, ← eq_div_iff ((parNeZero (powNeZeroDegreeIdentity D i₀ p1) i₀).2 hi)]
    exact (congrFun (mulDivMulLeftEq (powNeZeroDegreeIdentity D i₀ p1)) (i, i₀)).symm)
  rw [ev, sub_eq_zero, ← eq_div_iff m0] at this
  exact (congrFun (mulDivMulLeftEq (powNeZeroDegreeIdentity D i₀ p2)) (i, i₀)).symm.trans this.symm

structure SubringGenEvalCanData (g r M R : ℕ) where
  (𝔲 subInProof_23 : Sub r)
  D : distLeAdd g r M 𝔲
  D₁ : distLeAdd g r M subInProof_23
  (𝔮 𝔟 lieInProof_139 : Lie (g + r))
  (p q : Pt (g + r))
  (m n m' b : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ Fin D.n) ℤ)
  𝒬 : Set (MvPolynomial (Fin n ⊕ elimAddCases g r M × elimAddCases g r M) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₂ : Fin n → Fin m'
  e₃ : Fin m'
  (c c' : elimAddCases g r M)
  i : Fin D.n
  i' : Fin D₁.n
  G : DomIntegralIdentityFinFaceData
  l : submoduleFrame
  rk : ratFuncAlgebraicClosure
  eq : MvPolynomialSubmoduleCondition_9 g r M R
  off : ∀ T ∈ detEqUniv g r, subalgebraMvPolynomial (univFilter_2 g M) (OptimalSubvarieties.co M T)
  al : D.AlgImpl ∧ D₁.AlgImpl
  aevalLeMul : ∀ T ∈ detEqUniv g r, D.aevalLeMul T = OptimalSubvarieties.finrankLeMinpoly F.AlgebraicNumbersImpl (D.θ T) ∧ D₁.aevalLeMul T = OptimalSubvarieties.finrankLeMinpoly F.AlgebraicNumbersImpl (D₁.θ T)
  pMemIdeal : ∀ T T', OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T → T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔟 T → OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_139 T' → IsAlgebraicDetIdentityCondition F.AlgebraicNumbersImpl (D.θ T) (D₁.θ T')
  dg : (∀ i, (D.α i).degree + 1 ≤ R) ∧ ∀ i, (D₁.α i).degree + 1 ≤ R
  sl : LieSubNormalizerClsData 𝔮 𝔟 lieInProof_139 subInProof_23
  hu : detNeAlgebraMap g 𝔲 ≤ 𝔟
  hp : OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 p
  hq : OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_139 q
  natDegreeEqEval : q ∈ OptimalSubvarieties.submoduleSubmodule 𝔟 p
  full : OptimalSubvarieties.minpolyIdentity 𝔟 p ≤ OptimalSubvarieties.minpolyIdentity (𝔟 ⊓ lieInProof_2 𝔲 p) p
  hb : 2 * b ≤ R
  h𝒢 : MatrixAttributeFromColsData b 𝒢
  offInProof : MatrixAttributeFromColsData b 𝒬
  pair : ∀ p ∈ detEqUniv g r, ∀ p' ∈ detEqUniv g r, (∀ F ∈ 𝒬, aeval (Sum.elim (a ∘ e₂) fun k : elimAddCases g r M × elimAddCases g r M =>
    OptimalSubvarieties.co M p k.1 * OptimalSubvarieties.co M p' k.2) F = 0) ↔ ∃ δ ∈ subgroupInProof_5 g r M, ∃ δ' ∈ subgroupInProof_5 g r M,
      OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl δ.1 p) ∧ OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_139 (arithmeticActionImpl δ'.1 p') ∧ arithmeticActionImpl δ'.1 p' ∈ OptimalSubvarieties.submoduleSubmodule 𝔟 (arithmeticActionImpl δ.1 p)
  alg : ∀ i, a i ∈ F.AlgebraicNumbersImpl
  mvPolynomialInProof_7 : a e₃ = ThetaGaloisOrbits.mvPolynomialInProof_7 M
  mem : p ∈ ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 (a ∘ e₁)
  matrixCons : ¬ D.ClosedConditionDimCondition (ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 (a ∘ e₁)) p
  ne : OptimalSubvarieties.co M p c ≠ 0 ∧ OptimalSubvarieties.co M q c' ≠ 0 ∧ D.θ p i ≠ 0 ∧ D₁.θ q i' ≠ 0

theorem submoduleLeW (G : DomIntegralIdentityFinFaceData) {𝔲 : Sub r} {D : distLeAdd g r M 𝔲} (al : D.AlgImpl) {T τ : Pt (g + r)} (hT : T ∈ detEqUniv g r)
    (h : τ ∈ D.detLog F.AlgebraicNumbersImpl T) : D.zilberPinkConjectureEqToL (D.aevalIdentity_2 τ) ≤ D.zilberPinkConjectureEqToL (D.aevalIdentity_2 T) :=
  D.submoduleMatrixNoethLe G ((al.1.least τ h.1).2 ⟨(al.1.least T hT).1.1,
    ((G.f.subIff_5 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 F.AlgebraicNumbersImpl inferInstance T hT).1 h⟩)

namespace SubringGenEvalCanData
variable (s : SubringGenEvalCanData g r M R)
def x : elimAddCases g r M → ℂ := F.totalDegreeEqAeval (OptimalSubvarieties.co M) s.c s.p
def x' : elimAddCases g r M → ℂ := F.totalDegreeEqAeval (OptimalSubvarieties.co M) s.c' s.q
def y : Fin s.D.n → ℂ := F.totalDegreeEqAeval s.D.θ s.i s.p
def y' : Fin s.D₁.n → ℂ := F.totalDegreeEqAeval s.D₁.θ s.i' s.q

theorem sMemEval {T T' : Pt (g + r)} (h : OptimalSubvarieties.IntegralIdentityLogCondition s.𝔮 T) (h' : OptimalSubvarieties.IntegralIdentityLogCondition s.lieInProof_139 T') (w : T' ∈ OptimalSubvarieties.submoduleSubmodule s.𝔟 T)
    (v : T ∈ ZModTailDistSigData (detEqUniv g r) s.D.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.D.detLog F.AlgebraicNumbersImpl T)
    (sd : s.D₁.zilberPinkConjectureEqToL (s.D₁.aevalIdentity_2 T') ≤ s.D₁.zilberPinkConjectureEqToL (s.D₁.aevalIdentity_2 s.q) + s.D₁.aevalLeMul T') : s.D.aevalLeMul T = 0 ∧ s.D₁.aevalLeMul T' = 0 := by
  have r1 := unfoldAlgebraicIndependentLe s.rk (s.D.evalIffFilter h.1) (s.D₁.evalIffFilter h'.1) (s.pMemIdeal T T' h w h')
  rw [← (s.aevalLeMul T h.1).1, ← (s.aevalLeMul T' h'.1).2] at r1
  suffices z : s.D.aevalLeMul T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.matrixCons ⟨s.D.detLog F.AlgebraicNumbersImpl T, ((s.G.f.binaryPolynomial _ _ _ s.D.θ s.D.𝒯 s.D.model).2 (s.al.1.1.sub _ s.al.1.1.top).2 F.AlgebraicNumbersImpl
    inferInstance T h.1).1, lo, detLogIdentity ((mvPolynomialCastRingHom_2 _ s.D.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).nontrivialTensorProduct
      subset_rfl) v,
    Nat.one_le_iff_ne_zero.2 z, fun τ hτ => (submoduleLeW s.G s.al.1 h.1 hτ).trans ?_⟩
  show _ ≤ s.D.zilberPinkConjectureEqToL (s.D.aevalIdentity_2 s.p) + s.D.aevalLeMul T
  obtain ⟨a1, a2, -⟩ := s.l.conjInProof_7 g r _ _ _ _ _ _ _ s.sl s.hu h w h'
  obtain ⟨b1Impl, b2Impl, -⟩ := s.l.conjInProof_7 g r _ _ _ _ _ _ _ s.sl s.hu s.hp s.natDegreeEqEval s.hq
  have c1 := s.hp.minpolyIdentityIdentity s.l h
  have c2 := s.hq.minpolyIdentityIdentity s.l h'
  have c3Impl := minpolyIdentityBound (inf_le_left : s.𝔟 ⊓ lieInProof_2 s.𝔲 T ≤ s.𝔟) T
  have ofNatCond := s.full
  have d1 := distLeAdd.aevalIdentityEqMinpolyIdentity s.l s.al.1 h.1
  have d2 := distLeAdd.aevalIdentityEqMinpolyIdentity s.l s.al.1 s.hp.1
  have d3 := distLeAdd.aevalIdentityEqMinpolyIdentity s.l s.al.2 h'.1
  have mulLePow := distLeAdd.aevalIdentityEqMinpolyIdentity s.l s.al.2 s.hq.1
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : SubringValuationCondition R S I)
    (ia : Fin s.m' → σ) (ixImpl hInrIdentity_22 : elimAddCases g r M → σ) (isIntegralZMod : Fin s.D.n → σ)
    (finiteIndexInProof_41 : Fin s.D₁.n → σ) (ha : S ∘ ia = s.a) (hx : S ∘ ixImpl = s.x) (hx' : S ∘ hInrIdentity_22 = s.x') (hy : S ∘ isIntegralZMod = s.y)
    (hy' : S ∘ finiteIndexInProof_41 = s.y') (coeffEqSupport : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T T' : Pt (g + r)), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.AlgebraicNumbersImpl P → eval ξ P = 0 → P ∈ I) ∧
      OptimalSubvarieties.IntegralIdentityLogCondition s.𝔮 T ∧ OptimalSubvarieties.IntegralIdentityLogCondition s.lieInProof_139 T' ∧ T' ∈ OptimalSubvarieties.submoduleSubmodule s.𝔟 T ∧ T ∈ ZModTailDistSigData (detEqUniv g r) s.D.θ s.𝒢 (s.a ∘ s.e₁) ∧
      s.p ∈ s.D.detLog F.AlgebraicNumbersImpl T ∧ (s.D.θ T s.i ≠ 0 ∧ F.totalDegreeEqAeval s.D.θ s.i T = ξ ∘ isIntegralZMod) ∧
      s.D₁.θ T' s.i' ≠ 0 ∧ F.totalDegreeEqAeval s.D₁.θ s.i' T' = ξ ∘ finiteIndexInProof_41 := by
  obtain ⟨ξ, z, genIdentity⟩ := s.G.f.conjInProof_31 σ I F.AlgebraicNumbersImpl hI.1 algebraicNumbersCountable_2
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, IntegralClosureBounds.submoduleInProof_10 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (evalEqAeval_4 ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (genIdentity _ (overMvPolynomial _ i) ((eval_X i).trans k))))
  have singleIdentity : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (coeffEqSupport i)
  have z1Impl : S (ia s.e₃) = _ := (congrFun ha s.e₃).trans s.mvPolynomialInProof_7
  have z2Impl : ξ (ia s.e₃) = _ := (congrFun singleIdentity s.e₃).trans s.mvPolynomialInProof_7
  obtain ⟨T, t1, t2, t3Impl, univPiFinset⟩ := chartImpl s.eq s.D s.dg.1 s.hp.1 (s.off _ s.hp.1) s.ne.1 s.ne.2.2.1 rel ne z1Impl z2Impl hx hy
  obtain ⟨T', u1, primrecGtUnpair, wittVector, u4⟩ := chartImpl s.eq s.D₁ s.dg.2 s.hq.1 (s.off _ s.hq.1) s.ne.2.1 s.ne.2.2.2 rel ne z1Impl z2Impl hx' hy'
  have b1Impl := s.hb
  have pp : ∀ {x y x' y' : elimAddCases g r M → ℂ}, IdealIndRenameBindData x y → IdealIndRenameBindData x' y' →
      IdealIndRenameBindData (fun k : elimAddCases g r M × elimAddCases g r M => x k.1 * x' k.2) fun k => y k.1 * y' k.2 := by
    rintro x _ x' _ ⟨c, c0, rfl⟩ ⟨c', hValueNonneg_32, rfl⟩
    exact ⟨c * c', mul_ne_zero c0 hValueNonneg_32, funext fun k => mul_mul_mul_comm _ _ _ _⟩
  obtain ⟨δ, d1, δ', d2, d3, mulLePow, valuationIdentity_8⟩ := (s.pair T t1 T' u1).1 fun P hP => by
    obtain ⟨psImpl, k, hk⟩ := s.offInProof P hP
    have ev : ∀ t : σ → ℂ, aeval t (aeval (Sum.elim (fun i => X (ia (s.e₂ i))) fun k : elimAddCases g r M × elimAddCases g r M =>
        (X (ixImpl k.1) * X (hInrIdentity_22 k.2) : MvPolynomial σ ℤ)) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₂) fun k : elimAddCases g r M × elimAddCases g r M => (t ∘ ixImpl) k.1 * (t ∘ hInrIdentity_22) k.2) P := fun t => by
      rw [comp_aeval_apply]
      refine congrArg (fun u => aeval u P) (funext fun i => ?_)
      rcases i with i | i <;> simp
    rw [← aevalIff_31 _ hk (pp t2 primrecGtUnpair), ← singleIdentity, ← ev]
    refine rel _ (submoduleInProof_170 (b' := s.b) ((psImpl.comp (E := 2) le_rfl ?_).mono le_rfl (by simp)) b1Impl (by omega)) ?_
    · rintro (i | i)
      exacts [(IntegralClosureBounds.submoduleInProof_10.X _).mono one_le_two le_rfl, ((IntegralClosureBounds.submoduleInProof_10.X _).mul (IntegralClosureBounds.submoduleInProof_10.X _)).mono le_rfl (one_mul _).le]
    · rw [ev, ha, hx, hx', x, x', aevalIff_31 _ hk (pp (invNeZeroDivEqInvMul s.ne.1) (invNeZeroDivEqInvMul s.ne.2.1))]
      exact (s.pair _ s.hp.1 _ s.hq.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simpa only [arithmeticActionEqEval] using And.intro s.hp (And.intro s.hq s.natDegreeEqEval)⟩ P hP
  have q1Impl := s.D.coeffMembershipIdentity_2 s.G s.l d1 t1
  have q2Impl := s.D₁.coeffMembershipIdentity_2 s.G s.l d2 u1
  have q3Impl : IdealIndRenameBindData (s.D.θ T) (ξ ∘ isIntegralZMod) := univPiFinset ▸ invNeZeroDivEqInvMul t3Impl
  have q4Impl : IdealIndRenameBindData (s.D.θ s.p) (S ∘ isIntegralZMod) := by rw [hy]; exact invNeZeroDivEqInvMul s.ne.2.2.1
  refine ⟨ξ, _, _, z, genIdentity, d3, mulLePow, valuationIdentity_8, ⟨d3.1, fun P hP => ?_⟩, ⟨s.hp.1, ?_⟩, ⟨(parNeZero q1Impl _).2 t3Impl,
    Eq.trans (funext fun i => congrFun (mulDivMulLeftEq q1Impl) (i, s.i)) univPiFinset⟩, (parNeZero q2Impl _).2 wittVector,
    Eq.trans (funext fun i => congrFun (mulDivMulLeftEq q2Impl) (i, s.i')) u4⟩
  · obtain ⟨psImpl, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) isIntegralZMod) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ isIntegralZMod)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [aevalIff_31 _ hk q1Impl, ← aevalIff_31 _ hk q3Impl, ← singleIdentity, ← ev]
    refine rel _ (submoduleInProof_170 (matrixRename psImpl _) (by omega) (by omega)) ?_
    rw [ev, ha, aevalIff_31 _ hk q4Impl]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (genIdentity _ (overRename o isIntegralZMod) (by rw [eval_rename, evalIff_18 hk q3Impl, ← evalIff_18 hk q1Impl]; exact h))
    rwa [eval_rename, evalIff_18 hk q4Impl] at this

theorem fullEqSingle {σ : Type} {S ξ : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : SubringValuationCondition R S I)
    (genIdentity : ∀ P, Over F.AlgebraicNumbersImpl P → eval ξ P = 0 → P ∈ I) {j : σ} (h : ξ j ∈ F.AlgebraicNumbersImpl) : X j - C (S j) ∈ I := by
  have m := genIdentity _ (overInProof_14 j h) (by simp)
  have e : S j = ξ j := by simpa [sub_eq_zero] using hI.2.1 _ m
  rwa [e]

theorem inrMemI_2 {I} (hI : SubringValuationCondition R (Sum.elim (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)) I)
    (coeffEqSupport : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : Fin s.D.n) : X (.inr (.inr j)) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, genIdentity, a1, a2, a3, a4Impl, ackBound_2, ⟨-, ackBound_3⟩, a7, ackBound_5⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => coeffEqSupport (.inl i)
  have e : F.totalDegreeEqAeval s.D₁.θ s.i' T' = s.y' := ackBound_5.trans (funext fun i => by simpa [sub_eq_zero] using z _ (coeffEqSupport (.inr i)))
  have k := (s.sMemEval a1 a2 a3 a4Impl ackBound_2 (le_add_right (submoduleLeW s.G s.al.2 s.hq.1 ⟨a2.1, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (evalIff_18 hk (invNeZeroDivEqInvMul a7)).1 (by rw [e]; exact (evalIff_18 hk (invNeZeroDivEqInvMul s.ne.2.2.2)).2 h)⟩))).1
  rw [(s.aevalLeMul T a1.1).1, iffDivZeroZeroMem s.rk (s.D.evalIffFilter a1.1)] at k
  exact fullEqSingle hI genIdentity (j := .inr (.inr j)) ((congrFun ackBound_3 j).subst (motive := (· ∈ F.AlgebraicNumbersImpl)) (k s.i j))

theorem inrMemI (maxMatrix : ∀ j, s.y j ∈ F.AlgebraicNumbersImpl) {I}
    (hI : SubringValuationCondition R (Sum.elim (Sum.elim s.a s.y) (Sum.elim (Sum.elim s.x s.x') s.y')) I)
    (coeffEqSupport : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : Fin s.D₁.n) : X (.inr (.inr j)) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, genIdentity, a1, a2, a3, -, -, ⟨ackBound_2, ackBound_3⟩, -, ackBound_5⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inl (.inr i)) (fun i => .inr (.inr i))
    rfl rfl rfl rfl rfl fun i => coeffEqSupport (.inl i)
  have e : F.totalDegreeEqAeval s.D.θ s.i T = s.y := ackBound_3.trans (funext fun i => by simpa [sub_eq_zero] using z _ (coeffEqSupport (.inr i)))
  have k := unfoldAlgebraicIndependentLe s.rk (s.D.evalIffFilter a1.1) (s.D₁.evalIffFilter a2.1) (s.pMemIdeal T T' a1 a3 a2)
  rw [(iffDivZeroZeroMem s.rk (s.D.evalIffFilter a1.1)).2 fun c i => (congrFun (mulDivMulLeftEq (invNeZeroDivEqInvMul ackBound_2)) (i, c)).subst
    (motive := (· ∈ F.AlgebraicNumbersImpl)) (by rw [e]; exact div_mem (maxMatrix i) (maxMatrix c)), Nat.le_zero,
    iffDivZeroZeroMem s.rk (s.D₁.evalIffFilter a2.1)] at k
  exact fullEqSingle hI genIdentity (j := .inr (.inr j)) ((congrFun ackBound_5 j).subst (motive := (· ∈ F.AlgebraicNumbersImpl)) (k s.i' j))

def valueEqZero_46 (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ Fin s.D₁.n) ℤ) := {P | (IntegralClosureBounds.submoduleInProof_10 P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.D₁.θ s.q)) P = 0}

theorem lift (valuationLtOne : ContainsSpecialLinearCardCondition_3) (hR : ContainsSpecialLinearImpl R) (c1 : Fintype.card (Fin s.m' ⊕ Fin s.D₁.n) ≤ R)
    (c2 : Fintype.card ((elimAddCases g r M ⊕ elimAddCases g r M) ⊕ Fin s.D.n) ≤ R) :
    ¬ s.D₁.ClosedConditionDimCondition (ZModTailDistSigData (detEqUniv g r) s.D₁.θ (s.valueEqZero_46 (E 3 R)) s.a) s.q := by
  rintro ⟨W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.coeffX_3 _ _ _ s.D₁.θ s.D₁.𝒯 s.D₁.model).2 s.i').1 W w1Impl ⟨_, w2Impl, s.ne.2.2.2⟩
  have measureInProof_2 : ∀ P, P ∈ F.existsDifferentiableOnMetric s.D₁.θ s.i' W ↔ ∀ τ ∈ W, s.D₁.θ τ s.i' ≠ 0 → eval (F.totalDegreeEqAeval s.D₁.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, totalDegreeIffEval⟩ := valuationLtOne _ _ R hR c1 c2 (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)
    ((F.existsDifferentiableOnMetric s.D₁.θ s.i' W).comap (mvPolynomialInProof_9 s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (evalIdentity_157 _ _ P).symm.trans ((measureInProof_2 _).1 (Ideal.mem_comap.1 h) _ w2Impl s.ne.2.2.2),
      fun f a b => Ideal.mem_comap.2 <| (measureInProof_2 _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, p3Impl⟩ := aevalIdentity_191 IntegralClosureBounds.subgroupInProof_6.subInProof_7 a s.i'
        have quotientCarrier : Le 0 (E 2 R) (E 2 R) := Le.subInProof_2 le_rfl
        rw [evalIdentity_157, evalEqAeval_4, ← p3Impl _ _ (div_self t2), aevalIff_31 _ p2 (invNeZeroDivEqInvMul t2)]
        refine (submoduleExpSym t1).2 P ⟨⟨p1.mono (SiegelOptimalBounds.polynomialIdentity_2 hR (quotientCarrier.add quotientCarrier).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.subInProof_2 le_rfl) Le.ackBound) (Le.mul (Le.pow (quotientCarrier.add Le.ackBound) (Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 2 c1)))
            (Le.pow Le.ackBound (Le.subInProof_2 le_rfl)))
        · rw [← aevalIff_31 _ p2 (invNeZeroDivEqInvMul s.ne.2.2.2), p3Impl _ _ (div_self s.ne.2.2.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, genIdentity, a1, a2, a3, a4Impl, ackBound_2, -, a7, ackBound_5⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => by
      have := (totalDegreeIffEval (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, mvPolynomialInProof_9])
      rwa [map_sub, rename_X, rename_C] at this
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.existsDifferentiableOnMetric s.D₁.θ s.i' W := fun Q => by
    have := totalDegreeIffEval (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, mvPolynomialInProof_9, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2.1, fun Q hQ k hk => (evalIff_18 hk (invNeZeroDivEqInvMul a7)).1 (by
    rw [ackBound_5, ← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have prodEqMul : s.D₁.zilberPinkConjectureEqToL W ≤ s.D₁.aevalLeMul T' := s.D₁.submoduleMatrixNoethLe s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (genIdentity _ (overRename o _) (by
      rw [eval_rename, ← ackBound_5]; exact (evalIff_18 hk (invNeZeroDivEqInvMul a7)).2 h))) k hk⟩
  have := (s.sMemEval a1 a2 a3 a4Impl ackBound_2 ((hValuationEqMax T' m1).trans (Nat.add_le_add_left prodEqMul _))).2
  exact absurd (submoduleInProof_20.trans prodEqMul) (by omega)

end SubringGenEvalCanData
end MixedSiegelBounds.P
