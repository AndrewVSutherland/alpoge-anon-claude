import P.ExplicitAbelianVarieties.ThetaFunctions.SpecAlgebraicClosure
import P.ExplicitAbelianVarieties.ThetaFunctions.ExistsLift
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ExplicitBoundsCondition2
import P.ExplicitAbelianVarieties.ThetaFunctions.AnalyticAtCondition

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem hIdentity_4 {K : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {R R' R'' : Type} [CommRing R]
    [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'')
      (P : AdditiveOverSpecCarrier_2 A i) :
    AdditiveOverSpecCarrier_2.toFunAdditive A ψ' h' (AdditiveOverSpecCarrier_2.toFunAdditive A ψ h P) = AdditiveOverSpecCarrier_2.toFunAdditive A χ h'' P := by
  subst w
  apply AdditiveOverSpecCarrier_2.ext
  show CategoryTheory.CategoryStruct.comp (specInProof_4 ψ')
    (CategoryTheory.CategoryStruct.comp (specInProof_4 ψ) P.specInProof_2) = _
  rw [← CategoryTheory.Category.assoc, specIdentity_4]
  rfl

variable {K : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits ExplicitBounds.AbelianVarietyImpl.Complex TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem existsMatrixAlgebraicClosure {F : intermediateFieldAlgebraicClosure_2} {B : IrredInlCondition F}
    {φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B} (h : PullbackSpecCondition φ) (a : OpensExpMonObjData A)
    (b : OpensExpMonObjData B) :
    ∃ J : Matrix (Fin (topologicalKrullDimUnbotD_3 B)) (Fin (topologicalKrullDimUnbotD_3 A)) algebraicClosureInProof,
      ∀ (e : algebraicClosureInProof →+* ℂ) σ σ' (p : e.comp (algebraMap K algebraicClosureInProof) = σ)
      (p' : e.comp (algebraMap F algebraicClosureInProof) = σ') (u : _ →+ AdditiveOverSpecCarrier_2 A σ)
        (v : _ →+ AdditiveOverSpecCarrier_2 B σ'), AbelianVarietyToOverOpensToOverData a.t u → AbelianVarietyToOverOpensToOverData b.t v →
        ∀ z, haveIIsDomain h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := etaleChart_2 A
  have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : algebraicClosureInProof →+* ℂ := (IsAlgClosed.lift : algebraicClosureInProof →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, minimalPeriodInProof⟩ := a.exp (e₀.comp (algebraMap K algebraicClosureInProof))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F algebraicClosureInProof))
  obtain ⟨c, hc⟩ := C.hasFDerivAtIdentity_3 (C.specIffAffine.1 (u₀.map_zero ▸ minimalPeriodInProof.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] algebraicClosureInProof)) ⟶ schemeInProof_12 A := pullback.lift
    (Affine.specInProof_6 (includeLeft (R := K) (S := K) (B := algebraicClosureInProof)).toRingHom ≫
      Complex.specInProof_10 C.θ)
    (Affine.specInProof_6 (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show Complex.specInProof_10 C.θ ≫ A.X.hom = Affine.specInProof_6
        (algebraMap K C.S) from Over.w C.θ,
        ← Affine.specIdentity_7, ← Affine.specIdentity_7]
      exact congrArg Affine.specInProof_6 (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : algebraicClosureInProof →+* Ω)
    (P : AdditiveOverSpecCarrier_2 A (e.comp (algebraMap K algebraicClosureInProof)))
      (w : C.S ⊗[K] algebraicClosureInProof →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) →
        (∀ q, w (1 ⊗ₜ q) = e q) →
      P.specInProof_2 = Affine.specInProof_6 z ≫ Complex.specInProof_10 C.θ →
        (haveIIsDomain h e rfl rfl P).specInProof_2 = Affine.specInProof_6 w ≫ j ≫ schemeInProof_13 h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ schemeInProof_13 h) (pullback.hom_ext ?_ ?_)
    · rw [pullbackEqSpec, Category.assoc, pullback.lift_fst, ← Category.assoc,
        ← Affine.specIdentity_7, h3]
      exact congrArg (Affine.specInProof_6 · ≫ _) (RingHom.ext h1).symm
    · rw [pullbackEqSpec_2, Category.assoc, pullback.lift_snd, ← Affine.specIdentity_7]
      exact congrArg Affine.specInProof_6 (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (Affine.specInProof_6 (productMap ((Algebra.ofId K algebraicClosureInProof).comp C.o)
    (AlgHom.id K algebraicClosureInProof)).toRingHom ≫
      j ≫ schemeInProof_13 h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id algebraicClosureInProof) 0 _ ((Algebra.ofId K algebraicClosureInProof).comp C.o).toRingHom (by
      simp) (by simp)
      (congrArg Complex.specInProof_10 C.ackMembershipEqExp), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (AdditiveOverSpecCarrier_2.toFunAdditive B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (Affine.specInProof_6 e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    differentiableAtEqFderiv_2 (productMapOfId_2 C.o fun a =>
      algebraMapGt_15 (n := topologicalKrullDimUnbotD_3 A) C.o.toRingHom a 0) _ h0
        (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K algebraicClosureInProof), ?_⟩
  rintro e _ _ rfl rfl u v hu hvImpl z
  obtain ⟨L, M, l1, l2Impl, expLeNorm⟩ := hc _ _ u (mapZeroMemNhds_2 hu)
  obtain rfl := hu.deriv.unique l2Impl
  obtain ⟨-, c2⟩ := isUnitIdentity_6 expLeNorm
  obtain ⟨Z, z0, z1Impl, z2Impl, powMemAddSubmonoid⟩ := C.exists_liftImpl (mapZeroMemNhds_2 hu)
  obtain ⟨Y, y1Impl, y2⟩ : ∃ Y : _ → C.S ⊗[K] algebraicClosureInProof →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K algebraicClosureInProof)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, z1Impl x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have hRLeY : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← y1Impl, ← y2 x, ← map_mul]
    simp
  have maxInProof : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [hRLeY] using (z2Impl a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have y0Impl : Y 0 = e.comp (productMap ((Algebra.ofId K algebraicClosureInProof).comp C.o)
    (AlgHom.id K algebraicClosureInProof)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hRLeY, z0]
      | add a b h k => simp only [map_add, h, k]
  have ofRealInv : ∀ᶠ x in 𝓝 0, (((haveIIsDomain h e rfl rfl).comp u) x).specInProof_2 = Affine.specInProof_6
    (Y x) ≫ j ≫ schemeInProof_13 h :=
    powMemAddSubmonoid.mono fun x hx => key e _ _ _ (y1Impl x) (y2 x) hx
  have hw : OpensSpecDifferentiableAtIncludeData ((haveIIsDomain h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨k1Impl, k2Impl⟩ := topLeAffine _ maxInProof (ofRealInv.self_of_nhds ▸ hs) s
    exact ⟨(k1Impl.and ofRealInv).mono fun x hx => hx.2 ▸ hx.1,
      k2Impl.congr_of_eventuallyEq (ofRealInv.mono fun x hx => congrArg (sectionValueImpl · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.differentiableAtGtTop _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact hvImpl.mem)).2.hasFDerivAt
  refine ((hasFDerivAtIdentity_4 hvImpl).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i =>
    ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.isOfFinOrderEqValuationIdentity l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (powMemAddSubmonoid.mono fun x hx => by simp only [hx, C.sectionValueIdentity_11])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (ofRealInv.mono fun x hx => congrArg (sectionValueImpl · b.U (b.t i)) hx), hc' i e _ Y y0Impl y2 maxInProof,
      Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, y1Impl, ← k, EtaleChart.isOfFinOrderEqValuationIdentity]

theorem lEqZero_3 {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H]
    [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤)
      (d : EmbeddingInProof.ExplicitBoundsCondition_13 u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ,
      smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ :=
    Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

open Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {σ : K →+* ℂ} {V : A.X.left.Opens}

theorem specEqSectionValue {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ AdditiveOverSpecCarrier_2 A σ} (k : AbelianVarietyToOverOpensToOverData t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).specInProof_2 ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).specInProof_2 ⁻¹ᵁ V ∧
          p z = q z * sectionValueImpl (u z).specInProof_2 V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).specInProof_2 (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := topLeSectionValue (S := R) θ
  obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.isOpen_iff.1 (k.differentiableAtGtTop U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) :=
    ⟨(Affine.hEqSpec_2 (R := R) θ (u a).specInProof_2 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self tendstoGtAtTop) (Set.mem_univ x)))).choose⟩
  choose! Z hZImpl using fun z (m : z ∈ Metric.ball a r) =>
    Affine.hEqSpec_2 (R := R) θ (u z).specInProof_2 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have analyticAtGtPolynomial : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((analyticOnNhdInProof_4 (k.differentiableAtGtTop U s').1 (k.differentiableAtGtTop U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [hZImpl z m]
        exact (affineEqSectionValue h₁ _).2 s'
  refine ⟨r, tendstoGtAtTop, fun b m v => ?_⟩
  obtain ⟨f, g, pairIdentity, e⟩ := affineDistinct (S := R) θ (z₀ := Z b) (hZImpl b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨analyticAtGtPolynomial g z n, analyticAtGtPolynomial f z n, fun q => pairIdentity
    ((analyticAtGtPolynomial f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [hZImpl z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem sectionValueGt {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ AdditiveOverSpecCarrier_2 A σ} (k : AbelianVarietyToOverOpensToOverData t u)
    (s : Γ(A.X.left, V)) :
      ThetaFunctions.TendstoSubNhdsZeroIffEventuallyTheory.AnalyticAtCondition_16 fun z => sectionValueImpl (u z).specInProof_2 V s := by
  choose r tendstoGtAtTop h using specEqSectionValue k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).specInProof_2 ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a),
    ⊤ ≤ (u b).specInProof_2 ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (tendstoGtAtTop a))
  have c : closure {z | ⊤ ≤ (u z).specInProof_2 ⁻¹ᵁ V} = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, tendstoGtAtTop a, fun z q => by
      obtain ⟨b, b1Impl, b2Impl⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b b1Impl b2Impl
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, b1Impl, b2Impl⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b b1Impl b2Impl
  have := e a (Metric.mem_ball_self (tendstoGtAtTop a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (tendstoGtAtTop a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem isCompactMemAdd_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

variable {K : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type}
    [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ AdditiveOverSpecCarrier_2 A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : AdditiveOverSpecCarrier_2 A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem mulDivMulLeftEq_3 {x y : ι → ℂ} (h : EmbeddingInProof.ExplicitBoundsCondition_11 x y) (i j : ι) :
    x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem iffExplicitBoundsAbelianVariety {x y : ι → ℂ} (h : EmbeddingInProof.ExplicitBoundsCondition_11 x y) (j : ι) :
    x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem mvPolynomialDistinct_29 (k : AbelianVarietyToOverOpensToOverData t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : EmbeddingInProof.SurjectiveDiffDifferentiableLeData π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : AdditiveOverSpecCarrier_2 A σ, ⊤ ≤ Q.specInProof_2 ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r =>
          sectionValueImpl Q.specInProof_2 V (t r)) P = 0 := by
  classical
  have zilberPinkConjectureEqToL : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have differentiableOnGtEval : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp zilberPinkConjectureEqToL) i
  have analyticAtGtPolynomial : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    analyticOnNhdInProof_4 isOpen_univ (differentiableOnGtEval i).differentiableOn a trivial
  obtain ⟨C, hC, mapsToIdentity⟩ := isCompactMemAdd_2 s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          sectionValueImpl (u z).specInProof_2 V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          sectionValueImpl (u z).specInProof_2 V (t r)) P = 0 := fun p => by
    refine ThetaFunctions.TendstoSubNhdsZeroIffEventuallyTheory.evalEqZero_89 (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact ThetaFunctions.TendstoSubNhdsZeroIffEventuallyTheory.analyticAtConstOfForallGt (analyticAtGtPolynomial p.1) (analyticAtGtPolynomial p.2)
      | some r => exact sectionValueGt k (t r)
    · obtain ⟨y, hy, m⟩ := mapsToIdentity z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, mulDivMulLeftEq_3 b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, mulDivMulLeftEq_3 b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none =>
    exact (analyticAtGtPolynomial i z).continuousAt.div (analyticAtGtPolynomial j z).continuousAt ((iffExplicitBoundsAbelianVariety b j).1 n)
  | some r =>
    exact ((k.differentiableAtGtTop V (t r)).2.differentiableAt ((k.differentiableAtGtTop V (t r)).1.mem_nhds hQ)).continuousAt

theorem existsMatrix_23 (k : AbelianVarietyToOverOpensToOverData t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : EmbeddingInProof.SurjectiveDiffDifferentiableLeData π f)
    (e' : EmbeddingInProof.SurjectiveDiffDifferentiableLeData π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ}
      (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → EmbeddingInProof.ExplicitBoundsCondition_11 (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, AdditiveOverSpecCarrier_2.toFunAdditive A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := mvPolynomialDistinct_29 k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ :=
    ThetaFunctions.TendstoSubNhdsZeroIffEventuallyTheory.existsMatrix_25 e'
    (m.comp (κ.comp ((AdditiveOverSpecCarrier_2.toFunAdditive A _ c').comp u)))
    (τ := fun z r => sectionValueImpl (u z).specInProof_2 V (t r)) (analyticAt_pi_iff.2 fun j =>
      analyticOnNhdInProof_4 (k.differentiableAtGtTop V (t j)).1 (k.differentiableAtGtTop V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.differentiableAtGtTop V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := affineEqSectionValue hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.gEqInl (κ (AdditiveOverSpecCarrier_2.toFunAdditive A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (iffExplicitBoundsAbelianVariety p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (AdditiveOverSpecCarrier_2.toFunAdditive A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (mulDivMulLeftEq_3 p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : AdditiveOverSpecCarrier_2.toFunAdditive A _ c' (u x) = Q := by
    rw [← hx, hIdentity_4 (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply AdditiveOverSpecCarrier_2.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.specInProof_2 = _
    simp
  rw [← this]
  rfl

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end
