import P.ExplicitAbelianVarieties.ThetaFunctions.ProjSpec
import P.ExplicitAbelianVarieties.ThetaFunctions.IdealMvPolynomial
import P.ExplicitAbelianVarieties.ThetaFunctions.AppLEScheme
import P.ExplicitAbelianVarieties.ThetaFunctions.ExplicitBounds3

section

open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediateFieldAlgebraicClosure_2}
  {e : algebraicClosureInProof →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (FinInProof (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × FinInProof (Fin g))}

structure MatrixRingAutAddSubgroupQuotientData (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g →
    ℂ))
    (K : AddSubgroup (FinInProof (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × FinInProof (Fin g))) :
      Prop where
  sg : IsSymmPosDefCondition Ω
  weierstrassPIdentity : DiscreteTopologySubmoduleCondition Λ
  le : K ≤ addSubgroupInProof_14 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ addSubgroupInProof_14 g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  differentiableAtGtTop : ∀ x, ∃ q : (Fin g → ℂ) → FactorialCarrier (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (subalgebraOpens_2 4 Ω a b)) = c • q z

def DifferentiableAtSubalgebraOpens (Ω : Matrix (Fin g) (Fin g) ℂ) (j : FinInProof (Fin g) →+ A)
    (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → FactorialCarrier (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → explicitBounds_3 Ω a' = z → ∃ c : ℂ,
      (fun b => σ (subalgebraOpens_2 4 Ω a b)) = c • q z

structure MatrixEndKerQuotientAddGroupData (Ω : Matrix (Fin g) (Fin g) ℂ) (j : FinInProof (Fin g) →+ A)
    (φ : subgroupRingAut_3 (e '' M) →* Module.End ℤ A) : Prop where
  sg : IsSymmPosDefCondition Ω
  ker : j.ker ≤ addSubgroupInProof_14 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ addSubgroupInProof_14 g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset algebraicClosureInProof, ∀ σ : subgroupRingAut_3 (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  differentiableAtGtTop : ∀ σ, DifferentiableAtSubalgebraOpens Ω j σ.1 (φ σ)

structure AddMonoidEndSubmoduleQuotientAddData {n : Type} [Fintype n] [DecidableEq n] (E : ℚ →
    algebraicClosureInProof) (θ : ExplicitBoundsCarrier n → algebraicClosureInProof)
    (Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, SubmoduleCondition_35 E θ g.1 N U ∧ ∀ a : ExplicitBoundsCarrier n,
    N • a ∈ submoduleInProof_55 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset algebraicClosureInProof, ∀ g : algebraicClosureInProof_2 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

end

section

section
open ExplicitBounds.AbelianVarietyImpl
namespace ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

open Filter Topology CategoryTheory AlgebraicGeometry ExplicitBounds.AbelianVarietyImpl.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem topLeSpec_2 {F : Type} [Field F] {n : ℕ} {A : IrredInlCondition F}
    (C : EtaleChart A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ AdditiveOverSpecCarrier_2 A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left,
        W)),
        ⊤ ≤ (u z).specInProof_2 ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).specInProof_2 ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => sectionValueImpl (u x).specInProof_2 W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, zMod_11⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = AbelianVarietyImpl.Complex.specOverInProof o ≫ C.θ := by
    rw [zMod_11, AbelianVarietyImpl.Complex.specOverIdentity, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := sourceMembership (n := n) o
  have b0Impl : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have b1Impl : e₀.symm 0 = o := by rw [← b0Impl, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3Impl⟩ :
    ∃ e : OpenPartialHomeomorph (AbelianVarietyImpl.Complex.specOverImpl F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (AbelianVarietyImpl.Complex.specOverInProof w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = AbelianVarietyImpl.Complex.specOverInProof (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (AbelianVarietyImpl.Complex.isOpenEmbeddingGtSpecOver C.θ),
      ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (AbelianVarietyImpl.Complex.isOpenEmbeddingGtSpecOver
        C.θ), fun _ => rfl⟩
  have analyticAtGtPolynomial : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : AbelianVarietyImpl.Complex.specOverImpl F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ),
        (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      AbelianVarietyImpl.Complex.specOverInProof (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (AbelianVarietyImpl.Complex.specOverInProof (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hZImpl h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      AbelianVarietyImpl.Complex.specOverIdentity_2 C.θ h
      (congrArg AbelianVarietyImpl.Complex.specInProof_10 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((hZImpl (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div
        ((hZImpl f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S
        (.X l))))).congr ?_
    filter_upwards [(hZImpl f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : CommGroupTopologicalSpaceOpenData_2 e := ⟨e1, by rw [ho, e2, b0Impl], by
    simp only [e3Impl, AbelianVarietyImpl.Complex.specOverIdentity_3]
    refine analyticAtGtPolynomial _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← AbelianVarietyImpl.Complex.specOverIdentity_3, Prod.fst_zero, Prod.snd_zero, b1Impl, ← ho,
          _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := AbelianVarietyImpl.Complex.compactSpaceSpecOver (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := AbelianVarietyImpl.Complex.specOverEqSpec A
  obtain ⟨u, u1, primrecGtUnpair, wittVector, ⟨k, k1Impl, k2Impl, k3⟩, -⟩ := existsAdditiveSurjective_2 hc hd
  have derivationMvPolynomial : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [k2Impl]; exact (a3 a).differentiableAt)
      k3.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ AbelianVarietyImpl.Complex.specInProof_10 (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ AbelianVarietyImpl.Complex.specInProof_10 (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x =>
          sectionValueImpl (AbelianVarietyImpl.Complex.specInProof_10 (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := AbelianVarietyImpl.Complex.pEqSpecOver (u z).toMul
    have aevalEqOptionEquivLeft : ∀ᶠ x in 𝓝 0, AbelianVarietyImpl.Complex.specInProof_10 (u (z + x)).toMul = Affine.specInProof_6
      (productMap w (e₀.symm (k x))).toRingHom ≫
        AbelianVarietyImpl.Complex.specInProof_10 ((AbelianVarietyImpl.Complex.specOverInProof includeLeft ≫ κ) *
          (AbelianVarietyImpl.Complex.specOverInProof includeRight ≫ C.θ)) := k1Impl.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, e3Impl, AbelianVarietyImpl.Complex.specOverIdentity_3]; rfl
    obtain ⟨q1Impl, q2Impl⟩ :=
      topLeAffine (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (derivationMvPolynomial b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← aevalEqOptionEquivLeft.self_of_nhds, add_zero]; exact hz) s
    have tendstoGtAtTop_2 : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(tendstoGtAtTop_2.eventually (aevalEqOptionEquivLeft.and q1Impl)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ q2Impl)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((tendstoGtAtTop_2.eventually aevalEqOptionEquivLeft).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (sectionValueImpl · W s) hx
  exact ⟨u, u1, primrecGtUnpair, wittVector, key⟩

end ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

end

section
open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.TorusAlgebraization
namespace ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediateFieldAlgebraicClosure_2}
  {e : algebraicClosureInProof →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (FinInProof (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × FinInProof (Fin g))}

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj in
theorem existsSpec_2 {F k G J : Type} [Field F] [Field k] [IsAlgClosed k]
    [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : InjClosedMvPolynomialFromSpecData x) (ρ : subgroupRingAut_3 (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : ExplicitBoundsCondition_15
      (RingHom.id k) x) :
    ∃ (A : IrredInlCondition F) (c : OverSpecOpensFromSpecData A.X J) (Θ : AdditiveOverSpecCarrier_2 A i ≃+ G), ∀ P,
      c.PrimeValCondition P.specInProof_2 (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → subgroupRingAut_3 (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have smImpl : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have lieLeNorm : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := smImpl (f g.symm) a
    obtain ⟨v, -, hvImpl⟩ := smImpl (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← hvImpl]
    exact (g.apply_symm_apply _).symm.trans this
  have mvPolynomialInProof_9 : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := smImpl (f g) (ρ (f g.symm) a)
      rwa [lieLeNorm] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ :=
    evalIdentity_183 (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := isIntegralLocallyOfFiniteType_2 X X
  obtain ⟨_, _⟩ := isIntegralLocallyOfFiniteType_2 (X ⊗ X) X
  have aevalEqZero : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      IsClosedIsOpenCondition_2 ((·.left) '' (Set.univ : Set (overSpec_4 i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact rangeGt_2 _ T
  have ackMembershipLeCard := algebraMapInProof_62 (k := F) law fun g a =>
    ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact mvPolynomialInProof_9 g a.1
    · exact mvPolynomialInProof_9 g a.2, by
    simpa only [← map_sub] using (mvPolynomialInProof_9 g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := existsSpecDefault c (aevalEqZero (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (topLeOverSpec h₁ ![fst X X, snd X X] ackMembershipLeCard P.1).imp fun _ a => a.imp fun _ b =>
        ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l =>
      IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := smImpl (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ :=
      OverSpecOpensFromSpecData.PrimeValCondition.sizeBound c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.iffChartSmulApply.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := liftEqAdd_2 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => fEqG_6 (aevalEqZero X) fun P _ => e P) fun f g e =>
      fEqG_6 (aevalEqZero _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem surjectiveEqSpec {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : NormedAddCommGroupNormedSpaceAddData_2 (RingHom.id ℂ) Λ X) :
    ∃ (A : IrredInlCondition ℂ) (c : OverSpecOpensFromSpecData A.X J) (u : E →+ AdditiveOverSpecCarrier_2 A (RingHom.id ℂ)),
      Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.PrimeValCondition (u z).specInProof_2 (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ :=
    existsSpec_2 (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.yIdentity_16 hy fun p d hp k => H p fun a c =>
        (evalIdentity_60 hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, k1Impl⟩, b, d, k2Impl⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.nNeEval ⟨_, c, k1Impl⟩ ⟨_, d, k2Impl⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, p3Impl⟩ := h.bGt (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := p3Impl fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.iffChartSmulApply.2 ⟨Units.mk0 d d0, e⟩

theorem discreteTopologyOfIsOpenSingleton (h : IsSymmPosDefCondition Ω) (k : ∀ a, explicitBounds_3 Ω a ∈ Λ ↔
    a ∈ addSubgroupInProof_14 g) : DiscreteTopologySubmoduleCondition Λ := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by
        simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := addSubgroupIff_9.1 ((k a).1 hz)
    have e' : ‖explicitBounds_2 l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (addSubgroupIff_9.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [explicitBounds_2, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [explicitBounds_2, Pi.single_apply]⟩

open CategoryTheory in
theorem existsIdealWittVector (h : IsSymmPosDefCondition Ω) (σ : RingAut ℂ) :
    ∃ Λ G, MatrixRingAutAddSubgroupQuotientData Ω σ Λ (addSubgroupInProof_14 g) G := by
  obtain ⟨Λ, k, idealInProof_2⟩ := addSubgroupIff_6 h
  obtain ⟨A, c, u₀, u1, rfl, wittVector⟩ := surjectiveEqSpec idealInProof_2
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  obtain ⟨n, ⟨C⟩⟩ := exists_etaleChart_2 A
  obtain ⟨u, hu, k1Impl, k2Impl, k3⟩ := topLeSpec_2 C (σ : ℂ →+* ℂ)
  let m := AdditiveOverSpecCarrier_2.toFunAdditive A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := injectiveInProof_10 A _ rfl
  have prodEqMul : Function.Surjective m := fun Q =>
    ⟨AdditiveOverSpecCarrier_2.toFunAdditive A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q,
      AdditiveOverSpecCarrier_2.ext (by
      change specInProof_4 _ ≫ specInProof_4 _ ≫ Q.specInProof_2 = Q.specInProof_2
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (surjectiveNsmulAddMonoidHom_2 hu k1Impl k2Impl two_ne_zero).2
    have b := (surjectiveNsmulAddMonoidHom_2 (u := m.comp u₀) (prodEqMul.comp u1)
      (km ▸ (discreteTopologyOfIsOpenSingleton h k).1)
      (km ▸ (discreteTopologyOfIsOpenSingleton h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : FinInProof (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨k1Impl, k2Impl⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((prodEqMul.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.factorialBound_3 (u x).specInProof_2
  refine ⟨fun z b => sectionValueImpl (u z).specInProof_2 (c.U j) (c.t j b), ?_⟩
  filter_upwards [(k3 x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (k3 z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).specInProof_2 = specInProof_4 (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).specInProof_2 :=
    congrArg AdditiveOverSpecCarrier_2.specInProof_2 e
  have := (e' ▸ (wittVector (P a)).map c (σ : ℂ →+* ℂ)).chartImpl c j
  rw [h.subalgebraOpensEqExp, ← hP]
  generalize expInProof_3 _ = t
  refine ⟨σ t * σ (expInProof_24 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

end

end
