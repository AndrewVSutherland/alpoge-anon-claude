import P.SpecialClosureComplexity.HilbertFunctionBounds.TopCondition
import P.SpecialClosureComplexity.HilbertFunctionBounds.MatroidMatroid
import P.SpecialClosureComplexity.AuxiliaryModularForms.EvalRenameAlgebraicClosure
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition
open MvPolynomial hiding funext
open Matrix Complex PureShimura.Z.subringInProof PureShimura.GaloisActionOnPoints.K
open PureShimura.L (idealIdentity idealIdentityIdentity_2 lieInProof_3 lieInProof_6 canonicalHeights mulIdentity_4)
open PureShimura.AdelicGaloisAction (subMembershipLePow arithmeticActionIdentity_2 expSym_5 expSym_3 expSymIffCastRingHom)
open PureShimura.AutomorphicForms (BasisAevalIdentityCondition StarCastGtCondition)
open PureShimura.AutomorphicForms.P (subalgebraInProof_6 arithmeticActionIdentity arithmeticActionEqEval)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.GaloisActionOnPoints (idealInProof)
open SiegelModularVarieties.F (isHomogeneousIdentity totalDegreeEqAeval)
variable {D : Dt} {Γ Γ' : Subgroup (memPts D.n)} {M N k j : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {g g' : FlipCondition D.n ℝ} {β γ δ : memPts D.n}
  {x y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {B : Set (MatrixMvPolynomialCondition D.n ℝ)}

theorem grImpl (D : Dt) (Γ : Subgroup (memPts D.n)) : submoduleCompletion (finiteDimensionalAdjoin D Γ) :=
  ⟨fun c => ⟨(subalgebraInProof_6 D).algebraMap_mem c, fun _ _ _ _ => by rw [pow_zero, one_mul]⟩,
    fun k => ⟨(subalgebraInProof_6 D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩,
    fun k f a g b => ⟨(subalgebraInProof_6 D).add_mem a.1 b.1, fun γ c y m => by rw [Pi.add_apply, Pi.add_apply, a.2 γ c y m, b.2 γ c y m, mul_add]⟩,
    fun j k f a g b => ⟨(subalgebraInProof_6 D).mul_mem a.1 b.1, fun γ c y m => by
      rw [Pi.mul_apply, Pi.mul_apply, a.2 γ c y m, b.2 γ c y m]; ring⟩⟩
theorem baseSubMembershipSubset (h : Γ ≤ Γ') : finiteDimensionalAdjoin D Γ' k ⊆ finiteDimensionalAdjoin D Γ k := fun f a => ⟨a.1, fun γ c => a.2 γ (h c)⟩
theorem existsSubMembership {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) : ∃ k₀, SubmoduleCompletionMinpolyIdentity D.X θ 𝒯 (finiteDimensionalAdjoin D (D.subMembership M)) k₀ :=
  h.full.imp fun k a => ⟨grImpl _ _, ⟨h.model, a.1, fun i => by
    have := (a.2 1 fun y => θ y i).2 ⟨_, isHomogeneous_X ℂ i, fun y _ => (eval_X _).symm⟩
    rw [mul_one] at this
    exact this⟩, fun j f b => (a.2 j f).1 b⟩
theorem mulEqZeroImp (h : D.MvPolynomialEvalCondition_6 B) (n : B.Nonempty) : MvPolynomialIsHomogeneousCondition_14 (finiteDimensionalAdjoin D Γ) B := ⟨n, fun _ _ f a g b => h f g a.1.1 b.1.1⟩
theorem xMembership (h : y ∈ B) : y ∈ fixedFieldMemIcc Γ B := ⟨1, one_mem _, y, h, (arithmeticActionEqEval y).symm⟩
theorem yMemSubmoduleSubmodule_2 (h : y ∈ D.X) : y ∈ D.submoduleSubmodule U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem valueEqZero_335 (h : f ∈ finiteDimensionalAdjoin D Γ k) (b : B ⊆ D.X) (z : ∀ y ∈ B, f y = 0) : ∀ y ∈ fixedFieldMemIcc Γ B, f y = 0 := by
  rintro _ ⟨γ, a, y, m, rfl⟩
  rw [h.2 γ a y (b m), z y m, mul_zero]
theorem valuationLePow_9 (h : γ ∈ D.subMembership M) : γ ∈ D.subMembership 1 := subMembershipLePow (one_dvd M) h
theorem mulMemSubMembership (b : β ∈ D.subMembership N) (h : γ ∈ D.subMembership M) : β * γ * β⁻¹ ∈ D.subMembership M :=
  (subMembershipIff (mul_mem (valuationLePow_9 b) (valuationLePow_9 h)) (valuationLePow_9 b)).2 (by simpa only [mul_one, Units.val_mul] using expSym_5 (expSym_3 (A := β.1)) (zModEqOne h))
theorem invMulEqOneSubtypeEq (h : γ ∈ D.subMembership 3) (h' : δ ∈ D.subMembership 3) (m : y ∈ D.X) (e : arithmeticAction γ y = arithmeticAction δ y) : γ = δ :=
  inv_mul_eq_one.1 (congrArg Subtype.val (AutomorphicForms.P.vEqAlgebraicIndependent canonicalHeights dvd_rfl m ⟨γ⁻¹ * δ, mul_mem (inv_mem h) h'⟩
    (by rw [arithmeticActionIdentity, ← e, arithmeticActionIdentity_2])))
theorem effectiveFaltingsIffRoot (M0 : 0 < M) (h : D.subMembership M ≤ Γ) (h' : Γ' ≤ D.subMembership N) : ∃ (Q : Type) (_ : Fintype Q) (r : Q → memPts D.n),
    (∀ q, r q ∈ Γ') ∧ (∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) ∧ ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q' := by
  haveI : NeZero M := ⟨M0.ne'⟩
  have k : ∀ q q' : Γ' ⧸ Γ.subgroupOf Γ', q.out.1⁻¹ * q'.out.1⁻¹⁻¹ ∈ Γ → q = q' := fun q q' a => by
    rw [inv_inv] at a
    exact q.out_eq'.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 a)).trans q'.out_eq')
  haveI := Finite.of_injective (fun q : Γ' ⧸ Γ.subgroupOf Γ' => (q.out.1⁻¹).1.map (Int.castRingHom (ZMod M))) fun q q' e =>
    k q q' (h ((subMembershipIff (h' (inv_mem q.out.2)) (h' (inv_mem q'.out.2))).2 (expSymIffCastRingHom.2 e)))
  refine ⟨_, Fintype.ofFinite _, fun q => q.out.1⁻¹, fun q => inv_mem q.out.2, fun γ c =>
    ⟨QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ'), ?_⟩, k⟩
  have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1
    (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ') : Γ' ⧸ Γ.subgroupOf Γ')).symm)
  rw [inv_inv] at this ⊢
  exact this
theorem subMembershipNeZero (boundedDegreePolynomial : SubringBaseCondition) (al : CharZeroFamCondition) (M0 : 0 < M) (M3Impl : 3 ∣ M) (h : D.SubSubmoduleCondition U x) (m : y ∈ D.X) (n : y ∉ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U x)) :
    ∃ j, ∃ f ∈ finiteDimensionalAdjoin D (D.subMembership M) j, (∀ z ∈ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U x), f z = 0) ∧ f y ≠ 0 := by
  obtain ⟨r, θ, 𝒯, b⟩ := boundedDegreePolynomial D M M0 M3Impl
  obtain ⟨K, G⟩ := existsSubMembership b
  obtain ⟨_, ⟨d, P, p, -, rfl⟩, a⟩ := (isClosedIffTop.1 (al D M _ θ 𝒯 M0 M3Impl b U x h).1.1).2 y m n
  exact ⟨_, _, starRingEndEqPadicAlgCl G.grImpl G.minpolyIdentity.2.2 p, a⟩
theorem mapDomainEqDegree (b : β ∈ D.subMembership N) (h : D.SubSubmoduleCondition U x) : ∃ U', D.SubSubmoduleCondition U' (arithmeticAction β x) ∧ arithmeticAction β '' D.submoduleSubmodule U x = D.submoduleSubmodule U' (arithmeticAction β x) := by
  have := L.injMatrix D D _ U x (subsemiringDep_4 b) h
  rw [show matrixInProof_4 (algebraMapIffMul β) *ᵥ x = arithmeticAction β x from arithmeticActionIdentity_13 β x, TorCondition.matrixEqArithmeticAction] at this
  exact ⟨_, this.1, this.2.1⟩

theorem algebraicIndependentGt (boundedDegreePolynomial : SubringBaseCondition) (al : CharZeroFamCondition) (k1Impl : SiegelModularVarieties.F.submoduleMatrix_9) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (addBound_3 : F.LieSubmoduleCondition) : BallAlgebraicIndependentCondition := by
  intro D M w r z Δ U x E h
  obtain ⟨-, M0, M3Impl, finsuppStrictBound, -⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := boundedDegreePolynomial D M M0 M3Impl
  obtain ⟨K, G⟩ := existsSubMembership b
  obtain ⟨s, d⟩ := al D M _ θ 𝒯 M0 M3Impl b U x h
  obtain ⟨c₀, n⟩ := Function.ne_iff.1 (b.model.ne x h.1)
  have aevalSubalgebraCoe : x ∈ D.submoduleSubmodule U x := yMemSubmoduleSubmodule_2 h.1
  obtain ⟨J, hJImpl⟩ := ((k1Impl _ _ (((k2Impl _ _ _ θ 𝒯 b.model).2 c₀).1 _ s ⟨x, xMembership aevalSubalgebraCoe, n⟩).1).1 _).1
    (d.symm.trans ((kroneckerMapEqTrace _ _ _ θ 𝒯 b.model).2 _ c₀ s ⟨x, xMembership aevalSubalgebraCoe, n⟩)).le
  have ir := (addBound_3 D U x h).2.2.2.2.2.2.2.1
  have mvPolynomialBound_3 : D.submoduleSubmodule U x ⊆ D.X := fun _ a => a.1
  generalize D.submoduleSubmodule U x = B at *
  generalize D.minpolyIdentity U x = e at *
  obtain ⟨ε, hε⟩ : ∃ ε : MatrixMvPolynomialCondition D.n ℝ → subalgebraInProof_6 D →ₐ[ℂ] ℂ, ∀ y f, ε y f = f.1 y :=
    ⟨fun y => (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (subalgebraInProof_6 D).val, fun _ _ => rfl⟩
  have pr : (⨅ y ∈ B, RingHom.ker (ε y)).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun a => one_ne_zero
    ((map_one _).symm.trans (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 a x) aevalSubalgebraCoe)), fun {f g} a => by
      simp only [Ideal.mem_iInf, RingHom.mem_ker, hε] at a ⊢
      exact ir _ _ f.2.1 g.2.1 a⟩
  obtain ⟨R, _, _, _, π, hπ⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (π : subalgebraInProof_6 D →ₐ[ℂ] R),
      ∀ f, π f = 0 ↔ ∀ y ∈ B, ε y f = 0 := ⟨_, _, Ideal.Quotient.isDomain _, _, Ideal.Quotient.mkₐ ℂ (⨅ y ∈ B, RingHom.ker (ε y)),
        fun f => Ideal.Quotient.eq_zero_iff_mem.trans (by simp only [Ideal.mem_iInf, RingHom.mem_ker])⟩
  have e1 : ∀ {σ : Type} (u : σ → subalgebraInProof_6 D) y P, ε y (aeval u P) = eval (fun i => (u i).1 y) P := fun u y P =>
    (comp_aeval_apply u (ε y) P).trans (congrArg (aeval · P) (funext fun i => hε y _))
  have e2 : ∀ {σ : Type} (u : σ → subalgebraInProof_6 D) P, aeval (π ∘ u) P = π (aeval u P) := fun u P => (comp_aeval_apply u π P).symm
  obtain ⟨I, hI⟩ := pEqZero_11 (π ∘ fun i => ⟨_, (E.isHomogeneousIdentity i).1⟩) (π ∘ fun i : Fin (e + 1) => ⟨_, b.differentiableAtGtTop (Fin.cons (α := fun _ => _) c₀ J i)⟩)
    finsuppStrictBound G.minpolyIdentity.2.1 (fun m P p a => by
      simp only [e2, hπ, e1] at a
      have q : ∀ u : Fin (e + 1) → ℂ, u 0 ≠ 0 → eval (fun i => u (Fin.succ i) / u 0) (aeval (Fin.cons 1 MvPolynomial.X) P :
          MvPolynomial (Fin e) ℂ) = (u 0)⁻¹ ^ m * eval u P := fun u n =>
        (comp_aeval_apply _ (aeval _) P).trans ((congrArg (aeval · P) (funext (Fin.cases
          ((map_one _).trans (inv_mul_cancel₀ n).symm) fun i => (aeval_X _ i).trans (div_eq_inv_mul _ _)))).trans (aevalEqPolynomial_2 p _ u))
      have z := hJImpl (aeval (Fin.cons 1 MvPolynomial.X) P) (by
        rintro _ ⟨y, ⟨m, n⟩, rfl⟩
        exact (eval_rename _ _ _).trans ((q (fun i => θ y (Fin.cons (α := fun _ => _) c₀ J i)) n).trans (mul_eq_zero_of_right _
          (valueEqZero_335 (starRingEndEqPadicAlgCl G.grImpl (fun i => G.minpolyIdentity.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) p) mvPolynomialBound_3 a y m))))
      refine (mul_eq_zero.1 (MvPolynomial.funext fun u => ?_ : MvPolynomial.X 0 * P = 0)).resolve_left (X_ne_zero _)
      rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
      exact fun n => (mul_eq_zero.1 ((q u n).symm.trans (by rw [z, map_zero]))).resolve_left (pow_ne_zero _ (inv_ne_zero n)))
    fun i => by
      obtain ⟨P, p1, p2, p3Impl⟩ := E.int M K _ M0 (mul_comm K w ▸ finrankEqSubmodule G.grImpl (G.minpolyIdentity.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) w)
      refine ⟨P, p1, fun m => (p2 m).1, ?_⟩
      rw [Function.comp_apply, ← map_pow, show (aeval (π ∘ _)).toRingHom = π.toRingHom.comp (aeval _).toRingHom from
        RingHom.ext (e2 _)]
      refine (Polynomial.hom_eval₂ P _ π.toRingHom _).symm.trans ((hπ _).2 fun y m =>
        (Polynomial.hom_eval₂ P _ (ε y).toRingHom _).trans (Eq.trans ?_ (p3Impl y (mvPolynomialBound_3 m))))
      exact congrArg₂ (P.eval₂ · ·) (RingHom.ext (e1 _ y)) (hε y _)
  exact ⟨I, fun m P p a => hI m P p ((e2 (fun i => ⟨_, (E.isHomogeneousIdentity (I i)).1⟩) P).trans ((hπ _).2 fun y m => (e1 _ y P).trans (a y m)))⟩

variable (cn : BasisAevalIdentityCondition)
include cn
theorem idealEqCastGt_2 (a : StarCastGtCondition D g) (a' : StarCastGtCondition D g') (c : γ ∈ D.subMembership N) (e : g * idealIdentity ℝ γ = idealIdentity ℝ δ * g')
    (h : ∀ y ∈ D.X, f (arithmeticAction δ y) = D.castGt (δ.1.map Int.cast) y ^ k * f y) (m : y ∈ D.X) :
    idealInProof D g k f (arithmeticAction γ y) = D.castGt (γ.1.map Int.cast) y ^ k * idealInProof D g' k f y := by
  have z : ∀ γ : memPts D.n, (idealIdentity ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => A.map ofRealHom) e
  simp only [Matrix.map_mul] at e0
  have e1 := ((castGtDistinct cn (idealIdentity_7 cn c) m).2 _).symm.trans ((congrArg (D.castGt · y) e0).trans ((castGtDistinct cn a' m).2 _))
  have e2 : D.castGt (g.map ofReal) (arithmeticAction γ y) * D.castGt (γ.1.map Int.cast) y =
      D.castGt (δ.1.map Int.cast) (g' *ᵥ y) * D.castGt (g'.map ofReal) y := by rw [← z, ← z]; exact e1
  have e3Impl : g *ᵥ arithmeticAction γ y = arithmeticAction δ (g' *ᵥ y) :=
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm)
  unfold idealInProof
  rw [e3Impl, h _ (a'.2 y m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (castGtDistinct cn a (addSubgroupMembership c m)).1)
    (pow_ne_zero _ (castGtDistinct cn a' m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem mulNeZero_3 (a : StarCastGtCondition D g) (m : y ∈ D.X) : idealInProof D g k f y = 0 ↔ f (g *ᵥ y) = 0 :=
  div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (castGtDistinct cn a m).1))
theorem matrixOfReal (ch : MonodromyFramework.BasisDifferentiableCondition) : SubmoduleCompletionBaseCondition := fun D => ⟨grImpl D, fun M κ _ θ 𝒯 => existsSubMembership, fun α Γ Γ' k f i _ l h a => by
  obtain ⟨c, -⟩ := ch D
  rw [show InvariantKernel.matrixInProof_8 α = (matrixInProof_4 α).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine ⟨idealMembership_4 cn lieInProof_3 lieInProof_6 c (comapIdentity_6 i) a.1, fun γ b y m => ?_⟩
  obtain ⟨δ, d, e⟩ := h γ b
  exact idealEqCastGt_2 cn (comapIdentity_6 i) (comapIdentity_6 i) (l b) (show matrixInProof_4 α * _ = _ * matrixInProof_4 α by
    rw [← matrixEqArithmeticAction, ← matrixEqArithmeticAction, ← mulIdentity_4, ← mulIdentity_4]; exact congrArg matrixInProof_4 e.symm) (a.2 δ d) m⟩
variable (c : MatrixIsOpenConvexIsConnectedData D)
include c
theorem idealMemSubMembership (b : β ∈ D.subMembership N) (h : f ∈ finiteDimensionalAdjoin D (D.subMembership M) k) : idealInProof D (idealIdentity ℝ β) k f ∈ finiteDimensionalAdjoin D (D.subMembership M) k :=
  ⟨idealMembership_4 cn lieInProof_3 lieInProof_6 c (idealIdentity_7 cn b) h.1, fun γ a y m => idealEqCastGt_2 cn (idealIdentity_7 cn b) (idealIdentity_7 cn b) a
    (by rw [← idealIdentityIdentity_2, ← idealIdentityIdentity_2, inv_mul_cancel_right]) (h.2 _ (mulMemSubMembership b a)) m⟩
theorem trace {Q : Type} [Fintype Q] {r : Q → memPts D.n} (l : Γ' ≤ D.subMembership N) (r1 : ∀ q, r q ∈ Γ')
    (r2 : ∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) (addBound : ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q') (h : f ∈ finiteDimensionalAdjoin D Γ k) :
    (fun y => ∑ q, idealInProof D (idealIdentity ℝ (r q)) k f y) ∈ finiteDimensionalAdjoin D Γ' k := by
  refine ⟨AutomorphicForms.P.sumIdentity_5 _ fun q => idealMembership_4 cn lieInProof_3 lieInProof_6 c (idealIdentity_7 cn (l (r1 q))) h.1, fun γ a y m => ?_⟩
  choose π hπ using fun q => r2 _ (mul_mem (r1 q) a)
  have inj : Function.Injective π := fun q q' e => addBound q q' (by
    convert mul_mem (hπ q) (inv_mem (hπ q')) using 1
    rw [e]; group)
  beta_reduce
  rw [Finset.mul_sum]
  exact Fintype.sum_bijective π (Finite.injective_iff_bijective.1 inj) _ _ fun q => idealEqCastGt_2 cn (idealIdentity_7 cn (l (r1 q)))
    (idealIdentity_7 cn (l (r1 _))) (l a) (by rw [← idealIdentityIdentity_2, ← idealIdentityIdentity_2, inv_mul_cancel_right]) (h.2 _ (hπ q)) m
omit c

theorem addMemArithmeticAction (ch : MonodromyFramework.BasisDifferentiableCondition) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition) (boundedDegreePolynomial : SubringBaseCondition) : ∀ (D : Dt) Γ Γ' M B Z y₀ (s : Finset (memPts D.n)), MatrixZModCondition D Γ M → MatrixZModCondition D Γ' M →
    B ⊆ D.X → MvPolynomialIsHomogeneousCondition_14 (finiteDimensionalAdjoin D (D.subMembership M)) B → y₀ ∈ B → AdelicGaloisAction.submoduleResidueField D M Z → fixedFieldMemIcc Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ arithmeticAction a y₀ ∉ Z) →
    (∀ γ ∈ Γ', arithmeticAction γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, heightLeFinrank_4 (finiteDimensionalAdjoin D Γ' (k + C)) B m →
      heightLeFinrank_4 (finiteDimensionalAdjoin D Γ k) (⋃ a ∈ s, arithmeticAction a '' B) (s.card * m) := by
  rintro D Γ Γ' M B Z y₀ s ⟨M0, M3Impl, l1, l2Impl⟩ ⟨-, -, -, expLeNorm⟩ mvPolynomialBound_3 ir y0Impl cl inv hs evalEqFderiv
  classical
  obtain ⟨c, -⟩ := ch D
  obtain ⟨Q, _, r, r1, r2, addBound⟩ := effectiveFaltingsIffRoot M0 l1 expLeNorm
  obtain ⟨p1, p2, p3Impl⟩ := psImpl D Γ fun _ a => valuationLePow_9 (l2Impl a)
  obtain ⟨_, θ, 𝒯, b⟩ := boundedDegreePolynomial D 3 three_pos dvd_rfl
  obtain ⟨K, G⟩ := existsSubMembership b
  have gMemIdeal := fun q => addSubgroupMembership (expLeNorm (r1 q)) (mvPolynomialBound_3 y0Impl)
  have aevalMemSubmodule := fun q => idealIdentity_7 cn (expLeNorm (r1 q))
  have existsEqNegOfNatSmul : ∀ γ ∈ Γ, ∀ y, arithmeticAction γ y ∈ Z → y ∈ Z := fun γ a y m => inv.le ⟨γ⁻¹, inv_mem a, _, m, (arithmeticActionIdentity_2 γ y).symm⟩
  obtain ⟨p, hp⟩ : ∃ p : Q → Prop, ∀ q, p q ↔ ¬ arithmeticAction (r q) '' B ⊆ Z := ⟨_, fun _ => Iff.rfl⟩
  choose a a1 a2 using fun q : {q // p q} => (evalEqFderiv _ (r1 q)).resolve_left ((hp _).1 q.2)
  have cd : Fintype.card {q // p q} ≤ s.card := Finset.card_le_card_of_injOn a (fun q _ => a1 q)
    fun q _ q' _ e => Subtype.ext (addBound _ _ (by
      convert mul_mem (a2 q) (inv_mem (a2 q')) using 1
      rw [e]; group))
  have mvPolynomialInProof : ∀ i : {q // p q}, ∃ j, 0 < j ∧ ∃ χ ∈ finiteDimensionalAdjoin D Γ j, (∀ y ∈ Z, χ y = 0) ∧ χ (arithmeticAction (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (arithmeticAction (r q) y₀) = 0 := fun i => by
    obtain ⟨f, f1, f2, f3Impl⟩ := (isClosedIffTop.1 ((p2 Z).2 ⟨cl.1, inv⟩)).2 _ (gMemIdeal i) fun m => (hs _ (a1 i)).2
      (existsEqNegOfNatSmul _ (a2 i) _ (by rwa [← arithmeticActionIdentity, inv_mul_cancel_right]))
    obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := p3Impl _ (gMemIdeal i) ((fun q => arithmeticAction (r q) y₀) '' {q | q ≠ i.1}) (Set.image_subset_iff.2 fun q _ => gMemIdeal q)
      (Set.toFinite _) (by
        rintro ⟨γ, u, _, ⟨q, v, rfl⟩, e⟩
        refine v (addBound _ _ ?_).symm
        rwa [invMulEqOneSubtypeEq (expLeNorm (r1 i)) (mul_mem (l2Impl u) (expLeNorm (r1 q))) (mvPolynomialBound_3 y0Impl) (e.trans (arithmeticActionIdentity _ _ _).symm), mul_inv_cancel_right])
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (b.model.ne _ (gMemIdeal i))
    exact ⟨_, Nat.add_pos_right _ G.minpolyIdentity.2.1, _, mul (grImpl D Γ) (mul (grImpl D Γ) ⟨p1 f1, f1.choose_spec.2.1⟩ ⟨p1 g1, g1.choose_spec.2.1⟩
      rfl) (baseSubMembershipSubset l2Impl (G.minpolyIdentity.2.2 t)) rfl, fun y m => by rw [f2 y m, zero_mul, zero_mul], mul_ne_zero (mul_ne_zero f3Impl g2) ht,
      fun q v => by rw [continuousLinearMapInProof _ ⟨q, v, rfl⟩, mul_zero, zero_mul]⟩
  choose j j0Impl χ₀ b1Impl b2Impl b3Impl b4Impl using mvPolynomialInProof
  have k1Impl : ∀ i : {q // p q}, ∃ χ ∈ finiteDimensionalAdjoin D Γ (∏ i, j i), (∀ y ∈ Z, χ y = 0) ∧ χ (arithmeticAction (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (arithmeticAction (r q) y₀) = 0 := fun i => by
    have := (Finset.prod_pos fun l (_ : l ∈ Finset.univ.erase i) => j0Impl l).ne'
    exact ⟨_, Finset.mul_prod_erase _ j (Finset.mem_univ i) ▸ finrankEqSubmodule (grImpl D Γ) (b1Impl i) _, fun y m => by rw [b2Impl i y m, zero_pow this],
      pow_ne_zero _ (b3Impl i), fun q v => by rw [b4Impl i q v, zero_pow this]⟩
  generalize ∏ i, j i = C at k1Impl
  choose χ c1 c2 c3Impl ofNatCond using k1Impl
  refine ⟨C, fun k m h f hf => ?_⟩
  obtain ⟨u, u0, hu⟩ := sumDistinct_2 h _ (fun i t => trace cn c expLeNorm r1 r2 addBound (mul (grImpl D Γ) (hf t) (c1 i) rfl))
    ((Nat.lt_succ_of_le (Nat.mul_le_mul_right m cd)).trans_eq (Fintype.card_fin _).symm)
  have hF := gramEqDet (grImpl D Γ) Finset.univ u fun t _ => hf t
  refine ⟨u, u0, fun x m => ?_⟩
  obtain ⟨a₀, m0, y', m', rfl⟩ := Set.mem_iUnion₂.1 m
  obtain ⟨q₀, hq⟩ := r2 a₀ (hs _ m0).1
  have e := hF.2 _ hq _ (addSubgroupMembership (expLeNorm (r1 q₀)) (mvPolynomialBound_3 m'))
  rw [← arithmeticActionIdentity, inv_mul_cancel_right] at e
  refine e.trans (mul_eq_zero_of_right _ ((mulNeZero_3 cn (aevalMemSubmodule q₀) (mvPolynomialBound_3 m')).1 ((ir.2 _ _ _ (det (grImpl D _) fun i q : {q // p q} =>
    idealMemSubMembership cn c (expLeNorm (r1 q)) (baseSubMembershipSubset l1 (c1 i))) _ (idealMemSubMembership cn c (expLeNorm (r1 q₀)) (baseSubMembershipSubset l1 hF)) fun y m => mul_eq_zero.2
      (or_iff_not_imp_left.2 fun d => ?_)).resolve_left (fun z => ?_) y' m')))
  · exact congrFun (eq_zero_of_mulVec_eq_zero d (v := fun q => idealInProof D (idealIdentity ℝ (r q)) k (fun y => ∑ t, u t * f t y) y)
      (funext fun i => (Fintype.sum_of_injective _ Subtype.val_injective _ (fun q => idealInProof D (idealIdentity ℝ (r q)) C (χ i) y *
        idealInProof D (idealIdentity ℝ (r q)) k (fun y => ∑ t, u t * f t y) y) (fun q v => mul_eq_zero_of_left ((mulNeZero_3 cn (aevalMemSubmodule q) (mvPolynomialBound_3 m)).2
          (c2 i _ (by_contra fun n => v ⟨⟨q, (hp q).2 fun x => n (x ⟨y, m, rfl⟩)⟩, rfl⟩))) _) fun _ => rfl).trans (Eq.trans (by
            simp only [idealInProof, Finset.mul_sum, Finset.sum_div]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => by ring) (hu i y m))))
      ⟨q₀, (hp _).2 fun x => (hs _ m0).2 (inv.le ⟨_, hq, _, x ⟨y₀, y0Impl, rfl⟩, by rw [← arithmeticActionIdentity, inv_mul_cancel_right]⟩)⟩
  · have := z y₀ y0Impl
    rw [show (of fun i q : {q // p q} => idealInProof D (idealIdentity ℝ (r q)) C (χ i) y₀) = diagonal fun i =>
      idealInProof D (idealIdentity ℝ (r i.1)) C (χ i) y₀ from Matrix.ext fun i q => (eq_or_ne i q).elim (fun e => by rw [e, diagonal_apply_eq]; rfl)
        fun e => ((mulNeZero_3 cn (aevalMemSubmodule q) (mvPolynomialBound_3 y0Impl)).2 (ofNatCond i q (Subtype.val_injective.ne e.symm))).trans (diagonal_apply_ne _ e).symm,
      det_diagonal] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => mt (mulNeZero_3 cn (aevalMemSubmodule i.1) (mvPolynomialBound_3 y0Impl)).1 (c3Impl i)) this
theorem canonicalHeights_10 (ch : MonodromyFramework.BasisDifferentiableCondition) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition) (boundedDegreePolynomial : SubringBaseCondition) : FinrankAddSubgroupCondition := fun D Γ Γ' M B Z y₀ s l l' _ mvPolynomialBound_3 ir y0Impl cl inv hs n0 evalEqFderiv => by
  obtain ⟨a, a1, a2⟩ := (evalEqFderiv 1 (one_mem _)).resolve_left fun x => n0 (x ⟨y₀, y0Impl, arithmeticActionEqEval y₀⟩)
  rw [one_mul] at a2
  refine (addMemArithmeticAction cn ch psImpl boundedDegreePolynomial D Γ Γ' M B Z y₀ s l l' mvPolynomialBound_3 ir y0Impl cl inv hs evalEqFderiv).imp fun C h k m b f hf =>
    (h k m b f hf).imp fun u e => ⟨e.1, fun y n => ?_⟩
  have := (gramEqDet (grImpl D Γ) Finset.univ u fun t _ => hf t).2 _ a2 _ (addSubgroupMembership (l'.2.2.2 (hs a a1).1) (mvPolynomialBound_3 n))
  rw [arithmeticActionIdentity_2] at this
  exact this.trans (mul_eq_zero_of_right _ (e.2 _ (Set.mem_biUnion a1 ⟨y, n, rfl⟩)))

end PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition
