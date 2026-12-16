import P.EffectiveAbelianVarieties.AnalyticCones.RangeEqIdeal
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

namespace AllData.hSubmoduleZModEqLeAddLeft

open AlgebraicNumberSetting Filter Topology CategoryTheory AlgebraicGeometry MulLeProductMapTheory OpenPartialHomeomorphClosedPointTheory MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : snocLast} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} {A : OverSpecGrpGaloisData F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure OpensDifferentiableAtToMulData (u : E → Pt A σ) : Prop where
  zero : u 0 = 0
  differentiableAtGtTop : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).xIdentity_2 ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z => ev (u z).xIdentity_2 V s) 0

theorem mapZeroMemNhds {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ Pt A σ}
    (h : OpensSurjSurjectiveData t u) : OpensDifferentiableAtToMulData u :=
  ⟨u.map_zero, fun W s hs => have := (h.differentiableAtGtTop W s).1.mem_nhds hs
    ⟨this, (h.differentiableAtGtTop W s).2.differentiableAt this⟩⟩

theorem OpensDifferentiableAtToMulData.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E → Pt A σ}
    (h : OpensDifferentiableAtToMulData u) (L : E' →L[ℂ] E) : OpensDifferentiableAtToMulData fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.differentiableAtGtTop W s hs).1,
      DifferentiableAt.comp (g := fun z => ev (u z).xIdentity_2 W s) 0 (L.map_zero ▸ (h.differentiableAtGtTop W s hs).2)
        L.differentiableAt⟩⟩

namespace Et

variable (C : Et A n)

noncomputable def t (l : Fin n) : C.S := algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def s (l : Fin n) : Γ(A.X.left, C.U) := (C.sec (C.t l)).choose

theorem renameEqAeval {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    ev (aevalIdentity_2 w ≫ natDegreeEqQ C.θ) C.U (C.s l) = w (C.t l) :=
  ((depEqEval C.le w).2 _).trans (congrArg w (C.sec (C.t l)).choose_spec)

theorem ackMembershipEqExp {R : Type} [CommRing R] [Algebra F R] :
    (1 : overSpec_2 F R ⟶ A.X) = algebraicIndependentEqZero ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [computableGt_17, Category.assoc, ← C.one, MonObj.comp_one]

theorem affineIdentity_4 (σ : F →+* ℂ) : (0 : Pt A σ).xIdentity_2 = aevalIdentity_2 (σ.comp C.o.toRingHom) ≫ natDegreeEqQ C.θ :=
  letI := σ.toAlgebra
  congrArg natDegreeEqQ C.ackMembershipEqExp

theorem xIdentityIffAevalIdentity : ⊤ ≤ (0 : Pt A σ).xIdentity_2 ⁻¹ᵁ V ↔ ⊤ ≤ (aevalIdentity_2 C.o.toRingHom ≫ natDegreeEqQ C.θ) ⁻¹ᵁ V := by
  rw [C.affineIdentity_4]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := notIsUnitConstantCoeff _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [aevalIdentityIdentity_19, Category.assoc] using (depEqEval h σ).1

theorem toRingHomIdentity_5 {u : E → Pt A σ} (h : OpensDifferentiableAtToMulData u) : ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0, (u x).xIdentity_2 = aevalIdentity_2 (Z x) ≫ natDegreeEqQ C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).xIdentity_2 ⁻¹ᵁ C.U → (u x).xIdentity_2 = aevalIdentity_2 w ≫ natDegreeEqQ C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).xIdentity_2 ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ := idealBound_2 (natDegreeEqQ C.θ) (u x).xIdentity_2 (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := algebraMapIdentity_62 C.θ (P := (u x).hom) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).xIdentity_2 ⁻¹ᵁ C.U := h.zero ▸ C.affineIdentity_4 σ ▸ (depEqEval C.le _).1
  have h3 := (h.differentiableAtGtTop _ 0 h0).1.mono h2
  refine ⟨Z, wIdentity_12 (natDegreeEqQ C.θ) ((h2 0 h0).symm.trans (h.zero ▸ C.affineIdentity_4 σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.differentiableAtGtTop _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (depEqEval C.le _).2])

theorem arithmeticEqMvPolynomial {I : Type} [Fintype I] (h0 : ⊤ ≤ (aevalIdentity_2 C.o.toRingHom ≫ natDegreeEqQ C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → Pt A σ), OpensDifferentiableAtToMulData u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => ev (u z).xIdentity_2 C.U (C.s l)) L 0 ∧
        HasFDerivAt (fun z i => ev (u z).xIdentity_2 V (t i)) M 0 ∧ ∀ v, M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => ringHomBound_2 (fun a => algebraMapGt_14 (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, z1Impl, z2Impl, powMemAddSubmonoid⟩ := C.toRingHomIdentity_5 h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((z2Impl (C.t l)).hasFDerivAt).congr_of_eventuallyEq
    (powMemAddSubmonoid.mono fun x hx => by simp only [hx, renameEqAeval]), hasFDerivAt_pi.2 fun i =>
    ((topLeAevalIdentity _ z2Impl (by simpa only [z0, aevalIdentityIdentity_19, Category.assoc] using (depEqEval h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (powMemAddSubmonoid.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 z1Impl z2Impl, mulVec, dotProduct, Et.t]

theorem hasFDerivAtIdentity (σ : F →+* ℂ) : ∃ u : (Fin n → ℂ) →+ Pt A σ, OpensSurjSurjectiveData C.s u ∧ DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ Pt A σ)
      (L : E →L[ℂ] Fin n → ℂ), OpensDifferentiableAtToMulData w → HasFDerivAt (fun z l => ev (w z).xIdentity_2 C.U (C.s l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, zMod_11⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = algebraicIndependentEqZero o ≫ C.θ := zMod_11 ▸ C.ackMembershipEqExp
  obtain ⟨e₀, a1, a2, a3⟩ := sourceMembership_2 (n := n) o
  have b0Impl : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have b1Impl : e₀.symm 0 = o := by rw [← b0Impl, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3Impl⟩ : ∃ e : OpenPartialHomeomorph (overSpec_2 F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (algebraicIndependentEqZero w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = algebraicIndependentEqZero (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (isOpenEmbeddingGt C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (isOpenEmbeddingGt C.θ), fun _ => rfl⟩
  have analyticAtGtPolynomial : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : overSpec_2 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      algebraicIndependentEqZero (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (algebraicIndependentEqZero (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hZImpl h1
    obtain ⟨f, g, k, h0, -, h2⟩ := detLog C.θ h (congrArg natDegreeEqQ (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((hZImpl (g (C.t l))).div ((hZImpl f).pow (k (C.t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.t l)))).congr ?_
    filter_upwards [(hZImpl f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : CommGroupTopologicalSpaceOpenData e := ⟨e1, by rw [ho, e2, b0Impl], by
    simp only [e3Impl, mulEqProductMap]
    refine analyticAtGtPolynomial _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← mulEqProductMap, Prod.fst_zero, Prod.snd_zero, b1Impl, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := existsValuationSubringAlgebraMap_2 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := OpenPartialHomeomorphClosedPointTheory.rangeEqIdeal A
  obtain ⟨u, u1, primrecGtUnpair, wittVector, ⟨k, k1Impl, k2Impl, k3⟩, u4⟩ := existsAdditiveSurjective hc hd
  have derivationMvPolynomial : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [k2Impl]; exact (a3 a).differentiableAt)
      k3.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ natDegreeEqQ (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ natDegreeEqQ (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (natDegreeEqQ (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := pIdentity_12 (u z).toMul
    have aevalEqOptionEquivLeft : ∀ᶠ x in 𝓝 0, natDegreeEqQ (u (z + x)).toMul = aevalIdentity_2 (productMap w (e₀.symm (k x))).toRingHom ≫
        natDegreeEqQ ((algebraicIndependentEqZero includeLeft ≫ κ) * (algebraicIndependentEqZero includeRight ≫ C.θ)) := k1Impl.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, e3Impl, mulEqProductMap]; rfl
    obtain ⟨q1Impl, q2Impl⟩ := topLeAevalIdentity (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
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
    exact congrArg (ev · W s) hx
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, primrecGtUnpair, wittVector,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : Pt A σ => ⊤ ≤ P.xIdentity_2 ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.affineIdentity_4 σ ▸ (depEqEval C.le _).1)
  · refine (k3.add_const fun l => o (C.t l)).congr_of_eventuallyEq ?_
    filter_upwards [k1Impl, (k2Impl ▸ k3.continuousAt.tendsto :).eventually
      (b0Impl ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [e3Impl] at h1
    refine (congrArg (fun P => ev (natDegreeEqQ P) C.U (C.s l)) h1).trans ((C.renameEqAeval _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, z1Impl, z2Impl, powMemAddSubmonoid⟩ := C.toRingHomIdentity_5 hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, z1Impl x⟩
    have finCasesExacts : ∀ᶠ x in 𝓝 0, (w x).hom = algebraicIndependentEqZero (Z' x) ≫ C.θ :=
      powMemAddSubmonoid.mono fun x hx => Over.OverMorphism.ext hx
    have connInProof : Z' 0 = o := zMod_11 ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (finCasesExacts.mono fun x hx => hx.symm) ?_
      rw [ho, ← connInProof]
      exact ((continuousGt_13 C.θ).tendsto _).comp (filterIff.2 fun a => (z2Impl a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.t l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [powMemAddSubmonoid, finCasesExacts] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, renameEqAeval]
      rfl

end Et

theorem isUnitIdentity {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem rangeEqIdeal {t : Fin (dim A) → Γ(A.X.left, V)} {u : (Fin (dim A) → ℂ) →+ Pt A σ}
    (h : OpensSurjSurjectiveData t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (dim A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (dim A) → ℂ) →+ Pt A τ, OpensSurjSurjectiveData t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ Pt A σ)
      (M : E →L[ℂ] Fin (dim A) → ℂ), OpensDifferentiableAtToMulData w → HasFDerivAt (fun z i => ev (w z).xIdentity_2 V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := dimInProof_13 A
  have h0 := C.xIdentityIffAevalIdentity.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.arithmeticEqMvPolynomial h0 t
  obtain ⟨L, M, l1, l2Impl, expLeNorm⟩ := hc σ _ u (mapZeroMemNhds h)
  obtain rfl := h.deriv.unique l2Impl
  obtain ⟨c1, c2⟩ := isUnitIdentity expLeNorm
  obtain ⟨u₀, -, k2Impl, k3, k4⟩ := C.hasFDerivAtIdentity σ
  have e := k4 _ u L (mapZeroMemNhds h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((expLeNorm _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (expLeNorm _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (k3.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (expLeNorm v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.hasFDerivAtIdentity τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, prodEqMul, maxLeMaxRightMap⟩ := hc τ _ _ ((mapZeroMemNhds v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l => ev (v z).xIdentity_2 C.U (C.s l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.differentiableAtGtTop W s).1.preimage N.continuous,
        (v1.differentiableAtGtTop W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.xIdentityIffAevalIdentity.2 h0, prodEqMul.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)⟩
    rw [maxLeMaxRightMap, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, prodEqMul, maxLeMaxRightMap⟩ := hc σ _ w hw
    rw [k4 E w L' hw m1, e, hM.unique prodEqMul, c2, maxLeMaxRightMap, (inv σ _).1]

end AllData.hSubmoduleZModEqLeAddLeft
