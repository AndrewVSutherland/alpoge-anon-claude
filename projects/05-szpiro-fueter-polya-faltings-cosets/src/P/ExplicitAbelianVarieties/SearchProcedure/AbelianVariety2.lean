import P.ExplicitAbelianVarieties.SearchProcedure.TableInt
import P.ExplicitAbelianVarieties.SearchProcedure.NumberFieldBasisCondition
import P.ExplicitAbelianVarieties.GoodReduction.IntermediateFieldDiagonal
import P.ExplicitAbelianVarieties.Polarizations.ComputableRangeSum
import P.ExplicitAbelianVarieties.GoodReduction.GoodModel
import P.ExplicitAbelianVarieties.ThetaHeightBounds.AddLeAddPairingConjugate
import P.ExplicitAbelianVarieties.ThetaHeightBounds.Subalgebra
import P.ExplicitAbelianVarieties.SearchProcedure.EffectiveModelSearchBounds

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.TorusAlgebraization ExplicitBounds.ThetaFunctions
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain ExplicitAbelianVarieties AckCondition AbelianVarietyEnumeration

namespace AbelianSetting

open AbelianVarietyEncoding (factorialRange_3)

variable {K : Ground} {A B : AbelianVariety K} {b n m g : ℕ}

abbrev AbelianVariety.grpProper_3 {F : Type} [Field F] (A : AbelianVariety F) : OverSpecGrpData F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev abelianVariety (A : OverSpecGrpData K) : AbelianVariety K := ⟨.mk A.X, A.proper, A.integral⟩

private theorem grpProperIff {w} : A.PrimeAlgebraicCondition w ↔ RangePointsCondition A.grpProper_3 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => AdditiveOverSpecCarrier.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z =>
    s.2 z z.2) n P.overSpec_3 E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [AsIdealCondition] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg AdditiveOverSpecCarrier.specInProof_2 (h ⟨s.toRingEquiv,
      fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [ExplicitBoundsDimConditionCondition] using hs⟩ n (.ofMul P) (by
        simpa [AsIdealCondition] using hn) hP)⟩

private theorem abelianVarietyIff_2 [NumberField K] {w} : A.MvPolynomialSubtypeCondition w ↔ RangePointsCondition A.grpProper_3 w :=
  (goodModel K A.grpProper_3 w).symm

private theorem abelianVarietyIff [NumberField K] {δ : 𝓞 K} :
    A.AlgebraicNumbersFixedClassesPadic b δ ↔ ExplicitAbelianVarieties.AlgebraicNumbersFixedClassesPadic b (δ : K) A.grpProper_3 :=
  and_congr_right' (forall_congr' fun _ =>
    ⟨fun h E u => abelianVarietyIff_2.1 (h ((normIffAsIdeal E δ).1 u)),
    fun h u => abelianVarietyIff_2.2 fun s ⟨E, hs⟩ => h E ((normIffAsIdeal E δ).2 u) s ⟨E, hs⟩⟩)

private theorem abelianVarietyIff_3 {o Z} : A.SmulBoxSpanDisjointUnionRightData o Z ↔ ∃ c : ExplicitAbelianVarieties.MatrixLinearIndependentCondition A.X (Fin m),
    c.AevalIdentityCondition (0 : AlgebraMapCarrier_2 A.grpProper_3).specInProof_2 o ∧
      ∀ y, (∃ P : AlgebraMapCarrier_2 A.grpProper_3, c.AevalIdentityCondition P.specInProof_2 y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

private theorem additiveIff {σ Λ} : A.IsPeriodLattice σ Λ ↔
    ∃ (U : _) (t : Fin (topologicalKrullDimUnbotD A.grpProper_3) → _) (u : _ →+ AdditiveOverSpecCarrier A.grpProper_3 σ),
      IntermediateFieldOpensSurjSpecData (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem toGrpInProof (h : IsomorphicImpl A.grpProper_3 B.grpProper_3) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    fEqG_6 (S := Set.univ) (Set.image_univ ▸ rangeGt_2
      (algebraMap K AlgebraicClosureCarrier) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg AdditiveOverSpecCarrier.overSpec_3 (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem matrixExtIffMulVec {A : OverSpecGrpData K} {σ U} {t : Fin g → _} {u : _ →+ AdditiveOverSpecCarrier A σ}
    (h : IntermediateFieldOpensSurjSpecData (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) :
      Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const
    ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

private theorem leSelfAddGcongr {M D D' E : ℕ} {L : intermediateFieldInProof_5} [NumberField L]
    (z : MatrixRootIntermediateFieldData g M L)
    (M₀ : M ≠ 0) (h8Impl : 8 ∣ M) {x : ℝ}
    (x₀ : 0 ≤ x) (hL : finrank ℚ L ≤ D) (h : logHeight z.y ≤ E * x) (le : D + E ≤ D') :
    GroundNumberFieldCondition_3 ⟨z.Ω, z.pNeEval⟩ D' (D' * x) :=
  have ⟨y, κ, e, hy⟩ := z.expEqLogHeight M₀ h8Impl
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (le_self_add.trans le), hy.trans (h.trans (by gcongr; omega))⟩

theorem addGt_16 {D E D' E' : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, NumberFieldDimCondition_6 g M d (D (g, d, k)) (E (g, d, k)))
    (h' : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → NumberFieldDimCondition_3 g M d k (D' (g, d, k)) (E' (g, d, k))) :
    CharZeroIntermediateFieldCondition_2 fun x => D x + E x + (D' x + E' x) := by
  intro K _ A S σ Λ k good hΛ k₀
  obtain ⟨U, t, u, hu, rfl⟩ := additiveIff.1 hΛ
  have : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨?_, fun Ω ⟨N, N₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨M, M₀, h8Impl, h⟩ := h A.dimension
    obtain ⟨L, _, z, N, Q, hL, h₁, h₂, h₃, h₄⟩ :=
      h _ k K A.grpProper_3 S σ U t u le_rfl rfl (fun w hw => abelianVarietyIff_2.1 (good w hw)) hu
    exact ⟨⟨z.Ω, z.pNeEval⟩, ⟨N, Q, matrixExtIffMulVec hu h₁,
      fun z hz => ((h₃ z).1 hz).imp fun _ => Eq.symm, by rintro _ ⟨n, rfl⟩; exact h₂ n⟩,
      leSelfAddGcongr z M₀ h8Impl (by positivity) hL h₄ le_self_add⟩
  · obtain ⟨M, M₀, h8Impl, h⟩ := h' A.dimension
    obtain ⟨L, _, z, e, hL, h₄⟩ := h _ k k₀ K A.grpProper_3 S σ U t u Ω.1 N le_rfl rfl
      (fun w hw => abelianVarietyIff_2.1 (good w hw)) hu Ω.2 N₀ (fun v hvImpl => (h₁ v hvImpl).imp fun _ => Eq.symm)
      fun n => (map_nsmul u _ _).symm.trans (h₂ _ ⟨n, rfl⟩)
    obtain rfl : ⟨z.Ω, z.pNeEval⟩ = Ω := Subtype.ext e
    exact leSelfAddGcongr z M₀ h8Impl (by positivity) hL h₄ le_add_self

theorem existsCardCode {X : Type*} {r : X → X → Prop} (symm : ∀ x y, r x y → r y x) (N : ℕ)
    {p : X → Prop} (h : ∀ f : Fin (N + 1) → X, (∀ i, p (f i)) → ∃ a b, a ≠ b ∧ r (f a) (f b)) :
    ∃ l : List X, l.length ≤ N ∧ ∀ x, p x → ∃ y ∈ l, r x y := by
  induction N generalizing p with
  | zero =>
    exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim,
        ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem asIdealIff_8 {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v :=
    fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v =>
      ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e =>
      e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

open ExplicitBounds.AbelianVarietyImpl.Complex in
theorem topologicalKrullDimEqN {F : Type} [Field F] (A : AbelianVariety F) :
    ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := exists_etaleChart_2 ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((withBotLeRingKrullDim C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (AbelianVarietyImpl.Complex.specInProof_10 C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', hZImpl⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val hZImpl, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.ringKrullDimLeN θ y))

theorem grpForget (i : A.toGrp ≅ B.toGrp) {o : Fin m → _} {Z} (h : B.SmulBoxSpanDisjointUnionRightData o Z) :
    A.SmulBoxSpanDisjointUnionRightData o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := abelianVarietyIff_3.1 h
  refine abelianVarietyIff_3.2 ⟨MatrixLinearIndependentCondition.comapSubmodule c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [MatrixLinearIndependentCondition.comapSubmoduleIff_5 c]
    have : (0 : AlgebraMapCarrier_2 A.grpProper_3).specInProof_2 ≫ f.hom.left =
      (0 : AlgebraMapCarrier_2 B.grpProper_3).specInProof_2 :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.overSpec_3 ≫ f.hom), (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.overSpec_3 ≫ f.inv), (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).2 ?_⟩
    have : P.specInProof_2 = ((P.overSpec_3 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

private theorem grpProperFiniteToSet [NumberField K] : IsProperAbelianVarietyCondition A := by
  refine ⟨?_, fun _ => abelianVarietyIff_2.trans grpProperIff.symm, ?_, fun σ => ?_, fun B =>
    ⟨fun m o Z h =>
    ⟨fun h' => ?_, fun ⟨f⟩ => grpForget f.symm h⟩, fun b δ f k => ⟨.trans (Eq.le ?_) k.1,
      fun w hw =>
      (k.2 w hw).imp fun _ ⟨p, q, r, ⟨i⟩⟩ => ⟨p, q, r, ⟨f.symm ≪≫ i⟩⟩⟩⟩⟩
  · obtain ⟨n, h⟩ := topologicalKrullDimEqN A
    rw [AbelianVariety.dimension, h]
    rfl
  · obtain ⟨S, hS⟩ := (grpProper_2 K A.grpProper_3).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (abelianVarietyIff_2.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := hasFDerivAtIdentity_2 A.grpProper_3 σ
    exact ⟨_, additiveIff.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := abelianVarietyIff_3.1 h
    obtain ⟨c', o₂, h'⟩ := abelianVarietyIff_3.1 h'
    exact toGrpInProof (isomorphicInProof c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)
  · unfold AbelianVariety.dimension
    exact IsHomeomorph.topologicalKrullDim_eq _
      ((Over.forget _).mapIso ((Grp.forget _).mapIso f)).hom.homeomorph.isHomeomorph ▸ rfl

private theorem expNeZero_4 (Ω : SiegelImpl g) : expInProof_5 Ω ≠ 0 := fun e => by
  have h : IsSymmPosDefCondition Ω.1 := Ω.2
  refine valuationIdentityNeZero h (by decide : Even 8) (by decide) 0 (funext fun c => ?_)
  have a : Arithmetic.AbelianHeights.expInProof 8 Ω.1 c = expInProof_5 Ω c := by
    unfold expInProof_5 Arithmetic.AbelianHeights.expInProof Arithmetic.AbelianHeights.expInProof_2
    refine tsum_congr fun n => congrArg Complex.exp ?_
    rw [dotProduct_add, mul_add]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  rw [expEqIntermediateField h.1, e, Pi.zero_apply] at a
  replace a := (mul_eq_zero.1 a).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [ExplicitAbelianVarieties.valuationIdentityIdentity_8 h, expDifferentiable, zero_add, ← intermediateFieldInProof_3, a, mul_zero,
    Pi.zero_apply]

theorem abelianVarietyFactsAndExamples : AbelianVarietyFactsAndExamples := by
  refine ⟨fun K _ => ⟨⟨?_, asIdealIff_8⟩, fun _ => grpProperFiniteToSet⟩, fun _ _ => topologicalKrullDimEqN,
    fun g =>
    ⟨expNeZero_4, ?_, ?_, fun n h =>
      have ⟨K, i, A, k⟩ := grpProper_4 g n h; ⟨K, i, abelianVariety A, k⟩⟩⟩
  · let β := (RingOfIntegers.basis K).reindex (Fintype.equivFin _)
    refine ⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j => β.repr (β i * β j) k,
      fun i j => ?_⟩
    simpa only [β, map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using
      (congrArg (algebraMap _ K) (β.sum_repr (β i * β j))).symm
  · obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, mvPowerSeriesPderiv, N₀, h⟩ := keyFiniteEmpty g
    exact ⟨K, ‹_›, abelianVariety A, d, σ, _, ⟨Ω, mvPowerSeriesPderiv⟩, additiveIff.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
      fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ =>
        nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩
  · obtain ⟨K, _, A, w, d, h⟩ := ringEquivToRingHom _ g.succ_ne_zero
    exact ⟨K, ‹_›, abelianVariety A, d, w, mt abelianVarietyIff_2.1 h⟩

private theorem countInProof_8 {H : ℕ → ℕ → ℕ} (h : ∀ b n, ∀ g ≤ b, MatrixCondition_8 g (min b n) n (H b n)) :
    CountImpl fun b n => (b + 1) * H b n := fun b n K _ d D => by
  choose l hl hl' using fun g : Fin (b + 1) => existsCardCode
    (r := fun A B : AbelianVariety K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H b n) (p := fun A => A.dimension = g ∧ A.AlgebraicNumbersFixedClassesPadic b n.factorial) fun f hf =>
      (h b n g g.is_le K (fun i => (f i).grpProper_3) d D (fun i => (hf i).1) fun i w E lt =>
        abelianVarietyIff_2.1
        ((hf i).2.2 w (by
          rwa [← not_le, ← E.prime.1.dvd_factorial, ← valuationIff_4 E, AsIdealCondition,
            Int.cast_natCast] at lt))).imp
          fun _ => Exists.imp fun _ k => ⟨k.1, toGrpInProof k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl,
    good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

private theorem encodableEncodeIffGrpProper {β : Basis (Fin n) ℚ K} {x : ExplicitConstantsFormImpl n} :
    XIdentityGetCondition (encodableEncode β) x A ↔ ExplicitAbelianVarieties.XIdentityGetCondition (x.subInProof_8 β) A.grpProper_3 := by
  refine abelianVarietyIff_3.trans (Iff.trans ?_ ((and_iff_right fun a ha =>
    ?_).trans (and_iff_right fun Q hQ t ht => ?_)).symm)
  · exact exists_congr fun _ => and_congr_right' (forall_congr' fun _ => iff_congr .rfl
      (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm))
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

private theorem tableOfBasis {Φ : matrixSearchProcedure} {Q : ∀ {X : Type}, (X → Prop) →
    Prop} (h : ∀ (K : intermediateFieldInProof_5) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, AbelianVarietyCondition β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodableEncode β δ) →
      (∀ x ∈ Φ T δ b, ∃ A : OverSpecGrpData K, ExplicitAbelianVarieties.AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧
        ExplicitAbelianVarieties.XIdentityGetCondition (ExplicitConstantsFormImpl.subInProof_8 β x) A) ∧
        ∀ A : OverSpecGrpData K, ExplicitAbelianVarieties.AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A →
          Q fun x => x ∈ Φ T δ b ∧ ExplicitAbelianVarieties.XIdentityGetCondition (ExplicitConstantsFormImpl.subInProof_8 β x) A) :
    GroundBasisCondition Φ Q := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic)) = encodableEncode β := funext fun v => by
    rw [encodableEncode, Basis.equivFun_symm_apply]
  have e₂ : encodableEncode β (β.equivFun δ) = (δ : K) := by
    rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨p, q⟩ :=
    h K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  simp only [e₁, encodableEncodeIffGrpProper, abelianVarietyIff, ← e₂]
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨abelianVariety A, k⟩, fun A => q A.grpProper_3⟩

attribute [local irreducible] Computable AckCondition.rangeFactorialFactorial towerConstFactorial in
theorem soundGood : CMFieldPropertiesRangeSumCondition := by
  refine ⟨abelianVarietyFactsAndExamples, fun e C => ⟨fun h => ⟨?_,
    fun g d F _ _ A hg hd => (addLeAddPairingConjugate e C h g d).ringHomLeT F A.grpProper_3 hd hg,
    countInProof_8 fun b n => (addSubgroupInProof_18 e C h b n _ le_rfl).classes,
      tableOfBasis (tableInt e C h),
    tableOfBasis fun K _ n β T t δ b o i => (tableInt_2 e C h K n β T t δ b o i).imp_right fun ⟨p,
      q⟩ A good =>
      (p A good).imp fun x k => ⟨k, fun y l => q y l.1 x k.1 A A l.2 k.2 ⟨.refl _, .id _,
        fun _ => by simp⟩⟩⟩,
    tableOfBasis fun K _ n β T t δ b o i => ⟨tableInt_3 e C K n β T t δ b o i, fun _ _ => trivial⟩,
    fun he hC => ⟨computableRangeSum he hC, computableTorsionBound he hC, ?_⟩⟩⟩
  · have h := factorialInProof_96 h
    exact addGt_16
      (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ =>
        (h (8 * g)).2.2.goodAlgebraicNumbers (h _).1 (h _).2.1 fun _ => rangeBound_3 _⟩)
      fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk =>
        (h g).2.2.goodKer (h g).1 (h g).2.1 hk fun _ => rangeBound_3 _⟩
  · have E := (computableFactorialRange (computableInProof_8 he)
      (computableGt_27 he hC (computableInProof_8 he))).comp (.fst (α := ℕ) (β := ℕ))
    exact IntEquivNatListReverseTheory.computableGtMul (IntEquivNatListReverseTheory.computableGtAdd .fst (.const 1))
      (computableGt_24 .fst (computableGt_21 .fst E .snd) .snd)

end AbelianSetting
