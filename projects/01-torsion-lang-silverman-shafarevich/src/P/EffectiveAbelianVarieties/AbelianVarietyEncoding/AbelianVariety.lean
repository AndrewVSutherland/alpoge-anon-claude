import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableBoundsAndExamples
import P.EffectiveAbelianVarieties.CoordinateChartHeights.ComputableCondition
import P.EffectiveAbelianVarieties.CoordinateChartHeights.Isomorphic2
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.PrimcodableAlgebraicNumbersCondition
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.LocalRing
import P.EffectiveAbelianVarieties.LangSilvermanBound.FactorialRange
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Subalgebra
import P.EffectiveAbelianVarieties.RationalPeriodLattices.MvPolynomial

namespace ComputableAbelianBounds

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField Height Module
  Matrix IntermediateField IsDedekindDomain GaloisIsCommMonObjOfIsProperOfTheory ExplicitAbelianVarieties

variable {K : Ground} {A B : AbelianVariety K} {b n m g : ℕ} {β : ℕ → ℕ}

abbrev AbelianVariety.grpProper_3 (A : AbelianVariety K) : OverSpecGrpGaloisData K := ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev abelianVariety (A : OverSpecGrpGaloisData K) : AbelianVariety K := ⟨.mk A.X, A.proper, A.integral⟩

theorem abelianVarietyIff_2 {w} : A.MvPolynomialSubtypeCondition w ↔ GaloisIsCommMonObjOfIsProperOfTheory.MvPolynomialSubtypeCondition A.grpProper_3 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => Pt.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z => s.2 z z.2) n P.hom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [Dv] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg Pt.xIdentity_2 (h ⟨s.toRingEquiv, fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [SubalgebraMatrixCondition] using hs⟩ n (.ofMul P) (by simpa [Dv] using hn) hP)⟩

theorem factorialIffDimCondition : A.AlgebraicNumbersFixedClassesPadic b n.factorial ↔ ExplicitAbelianVarieties.DimCondition_2 b n A.grpProper_3 := by
  have e : ∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), (n.factorial : 𝓞 K) ∉ w.asIdeal ↔ n < E.p := fun w E => by
    rw [← not_le, ← E.prime.1.dvd_factorial, ← valuationIff_4 E, Dv, Int.cast_natCast]
  exact and_congr_right' ⟨fun h w E lt => abelianVarietyIff_2.1 (h w ((e w E).2 lt)),
    fun h w hw => abelianVarietyIff_2.2 fun s ⟨E, hs⟩ => h w E ((e w E).1 hw) s ⟨E, hs⟩⟩

theorem abelianVarietyIff [NumberField K] {δ : 𝓞 K} : A.AlgebraicNumbersFixedClassesPadic b δ ↔ ExplicitAbelianVarieties.AlgebraicNumbersFixedClassesPadic b (δ : K) A.grpProper_3 :=
  and_congr_right' (forall_congr' fun _ => ⟨fun h E u => abelianVarietyIff_2.1 (h ((normIffAsIdeal E δ).1 u)),
    fun h u => abelianVarietyIff_2.2 fun s ⟨E, hs⟩ => h E ((normIffAsIdeal E δ).2 u) s ⟨E, hs⟩⟩)

theorem abelianVarietyIff_3 {o Z} : A.SmulBoxSpanDisjointUnionRightData o Z ↔ ∃ c : ExplicitAbelianVarieties.MatrixLinearIndependentCondition A.X (Fin m),
    c.AevalIdentityCondition (0 : MatrixMvPolynomialMatrixZeroLocus A.grpProper_3).xIdentity_2 o ∧
      ∀ y, (∃ P : MatrixMvPolynomialMatrixZeroLocus A.grpProper_3, c.AevalIdentityCondition P.xIdentity_2 y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem additiveIff {σ Λ} : A.IsPeriodLattice σ Λ ↔
    ∃ (U : _) (t : Fin (dim A.grpProper_3) → _) (u : _ →+ Pt A.grpProper_3 σ), OpensSurjSurjectiveData (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem toGrpInProof (h : IsomorphicImpl A.grpProper_3 B.grpProper_3) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    ChartsAndUniformization.hom_ext_of_comp_eq (S := Set.univ) (Set.image_univ ▸ ChartsAndUniformization.lNeCard (algebraMap K AlgebraicNumbers) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg Pt.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem matrixExtIffMulVec {A : OverSpecGrpGaloisData K} {σ U} {t : Fin g → _} {u : _ →+ Pt A σ} (h : OpensSurjSurjectiveData (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) : Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

theorem leSelfAddGcongr {M D D' E : ℕ} {L : snocLast} [NumberField L] (z : MatrixRootIntermediateFieldData g M L) (M₀ : M ≠ 0) (h8Impl : 8 ∣ M) {x : ℝ}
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
  | zero => exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim, ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem countInProof_8 (hβ : Computable β) (h : ComputableMatrixConditionCondition β) : CountImpl β := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => (β n + 1) * H n, by fun_prop, fun n K _ d D => ?_⟩
  choose l hl hl' using fun g : Fin (β n + 1) => existsCardCode
    (r := fun A B : AbelianVariety K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H n) (p := fun A => A.dimension = g ∧ A.AlgebraicNumbersFixedClassesPadic (β n) n.factorial) fun f hf =>
      (h n g g.is_le K (fun i => (f i).grpProper_3) d D (fun i => (hf i).1) fun i => (factorialIffDimCondition.1 (hf i).2).2).imp
        fun _ => Exists.imp fun _ k => ⟨k.1, toGrpInProof k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

theorem torsionInProof {t : ℕ → ℕ → ℕ} (h : ∀ g d, NumberFieldFinrankCondition_37 g d (t g d)) : TorsionImpl t :=
  fun K _ A => (h _ _ K A.grpProper_3 le_rfl le_rfl).1

theorem asIdealIff_8 {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v := fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v => ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e => e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

theorem existsPrimitiveElementElim [NumberField K] : HeightOneSpectrumPrimeCondition K :=
  ⟨(Field.exists_primitive_element ℚ K).elim fun α h => ⟨α, by rw [← lift_adjoin_simple, h, lift_top]⟩,
    fun w => (AllData.isMaximalIdeal w).elim fun E => ⟨E.p, E.prime, E.e, E.above⟩, asIdealIff_8⟩

theorem grpProperFiniteToSet [NumberField K] : IsProperAbelianVarietyCondition A := by
  refine ⟨fun w h => abelianVarietyIff_2.2 (powOneAlgebraMap K _ w h), ?_, fun σ => ?_, fun B m o Z h h' => ?_⟩
  · obtain ⟨S, hS⟩ := (grpProper_2 K A.grpProper_3).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (abelianVarietyIff_2.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := hasFDerivAtIdentity_2 A.grpProper_3 σ
    exact ⟨_, additiveIff.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := abelianVarietyIff_3.1 h
    obtain ⟨c', o₂, h'⟩ := abelianVarietyIff_3.1 h'
    exact toGrpInProof (isomorphicInProof c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)

open ThetaCharacteristics.K in
theorem expNeZero_4 (Ω : SiegelImpl g) : expInProof_5 Ω ≠ 0 := fun e => by
  have h : subringMvPolynomial Ω.1 := Ω.2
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
  rw [valuationIdentityEqIntermediate h, algebraicIndependentEqZero, zero_add, ← intermediateFieldInProof_3, a, mul_zero, Pi.zero_apply]

theorem abelianVarietyFactsAndExamples : AbelianVarietyFactsAndExamples := by
  refine ⟨fun K _ => ⟨existsPrimitiveElementElim, fun _ => grpProperFiniteToSet⟩, fieldBGt_2.1, fun g => ⟨expNeZero_4, ?_,
    fun n h => have ⟨K, i, A, k⟩ := grpProper_4 g n h; ⟨K, i, abelianVariety A, k⟩⟩⟩
  obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, mvPowerSeriesPderiv, N₀, h⟩ := keyFiniteEmpty g
  exact ⟨K, ‹_›, abelianVariety A, d, σ, _, ⟨Ω, mvPowerSeriesPderiv⟩, additiveIff.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
    fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ => nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩

theorem dimEqZero [Primcodable Algebraic] (field : ComputableAlgebraicNumbersCondition) : ∃ L : ℕ → _, Computable₂ L ∧
    ∀ M C, ComputableCondition_2 M C → (∀ g, factorialInProof_6 g ∣ M g) → ∀ b, ∀ E ≥ factorialRange_2 M C b, AlgebraicNumbersComputableCondition (L E) b := by
  obtain ⟨L, hL, h⟩ := fieldLarge field
  have number (α : Algebraic) : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have e {K : Ground} {x} {A : AbelianVariety K} : XIdentityGetCondition x A ↔ ExplicitAbelianVarieties.XIdentityGetCondition x A.grpProper_3 :=
    and_congr_right' (and_congr_right' abelianVarietyIff_3)
  exact ⟨fun E q => L (E, q), hL, fun M C θ level b E p α δ d o =>
    ⟨fun x hx => ((h E b α δ).1 x hx).elim fun A k => ⟨abelianVariety A, abelianVarietyIff.2 k.1, e.2 k.2⟩, fun A good =>
      ((h E b α δ).2 M C θ level p d o _ (abelianVarietyIff.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩⟩

theorem soundGood : CMFieldPropertiesRangeSumCondition := by
  refine ⟨abelianVarietyFactsAndExamples, fun h => ⟨?_, ?_, fun b => ?_⟩, fun h => ⟨?_, (mvPolynomialInProof_649.2 h).imp fun _ =>
    And.imp_right torsionInProof, countInProof_8 .id ((levelComputable h).linearUnitLowLevel .id)⟩, fun field =>
      (dimEqZero field).elim fun L ⟨hL, k⟩ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h₁, h₂, -⟩ := soundGood_2.2.1 h
    choose M M₀ h8Impl D E h₁ using h₁
    choose! M' M₁ hPowEqOnePow D' E' h₂ using h₂
    exact ⟨_, addGt_16 (D := fun x => D x.1 x.2.1) (E := fun x => E x.1 x.2.1) (D' := fun x => D' x.1 x.2.1 x.2.2)
      (E' := fun x => E' x.1 x.2.1 x.2.2) (fun g => ⟨_, M₀ g, h8Impl g, fun d _ => h₁ g d⟩) fun g => ⟨_, M₁ g, hPowEqOnePow g, h₂ g⟩⟩
  · choose t ht using mvPolynomialInProof_649.1 h
    exact ⟨t, torsionInProof ht⟩
  · obtain ⟨_, _, t, level⟩ := factorialDivisibility (.inl h)
    exact countInProof_8 (.const b) ((bGt_2 t level b).linearUnitLowLevel (.const b))
  · obtain ⟨M, D, -, hD, h₁⟩ := (soundGood_2.2.2 h).1
    obtain ⟨M', D', E', -, hD', hEImpl, h₂⟩ := computableCondition_20 h
    have hD : Computable fun x : ℕ × ℕ × ℕ => D x.1 x.2.1 := hD.comp .fst (Computable.fst.comp .snd)
    exact ⟨_, ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.add hD hD) (ComputableAlgebraicNumbers.affineHeightIdeal.add hD' hEImpl),
      addGt_16 (fun g => ⟨_, (h₁ g).1, (h₁ g).2.1, fun d _ => (h₁ g).2.2 d⟩) fun g => ⟨_, h₂ g⟩⟩
  · obtain ⟨M, C, t, level⟩ := factorialDivisibility (.inl h)
    exact ⟨L, hL, fun b => ⟨_, k M C t level b⟩⟩
  · obtain ⟨M, C, hM, hC, t, level⟩ := computableDivisibility h
    exact ⟨_, hL.comp ((computableFactorialRange hM hC).comp .snd) .id, fun b => k M C t level b _ le_rfl⟩

end ComputableAbelianBounds
