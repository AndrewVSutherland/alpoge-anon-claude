module
public import P.FaltingsHeightBounds.NeronModels.NumberFieldHeightOneSpectrum
public import P.FaltingsHeightBounds.NeronModels.IntermediateFieldAdjoin
public import P.FaltingsHeightBounds.NeronModels.IntermediateFieldAlgebraicClosure
public import P.FaltingsHeightBounds.NeronModels.AlgebraMapSubtype
public import P.FaltingsHeightBounds.NeronModels.MvPolynomialAeval2

public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.LogConditionCondition_3

open IsDedekindDomain NumberField

section IntermediateFieldAlgebraicCondition
variable {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']

private lemma derivationIdentity_53 [CharZero L'] {n : ℕ} (u : Fin n → K')
    (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K') :
    ∃ D : Fin n → Derivation L' K' K', ∀ i k, D i (u k) = if i = k then 1 else 0 := by
  classical
  let P := MvPolynomial (Fin n) L'
  let Q := FractionRing P
  let F := IntermediateField.adjoin L' (Set.range u)
  let : Algebra Q F := (hu.aevalEquivField : Q →+* F).toAlgebra
  let : Algebra Q K' := ((algebraMap F K').comp (hu.aevalEquivField : Q →+* F)).toAlgebra
  let : Algebra P K' := ((algebraMap Q K').comp (algebraMap P Q)).toAlgebra
  have : IsScalarTower P Q K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Q F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK (p : P) : algebraMap P K' p = MvPolynomial.aeval u p :=
    hu.aevalEquivField_algebraMap_apply_coe p
  have : IsScalarTower L' P K' := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hPK, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have : Module.Finite Q F :=
    Module.Finite.of_surjective (Algebra.linearMap Q F) hu.aevalEquivField.surjective
  have : Module.Finite Q K' := Module.Finite.trans F K'
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap L' Q).injective
  have : Algebra.IsSeparable Q K' := inferInstance
  have : Algebra.FormallyEtale Q K' := Algebra.FormallyEtale.of_isSeparable Q K'
  have : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K' := Algebra.FormallyEtale.comp P Q K'
  let f : Fin n → TensorProduct P K' Ω[P⁄L'] →ₗ[K'] K' := fun i =>
    LinearMap.liftBaseChange K'
      ((Algebra.linearMap P K') ∘ₗ (KaehlerDifferential.mvPolynomialBasis L' (Fin n)).coord i)
  refine ⟨fun i => ((f i) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm.toLinearMap).compDer
      (KaehlerDifferential.D L' K'), fun i k => ?_⟩
  have hu' : u k = algebraMap P K' (MvPolynomial.X k) := by rw [hPK, MvPolynomial.aeval_X]
  change f i ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm
    (KaehlerDifferential.D L' K' (u k))) = _
  rw [hu', KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp only [f, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    Module.Basis.coord_apply, Algebra.linearMap_apply]
  erw [KaehlerDifferential.mvPolynomialBasis_repr_D_X]
  rw [Finsupp.single_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma mvPolynomialFractionRingEq [CharZero L'] {n : ℕ} (u : Fin n → K')
    (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K')
    {M : Type} [AddCommGroup M] [Module K' M] [Module L' M] [IsScalarTower L' K' M]
    (D₁ D₂ : Derivation L' K' M) (h : ∀ i, D₁ (u i) = D₂ (u i)) : D₁ = D₂ := by
  classical
  let P := MvPolynomial (Fin n) L'
  let Q := FractionRing P
  let F := IntermediateField.adjoin L' (Set.range u)
  let : Algebra Q F := (hu.aevalEquivField : Q →+* F).toAlgebra
  let : Algebra Q K' := ((algebraMap F K').comp (hu.aevalEquivField : Q →+* F)).toAlgebra
  let : Algebra P K' := ((algebraMap Q K').comp (algebraMap P Q)).toAlgebra
  have : IsScalarTower P Q K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Q F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK (p : P) : algebraMap P K' p = MvPolynomial.aeval u p :=
    hu.aevalEquivField_algebraMap_apply_coe p
  have : Module.Finite Q F :=
    Module.Finite.of_surjective (Algebra.linearMap Q F) hu.aevalEquivField.surjective
  have : Module.Finite Q K' := Module.Finite.trans F K'
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap L' Q).injective
  have : Algebra.IsSeparable Q K' := inferInstance
  have : Algebra.FormallyEtale Q K' := Algebra.FormallyEtale.of_isSeparable Q K'
  have : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K' := Algebra.FormallyEtale.comp P Q K'
  set D := D₁ - D₂ with hD
  have hP : ∀ p : P, D (algebraMap P K' p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [hPK, MvPolynomial.aeval_C]
      exact D.map_algebraMap a
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, Derivation.leibniz, hp, smul_zero, add_zero, hPK (MvPolynomial.X i),
        MvPolynomial.aeval_X]
      rw [hD, Derivation.sub_apply, h, sub_self, smul_zero]
  letI : Module P M := Module.compHom M (algebraMap P K')
  haveI : IsScalarTower P K' M := ⟨fun p x m => mul_smul (algebraMap P K' p) x m⟩
  let D' : Derivation P K' M :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun p x => by
        change D (algebraMap P K' p * x) = algebraMap P K' p • D x
        rw [Derivation.leibniz, hP, smul_zero, add_zero]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  ext x
  have hx : D x = 0 := by
    change D' x = 0
    rw [← Derivation.liftKaehlerDifferential_comp_D D',
      Subsingleton.elim (KaehlerDifferential.D P K' x) 0, map_zero]
  rw [hD, Derivation.sub_apply, sub_eq_zero] at hx
  exact hx

end IntermediateFieldAlgebraicCondition

section CharZeroDerivationCondition
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma tMembership_17 {R₀ : Type} [CommRing R₀] [Algebra R₀ K]
    (D : Derivation R₀ K K) {S : Set K} {T : Subring K} (hST : Subring.closure S ≤ T)
    (hS : ∀ s ∈ S, D s ∈ T) : ∀ x ∈ Subring.closure S, D x ∈ T := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => rw [map_zero]; exact T.zero_mem
  | one => rw [Derivation.map_one_eq_zero]; exact T.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact T.neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact T.add_mem (T.mul_mem (hST hx') hy) (T.mul_mem (hST hy') hx)

private lemma aevalMemAdjoin (w : HeightOneSpectrum (𝓞 L)) {g : ℕ} (u : Fin g → K) (T : Subring K)
    (hc : valuationAlgebraMap_3 w ⊆ (T : Set K)) (hu : ∀ i, u i ∈ T) (p : MvPolynomial (Fin g) L)
    (hp : ∀ d, w.valuation L (p.coeff d) ≤ 1) : MvPolynomial.aeval u p ∈ T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun d _ => mul_mem (hc ⟨_, hp d, rfl⟩) (prod_mem fun i _ => pow_mem (hu i) _)

private lemma isFractionRingInProof_8 (T : Subring K)
    (h : ∀ x : K, ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r) : IsFractionRing T K := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, by rw [Subtype.ext hxy]⟩⟩
  · have hy : ((y : T) : K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
    exact isUnit_iff_ne_zero.2 hy
  · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := h z
    exact ⟨(⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h0 => hs0 (congrArg Subtype.val h0)⟩),
      hrs⟩

private lemma addDistinct_3 {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x + y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', hs0Impl, hysImpl⟩ := hy
  refine ⟨r * s' + r' * s, T.add_mem (T.mul_mem hr hs') (T.mul_mem hr' hs), s * s', T.mul_mem hs hs',
    mul_ne_zero hs0 hs0Impl, ?_⟩
  rw [← hxs, ← hysImpl]; ring

private lemma mulDistinct_6 {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x * y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', hs0Impl, hysImpl⟩ := hy
  refine ⟨r * r', T.mul_mem hr hr', s * s', T.mul_mem hs hs', mul_ne_zero hs0 hs0Impl, ?_⟩
  rw [← hxs, ← hysImpl]; ring

end CharZeroDerivationCondition

private lemma valuationIff_78 {L E : Type} [Field L] [NumberField L] [Field E]
    [NumberField E] [Algebra L E] {w : HeightOneSpectrum (𝓞 L)} {heightOneSpectrum_37 : HeightOneSpectrum (𝓞 E)}
    (h : IsAbovePlace w heightOneSpectrum_37) (c : L) :
    heightOneSpectrum_37.valuation E (algebraMap L E c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap L E c ≠ 0 := (map_ne_zero _).2 hc
  have h' := h c⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 hc'),
    inv_lt_one₀ ((Valuation.pos_iff _).2 hc)] at h'
  rw [← not_lt, ← not_lt, h']

set_option maxHeartbeats 1000000 in
theorem padicValNatFactorial (hS : NumberFieldHeightOneSpectrum_15) (hU : NumberFieldHeightOneSpectrum_69) (hC : NumberFieldIntermediateField_13)
    (hP : NumberFieldHeightOneSpectrum_59) : LogConditionCondition_3 := by
  intro hLog computableInProof_172 L K _ _ _ _ g δ l w u hl valuationInProof_86 _ halg hu hfin hδ hallImpl
  classical
  set e := 2 * padicValNat l δ.factorial + 2 with he
  obtain ⟨D, hD⟩ := derivationIdentity_53 u hu hfin
  obtain ⟨h, m, b, P, hh, hh1Impl, listHeightLog, coneInProof_46, hfr, hst⟩ := hS hLog L K g δ l w u D hl valuationInProof_86 hu hfin hδ
    (fun i j => by rw [hD]; exact if_congr eq_comm rfl rfl)
  obtain ⟨E, _, heightOneSpectrum_37, u₀, isAbovePlace_4, minimalPeriodInProof, ihxInProof_6, hsplit⟩ :=
    hU L g m w h P (AlgebraicClosure K) hh hh1Impl fun k => (coneInProof_46 k).1
  haveI : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite ℚ L E
  obtain ⟨hcomp, hspanImpl, algebraMapRatFunc_6, hFiniteDimensionalEqIntermediate_2, -⟩ := hC L K (AlgebraicClosure K) E g δ u halg hu hfin hδ
  set intermediateFieldAdjoin_56 := IntermediateField.adjoin E (Set.range (algebraMap K (AlgebraicClosure K))) with isAlgebraicInProof_149
  set φ : K →+* intermediateFieldAdjoin_56 := (algebraMap K (AlgebraicClosure K)).codRestrict intermediateFieldAdjoin_56
    (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩) with hφ
  letI : Algebra K intermediateFieldAdjoin_56 := φ.toAlgebra
  have algebraMapCoordBlowupChartRing : ∀ c : L, φ (algebraMap L K c) = algebraMap E intermediateFieldAdjoin_56 (algebraMap L E c) :=
    fun c => RingHom.congr_fun hcomp.1 c
  have hInjectiveEqHahnSeries : Function.Injective φ := φ.injective
  set h' := h.map (algebraMap L E) with algebraMapInProof_191
  set P' := fun k => (P k).map (MvPolynomial.map (algebraMap L E)) with hCoeffInProof_26
  have hasCompactSupportInProof_6 : φ (MvPolynomial.aeval u h) = MvPolynomial.aeval (φ ∘ u) h' := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hcomp.1, ← MvPolynomial.eval₂_map,
      ← MvPolynomial.aeval_def]
  have hring : (MvPolynomial.aeval (φ ∘ u)).toRingHom.comp (MvPolynomial.map (algebraMap L E)) =
      φ.comp (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      exact (algebraMapCoordBlowupChartRing c).symm
    · intro i
      simp
  have hMvPolynomialIdentity_21 : ∀ k, ((P' k).map (MvPolynomial.aeval (φ ∘ u)).toRingHom).eval (φ (b k)) = 0 := by
    intro k
    rw [hCoeffInProof_26, Polynomial.map_map, hring, Polynomial.eval_map, ← Polynomial.hom_eval₂,
      ← Polynomial.eval_map, (coneInProof_46 k).2.2, map_zero]
  have hValuationIdentity_16 : ∀ d, heightOneSpectrum_37.valuation E (h'.coeff d) ≤ 1 := fun d => by
    rw [algebraMapInProof_191, MvPolynomial.coeff_map, valuationIff_78 isAbovePlace_4]; exact hh d
  set R := subringInProof_135 heightOneSpectrum_37 (φ ∘ u) (MvPolynomial.aeval (φ ∘ u) h') (φ ∘ b) with hR
  obtain ⟨ev, hFormallyEtale_4, hFormallyEtale_2, hFormallyEtale_3⟩ := hP E intermediateFieldAdjoin_56 g m heightOneSpectrum_37 (φ ∘ u) h' (φ ∘ b) P' u₀ algebraMapRatFunc_6 hValuationIdentity_16 minimalPeriodInProof ihxInProof_6
    fun k => ⟨(coneInProof_46 k).1.map _, fun i d => by
      rw [hCoeffInProof_26]
      simp only [Polynomial.coeff_map, MvPolynomial.coeff_map]
      rw [valuationIff_78 isAbovePlace_4]; exact (coneInProof_46 k).2.1 i d, hMvPolynomialIdentity_21 k, hsplit k⟩
  have baseIntermediateFieldMem : ∀ c : E, heightOneSpectrum_37.valuation E c ≤ 1 → algebraMap E intermediateFieldAdjoin_56 c ∈ R := fun c hc =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))
  have condMembership : ∀ i, φ (u i) ∈ R := fun i =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have mem_inv : (MvPolynomial.aeval (φ ∘ u) h')⁻¹ ∈ R :=
    Subring.subset_closure (Or.inl (Or.inr rfl))
  have matrixMemPre : ∀ k, φ (b k) ∈ R := fun k => Subring.subset_closure (Or.inr ⟨k, rfl⟩)
  have hmapImpl : subringInProof_135 w u (MvPolynomial.aeval u h) b ≤ R.comap φ := by
    refine Subring.closure_le.2 ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · change φ (algebraMap L K c) ∈ R
      rw [algebraMapCoordBlowupChartRing]
      exact baseIntermediateFieldMem _ ((valuationIff_78 isAbovePlace_4 c).2 hc)
    · exact condMembership i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      change φ (MvPolynomial.aeval u h)⁻¹ ∈ R
      rw [map_inv₀, hasCompactSupportInProof_6]; exact mem_inv
    · exact matrixMemPre k
  obtain ⟨D₀, hFactorialIdentity⟩ := derivationIdentity_53 (L' := E) (φ ∘ u) algebraMapRatFunc_6 hFiniteDimensionalEqIntermediate_2
  haveI : IsScalarTower L K intermediateFieldAdjoin_56 := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply L K (AlgebraicClosure K) c
  have hcompat : ∀ j x, D₀ j (φ x) = φ (D j x) := by
    intro j x
    have := mvPolynomialFractionRingEq u hu hfin
      (((D₀ j).restrictScalars L).compAlgebraMap K) ((Algebra.linearMap K intermediateFieldAdjoin_56).compDer (D j))
      (fun i => by
        change D₀ j (φ (u i)) = φ (D j (u i))
        rw [show φ (u i) = (φ ∘ u) i from rfl, hFactorialIdentity, hD]
        split_ifs <;> simp)
    exact congrArg (fun d : Derivation L K intermediateFieldAdjoin_56 => d x) this
  set D' : Fin g → Derivation E intermediateFieldAdjoin_56 intermediateFieldAdjoin_56 := fun j => ((l : intermediateFieldAdjoin_56) ^ e) • D₀ j with hD'
  have hPowIdentity_202 : ∀ i j, D' j (φ (u i)) = if i = j then (l : intermediateFieldAdjoin_56) ^ e else 0 := by
    intro i j
    rw [hD', Derivation.smul_apply, show φ (u i) = (φ ∘ u) i from rfl, hFactorialIdentity, smul_eq_mul]
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [mul_zero]
  have hByIdentity_552 : ∀ j i, D' j (φ (u i)) ∈ R := by
    intro j i
    rw [hPowIdentity_202]
    split_ifs
    · exact pow_mem (natCast_mem R l) e
    · exact R.zero_mem
  have hAlgebraMapEqMapAlgebraMap : ∀ j (c : E), D' j (algebraMap E intermediateFieldAdjoin_56 c) = 0 := fun j c => (D' j).map_algebraMap c
  have hCardIdentity_4 : Subring.closure (valuationAlgebraMap_3 heightOneSpectrum_37 ∪ Set.range (φ ∘ u)) ≤ R := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · exact baseIntermediateFieldMem c hc
    · exact condMembership i
  have hsmemImpl : MvPolynomial.aeval (φ ∘ u) h' ∈
      Subring.closure (valuationAlgebraMap_3 heightOneSpectrum_37 ∪ Set.range (φ ∘ u)) :=
    aevalMemAdjoin heightOneSpectrum_37 (φ ∘ u) _ (fun x hx => Subring.subset_closure (Or.inl hx))
      (fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)) h' hValuationIdentity_16
  have matrixCondition_91 : ∀ j, ∀ r ∈ R, D' j r ∈ R := by
    intro j
    refine tMembership_17 (D' j) le_rfl ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · rw [hAlgebraMapEqMapAlgebraMap]; exact R.zero_mem
    · exact hByIdentity_552 j i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [Derivation.leibniz_inv, smul_eq_mul]
      refine R.mul_mem (R.neg_mem (pow_mem mem_inv 2)) ?_
      refine tMembership_17 (D' j) hCardIdentity_4 ?_ _ hsmemImpl
      rintro y (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · rw [hAlgebraMapEqMapAlgebraMap]; exact R.zero_mem
      · exact hByIdentity_552 j i
    · change D' j (φ (b k)) ∈ R
      rw [hD', Derivation.smul_apply, hcompat, smul_eq_mul,
        show ((l : intermediateFieldAdjoin_56) ^ e) = φ ((l : K) ^ e) by rw [map_pow, map_natCast], ← map_mul]
      exact hmapImpl (hst j k)
  have hValuationIdentity : ∀ x : intermediateFieldAdjoin_56, ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r := by
    intro x
    obtain ⟨n, c, y, rfl⟩ := hspanImpl x
    refine Finset.sum_induction _ (fun x : intermediateFieldAdjoin_56 => ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r)
      (fun _ _ => addDistinct_3) ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by rw [zero_mul]⟩ ?_
    intro i _
    refine mulDistinct_6 ?_ ?_
    · obtain ⟨a, d, hd, hIsFractionRingDivSurjective_3⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (c i)
      have hd0Impl : algebraMap (𝓞 E) E d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 (nonZeroDivisors.ne_zero hd)
      refine ⟨algebraMap E intermediateFieldAdjoin_56 (algebraMap (𝓞 E) E a), baseIntermediateFieldMem _ (heightOneSpectrum_37.valuation_le_one a),
        algebraMap E intermediateFieldAdjoin_56 (algebraMap (𝓞 E) E d), baseIntermediateFieldMem _ (heightOneSpectrum_37.valuation_le_one d),
        (map_ne_zero _).2 hd0Impl, ?_⟩
      rw [← hIsFractionRingDivSurjective_3, ← map_mul, div_mul_cancel₀ _ hd0Impl]
    · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := hfr (y i)
      exact ⟨φ r, hmapImpl hr, φ s, hmapImpl hs, (map_ne_zero _).2 hs0, by rw [← map_mul, hrs]⟩
  have hLENeZero : (l : 𝓞 E) ∈ heightOneSpectrum_37.asIdeal := by
    have h1 : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 valuationInProof_86
    have h2 := (isAbovePlace_4 (l : L)).2 h1
    rw [map_natCast] at h2
    exact (heightOneSpectrum_37.valuation_lt_one_iff_mem (K := E) (l : 𝓞 E)).1 (by simpa using h2)
  let u' : Fin g → R := fun i => ⟨φ (u i), condMembership i⟩
  obtain ⟨O, hO⟩ := computableInProof_172 E intermediateFieldAdjoin_56 g l e heightOneSpectrum_37 R u' D' ev hl hLENeZero algebraMapRatFunc_6 (isFractionRingInProof_8 R hValuationIdentity)
    hFiniteDimensionalEqIntermediate_2 (fun c hc => ⟨baseIntermediateFieldMem c hc, hFormallyEtale_4 c hc _⟩) hFormallyEtale_3 (fun i j => hPowIdentity_202 i j) matrixCondition_91
  refine hallImpl E intermediateFieldAdjoin_56 heightOneSpectrum_37 hcomp isAbovePlace_4 ⟨fun i => ev (u' i), O, fun i => hFormallyEtale_3 _, ?_⟩
  convert hO using 3
  rw [he]
  push_cast
  ring

end Arithmetic.AbelianHeights.Neron.LogConditionCondition_3

namespace Arithmetic.AbelianHeights.Neron

public theorem arithmeticAbelianHeights_140 : LogConditionCondition_3 :=
  LogConditionCondition_3.padicValNatFactorial LogConditionCondition_3.intermediateFieldAdjoin_30 LogConditionCondition_3.intermediateFieldAlgebraicClosure_5
    LogConditionCondition_3.algebraMapSubtype LogConditionCondition_3.mvPolynomialAeval_32

end Arithmetic.AbelianHeights.Neron
