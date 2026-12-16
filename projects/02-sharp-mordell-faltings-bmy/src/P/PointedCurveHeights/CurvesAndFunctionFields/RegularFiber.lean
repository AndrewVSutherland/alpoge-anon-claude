import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace NumberFieldFinitePlaceCondition_22

open NumberField Module IntermediateField TensorProduct

theorem formallySmoothInProof_7 {R S k k' A : Type} [CommRing R] [CommRing S] [Algebra R S] [Field k]
    [Algebra R k] [Field k'] [CommRing A] [Algebra k' A] [Algebra.FormallySmooth k' A]
    (e : k ≃+* k') (β : S →+* A)
    (hc : ∀ r, β (algebraMap R S r) = algebraMap k' A (e (algebraMap R k r)))
    (T : Submonoid R) (hT : ∀ x : k, ∃ a, ∃ s ∈ T, x * algebraMap R k s = algebraMap R k a)
    (hNeInProof : ∀ s ∈ T, algebraMap R k s ≠ 0)
    (hsurj : ∀ y : A, ∃ b, ∃ s ∈ T, y * β (algebraMap R S s) = β b)
    (hkerImpl : ∀ b, β b = 0 → (1 : k) ⊗ₜ[R] b = 0) :
    Algebra.FormallySmooth k (k ⊗[R] S) := by
  let : Algebra k k' := e.toRingHom.toAlgebra
  let : Algebra k A := ((algebraMap k' A).comp e.toRingHom).toAlgebra
  let : Algebra R A := ((algebraMap k A).comp (algebraMap R k)).toAlgebra
  have : IsScalarTower k k' A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R k A := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth k k' :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl : k ≃ₐ[k] k')
  have : Algebra.FormallySmooth k A := .comp k k' A
  let commutesInProof_2 : S →ₐ[R] A := { β with commutes' := fun r => hc r }
  let KInProof : k ⊗[R] S →ₐ[k] A :=
    Algebra.TensorProduct.lift (Algebra.ofId k A) commutesInProof_2 fun _ _ => Commute.all _ _
  have hL : ∀ x b, KInProof (x ⊗ₜ b) = algebraMap k A x * β b := fun x b => by
    rw [Algebra.TensorProduct.lift_tmul]; rfl
  have hSStrictBound : ∀ s, β (algebraMap R S s) = algebraMap k A (algebraMap R k s) := fun s => hc s
  have mvPolynomialEqEval : ∀ z : k ⊗[R] S, ∃ b, ∃ s ∈ T, z = (algebraMap R k s)⁻¹ ⊗ₜ b := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x b =>
      obtain ⟨a, s, hs, h⟩ := hT x
      refine ⟨a • b, s, hs, ?_⟩
      have hx : x = (algebraMap R k s)⁻¹ * algebraMap R k a := by
        rw [← h, mul_comm x, ← mul_assoc, inv_mul_cancel₀ (hNeInProof s hs), one_mul]
      rw [hx, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    | add x y hx hy =>
      obtain ⟨b, s, hs, rfl⟩ := hx
      obtain ⟨b', s', hs', rfl⟩ := hy
      refine ⟨s' • b + s • b', s * s', T.mul_mem hs hs', ?_⟩
      have h1 : (algebraMap R k s)⁻¹ = algebraMap R k s' * (algebraMap R k (s * s'))⁻¹ := by
        rw [map_mul]; field_simp [hNeInProof s hs, hNeInProof s' hs']
      have h2 : (algebraMap R k s')⁻¹ = algebraMap R k s * (algebraMap R k (s * s'))⁻¹ := by
        rw [map_mul]; field_simp [hNeInProof s hs, hNeInProof s' hs']
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def,
        ← h1, ← h2]
  have bij : Function.Bijective KInProof := by
    refine ⟨(injective_iff_map_eq_zero KInProof).2 fun z hz => ?_, fun y => ?_⟩
    · obtain ⟨b, s, hs, rfl⟩ := mvPolynomialEqEval z
      rw [hL] at hz
      have hb : β b = 0 := by
        have h2 := congrArg (algebraMap k A (algebraMap R k s) * ·) hz
        simpa [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hNeInProof s hs)] using h2
      have h1 := hkerImpl b hb
      rw [show (algebraMap R k s)⁻¹ ⊗ₜ[R] b = (algebraMap R k s)⁻¹ • ((1 : k) ⊗ₜ[R] b) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], h1, smul_zero]
    · obtain ⟨b, s, hs, h⟩ := hsurj y
      refine ⟨(algebraMap R k s)⁻¹ ⊗ₜ b, ?_⟩
      rw [hL, ← h, hSStrictBound, mul_comm y, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hNeInProof s hs), map_one,
        one_mul]
  exact .of_equiv (AlgEquiv.ofBijective KInProof bij).symm

end NumberFieldFinitePlaceCondition_22

namespace NumberFieldFinitePlaceCondition_22

open NumberField Module IntermediateField TensorProduct

theorem finiteTypeSubring {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K)
    (h : Module.Finite (Algebra.adjoin R {t}) (integralClosure (Algebra.adjoin R {t}) K)) :
    Algebra.FiniteType R (existsCharZeroIsAlgClosed_2 R t) := by
  have h1 : Algebra.FiniteType R (Algebra.adjoin R {t}) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have h2 : Algebra.FiniteType R (integralClosure (Algebra.adjoin R {t}) K) :=
    h1.trans inferInstance
  let e : integralClosure (Algebra.adjoin R {t}) K ≃ₐ[R] existsCharZeroIsAlgClosed_2 R t :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  exact h2.equiv e

end NumberFieldFinitePlaceCondition_22

namespace NumberFieldFinitePlaceCondition_22

open NumberField Module IntermediateField TensorProduct

theorem natDegreeLtDerivative (hc : Field.ValuationSubringIdealCondition_2) {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    SubalgebraFiniteTypeFiniteTypeQuot (existsCharZeroIsAlgClosed_2 k t) := by
  obtain ⟨h1, h2, h3, -⟩ := hc k K t ht hfin
  refine ⟨finiteTypeSubring t h1, h2, ?_⟩
  have : FaithfulSMul (existsCharZeroIsAlgClosed_2 k t) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine .of_field _ _ fun z => ?_
  obtain ⟨c, hc, hc0, hcz⟩ := h3 z
  refine ⟨⟨c * z, hcz⟩, ⟨c, isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {t}))⟩, ?_⟩
  change z = c * z / c
  rw [mul_div_cancel_left₀ _ hc0]

theorem algebraMapLocalization (hc : Field.ValuationSubringIdealCondition_2) (hs : SubalgebraSmoothCondition) {k K : Type} [Field k] [PerfectField k]
    [Field K] [Algebra k K] (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.FormallySmooth k (existsCharZeroIsAlgClosed_2 k t) :=
  (hs k K ⟨t, ht, hfin⟩ _ (natDegreeLtDerivative hc t ht hfin)).1.formallySmooth

end NumberFieldFinitePlaceCondition_22

namespace NumberFieldFinitePlaceCondition_22

open NumberField Module IntermediateField TensorProduct

section PlaceImpl
variable {F : Type} [Field F] [NumberField F] {w : FinitePlace F} {O : Subring F}

theorem oEqMaximalIdeal_2 (h : ∀ a, a ∈ O ↔ w a ≤ 1) : O = (w.maximalIdeal.valuation F).integer := by
  ext a
  rw [h, Valuation.mem_integer_iff, ← w.norm_embedding_eq, FinitePlace.norm_embedding',
    ← NNReal.coe_one, NNReal.coe_le_coe,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem isDiscreteValuationRingInProof (h : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  obtain rfl := oEqMaximalIdeal_2 h
  infer_instance

theorem isFractionRingField (h : ∀ a, a ∈ O ↔ w a ≤ 1) : IsFractionRing O F := by
  obtain rfl := oEqMaximalIdeal_2 h
  infer_instance

theorem iEqIsLocalRing {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (I : Ideal R) [I.IsPrime] : I = ⊥ ∨ I = IsLocalRing.maximalIdeal R := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · exact Or.inr (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance hI))

end PlaceImpl

section Red
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}
  (D : Field.NumberFieldFinrankCondition F K g)

theorem valuationIff_12 (f : D.V) : D.ρ f = 0 ↔ D.V.valuation f.1 < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff,
    ← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective D.ρ D.gEqInl), RingHom.mem_ker]

theorem algebraMapMembership (a : F) : algebraMap F K a ∈ D.V ↔ a ∈ D.O := (D.mem a).2.trans (D.mem a).1.symm

theorem algebraMapMembership_10 (f : D.V) (hf : f.1 ∈ (algebraMap F K).range) :
    D.ρ f ∈ (algebraMap D.κ D.L).range := by
  have h : D.ρ f ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨f, hf, rfl⟩
  rwa [D.constants] at h

theorem bNeMvPolynomial : ∃ τ : D.O →+* D.κ, Function.Surjective τ ∧
    ∀ (a : D.O) (f : D.V), f.1 = algebraMap F K a → D.ρ f = algebraMap D.κ D.L (τ a) := by
  let c : D.O →+* D.V :=
    ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (algebraMapMembership D a).2 a.2
  have inj := (algebraMap D.κ D.L).injective
  choose t ht using fun a : D.O => algebraMapMembership_10 D (c a) ⟨a, rfl⟩
  refine ⟨⟨⟨⟨t, inj ?_⟩, fun a b => inj ?_⟩, inj ?_, fun a b => inj ?_⟩, fun x => ?_,
    fun a f hf => ?_⟩
  · simp only [ht, map_one]
  · simp only [ht, map_mul]
  · simp only [ht, map_zero]
  · simp only [ht, map_add]
  · obtain ⟨f, ⟨a, ha⟩, hf⟩ : algebraMap D.κ D.L x ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [D.constants]; exact ⟨x, rfl⟩
    refine ⟨⟨a, (algebraMapMembership D a).1 (ha ▸ f.2)⟩, inj ((ht _).trans ?_)⟩
    rw [← hf]
    exact congrArg D.ρ (Subtype.ext ha)
  · exact (congrArg D.ρ (Subtype.ext hf)).trans (ht a).symm

theorem valueNeZero_214 : D.ρ D.φ ≠ 0 := fun h => D.regular.1 (h ▸ zero_mem _)

theorem valuationEqOne_55 : D.V.valuation D.φ.1 = 1 :=
  (D.V.valuation_le_one D.φ).antisymm
    (not_lt.1 fun h => valueNeZero_214 D ((valuationIff_12 D _).2 h))

theorem transcendentalFiniteDimensional_2 : Transcendental F D.φ.1 ∧ FiniteDimensional F⟮D.φ.1⟯ K :=
  (D.genusImpl.1.2 _ fun h => D.regular.1 (algebraMapMembership_10 D _ h)).imp_right And.left

theorem transcendentalFiniteDimensional :
    Transcendental D.κ (D.ρ D.φ) ∧ FiniteDimensional D.κ⟮D.ρ D.φ⟯ D.L :=
  (D.genusImpl.2.2 _ D.regular.1).imp_right And.left

theorem fMemO_2 {f : K} (hf : f ∈ Algebra.adjoin D.O {D.φ.1}) : f ∈ D.V := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ D.φ.2
  | algebraMap a => exact (algebraMapMembership D a).2 a.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem adjoinMembership_12 (f : D.V) (hf : f.1 ∈ Algebra.adjoin D.O {D.φ.1}) :
    D.ρ f ∈ Algebra.adjoin D.κ {D.ρ D.φ} := by
  obtain ⟨f, hV⟩ := f
  change f ∈ _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (congrArg D.ρ (Subtype.ext hx))
  | algebraMap a =>
    obtain ⟨b, hb⟩ := algebraMapMembership_10 D ⟨_, hV⟩ ⟨a, rfl⟩
    exact hb ▸ Subalgebra.algebraMap_mem _ b
  | add x y hx' hy' hx hy =>
    exact (map_add D.ρ ⟨x, fMemO_2 D hx'⟩ ⟨y, fMemO_2 D hy'⟩).symm ▸
      add_mem (hx _) (hy _)
  | mul x y hx' hy' hx hy =>
    exact (map_mul D.ρ ⟨x, fMemO_2 D hx'⟩ ⟨y, fMemO_2 D hy'⟩).symm ▸
      mul_mem (hx _) (hy _)

def adjoinInProof_5 : Algebra.adjoin D.O {D.φ.1} →+* D.V :=
  (Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict D.V fun f => fMemO_2 D f.2

theorem xMemO_2 {f : K} (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f) : f ∈ D.V := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (hf.map_of_comp_eq (adjoinInProof_5 D) (RingHom.id K) (RingHom.ext fun _ => rfl) : IsIntegral D.V f)
  exact (show y.1 = f from hy) ▸ y.2

theorem isIntegralAdjoin_15 (f : D.V) (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1) :
    IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) (D.ρ f) := by
  let := (adjoinInProof_5 D).toAlgebra
  have : IsScalarTower (Algebra.adjoin D.O {D.φ.1}) D.V K := .of_algebraMap_eq fun _ => rfl
  have h : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f :=
    (isIntegral_algebraMap_iff (B := K)).1 hf
  exact h.map_of_comp_eq ((D.ρ.comp (adjoinInProof_5 D)).codRestrict (Algebra.adjoin D.κ {D.ρ D.φ})
    fun x => adjoinMembership_12 D _ x.2) D.ρ (RingHom.ext fun _ => rfl)

def fderivIdentity : D.V :=
  ⟨D.φ.1⁻¹, (D.V.valuation_le_one_iff _).1 (by rw [map_inv₀, valuationEqOne_55, inv_one])⟩

theorem matrixZModMembership : D.ρ (fderivIdentity D) = (D.ρ D.φ)⁻¹ := by
  have h : D.φ.1 ≠ 0 := fun h => by simpa [h] using valuationEqOne_55 D
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_one D.ρ]
  exact congrArg D.ρ (Subtype.ext (inv_mul_cancel₀ h))

theorem intermediateFieldIdentity_8 {k E : Type} [Field k] [Field E] [Algebra k E] (x : E) : k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)))

def swap : Field.NumberFieldFinrankCondition F K g := { D with
  φ := fderivIdentity D
  regular := by
    rw [matrixZModMembership, intermediateFieldIdentity_8, show (fderivIdentity D).1 = D.φ.1⁻¹ from rfl, intermediateFieldIdentity_8]
    exact ⟨fun ⟨a, ha⟩ => D.regular.1 ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩, D.regular.2⟩ }

end Red

end NumberFieldFinitePlaceCondition_22

namespace NumberFieldFinitePlaceCondition_22

open NumberField Module IntermediateField TensorProduct

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem xIdentity_177 {R k L : Type} [CommRing R] [CommRing k] [CommRing L] [Algebra R L] [Algebra k L]
    (S : Subalgebra R L) (A : Subalgebra k L) (h : ∀ x ∈ S, x ∈ A) : ∃ β : S →+* A, ∀ x, (β x : L) = x :=
  ⟨S.val.toRingHom.codRestrict A fun x => h x.1 x.2, fun _ => rfl⟩

theorem formallySmoothIdeal {R S k A : Type} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Field k] [Algebra R k]
    [IsFractionRing R k] [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A] (β : S →+* A)
    (hc : ∀ r, β (algebraMap R S r) = algebraMap k A (algebraMap R k r))
    (hs : ∀ y, ∃ b, ∃ s ∈ nonZeroDivisors R, y * β (algebraMap R S s) = β b) (hz : ∀ b, β b = 0 → b = 0) :
    Algebra.FormallySmooth (⊥ : Ideal R).ResidueField ((⊥ : Ideal R).Fiber S) := by
  refine formallySmoothInProof_7 (IsLocalization.algEquiv (nonZeroDivisors R) (⊥ : Ideal R).ResidueField k).toRingEquiv β
    (fun r => (hc r).trans (congrArg _ (AlgEquiv.commutes _ r).symm)) (nonZeroDivisors R) (fun x => ?_)
    (fun s hs => ?_) hs (fun b hb => ?_)
  · obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) x
    exact ⟨a, s, s.2, h⟩
  · exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  · rw [hz b hb, TensorProduct.tmul_zero]

theorem nonZeroDivisorsIdentity_2 (E : DegreeMvPolynomialCondition) (D : Field.NumberFieldFinrankCondition F K g)
    (β : existsCharZeroIsAlgClosed_2 D.O D.φ.1 →+* existsCharZeroIsAlgClosed_2 F D.φ.1) (h : ∀ x, (β x : K) = x)
    (y : existsCharZeroIsAlgClosed_2 F D.φ.1) : ∃ b, ∃ s ∈ nonZeroDivisors D.O,
      y * β (algebraMap D.O _ s) = β b := by
  obtain ⟨-, -, hvalImpl, hclImpl⟩ := E.regular F K g D
  obtain ⟨-, hclImpl⟩ := hclImpl D.φ.1 (Set.mem_insert _ _)
  obtain ⟨a, ha⟩ := hvalImpl y.1
  by_cases hy : y.1 ∈ D.V
  · refine ⟨⟨y.1, (hclImpl y.1).2 ⟨hy, y.2⟩⟩, 1, one_mem _, Subtype.ext ?_⟩
    rw [map_one, map_one, mul_one, h]
  · have hy' : 1 < D.V.valuation y.1 := not_le.1 fun h => hy ((D.V.valuation_le_one_iff _).1 h)
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha; simp [ha] at hy'
    have hinv : algebraMap F K a⁻¹ ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_inv₀, map_inv₀, ← ha]
      exact (inv_lt_one_of_one_lt₀ hy').le
    have hs : a⁻¹ ∈ D.O := (algebraMapMembership D _).1 hinv
    have hb : algebraMap F K a⁻¹ * y.1 ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_mul, ha, ← map_mul D.V.valuation,
        ← map_mul (algebraMap F K), inv_mul_cancel₀ ha0, map_one, map_one]
    refine ⟨⟨_, (hclImpl _).2 ⟨hb, (existsCharZeroIsAlgClosed_2 F D.φ.1).mul_mem (Subalgebra.algebraMap_mem _ a⁻¹) y.2⟩⟩,
      ⟨a⁻¹, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h' => ?_, Subtype.ext ?_⟩
    · exact inv_ne_zero ha0 ((Subtype.ext_iff.1 h').trans (ZeroMemClass.coe_zero _))
    · rw [MulMemClass.coe_mul, h, h, Subalgebra.coe_algebraMap,
        IsScalarTower.algebraMap_apply D.O F K, mul_comm]
      rfl

theorem bEqZero_7 (D : Field.NumberFieldFinrankCondition F K g)
    (β : existsCharZeroIsAlgClosed_2 D.O D.φ.1 →+* existsCharZeroIsAlgClosed_2 F D.φ.1) (h : ∀ x, (β x : K) = x)
    (b : existsCharZeroIsAlgClosed_2 D.O D.φ.1) (hb : β b = 0) : b = 0 := by
  apply Subtype.ext
  rw [← h, hb, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]

theorem specIdentity (E : DegreeMvPolynomialCondition) (hs : SubalgebraSmoothCondition) (D : Field.NumberFieldFinrankCondition F K g) [IsFractionRing D.O F] :
    Algebra.FormallySmooth (⊥ : Ideal D.O).ResidueField
      ((⊥ : Ideal D.O).Fiber (existsCharZeroIsAlgClosed_2 D.O D.φ.1)) := by
  obtain ⟨β, h⟩ := xIdentity_177 (existsCharZeroIsAlgClosed_2 D.O D.φ.1) (existsCharZeroIsAlgClosed_2 F D.φ.1)
    fun f hf => (((E.regular F K g D).2.2.2 D.φ.1 (Set.mem_insert _ _)).2 f |>.1 hf).2
  obtain ⟨htrImpl, hfin⟩ := transcendentalFiniteDimensional_2 D
  have := algebraMapLocalization E.closure hs D.φ.1 htrImpl hfin
  refine formallySmoothIdeal (k := F) β (fun r => Subtype.ext ?_) (nonZeroDivisorsIdentity_2 E D β h) (bEqZero_7 D β h)
  rw [h, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem formallySmoothIsLocalRing (E : DegreeMvPolynomialCondition) (hs : SubalgebraSmoothCondition) (D : Field.NumberFieldFinrankCondition F K g)
    [IsLocalRing D.O] :
    Algebra.FormallySmooth (IsLocalRing.maximalIdeal D.O).ResidueField
      ((IsLocalRing.maximalIdeal D.O).Fiber (existsCharZeroIsAlgClosed_2 D.O D.φ.1)) := by
  obtain ⟨hκ, -, hvalImpl, hclImpl⟩ := E.regular F K g D
  obtain ⟨-, hclImpl⟩ := hclImpl D.φ.1 (Set.mem_insert _ _)
  have carrierInProof_18 := E.gEqInl F K g D
  obtain ⟨htrImpl, hfin⟩ := transcendentalFiniteDimensional D
  have := algebraMapLocalization E.closure hs (D.ρ D.φ) htrImpl hfin
  obtain ⟨τ, hτ, hOfComplex⟩ := bNeMvPolynomial D
  let m := IsLocalRing.maximalIdeal D.O
  let k := m.ResidueField
  have hkerImpl : m ≤ RingHom.ker τ := (IsLocalRing.ker_eq_maximalIdeal τ hτ).ge
  have hunit : m.primeCompl ≤ (IsUnit.submonoid D.κ).comap τ := fun x hx => by
    have hu : IsUnit x := by
      by_contra h
      exact hx ((IsLocalRing.mem_maximalIdeal x).2 h)
    exact (IsUnit.mem_submonoid_iff _).2 (hu.map τ)
  let ℓ := Ideal.ResidueField.lift m τ hkerImpl hunit
  have hℓ : ∀ r, ℓ (algebraMap D.O k r) = τ r := Ideal.ResidueField.lift_algebraMap _ _ _ hunit
  let e : k ≃+* D.κ := RingEquiv.ofBijective ℓ ⟨ℓ.injective, fun y => by
    obtain ⟨r, hr⟩ := hτ y
    exact ⟨algebraMap D.O k r, (hℓ r).trans hr⟩⟩
  let ι : existsCharZeroIsAlgClosed_2 D.O D.φ.1 →+* D.V :=
    (existsCharZeroIsAlgClosed_2 D.O D.φ.1).val.toRingHom.codRestrict D.V fun x => xMemO_2 D x.2
  let β : existsCharZeroIsAlgClosed_2 D.O D.φ.1 →+* existsCharZeroIsAlgClosed_2 D.κ (D.ρ D.φ) :=
    (D.ρ.comp ι).codRestrict (existsCharZeroIsAlgClosed_2 D.κ (D.ρ D.φ)) fun x => isIntegralAdjoin_15 D (ι x) x.2
  refine formallySmoothInProof_7 e β (fun r => Subtype.ext ?_) ⊥ (fun x => ?_) (fun s hs => ?_) (fun y => ?_)
    (fun b hb => ?_)
  · show D.ρ (ι (algebraMap D.O _ r)) =
      ((algebraMap D.κ (existsCharZeroIsAlgClosed_2 D.κ (D.ρ D.φ)) (ℓ (algebraMap D.O k r)) :
        existsCharZeroIsAlgClosed_2 D.κ (D.ρ D.φ)) : D.L)
    rw [Subalgebra.coe_algebraMap, hℓ]
    refine hOfComplex r _ ?_
    show ((algebraMap D.O (existsCharZeroIsAlgClosed_2 D.O D.φ.1) r : existsCharZeroIsAlgClosed_2 D.O D.φ.1) : K) = _
    rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply D.O F K]
    rfl
  · obtain ⟨a, ha⟩ := Ideal.algebraMap_residueField_surjective m x
    exact ⟨a, 1, one_mem _, by rw [map_one, mul_one, ha]⟩
  · rw [Submonoid.mem_bot.1 hs, map_one]
    exact one_ne_zero
  · obtain ⟨f, hf, hfy⟩ := (carrierInProof_18 y.1).1 y.2
    refine ⟨⟨f.1, hf⟩, 1, one_mem _, ?_⟩
    rw [map_one, map_one, mul_one]
    exact Subtype.ext hfy.symm
  · have hb0Impl : D.ρ (ι b) = 0 := by
      have := congrArg Subtype.val hb
      rwa [ZeroMemClass.coe_zero] at this
    have hvImpl : D.V.valuation b.1 < 1 := (valuationIff_12 D _).1 hb0Impl
    by_cases hz : b.1 = 0
    · rw [show b = 0 from Subtype.ext hz, TensorProduct.tmul_zero]
    obtain ⟨a, ha⟩ := hvalImpl b.1
    have hvb : D.V.valuation b.1 ≠ 0 := by simpa using hz
    have ha0 : a ≠ 0 := fun h => hvb (by rw [ha, h, map_zero, map_zero])
    have haVImpl : algebraMap F K a ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, ← ha]; exact hvImpl.le
    let a' : D.O := ⟨a, (algebraMapMembership D a).1 haVImpl⟩
    have ham : a' ∈ m := by
      change a' ∈ IsLocalRing.maximalIdeal D.O
      rw [← IsLocalRing.ker_eq_maximalIdeal τ hτ, RingHom.mem_ker]
      have h1 := hOfComplex a' ⟨_, haVImpl⟩ rfl
      rw [(valuationIff_12 D _).2 (by rw [← ha]; exact hvImpl)] at h1
      exact (algebraMap D.κ D.L).injective (h1.symm.trans (map_zero _).symm)
    have hV' : algebraMap F K a⁻¹ * b.1 ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_mul, ha, ← map_mul D.V.valuation,
        ← map_mul (algebraMap F K), inv_mul_cancel₀ ha0, map_one, map_one]
    let b' : existsCharZeroIsAlgClosed_2 D.O D.φ.1 := ⟨_, (hclImpl _).2 ⟨hV', (existsCharZeroIsAlgClosed_2 F D.φ.1).mul_mem
      (Subalgebra.algebraMap_mem _ a⁻¹) ((hclImpl b.1).1 b.2).2⟩⟩
    have hbbImpl : b = a' • b' := Subtype.ext (by
      rw [SetLike.val_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply D.O F K]
      show b.1 = algebraMap F K a * (algebraMap F K a⁻¹ * b.1)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul])
    rw [hbbImpl, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      (Ideal.algebraMap_residueField_eq_zero).2 ham, TensorProduct.zero_tmul]

theorem smoothAdjoin_2 (E : DegreeMvPolynomialCondition) (hs : SubalgebraSmoothCondition) (D : Field.NumberFieldFinrankCondition F K g) :
    Algebra.Smooth D.O (existsCharZeroIsAlgClosed_2 D.O D.φ.1) ∧
      Module.Finite (Algebra.adjoin D.O {D.φ.1})
        (integralClosure (Algebra.adjoin D.O {D.φ.1}) K) := by
  have hmem : ∀ a, a ∈ D.O ↔ D.w a ≤ 1 := fun a => (D.mem a).1
  have := isDiscreteValuationRingInProof hmem
  have := isFractionRingField hmem
  obtain ⟨-, -, -, hclImpl⟩ := E.regular F K g D
  obtain ⟨hmodImpl, -⟩ := hclImpl D.φ.1 (Set.mem_insert _ _)
  refine ⟨?_, hmodImpl⟩
  have : Algebra.FinitePresentation D.O (existsCharZeroIsAlgClosed_2 D.O D.φ.1) :=
    Algebra.FinitePresentation.of_finiteType.1 (finiteTypeSubring _ hmodImpl)
  have : Module.Flat D.O (existsCharZeroIsAlgClosed_2 D.O D.φ.1) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro b ⟨⟨r, hr⟩, h⟩
    have h2 : (r • b : existsCharZeroIsAlgClosed_2 D.O D.φ.1) = 0 := h
    have h' : algebraMap D.O K r * b.1 = 0 := by
      have := congrArg Subtype.val h2
      rwa [SetLike.val_smul, ZeroMemClass.coe_zero, Algebra.smul_def] at this
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact absurd (Subtype.ext ((algebraMap F K).injective (h0.trans (map_zero _).symm)))
        (nonZeroDivisors.ne_zero hr)
    · exact (Submodule.mem_bot _).2 (Subtype.ext h0)
  refine Algebra.Smooth.of_formallySmooth_fiber fun I _ => ?_
  rcases iEqIsLocalRing I with rfl | rfl
  · exact specIdentity E hs D
  · exact formallySmoothIsLocalRing E hs D

end Main

end NumberFieldFinitePlaceCondition_22


theorem hconstToSubring : EtaleChartCondition := by
  intro E _ _ hs F K _ _ _ _ w O g hO hF hred
  obtain ⟨V, κ, L, _, _, _, ρ, φ, hV, hρ, hconst, hgen, hφ, hdegImpl⟩ := hred
  let D : Field.NumberFieldFinrankCondition F K g :=
    { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := φ
      mem := fun a => ⟨hO a, hV a⟩, gEqInl := hρ, constants := hconst, genusImpl := ⟨hF, hgen⟩
      regular := ⟨hφ, hdegImpl⟩ }
  refine ⟨φ.1, (NumberFieldFinitePlaceCondition_22.transcendentalFiniteDimensional_2 D).1, ?_⟩
  rintro ψ (rfl | rfl)
  · exact NumberFieldFinitePlaceCondition_22.smoothAdjoin_2 E hs D
  · exact NumberFieldFinitePlaceCondition_22.smoothAdjoin_2 E hs (NumberFieldFinitePlaceCondition_22.swap D)

end Arithmetic.SmoothCurve
