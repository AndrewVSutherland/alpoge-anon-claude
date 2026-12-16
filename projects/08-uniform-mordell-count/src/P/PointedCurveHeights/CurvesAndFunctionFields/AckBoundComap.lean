import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace NumberFieldIsAlgClosureCondition_2
open IntermediateField Polynomial

theorem wMembership_13 {L : Type} [Field L] (W : ValuationSubring L) (y : W) (h : IsUnit y) :
    (y : L)⁻¹ ∈ W := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  have : (y : L) * z = 1 := by simpa using congrArg Subtype.val hz
  rw [inv_eq_of_mul_eq_one_right this]; exact z.2

theorem isUnitInProof_72 {L : Type} [Field L] (W : ValuationSubring L) (y : W)
    (h0 : (y : L) ≠ 0) (h : (y : L)⁻¹ ∈ W) : IsUnit y :=
  IsUnit.of_mul_eq_one (a := y) ⟨_, h⟩ (Subtype.ext (by simp [mul_inv_cancel₀ h0]))

theorem isAlgClosedInProof_7 {k E : Type} [Field k] [IsAlgClosed k] [Field E]
    (A : ValuationSubring k) (τ : A →+* E) (hτ : Function.Surjective τ) : IsAlgClosed E := by
  refine IsAlgClosed.of_exists_root _ fun p hmonImpl hirr => ?_
  obtain ⟨q, hq, hdegImpl, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => hτ _) hmonImpl
  have hp1 : p.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by rw [hmonImpl.natDegree_eq_zero.1 h]; exact isUnit_one)
  have hd : (q.map A.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Subtype.val_injective]
    exact Polynomial.degree_ne_of_natDegree_ne (hdegImpl ▸ hp1)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  have hx0 : Polynomial.eval₂ A.subtype x q = 0 := by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hx; exact hx
  have hint : IsIntegral A x := ⟨q, hqm, hx0⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨τ y, ?_⟩
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_hom]
  have : Polynomial.eval y q = 0 := by
    apply Subtype.val_injective
    have := Polynomial.eval₂_hom A.subtype y (p := q)
    simp only [ValuationSubring.coe_subtype] at this
    rw [← this]; simpa using hx0
  rw [this, map_zero]

theorem algebraMapEqZero_38 {F k : Type} [Field F] [Field k] [Algebra F k] (B : ValuationSubring k)
    (a : k) (ha : IsAlgebraic F a) : ∃ p : F[X], (∀ i, algebraMap F k (p.coeff i) ∈ B) ∧
      (∃ i, B.valuation (algebraMap F k (p.coeff i)) = 1) ∧ aeval a p = 0 := by
  obtain ⟨p, hp0, hpa⟩ := ha
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => B.valuation (algebraMap F k (p.coeff j))) (Polynomial.nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  have hvImpl : B.valuation (algebraMap F k (p.coeff i)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  refine ⟨Polynomial.C (p.coeff i)⁻¹ * p, fun j => ?_, ⟨i, ?_⟩, ?_⟩
  · rw [Polynomial.coeff_C_mul, ← B.valuation_le_one_iff, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hj : j ∈ p.support
    · exact (inv_mul_le_one₀ (zero_lt_iff.2 hvImpl)).2 (hmax j hj)
    · rw [Polynomial.notMem_support_iff.1 hj]; simp
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc]; simp
  · simp [hpa]

theorem valuationIdentity_28 {K L : Type} [Field K] [Field L] [Algebra K L] (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, (∀ f ∈ V, algebraMap K L f ∈ W) ∧
      ∀ f ∈ V, (algebraMap K L f)⁻¹ ∈ W → f⁻¹ ∈ V := by
  obtain ⟨W, hle, hloc⟩ := LocalSubring.exists_le_valuationSubring
    (LocalSubring.map (algebraMap K L) V.toLocalSubring)
  refine ⟨W, fun f hf => hle ⟨f, hf, rfl⟩, fun f hf hinv => ?_⟩
  by_cases h0 : f = 0
  · simp [h0]
  let y : (LocalSubring.map (algebraMap K L) V.toLocalSubring).toSubring :=
    ⟨algebraMap K L f, ⟨f, hf, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle y) :=
    IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by simp [y, h0]))
  have hy : IsUnit y := isUnit_of_map_unit _ _ hu
  obtain ⟨z, hz⟩ := hy.exists_right_inv
  obtain ⟨g, hg, hgzImpl⟩ := z.2
  have hfg : algebraMap K L (f * g) = 1 := by
    rw [map_mul, hgzImpl]; simpa [y] using congrArg Subtype.val hz
  have : f * g = 1 := (algebraMap K L).injective (by rw [hfg, map_one])
  rw [inv_eq_of_mul_eq_one_right this]; exact hg

end NumberFieldIsAlgClosureCondition_2

theorem ackBoundComap : DegreeLeBoundedDegreeCondition := by
  intro hE hFG hEF arithmeticEffectiveForm_61 hDL _
  intro F K k L _ _ _ _ _ _ _ _ _ _ _ _ _ g w hadj hgen hred
  obtain ⟨V, κ, hLNonneg, _, _, _, ackBound_4, φ, hV, kInProof, hcon, hgen0, hφ, hdegImpl⟩ := hred
  have hfin : Finite κ := by
    let D : MilnorWood.Field.NumberFieldFinrankCondition F K g :=
      { w := w, O := (V.comap (algebraMap F K)).toSubring, V := V, κ := κ, L := hLNonneg, ρ := ackBound_4,
        φ := φ, mem := fun a => ⟨hV a, hV a⟩, gEqInl := kInProof, constants := hcon,
        genusImpl := ⟨hgen, hgen0⟩, regular := ⟨hφ, hdegImpl⟩ }
    exact (hE.regular F K g D).1
  have : PerfectField κ := PerfectField.ofFinite
  have hIsFunctionFieldIdentity_2 : IsFunctionFieldImpl F K := (((hFG F K).1 g).1 hgen).1
  have hIsFunctionFieldIdentity : IsFunctionFieldImpl κ hLNonneg := (((hFG κ hLNonneg).1 g).1 hgen0).1
  have mvPolynomialInProof_1026 : φ.1 ∉ (algebraMap F K).range := by
    rintro ⟨a, ha⟩
    apply hφ
    have : ackBound_4 φ ∈ ((algebraMap κ hLNonneg).range : Set hLNonneg) := by
      rw [← hcon]; exact ⟨φ, ⟨a, ha⟩, rfl⟩
    exact this
  have hResidueField := hgen.2 φ.1 mvPolynomialInProof_1026
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic F k := IsAlgClosure.isAlgebraic
  obtain ⟨hTraceIdentity_3, hSubfieldIdentity_10⟩ := (hEF F K k L hIsFunctionFieldIdentity_2 inferInstance hadj).2.2 φ.1 hResidueField.1
  obtain ⟨W, hWV, hIsUnitEqBy⟩ := NumberFieldIsAlgClosureCondition_2.valuationIdentity_28 (L := L) V
  let ι : V →+* W := (algebraMap K L).restrict V W hWV
  have hResultantIdentity : ∀ y : W, IsLocalRing.residue W y = 0 ↔ ¬ IsUnit y := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hOverEqArithmetic : ∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1 := by
    intro a
    rw [IsScalarTower.algebraMap_apply F K L]
    refine ⟨fun h => ?_, fun h => hWV _ ((hV a).2 h)⟩
    by_contra hw
    have hSupportIdentity_3 : algebraMap F K a ∉ V := fun h' => hw ((hV a).1 h')
    have hinv : (algebraMap F K a)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left hSupportIdentity_3
    exact hSupportIdentity_3 (by simpa using hIsUnitEqBy _ hinv (by simpa using h))
  have hkerImpl : RingHom.ker ackBound_4 ≤ RingHom.ker ((IsLocalRing.residue W).comp ι) := by
    intro v hvImpl
    rw [RingHom.mem_ker] at hvImpl ⊢
    rw [RingHom.comp_apply, hResultantIdentity]
    intro hu
    have h0 : (v : K) ≠ 0 := by
      intro h0
      have : ι v = 0 := Subtype.ext (by simp [ι, h0])
      exact not_isUnit_zero (this ▸ hu)
    have hvu : IsUnit v := NumberFieldIsAlgClosureCondition_2.isUnitInProof_72 V v h0
      (hIsUnitEqBy v v.2 (NumberFieldIsAlgClosureCondition_2.wMembership_13 W (ι v) hu))
    exact (hvu.map ackBound_4).ne_zero hvImpl
  let ψ : hLNonneg →+* IsLocalRing.ResidueField W := ackBound_4.liftOfSurjective kInProof ⟨_, hkerImpl⟩
  have hψ : ∀ v, ψ (ackBound_4 v) = IsLocalRing.residue W (ι v) := fun v =>
    RingHom.liftOfSurjective_comp_apply ackBound_4 kInProof ⟨_, hkerImpl⟩ v
  letI : Algebra hLNonneg (IsLocalRing.ResidueField W) := ψ.toAlgebra
  letI : Algebra κ (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap κ hLNonneg)).toAlgebra
  have : IsScalarTower κ hLNonneg (IsLocalRing.ResidueField W) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let valuationSubringInProof_5 := W.comap (algebraMap k L)
  let r : valuationSubringInProof_5 →+* W := (algebraMap k L).restrict valuationSubringInProof_5 W fun _ h => h
  let θ : valuationSubringInProof_5 →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp r
  have hAlgebraMapEqBy_66 : ∀ c : κ, algebraMap κ (IsLocalRing.ResidueField W) c ∈ θ.range := by
    intro c
    have hc : algebraMap κ hLNonneg c ∈ ackBound_4 '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [hcon]; exact ⟨c, rfl⟩
    obtain ⟨v, ⟨a, ha⟩, hvImpl⟩ := hc
    have hka : algebraMap k L (algebraMap F k a) = algebraMap K L v := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K L, ha]
    refine ⟨⟨algebraMap F k a, ?_⟩, ?_⟩
    · show algebraMap k L (algebraMap F k a) ∈ W
      rw [hka]; exact hWV _ v.2
    · show IsLocalRing.residue W _ = ψ (algebraMap κ hLNonneg c)
      rw [← hvImpl, hψ]; congr 1; exact Subtype.ext hka
  have hRangeEqBy_19 : ∀ x ∈ θ.range, x⁻¹ ∈ θ.range := by
    rintro _ ⟨a, rfl⟩
    by_cases h : θ a = 0
    · rw [h, inv_zero]; exact zero_mem _
    have hu : IsUnit (r a) := by
      by_contra hn; exact h ((hResultantIdentity _).2 hn)
    have hinv := NumberFieldIsAlgClosureCondition_2.wMembership_13 W _ hu
    have ha0 : (a : k) ≠ 0 := fun h0 => h (by rw [show a = 0 from Subtype.ext h0, map_zero])
    refine ⟨⟨(a : k)⁻¹, ?_⟩, ?_⟩
    · show algebraMap k L (a : k)⁻¹ ∈ W
      rw [map_inv₀]; exact hinv
    · apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      convert map_one θ
      exact Subtype.ext (inv_mul_cancel₀ ha0)
  let subalgebraIsLocalRing : Subalgebra κ (IsLocalRing.ResidueField W) :=
    { θ.range.toSubsemiring with algebraMap_mem' := hAlgebraMapEqBy_66 }
  let intermediateFieldIsLocalRing : IntermediateField κ (IsLocalRing.ResidueField W) := subalgebraIsLocalRing.toIntermediateField hRangeEqBy_19
  let τ : valuationSubringInProof_5 →+* intermediateFieldIsLocalRing := θ.codRestrict intermediateFieldIsLocalRing fun a => ⟨a, rfl⟩
  have hτ : Function.Surjective τ := by
    rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
  have : IsAlgClosed intermediateFieldIsLocalRing := NumberFieldIsAlgClosureCondition_2.isAlgClosedInProof_7 valuationSubringInProof_5 τ hτ
  let O := V.comap (algebraMap F K)
  let discriminantInProof : O →+* V := (algebraMap F K).restrict O V fun _ h => h
  have algebraMapInProof_146 : ∀ o : O, ackBound_4 (discriminantInProof o) ∈ (algebraMap κ hLNonneg).range := fun o => by
    have : ackBound_4 (discriminantInProof o) ∈ ((algebraMap κ hLNonneg).range : Set hLNonneg) := by
      rw [← hcon]; exact ⟨discriminantInProof o, ⟨o, rfl⟩, rfl⟩
    exact this
  let hCardEquiv : κ ≃+* (algebraMap κ hLNonneg).range := RingEquiv.ofBijective (algebraMap κ hLNonneg).rangeRestrict
    ⟨fun x y h => (algebraMap κ hLNonneg).injective (congrArg Subtype.val h),
      (algebraMap κ hLNonneg).rangeRestrict_surjective⟩
  let σ : O →+* κ := hCardEquiv.symm.toRingHom.comp ((ackBound_4.comp discriminantInProof).codRestrict _ algebraMapInProof_146)
  have hσ : ∀ o, algebraMap κ hLNonneg (σ o) = ackBound_4 (discriminantInProof o) := fun o =>
    congrArg Subtype.val (hCardEquiv.apply_symm_apply ⟨ackBound_4 (discriminantInProof o), algebraMapInProof_146 o⟩)
  have hγ : ∀ x ∈ O, algebraMap F L x ∈ W := fun x hx => by
    rw [IsScalarTower.algebraMap_apply F K L]; exact hWV _ hx
  let γ : O →+* W := (algebraMap F L).restrict O W hγ
  have hAlgebraMapIdentity_146 : (algebraMap κ (IsLocalRing.ResidueField W)).comp σ =
      (IsLocalRing.residue W).comp γ := by
    ext o
    show ψ (algebraMap κ hLNonneg (σ o)) = _
    rw [hσ, hψ]
    exact congrArg (IsLocalRing.residue W)
      (Subtype.ext (IsScalarTower.algebraMap_apply F K L _).symm)
  have halg : ∀ a : valuationSubringInProof_5, IsAlgebraic κ (θ a) := by
    intro a
    have ha : IsAlgebraic F (algebraMap k L a) :=
      (Algebra.IsAlgebraic.isAlgebraic (a : k)).algHom (IsScalarTower.toAlgHom F k L)
    obtain ⟨p, hpW, ⟨i, hi⟩, hp⟩ := NumberFieldIsAlgClosureCondition_2.algebraMapEqZero_38 W _ ha
    have valuationInProof_92 : ∀ j, p.coeff j ∈ O := fun j => (hV _).2 ((hOverEqArithmetic _).1 (hpW j))
    obtain ⟨P, hP⟩ := (Polynomial.mem_lifts (f := O.subtype) p).1
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨p.coeff j, valuationInProof_92 j⟩, rfl⟩)
    have hPc : ∀ j, ((P.coeff j : O) : F) = p.coeff j := fun j => by
      rw [← hP, Polynomial.coeff_map]; rfl
    have hvalImpl : W.subtype (Polynomial.eval₂ γ (r a) P) = 0 := by
      rw [Polynomial.hom_eval₂]
      have hsub : W.subtype.comp γ = (algebraMap F L).comp O.subtype := rfl
      rw [hsub, ← Polynomial.eval₂_map, hP]
      show Polynomial.eval₂ (algebraMap F L) (algebraMap k L a) p = 0
      rw [← Polynomial.aeval_def]; exact hp
    refine ⟨P.map σ, fun h0 => ?_, ?_⟩
    · have hc : σ (P.coeff i) = 0 := by rw [← Polynomial.coeff_map, h0, Polynomial.coeff_zero]
      have hu : IsUnit (γ (P.coeff i)) := by
        rw [ValuationSubring.valuation_eq_one_iff]
        show W.valuation (algebraMap F L (P.coeff i : F)) = 1
        rw [hPc]; exact hi
      have := congrArg (algebraMap κ (IsLocalRing.ResidueField W)) hc
      rw [map_zero, ← RingHom.comp_apply, hAlgebraMapIdentity_146, RingHom.comp_apply, hResultantIdentity] at this
      exact this hu
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hAlgebraMapIdentity_146]
      show Polynomial.eval₂ ((IsLocalRing.residue W).comp γ) (IsLocalRing.residue W (r a)) P = 0
      rw [← Polynomial.hom_eval₂]
      have h0 : Polynomial.eval₂ γ (r a) P = 0 := by
        apply Subtype.val_injective
        show W.subtype _ = 0
        exact hvalImpl
      rw [h0, map_zero]
  have hIsAlgebraicEqBy_21 : Algebra.IsAlgebraic κ intermediateFieldIsLocalRing := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hτ x
    rw [IntermediateField.isAlgebraic_iff]
    exact halg a
  let K' : IntermediateField intermediateFieldIsLocalRing (IsLocalRing.ResidueField W) :=
    IntermediateField.adjoin intermediateFieldIsLocalRing (Set.range ψ)
  have hIntermediateFieldIdentity_32 : ∀ z, ψ z ∈ K' := fun z => IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩
  letI : Algebra hLNonneg K' := (ψ.codRestrict K' hIntermediateFieldIdentity_32).toAlgebra
  have : IsScalarTower κ hLNonneg K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ intermediateFieldIsLocalRing K' := inferInstance
  have hIntermediateFieldEqTop_17 : IntermediateField.adjoin intermediateFieldIsLocalRing (Set.range (algebraMap hLNonneg K')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hTraceIntermediateField : Transcendental κ (ackBound_4 φ) := (hgen0.2 (ackBound_4 φ) hφ).1
  obtain ⟨hAckBound_11, hAckBound_13⟩ := (hEF κ hLNonneg intermediateFieldIsLocalRing K' hIsFunctionFieldIdentity hIsAlgebraicEqBy_21 hIntermediateFieldEqTop_17).2.2 (ackBound_4 φ) hTraceIntermediateField
  have hTranscendentalIdentity_3 : Transcendental intermediateFieldIsLocalRing (ψ (ackBound_4 φ)) :=
    (transcendental_algebraMap_iff (R := intermediateFieldIsLocalRing) (S := K') (A := IsLocalRing.ResidueField W)
      Subtype.val_injective).2 hAckBound_11
  have hxy : IsLocalRing.residue W (ι φ) = ψ (ackBound_4 φ) := (hψ φ).symm
  have hsub : IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap k L).range} ⊆
      (algebraMap intermediateFieldIsLocalRing (IsLocalRing.ResidueField W)).range := by
    rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
    refine ⟨τ ⟨a, show algebraMap k L a ∈ W from ha ▸ f.2⟩, ?_⟩
    show θ _ = _
    exact congrArg (IsLocalRing.residue W) (Subtype.ext ha)
  have hFiniteDimensionalEqBy_5 : FiniteDimensional (IntermediateField.adjoin k {(ι φ).1}) L := by
    have : 0 < Module.finrank (IntermediateField.adjoin k {(ι φ).1}) L := by
      have := hResidueField.2.1
      show 0 < Module.finrank (IntermediateField.adjoin k {algebraMap K L φ.1}) L
      rw [hSubfieldIdentity_10]; exact Module.finrank_pos
    exact Module.finite_of_finrank_pos this
  obtain ⟨hBoundedDegreeEqBy_3, hIsLocalRingResidueField_3⟩ := (hDL k L intermediateFieldIsLocalRing (IsLocalRing.ResidueField W) W (IsLocalRing.residue W)
    (ι φ) IsLocalRing.residue_surjective hsub (hxy ▸ hTranscendentalIdentity_3)).2 hFiniteDimensionalEqBy_5
  rw [hxy] at hBoundedDegreeEqBy_3 hIsLocalRingResidueField_3
  let y' : K' := algebraMap hLNonneg K' (ackBound_4 φ)
  have hIntermediateFieldIdentity_10 : IntermediateField.adjoin intermediateFieldIsLocalRing {ψ (ackBound_4 φ)} ≤ K' :=
    IntermediateField.adjoin_simple_le_iff.2 (hIntermediateFieldIdentity_32 _)
  have hrel : (IntermediateField.adjoin intermediateFieldIsLocalRing {ψ (ackBound_4 φ)}).relfinrank K' =
      Module.finrank (IntermediateField.adjoin intermediateFieldIsLocalRing {y'}) K' := by
    have h1 := IntermediateField.relfinrank_map_map (IntermediateField.adjoin intermediateFieldIsLocalRing {y'}) ⊤ K'.val
    rw [← IntermediateField.relfinrank_top_right, ← h1]
    congr 1
    · exact (IntermediateField.lift_adjoin_simple intermediateFieldIsLocalRing K' y').symm
    · exact (IntermediateField.lift_top intermediateFieldIsLocalRing K').symm
  have hmul := IntermediateField.relfinrank_mul_finrank_top hIntermediateFieldIdentity_10
  rw [hrel, hAckBound_13, hdegImpl] at hmul
  have hN : 0 < Module.finrank (IntermediateField.adjoin F {φ.1}) K := by
    have := hResidueField.2.1; exact Module.finrank_pos
  have hpos : 0 < Module.finrank (IntermediateField.adjoin intermediateFieldIsLocalRing {ψ (ackBound_4 φ)})
      (IsLocalRing.ResidueField W) := Module.finrank_pos
  have hle2 : Module.finrank (IntermediateField.adjoin intermediateFieldIsLocalRing {ψ (ackBound_4 φ)})
      (IsLocalRing.ResidueField W) ≤ Module.finrank (IntermediateField.adjoin F {φ.1}) K :=
    hIsLocalRingResidueField_3.trans_eq hSubfieldIdentity_10
  have hm : Module.finrank K' (IsLocalRing.ResidueField W) = 1 := by
    rcases Nat.lt_trichotomy (Module.finrank K' (IsLocalRing.ResidueField W)) 1 with h | h | h
    · have h0 : Module.finrank K' (IsLocalRing.ResidueField W) = 0 := by omega
      rw [h0, mul_zero] at hmul; omega
    · exact h
    · nlinarith
  have hTopLeIffIdentity_3 : K' = ⊤ := top_le_iff.1 (IntermediateField.relfinrank_eq_one_iff.1
    (by rw [IntermediateField.relfinrank_top_right]; exact hm))
  rw [hm, mul_one] at hmul
  have hIsLocalRingIdentity_6 : AlgebraMapRangeCondition intermediateFieldIsLocalRing (IsLocalRing.ResidueField W) g :=
    arithmeticEffectiveForm_61 κ hLNonneg intermediateFieldIsLocalRing (IsLocalRing.ResidueField W) hIsFunctionFieldIdentity hIsAlgebraicEqBy_21 hTopLeIffIdentity_3 g hgen0
  have hIntermediateFieldAdjoin : IntermediateField.adjoin intermediateFieldIsLocalRing
      (IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap K L).range}) = ⊤ := by
    rw [eq_top_iff, ← hTopLeIffIdentity_3]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := kInProof z
    exact IntermediateField.subset_adjoin _ _ ⟨ι v, ⟨v.1, rfl⟩, (hψ v).symm⟩
  refine ⟨intermediateFieldIsLocalRing, IsLocalRing.ResidueField W, inferInstance, inferInstance, inferInstance,
    inferInstance, W, IsLocalRing.residue W, τ, ι φ, IsLocalRing.residue_surjective, hτ,
    fun a => rfl, hOverEqArithmetic, hIsLocalRingIdentity_6, ⟨φ.1, rfl⟩, hxy ▸ hTranscendentalIdentity_3, ?_, hIntermediateFieldAdjoin⟩
  rw [hxy, ← hmul]
  exact hSubfieldIdentity_10.symm

end Arithmetic.SmoothCurve
