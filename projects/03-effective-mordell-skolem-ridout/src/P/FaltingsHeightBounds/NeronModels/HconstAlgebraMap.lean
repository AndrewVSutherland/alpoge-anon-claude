module
public import P.FaltingsHeightBounds.NeronModels.IsLocalRingIsLocalHomCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.NumberFieldHeightOneSpectrum_8

open NumberField IsDedekindDomain IsLocalRing

private theorem isUnitIff_17 {R E : Type} [CommRing R] [Field E] [Algebra R E] (A : Subalgebra R E)
    (a : A) : IsUnit a ↔ (a : E) ≠ 0 ∧ (a : E)⁻¹ ∈ A := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : ((u : A) : E) * (((u⁻¹ : Aˣ) : A) : E) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]
      rfl
    refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h]
    exact ((u⁻¹ : Aˣ) : A).2
  · rintro ⟨h0, hinv⟩
    exact ⟨⟨a, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩

private theorem isFractionRingValuationRing {R E : Type} [CommRing R] [Field E] [Algebra R E]
    (A : Subalgebra R E) (h : ∀ z : E, z ∈ A ∨ z⁻¹ ∈ A) : IsFractionRing A E ∧ ValuationRing A := by
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).mpr Subtype.val_injective
  have : IsFractionRing A E := IsFractionRing.of_field A E fun z => by
    rcases h z with hz | hz
    · exact ⟨⟨z, hz⟩, 1, by rw [map_one, div_one]; rfl⟩
    · exact ⟨1, ⟨z⁻¹, hz⟩, by rw [map_one]; show z = 1 / z⁻¹; rw [one_div, inv_inv]⟩
  refine ⟨inferInstance, (ValuationRing.iff_isInteger_or_isInteger A E).mpr fun z => ?_⟩
  rcases h z with hz | hz
  · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
  · exact Or.inr ⟨⟨z⁻¹, hz⟩, rfl⟩

theorem submoduleEqTop_13 {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.FormallyUnramified A B]
    {ι : Type} (t : ι → A)
    (h : Submodule.span A (Set.range fun i => KaehlerDifferential.D R A (t i)) = ⊤) :
    Submodule.span B (Set.range fun i => KaehlerDifferential.D R B (algebraMap A B (t i))) = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  have hb : KaehlerDifferential.D R B b ∈ LinearMap.range (KaehlerDifferential.mapBaseChange R A B) := by
    rw [KaehlerDifferential.range_mapBaseChange]
    exact LinearMap.mem_ker.2 (Subsingleton.elim _ _)
  obtain ⟨z, hz⟩ := hb
  rw [← hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a ω =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    refine Submodule.smul_mem _ a ?_
    have hω : ω ∈ Submodule.span A (Set.range fun i => KaehlerDifferential.D R A (t i)) :=
      h ▸ Submodule.mem_top
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [KaehlerDifferential.map_D]
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [LinearMap.map_smul]; exact Submodule.smul_of_tower_mem _ r hx
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem hconstAlgebraMap (hG : NumberFieldHeightOneSpectrum_65) (hU : IsDomainValuationRingCondition) (hR : IsLocalRingIsLocalHomCondition) :
    NumberFieldHeightOneSpectrum_8 := by
  intro L K _ _ _ _ g w O T hind hfin mvPolynomialInProof_1021 hvalImpl hsep
  have hconst : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
    intro c
    have h := mvPolynomialInProof_1021 (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C] at h
    rw [h]
    constructor
    · intro H; simpa using H 0
    · intro H d; rw [MvPolynomial.coeff_C]; split_ifs <;> simp [H]
  have hT : ∀ i, T i ∈ O := by
    intro i
    have h := mvPolynomialInProof_1021 (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X] at h
    rw [h]; intro d; rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  have hint : ∀ r : 𝓞 L, algebraMap (𝓞 L) K r ∈ O := fun r => by
    rw [IsScalarTower.algebraMap_apply (𝓞 L) L K, hconst]
    exact w.valuation_le_one (K := L) r
  let O' : Subalgebra (𝓞 L) K := { O.toSubring with algebraMap_mem' := hint }
  let F := IntermediateField.adjoin L (Set.range T)
  let S : Subalgebra (𝓞 L) F := O'.comap (F.val.restrictScalars (𝓞 L))
  obtain ⟨hNoethImpl, cotInProof, flatAlgebraMap, hspanImpl⟩ := hG L K g w O T hind mvPolynomialInProof_1021 hvalImpl S fun _ => Iff.rfl
  let φ : S →+* O' :=
    { toFun := fun s => ⟨((s : F) : K), s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra S O' := φ.toAlgebra
  have : IsScalarTower S F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S O' K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 L) S O' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hCardIdentity_86, hKaehlerDifferential_6⟩ := isFractionRingValuationRing S fun z => by
    rcases O.mem_or_inv_mem (z : K) with h | h
    · exact Or.inl h
    · right; show ((z⁻¹ : F) : K) ∈ O; rw [IntermediateField.coe_inv]; exact h
  obtain ⟨hMemOrInvMem_2, hMemOrInvMem⟩ := isFractionRingValuationRing O' fun z => O.mem_or_inv_mem z
  have := hCardIdentity_86; have := hKaehlerDifferential_6; have := hMemOrInvMem_2; have := hMemOrInvMem; have := hNoethImpl; have := hfin
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  let ψ : O' →+* O :=
    { toFun := fun a => ⟨a, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let ψ' : O →+* O' :=
    { toFun := fun a => ⟨a, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hIsLocalRingDistinct : ∀ a : O', IsUnit a ↔ O.valuation (a : K) = 1 := fun a =>
    ⟨fun h => (O.valuation_eq_one_iff (ψ a)).1 (h.map ψ),
      fun h => ((O.valuation_eq_one_iff (ψ a)).2 h).map ψ'⟩
  have hIsLocalRingIdentity_4 : IsLocalRing O' := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rw [hIsLocalRingDistinct, hIsLocalRingDistinct]
    by_cases h : O.valuation (a : K) = 1
    · exact Or.inl h
    · right
      have hlt : O.valuation (a : K) < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 a.2) h
      show O.valuation (1 - (a : K)) = 1
      exact Valuation.map_one_sub_of_lt _ hlt
  have hMaximalIdealIffValuation : ∀ a : O', a ∈ maximalIdeal O' ↔ O.valuation (a : K) < 1 := fun a => by
    rw [mem_maximalIdeal, mem_nonunits_iff, hIsLocalRingDistinct]
    have : O.valuation (a : K) ≤ 1 := (O.valuation_le_one_iff _).2 a.2
    exact ⟨fun h => lt_of_le_of_ne this h, ne_of_lt⟩
  have hIsUnitIffValuation : ∀ s : S, IsUnit s ↔ O.valuation ((s : F) : K) = 1 := fun s => by
    rw [show O.valuation ((s : F) : K) = O.valuation ((φ s : O') : K) from rfl, ← hIsLocalRingDistinct,
      isUnitIff_17, isUnitIff_17]
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨fun h' => h0 (Subtype.ext h'), ?_⟩
      have h2 : (((s : F)⁻¹ : F) : K) ∈ O := h
      rw [IntermediateField.coe_inv] at h2
      exact h2
    · rintro ⟨h0, h⟩
      refine ⟨fun h' => h0 (by show ((s : F) : K) = 0; rw [h']; rfl), ?_⟩
      show (((s : F)⁻¹ : F) : K) ∈ O
      rw [IntermediateField.coe_inv]; exact h
  have instSImpl : IsLocalRing S := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun s => by
    rw [hIsUnitIffValuation, hIsUnitIffValuation]
    by_cases h : O.valuation ((s : F) : K) = 1
    · exact Or.inl h
    · right
      have hlt : O.valuation ((s : F) : K) < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 s.2) h
      show O.valuation (1 - ((s : F) : K)) = 1
      exact Valuation.map_one_sub_of_lt _ hlt
  have hloc : IsLocalHom (algebraMap S O') := ⟨fun s hs => (hIsUnitIffValuation s).2 ((hIsLocalRingDistinct _).1 hs)⟩
  have hmax : (maximalIdeal S).map (algebraMap S O') = maximalIdeal O' := by
    ext a
    constructor
    · intro ha
      refine (Ideal.map_le_iff_le_comap.2 (fun s hs => ?_) : (maximalIdeal S).map (algebraMap S O') ≤ _) ha
      rw [Ideal.mem_comap, mem_maximalIdeal]
      exact (map_mem_nonunits_iff (algebraMap S O') s).2 hs
    · intro ha
      rw [hMaximalIdealIffValuation] at ha
      obtain ⟨c, hc⟩ := hvalImpl a
      by_cases ha0 : (a : K) = 0
      · have : a = 0 := Subtype.ext ha0
        rw [this]; exact zero_mem _
      have hc0 : algebraMap L K c ≠ 0 := by
        intro h0; rw [h0, map_zero, Valuation.zero_iff] at hc; exact ha0 hc
      have hOneBound_27 : algebraMap L K c ∈ O := by
        rw [← O.valuation_le_one_iff, ← hc]; exact ha.le
      let cS : S := ⟨algebraMap L F c, hOneBound_27⟩
      have hcmImpl : cS ∈ maximalIdeal S := by
        rw [mem_maximalIdeal, mem_nonunits_iff, hIsUnitIffValuation]
        show O.valuation (algebraMap L K c) ≠ 1
        rw [← hc]; exact ha.ne
      have hq : (a : K) / algebraMap L K c ∈ O := by
        rw [← O.valuation_le_one_iff, map_div₀, ← hc, div_self ((Valuation.ne_zero_iff _).2 ha0)]
      have : a = algebraMap S O' cS * ⟨_, hq⟩ := Subtype.ext (by
        show (a : K) = algebraMap L K c * ((a : K) / algebraMap L K c)
        field_simp)
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hcmImpl)
  have logHeightLeFinrank : ∀ (x : O') (p : Polynomial S),
      ((Polynomial.aeval x p : O') : K) = (p.map (algebraMap S K)).eval (x : K) := fun x p => by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Polynomial.aeval_algebraMap_apply (B := K) x p).symm
  have hres : Algebra.IsSeparable (ResidueField S) (ResidueField O') := by
    refine hR S O' fun x => ?_
    obtain ⟨q, hqc, hq0Impl, hq1Impl⟩ := hsep x x.2
    have hl : q ∈ Polynomial.lifts (algebraMap S K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨⟨_, (hqc n).2⟩, (hqc n).1⟩, rfl⟩
    obtain ⟨lamInProof_6, hqS⟩ := (Polynomial.mem_lifts q).1 hl
    refine ⟨lamInProof_6, ?_, ?_⟩
    · rw [hMaximalIdealIffValuation, logHeightLeFinrank, hqS]; exact hq0Impl
    · rw [hIsLocalRingDistinct, logHeightLeFinrank, ← Polynomial.derivative_map, hqS]; exact hq1Impl
  obtain ⟨hKaehlerDifferential_7, hFE⟩ := hU S O' F K hmax hres
  refine ⟨O', rfl, ⟨⟨fun x => O.mem_or_inv_mem x, ?_, ?_⟩, hconst, hT, hind, ?_⟩⟩
  · exact Algebra.EssFiniteType.comp (𝓞 L) S O'
  · exact Algebra.FormallySmooth.comp (𝓞 L) S O'
  · intro f hf
    let t : Fin g → S := fun i => ⟨⟨T i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, hT i⟩
    have hSubmoduleEqTop_2 := hspanImpl t fun _ => rfl
    have hSubmoduleGt_4 : Submodule.span O' (Set.range fun i =>
        KaehlerDifferential.D (𝓞 L) O' (algebraMap S O' (t i))) = ⊤ :=
      submoduleEqTop_13 t hSubmoduleEqTop_2
    have hmem : KaehlerDifferential.D (𝓞 L) O' ⟨f, hf⟩ ∈ Submodule.span O' (Set.range fun i =>
        KaehlerDifferential.D (𝓞 L) O' (algebraMap S O' (t i))) := hSubmoduleGt_4 ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun O').1 hmem
    refine ⟨fun i => (a i : K), fun i => (a i).2, ?_⟩
    have := congrArg (KaehlerDifferential.map (𝓞 L) L O' K) ha
    simp only [map_sum, LinearMap.map_smul, KaehlerDifferential.map_D] at this
    change KaehlerDifferential.D L K (algebraMap O' K ⟨f, hf⟩) = _
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (algebraMap_smul K (a i) (KaehlerDifferential.D L K (T i)) : _)

end Arithmetic.AbelianHeights.Neron.NumberFieldHeightOneSpectrum_8
