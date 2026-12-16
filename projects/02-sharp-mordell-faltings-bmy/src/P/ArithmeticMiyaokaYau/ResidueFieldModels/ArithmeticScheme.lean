import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace arithmeticScheme

theorem maximalIdealIff_4 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    a ∈ (w.maximalIdeal.valuation F).valuationSubring ↔ w a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem comapAtTop {F : Type} [Field F] [NumberField F]
    (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (l.valuation F).valuationSubring ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.ne_bot
  have hlt : l.valuation F (algebraMap (𝓞 F) F x) < 1 := (l.valuation_lt_one_iff_mem x).2 hx
  have hNeInProof : algebraMap (𝓞 F) F x ≠ 0 := by
    simpa using hx0
  have hinv : (algebraMap (𝓞 F) F x)⁻¹ ∈ (l.valuation F).valuationSubring := by
    rw [h]; trivial
  rw [Valuation.mem_valuationSubring_iff, map_inv₀] at hinv
  have hpos : 0 < l.valuation F (algebraMap (𝓞 F) F x) := (Valuation.pos_iff _).2 hNeInProof
  exact absurd hlt (not_lt.2 ((inv_le_one₀ hpos).1 hinv))

theorem submoduleIff_81 {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (ω : M)
    (hω : Function.Injective fun φ : L => φ • ω) {ι : Type} (f : ι → L) (φ : L) :
    φ • ω ∈ Submodule.span k (Set.range fun j => f j • ω) ↔
      φ ∈ Submodule.span k (Set.range f) := by
  let Φ : L →ₗ[k] M :=
    { toFun := fun φ => φ • ω
      map_add' := fun a b => add_smul a b ω
      map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
  have hr : (Set.range fun j => f j • ω) = Φ '' Set.range f := by
    rw [← Set.range_comp]; rfl
  rw [hr, Submodule.span_image, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hHball_24⟩
    rwa [hω hHball_24] at hy
  · intro h
    exact ⟨φ, h, rfl⟩

theorem submoduleIdentity_11 {E K₁ K : Type} [Field E] [Field K₁] [Field K] [Algebra E K₁] [Algebra E AlgebraicClosureCarrier]
    [Algebra AlgebraicClosureCarrier K] [Algebra K₁ K] [Algebra E K] [IsScalarTower E K₁ K] [IsScalarTower E AlgebraicClosureCarrier K]
    (T : Set K₁) : Submodule.span AlgebraicClosureCarrier (algebraMap K₁ K '' (Submodule.span E T : Set K₁)) =
      Submodule.span AlgebraicClosureCarrier (algebraMap K₁ K '' T) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E AlgebraicClosureCarrier K, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem instConjActToConjAct (primePadicAlgCl_2 Q M R L Dd H fieldInProof_19 fieldInProof_21 ε ε' d G : ℝ) (hEF : 0 ≤ primePadicAlgCl_2) (hQ : 1 ≤ Q) (hNatDegreeLeN_2 : Q ≤ d)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ Dd) (hε' : 0 < ε') (hLe_73 : ε' * (|fieldInProof_21| + 1) = ε)
    (diteEqLeftOfEqTrue : Q * H ≤ fieldInProof_21 * L + fieldInProof_21 * Dd + fieldInProof_21) :
    primePadicAlgCl_2 * Q * (M * ((R + (G + ε') * Dd) / Q + ε' * H) + fieldInProof_19) ≤
      primePadicAlgCl_2 * (M * (R + ε * L + (G + ε) * Dd) + (d * |fieldInProof_19| + M * (ε' * |fieldInProof_21|))) := by
  have hAevalGtElim : Q ≠ 0 := by positivity
  have h1 : Q * fieldInProof_19 ≤ d * |fieldInProof_19| := (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
    (mul_le_mul_of_nonneg_right hNatDegreeLeN_2 (abs_nonneg _))
  have h2 : fieldInProof_21 * L + fieldInProof_21 * Dd + fieldInProof_21 ≤ |fieldInProof_21| * L + |fieldInProof_21| * Dd + |fieldInProof_21| := by
    have := le_abs_self fieldInProof_21
    nlinarith [mul_le_mul_of_nonneg_right this hL, mul_le_mul_of_nonneg_right this hD]
  have h3 : ε' * (Q * H) ≤ ε' * (|fieldInProof_21| * L + |fieldInProof_21| * Dd + |fieldInProof_21|) :=
    mul_le_mul_of_nonneg_left (diteEqLeftOfEqTrue.trans h2) hε'.le
  have h5 : ε * L = ε' * |fieldInProof_21| * L + ε' * L := by rw [← hLe_73]; ring
  have h6Impl : ε * Dd = ε' * |fieldInProof_21| * Dd + ε' * Dd := by rw [← hLe_73]; ring
  have h4 : ε' * Dd + ε' * (Q * H) ≤ ε * L + ε * Dd + ε' * |fieldInProof_21| := by
    nlinarith [mul_nonneg hε'.le hL]
  have h7 : primePadicAlgCl_2 * Q * (M * ((R + (G + ε') * Dd) / Q + ε' * H) + fieldInProof_19) =
      primePadicAlgCl_2 * (M * (R + (G + ε') * Dd + ε' * (Q * H)) + Q * fieldInProof_19) := by
    field_simp
  rw [h7]
  apply mul_le_mul_of_nonneg_left _ hEF
  nlinarith [mul_le_mul_of_nonneg_left h4 hM]

theorem rangeEqIdeal : ArithmeticAllDegreesFormCondition_14 := by
  intro hK germCondition_6 filterInProof_55 schemeInProof_21 schemeInProof_20 hAlgebraMapMemO fieldInProof_14 hMem_31 hPL formHeightCoeff argInProof_13 hSP distCone g d ε hg hε
  obtain ⟨n, fieldInProof_21, hField_14⟩ := hSP g hg d
  have hA1 : (0 : ℝ) < |fieldInProof_21| + 1 := by positivity
  set ε' : ℝ := ε / (|fieldInProof_21| + 1) with logHeightInProof_21
  have hε' : 0 < ε' := div_pos hε hA1
  have hLe_73 : ε' * (|fieldInProof_21| + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hA1)
  obtain ⟨m₀, hm₀⟩ := distCone g d n ε' hg hε'
  refine ⟨max m₀ 2, fun m hm => ?_⟩
  obtain ⟨fieldInProof_19, hLeTransLeMaxLeft_2⟩ := hm₀ m (le_trans (le_max_left _ _) hm)
  have hm2Impl : 2 ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨d * |fieldInProof_19| + (m : ℝ) ^ 2 / 2 * (ε' * |fieldInProof_21|), ?_⟩
  intro F E _ _ _ _ _ C C' p S r hd hMaxEqAdd hbase hgood hS N t s γ γ' ht hs hspanImpl hinf hfin hfinite
  have hOverEqArithmetic := (hK.uniformMordellCountSharpEqRoot F C).1
  have withTopInProof_5 := (hK.uniformMordellCountSharpEqRoot E C').1
  obtain ⟨i, hIntegrableIdentity_3, hFieldHbase, -⟩ := hK.fieldInProof_2 F E C C' p hbase
  obtain ⟨t₀, ht₀, -⟩ := hOverEqArithmetic.1
  have ht' : Transcendental E (i t₀) := by
    intro halg
    let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
    have _ : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h2 : IsAlgebraic F (i t₀) := halg.restrictScalars F
    let fractionRingMvPolynomial_13 : C.field →ₐ[F] C'.field := { i with commutes' := fun a => hIntegrableIdentity_3 a }
    exact ht₀ ((isAlgebraic_algHom_iff fractionRingMvPolynomial_13 fractionRingMvPolynomial_13.toRingHom.injective).1 h2)
  obtain ⟨d₀, hField_8, -, -, hField_13, -⟩ := schemeInProof_21 F C t₀ ht₀
  obtain ⟨d₁, hHt_5, -, hHt_6, -, hHt_4⟩ := schemeInProof_21 E C' (i t₀) ht'
  have hMvPolynomialNeFindSpec : d₀ ≠ 0 := by
    intro h0; rw [h0] at hField_8; simp at hField_8
  obtain ⟨K, _, _, _, _, _, _, _, _, _, _, _, _, _, X, hupImpl, hILeK, hadj, hXIdentity_6, hField_12, hField_11⟩ :=
    argInProof_13 F E C.field C'.field i t₀ d₀ d₁ hOverEqArithmetic withTopInProof_5 hIntegrableIdentity_3 hFieldHbase hField_8 hHt_5
  have hx0 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, hXIdentity_6.symm⟩
  have hadj1 : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (algebraMap C'.field K)) = ⊤ := by
    rw [eq_top_iff, ← hadj]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨i b, hILeK b⟩
  have hx1 : X.x ∈ Set.range (algebraMap C'.field K) := ⟨i t₀, by rw [hILeK, hXIdentity_6]⟩
  have hBoundedDegreeMemUniv : ∀ a : E, algebraMap C'.field K (algebraMap E C'.field a) = algebraMap AlgebraicClosureCarrier K (up a) :=
    fun a => (IsScalarTower.algebraMap_apply E C'.field K a).symm.trans
      (IsScalarTower.algebraMap_apply E AlgebraicClosureCarrier K a)
  obtain ⟨z, G, hzG, hGH⟩ := hField_14 F C S hd hMaxEqAdd hgood
  obtain ⟨SubgroupIndexCondition, hHt, hH0, hField_7, hRationalPointEqCommutes⟩ := hPL F C.field hOverEqArithmetic K X d₀ hadj hx0 hField_12 n z G hzG

  have hToNatIdentity : genusImpl AlgebraicClosureCarrier K = g := by
    have hFieldIdentity_10 := hAlgebraMapMemO F C.field hOverEqArithmetic K X d₀ hadj hx0 hField_12 1
    have hsep : CoeffSubfieldCondition F t₀ := by
      have _ := (hK.mvPolynomialInProof_17 F C.field hOverEqArithmetic.1).1 t₀ ht₀
      exact ⟨ht₀, inferInstance⟩
    have hbij := (hK.mvPolynomialInProof_17 F C.field hOverEqArithmetic.1).2.2 t₀ hsep
    let Φ : C.field →ₗ[F] Ω[C.field⁄F] :=
      { toFun := fun φ => φ • D F C.field t₀
        map_add' := fun a b => add_smul a b _
        map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
    let V : Submodule F C.field := C.forms.comap Φ
    have hV : {φ | CoeffEvalCondition d₀ 1 φ} = (V : Set C.field) := by
      ext φ; exact (hField_13 φ).symm
    have hVfImpl : finrank F V = C.genus := by
      have e := Submodule.equivMapOfInjective Φ hbij.injective V
      rw [e.finrank_eq, Submodule.map_comap_eq_of_surjective hbij.surjective]
      rfl
    have _ : Module.Finite F V := Module.finite_of_finrank_pos (by rw [hVfImpl, hMaxEqAdd]; omega)
    let b := Module.finBasis F V
    let e : Fin (finrank F V) → C.field := fun j => (b j : C.field)
    have hli : LinearIndependent F e := b.linearIndependent.map' V.subtype V.ker_subtype
    have hspanV : Submodule.span F (Set.range e) = V := by
      have : Set.range e = V.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    have linearIndependentInProof_54 := (schemeInProof_20 F C.field hOverEqArithmetic K X d₀ hadj hx0 hField_12).2.2 _ e hli
    have hR1 := hFieldIdentity_10.1
    rw [Nat.cast_one] at hR1
    rw [← hFieldIdentity_10.2.1, hR1, hV, ← hspanV, submoduleIdentity_11, ← Set.range_comp, finrank_span_eq_card linearIndependentInProof_54,
      Fintype.card_fin, hVfImpl, hMaxEqAdd]

  let r' : FinitePlace F →₀ ℕ := Finsupp.onFinset (S.image FinitePlace.mk)
    (fun w => if w.maximalIdeal ∈ S then r w.maximalIdeal else 0) (by
      intro w hw
      by_cases h : w.maximalIdeal ∈ S
      · exact Finset.mem_image.2 ⟨_, h, FinitePlace.mk_maximalIdeal w⟩
      · simp [h] at hw)
  have hr' : ∀ w, r' w = if w.maximalIdeal ∈ S then r w.maximalIdeal else 0 :=
    fun w => Finsupp.onFinset_apply
  have hsum : r'.sum (fun l k => (k : ℝ) * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image
      (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [FinitePlace.maximalIdeal_mk, hl]
  have absoluteValueInProof_14 : ∀ w : FinitePlace F, 2 * g - 2 ≤ r' w ∨ ∃ ν, DimSubmoduleCondition SubgroupIndexCondition X g w ν ∧ 3 * ν ≤ r' w := by
    intro w
    have mk : ∀ ν, SchemeIsIntegralCondition_2 C (w.maximalIdeal.valuation F).valuationSubring ν →
        DimSubmoduleCondition SubgroupIndexCondition X g w ν := by
      intro ν hν
      obtain ⟨k, B, θ, ch, hat⟩ := germCondition_6 F C _ ν d₀ (comapAtTop _) hMvPolynomialNeFindSpec hν
      have := fieldInProof_14 F C.field hOverEqArithmetic K X d₀ hadj hx0 hField_12 n SubgroupIndexCondition w _ k ν B θ ch (by omega)
        (maximalIdealIff_4 w) hField_7 hat
      rwa [hToNatIdentity] at this
    by_cases hS' : w.maximalIdeal ∈ S
    · have hr : r' w = r w.maximalIdeal := by rw [hr']; simp [hS']
      rcases hS _ hS' with h | ⟨ν, hν, h3⟩
      · left; rw [hr]; exact h
      · right; exact ⟨ν, mk ν hν, hr ▸ h3⟩
    · right
      refine ⟨0, mk 0 (filterInProof_55 F C _ (comapAtTop _) (hgood _ hS')), by omega⟩

  obtain ⟨c, hc0, hc⟩ := formHeightCoeff E C' m t (i t₀) (by omega) ht ht'
  have hRangeIdentity_23 : ∀ y, SubgroupIndexCondition.RationalPointInProof F y → y ∈ Set.range (algebraMap C'.field K) := fun y hy => by
    obtain ⟨b, hb⟩ := (hField_7 y).1 hy
    exact ⟨i b, (hILeK b).trans hb⟩
  have hxt : algebraMap C'.field K (i t₀) = X.x := (hILeK t₀).trans hXIdentity_6.symm
  have hInfinitePlaceEqFinrank : ∀ a : Fin N → E, ∑ j, up (a j) • algebraMap C'.field K (s j * c) =
      algebraMap C'.field K ((∑ j, a j • s j) * c) := by
    intro a
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, Algebra.smul_def (a j) (s j * c),
      map_mul (algebraMap C'.field K) (algebraMap E C'.field (a j)), hBoundedDegreeMemUniv, Algebra.smul_def]
  have hAlgebraMapMemSubfield : ∀ y : C'.field, algebraMap C'.field K y ∈ Subfield.closure
      (Set.range (algebraMap C.field K) ∪ Set.range fun a : E => algebraMap AlgebraicClosureCarrier K (up a)) := by
    intro y
    have hy : y ∈ (IntermediateField.adjoin E (Set.range i)).toSubfield := by
      rw [hFieldHbase]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hy
    have hle : Subfield.closure (Set.range (algebraMap E C'.field) ∪ Set.range i) ≤
        (Subfield.closure (Set.range (algebraMap C.field K) ∪
          Set.range fun a : E => algebraMap AlgebraicClosureCarrier K (up a))).comap (algebraMap C'.field K) := by
      rw [Subfield.closure_le]
      rintro x (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨a, (hBoundedDegreeMemUniv a).symm⟩)
      · exact Subfield.subset_closure (Or.inl ⟨b, (hILeK b).symm⟩)
    exact hle hy
  have hscImpl : LinearIndependent E fun j => s j * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  have hFieldIdentity_2 := (schemeInProof_20 E C'.field withTopInProof_5 K X d₁ hadj1 hx1 hField_11).2.2 N _ hscImpl
  have hsep : CoeffSubfieldCondition E (i t₀) := by
    have _ := (hK.mvPolynomialInProof_17 E C'.field withTopInProof_5.1).1 (i t₀) ht'
    exact ⟨ht', inferInstance⟩
  have hinj := ((hK.powers E C'.field withTopInProof_5.1 (i t₀) m hsep).1).injective
  have hc1 : ∀ x : C'.field, x • power E m (D E C'.field t) =
      (x * c) • power E m (D E C'.field (i t₀)) := fun x => (hc x).1
  simp only [hc1] at hspanImpl
  have updateInProof_19 : {φ | CoeffEvalCondition d₁ m φ} =
      (Submodule.span E (Set.range fun j => s j * c) : Set C'.field) := by
    ext φ
    change CoeffEvalCondition d₁ m φ ↔ _
    rw [← hHt_6 m φ, ← hspanImpl]
    exact submoduleIff_81 _ hinj _ φ
  have hsspan : Submodule.span AlgebraicClosureCarrier (Set.range fun j => algebraMap C'.field K (s j * c)) =
      X.R m 0 := by
    rw [(hAlgebraMapMemO E C'.field withTopInProof_5 K X d₁ hadj1 hx1 hField_11 m).1, updateInProof_19, submoduleIdentity_11, ← Set.range_comp]
    rfl

  have hENNRealGt : ∀ v : InfinitePlace E, (γ v).det ≠ 0 ∧ ∀ i' (σ : AlgebraicClosureCarrier →+* ℂ),
      (∀ a : E, ‖σ (up a)‖ = v a) →
        FramePolynomialCondition SubgroupIndexCondition X σ m (∑ j, up (γ v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hinf v).1, fun i' σ hσ => ?_⟩
    have hmkImpl : InfinitePlace.mk (σ.comp (algebraMap E AlgebraicClosureCarrier)) = v :=
      InfinitePlace.ext _ _ fun a => by rw [InfinitePlace.apply]; exact hσ a
    have h1 := (hinf v).2 i' _ hmkImpl
    rw [(hc _).2] at h1
    rw [hInfinitePlaceEqFinrank]
    exact hMem_31 E C'.field withTopInProof_5 K X d₁ hadj1 hx1 hField_11 F n SubgroupIndexCondition σ m _ (i t₀) hm2Impl hxt hRangeIdentity_23 h1
  have differentiableOnEqExp : ∀ v : FinitePlace E, (γ' v).det ≠ 0 ∧ ∀ i' (v' : AbsoluteValue AlgebraicClosureCarrier ℝ)
      (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) → AlgebraMapIntermediateFieldCondition V v' →
        ArithmeticCondition_73 X V m (∑ j, up (γ' v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hfin v).1, fun i' v' V hv' hV => ?_⟩
    have h1 := (hfin v).2 i'
    rw [hc1] at h1
    obtain ⟨c', hc', u, hu⟩ := hHt_4 m _ v.1 h1 (V.comap (algebraMap C'.field K)) fun a => by
      rw [ValuationSubring.mem_comap, hBoundedDegreeMemUniv, hV (up a), hv' a, FinitePlace.coe_apply]
    refine ⟨algebraMap C'.field K c', hc', algebraMap C'.field K u, ?_⟩
    rw [hInfinitePlaceEqFinrank, hu, map_mul, map_pow, map_div₀, hField_11]
  have key := hLeTransLeMaxLeft_2 F E K SubgroupIndexCondition X r' N (fun j => algebraMap C'.field K (s j * c)) γ γ'
    (fun a ha => by
      obtain ⟨b, hb⟩ := ha
      exact ⟨algebraMap F E b, by rw [hupImpl]; exact hb⟩)
    hd hToNatIdentity ((hField_7 X.x).2 hx0) absoluteValueInProof_14 (fun j => hRationalPointEqCommutes E _ (hAlgebraMapMemSubfield _)) hFieldIdentity_2 hsspan hENNRealGt differentiableOnEqExp
    hfinite
  rw [hsum] at key
  refine key.trans ?_

  have hGt_9 : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hdist : ∑ l ∈ S, ((r l : ℝ) + ε) * Real.log (Ideal.absNorm l.asIdeal : ℝ) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal : ℝ) +
        ε * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => add_mul _ _ _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rcases eq_or_ne (discr F) 0 with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs h)
  simp only [bound] at hGH
  rw [hGt_9, hdist]
  exact instConjActToConjAct _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast Module.finrank_pos)
    (by exact_mod_cast hd) (by positivity)
    (Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _) hD hε' hLe_73 (hHt.trans hGH)

end arithmeticScheme

theorem arithmeticScheme : ArithmeticAllDegreesFormCondition_14 := by
  exact Arithmetic.Parshin.Scheme.arithmeticScheme.rangeEqIdeal

end Arithmetic.Parshin.Scheme
