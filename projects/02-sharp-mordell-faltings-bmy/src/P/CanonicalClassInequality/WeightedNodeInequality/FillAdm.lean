import P.CanonicalClassInequality.WeightedNodeInequality.AddMemSupHG
import P.CanonicalClassInequality.WeightedNodeInequality.BoolFamilyMap
import P.CanonicalClassInequality.WeightedNodeInequality.MvPolynomial
import P.CanonicalClassInequality.WeightedNodeInequality.HcAlgebraMap
import P.CanonicalClassInequality.WeightedNodeInequality.MatrixVecMulLinear

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

open DistConditionImageCondition in
theorem formInProof_6 : LocalCondition := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE j hj b b' n N d d' y hm ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (o.k.form.redInProof_7 Ω F E.X j hj.x).1
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  have hT : ∀ (a : F) w, toFunMapZero_4 j ρ (a • w) = (j.σ : F →+* F) a • toFunMapZero_4 j ρ w := fun a w => by ext <;> simp [toFunMapZero_4]
  have hu : ∀ e, toFunMapZero_4 j ρ (up F e) = up F (j.τ ∘ e) := fun e => by simpa using commEq (j := j) 1 e
  obtain ⟨μ', subInProof_60, p3Impl, -⟩ := o.parInProof_9 L Ω F t hb hg ρ r E η ξ hE j hj b b' n d μ 𝒱 _ hm h3
  have fl : ∀ e : Finset (ExplicitConstantsFormCarrier Ω F ρ), ExpBoundCondition d e → ExpBoundCondition (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) (e.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have := tensorProductMemAdjoin (j.σ : F →+* F) (fun _ h => h) _ hT (U := weierstrassPIdentity (valuationLtIsAlgebraic (e.image (ExplicitConstantsFormCarrier.valuationStrictBound j))) V)
      (fun s hs => Submodule.subset_span (by rw [imageIdentity_8]; exact ⟨s, hs, rfl⟩))
      (he (V.comap (j.σ : F →+* F)) (fun a => by
        rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
        exact hV _) i hi (j.τ.symm ∘ v))
    rwa [commEq, show j.τ ∘ j.τ.symm ∘ v = v from funext fun _ => by simp] at this
  refine ⟨⟨imageInProof_2 hj hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_, ?_⟩, z, μ', subInProof_60, imageInProof_10 hj hm h2, p3Impl⟩
  · obtain ⟨u, x, z, m, _, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, rfl⟩, hl⟩ := hF.valuationBound_2 _ (comapInProof_4 h hV)
    refine ⟨1 * j.σ u, j.σ x, j.σ z, j.σ m, j.τ ∘ (c • p₀), toFunMapZero_4 j ρ l, by simpa using hu0, by simpa using hx,
      by rw [one_mul, ← valueGroupEqValuation_3, hvu, injectiveIdentityEqValueGroup], ?_, (tailGtIff_3 h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [← Finset.mem_coe, imageInProof_8]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, ?_⟩
    · have := congrArg (valueGroupInProof_3 j.σ V) heq
      rwa [valueGroupIdentity_3, valueGroupIdentity_3, valueGroupIdentity_4, valueGroupIdentity_4, valueGroupEqValuation_3, ← tailIdentity hj, ← supEqValueGroup hj, ← colIdentity_2, map_mul,
        ← one_mul (j.σ u)] at this
    · rw [← hu]
      refine hl.map (j.σ : F →+* F) (fun _ h => h) _ hT (fun _ => rfl) (matrixZModEqBoolFamilyMap hj) 1 ?_ ?_
        (fun g hg => by rw [uNeIdeal_2, ← imageIdentity_8]; exact Submodule.subset_span hg) (by rw [uNeIdeal_2, imageIdentity_8])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, (tailGtIff_3 h d _).2 he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [boolFamilyMap, ExplicitConstantsFormCarrier.valuationStrictBound, Prod.map] using boolFamilyMapEqMatrixIdentity hj hD 1 i.φ⟩
  · obtain ⟨c, hc⟩ := hF.hTailGtLeOne
    refine ⟨c, ?_⟩
    rw [tailGtIdentity h]
    rintro _ ⟨v, hvImpl, rfl⟩
    have := hc v hvImpl
    rwa [h, map_mul, map_sub, hj.base, hj.const, ← dotProductMapSumEq j.τ _ _ hj.κ] at this

theorem coeffDistinct {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (h : IntegralIdentityLogCondition E n d) (V : ValuationSubring F) : ∃ i ∈ d, injectiveIdentity d V = V.valuation i.s :=
  Finset.exists_mem_eq_sup d (h.base.1.imp fun _ h => h.1) _

theorem ExpBoundCondition.le {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d d' : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (hf : ExpBoundCondition d d') (h : IntegralIdentityLogCondition E n d) {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) {s : F} (hs : V.valuation s ≤ injectiveIdentity d V) (e : Fin ρ → Ω) :
    s • up F e ∈ weierstrassPIdentity (valuationLtIsAlgebraic d') V := by
  obtain ⟨i, hi, e1⟩ := coeffDistinct h V
  by_cases h0 : i.s = 0
  · rw [e1, h0, map_zero, le_zero_iff, map_eq_zero] at hs
    simp [hs]
  · exact uMembership_5 h0 ((comapIffValuation_5 V h0).1 (e1 ▸ hs)) (hf V hV i hi e)

open CanonicalClassInequality.MonoFamIsClosedIInterData in
theorem hsHd : BoundedDegreeRulesConditionCondition := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' e e' y ⟨hF, z, μ, 𝒱, h2, h3⟩ hs hs' hd hd'
  have fl : ∀ f f' : Finset (ExplicitConstantsFormCarrier Ω F ρ), f ⊆ f' → ExpBoundCondition d f → ExpBoundCondition e f' := fun f f' hf h V hV i hi v =>
    Submodule.span_mono (coeSubsetImageSubsetImageSubset hf) (h.le hF.adm hV
      (injectiveIdentityIdentity_3 hs hd (fun a _ => hV a) ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi) v)
  refine ⟨⟨baseTopUnique hs hd E n hF.adm, ⟨fl _ _ hs hF.fill.1, fl _ _ hs' hF.fill.2⟩, fun V hV => ?_,
    tailGtIdentity hs hd ▸ hF.hTailGtLeOne⟩, z, μ, 𝒱, unfoldInProof_19 hs hd E h2, countBound hs hd E n o.k.aevalEqAlgebraMap t h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := hF.valuationBound_2 _ hV
  refine ⟨1 * u, x, z, m, p, l, by simpa using hu0, hx, by rw [one_mul, hvu, injectiveIdentityIdentity_3 hs hd hV],
    by rw [one_mul, maxIdentity_10 hs hd hV, heq], tailGtIdentity hs hd ▸ hp, ⟨c, p₀, coeSubsetImageSubsetImageSubset_2 hs hp₀, e1⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) 1
      (fun _ h => tailGtIdentity hs hd ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨i, hs hi, h⟩) (fun g hg => ?_) ?_⟩
  · simpa [uNeIdeal_2, ← submoduleIdentity_166 hs hd hV] using Submodule.subset_span hg
  · simp only [uNeIdeal_2, AddMonoidHom.id_apply, Set.image_id']
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_mono (coeSubsetImageSubsetImageSubset hs'))
    obtain ⟨i, hi, rfl⟩ := sIdentity_33 hg
    exact hd' i hi V hV

open CanonicalClassInequality.UltrafilterTendstoAtTopRepData in
theorem hcAlgebraMap : SubmoduleCoreCondition := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' y c hc ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hc' : algebraMap Ω F c ≠ 0 := by simpa using hc
  have fl : ∀ e : Finset (ExplicitConstantsFormCarrier Ω F ρ), ExpBoundCondition d e → ExpBoundCondition (d.image (ExplicitConstantsFormCarrier.smImpl c)) (e.image (ExplicitConstantsFormCarrier.smImpl c)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    rw [weierstrassPIdentity, imageEqAlgebraMap, submoduleIff_39 hc', show (i.smImpl c).s = _ from Algebra.smul_def c i.s, mul_smul,
      inv_smul_smul₀ hc']
    exact he V hV i hi v
  refine ⟨⟨imageInProof_4 hc hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    (tailGtIdentity_2 (d := d) b.1 hc).symm ▸ hF.hTailGtLeOne⟩, z, μ, 𝒱, imageInProof_9 hc h2, countImage o.k.aevalEqAlgebraMap.unfoldVAdd o.k.aevalEqAlgebraMap.ratFunc hc h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.valuationBound_2 _ hV
  refine ⟨algebraMap Ω F c * u, x, z, m, p, l, mul_ne_zero hc' hu0, hx, by rw [map_mul, hvu, injectiveIdentityEqValuation], ?_,
    (tailGtIdentity_2 (d := d) b.1 hc).symm ▸ hp, ⟨c₀ / c, c • p₀, by rw [← Finset.mem_coe, imageInProof_5]; exact ⟨p₀, hp₀, rfl⟩,
      by rw [smul_smul, div_mul_cancel₀ _ hc, e1]⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _
      (fun _ h => (tailGtIdentity_2 (d := d) b.1 hc).symm ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
      (fun g hg => ?_) (by simp [aevalIdentity_2, imageEqAlgebraMap])⟩
  · rw [imageEqValuation, mul_pow, mul_assoc, heq, mul_left_comm x, map_mul _ _ (x * u), mul_pow, mul_assoc]
  · rw [imageEqAlgebraMap] at hg
    exact Submodule.subset_span (by simpa using hg)

open CanonicalClassInequality.SymMapSymSymMapData in
theorem algebraMapVecMulLinear : ArithmeticCondition_104 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE m hm n N b d d' y ⟨hF, z, μ, 𝒱, h2, h3⟩
  let T : submoduleAddSubmonoid F ρ →ₗ[F] submoduleAddSubmonoid F ρ := (m.map (algebraMap Ω F)).vecMulLinear.prodMap LinearMap.id
  have hg' : ∀ e : Finset (ExplicitConstantsFormCarrier Ω F ρ), (valuationLtIsAlgebraic (e.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) : Set (submoduleAddSubmonoid F ρ)) = T '' valuationLtIsAlgebraic e := fun e => by
    rw [imageIdentity_6, Finset.coe_image]
    rfl
  have hu : ∀ e, T (up F e) = up F (e ᵥ* m) := fun e => by
    ext <;> simp [T, up, Matrix.vecMul, dotProduct]
  have fl : ∀ e : Finset (ExplicitConstantsFormCarrier Ω F ρ), ExpBoundCondition d e → ExpBoundCondition (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) (e.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    obtain ⟨v, rfl⟩ := (matrixVecMulLinear m hm).surjective v
    have := addMemLifts T (U := weierstrassPIdentity (valuationLtIsAlgebraic (e.image (ExplicitConstantsFormCarrier.subMemSubmodule m))) V)
      (fun s hs => Submodule.subset_span (by rw [hg']; exact ⟨s, hs, rfl⟩)) (he V hV i hi v)
    rwa [map_smul, hu] at this
  refine ⟨⟨imageInProof_7 E m hm n d hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    tailGtLeOne t E m hm _ d hF.hTailGtLeOne⟩, z, μ, 𝒱, imageInProof_3 E m hm _ d z y h2, countImage_2 t E m n _ d μ 𝒱 _ h3⟩
  obtain ⟨u, x, z, m', p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.valuationBound_2 _ hV
  refine ⟨1 * u, x, z, m', p ᵥ* m, T l, by simpa using hu0, hx, by rw [one_mul, hvu, injectiveIdentityIdentity_2],
    by rw [one_mul, imageIdentity_9]; exact heq, by rw [tailGtIdentity_3 _ m hm]; exact ⟨p, hp, rfl⟩,
    ⟨c₀, p₀ ᵥ* m, by rw [imageIdentity_4]; exact Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.smul_vecMul]⟩, ?_⟩
  rw [← hu]
  refine hl.map (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul (fun _ => rfl) (matrixZModIdentity_31 E.κ m) 1 ?_
    (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
    (fun g hg => by rw [uNeIdeal_2]; exact Submodule.subset_span (hg' d ▸ hg)) (by rw [uNeIdeal_2, hg']; rfl)
  rintro _ ⟨e, he, rfl⟩
  exact ⟨_, by rw [tailGtIdentity_3 _ m hm]; exact ⟨e, he, rfl⟩, (hu e).symm⟩

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
