import P.ArithmeticMiyaokaYau.ResidueFieldModels.StalkClosedPointToSections
import P.ArithmeticMiyaokaYau.NodalCharts.IteratedPreimage
import P.ArithmeticMiyaokaYau.NodalCharts.Count
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Reduce3
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.FibreFlatGen
import P.ArithmeticMiyaokaYau.NodalCharts.Chart

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting.MonicityComputeDegreeTheory
open CategoryTheory SmoothCurve AlgebraicGeometry ToLinearMapSmulEqZModAddRightData KaehlerDifferential
open SlopeInequality (iteratedPreimage)
open DerivationIntermediateFieldCondition (xMemU_3)
open scoped TensorProduct
variable {F K O : Type} [Field K] [CommRing O] [Algebra O K]

theorem rangeIffPresheaf (hK : Scheme.CMFieldPropertiesCentreSmoothCurve) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] {x : K}
    (j : Spec (.of (existsCharZeroIsAlgClosed_2 O x)) ⟶ 𝒳) [IsOpenImmersion j] {ι : existsCharZeroIsAlgClosed_2 O x →+* 𝒳.functionField}
    (g : genericPoint 𝒳 ∈ j.opensRange) (h : spec ι ≫ j = 𝒳.fromSpecStalk (genericPoint 𝒳)) {z : 𝒳} {m}
    (h1 : ι ⟨x, m⟩ ^ 2 ∈ localRing z) (h2 : ∀ a, ι (algebraMap O _ a) ∈ localRing z) : z ∈ j.opensRange := by
  refine xMemU_3 hK t (isAffineOpen_opensRange j) g fun W hW => ?_
  have int : ∀ f, _root_.IsIntegral W f → f ∈ W := fun f hf => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hf
    exact w.2
  have h3 := int _ (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hW _ h1⟩ : W))))
  let χ : integralClosure (Algebra.adjoin O {x}) K →+* 𝒳.functionField := ι
  let χ' := χ.comp (algebraMap (Algebra.adjoin O {x}) _)
  let φ : Algebra.adjoin O {x} →+* W := χ'.codRestrict W
    fun ⟨a, ha⟩ => by
      induction ha using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = x := hy; exact h3
      | algebraMap a => exact hW _ (h2 a)
      | add y w h h' hy hw => exact (congrArg (· ∈ W) (map_add χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (add_mem hy hw)
      | mul y w h h' hy hw => exact (congrArg (· ∈ W) (map_mul χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (mul_mem hy hw)
  rintro _ ⟨g, a, rfl⟩
  have le : ⊤ ≤ j ⁻¹ᵁ j.opensRange := fun q _ => ⟨q, rfl⟩
  have e : j.appLE _ _ le ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom ι = 𝒳.presheaf.germ _ _ g := by
    have e1 : ∀ f : Spec _ ⟶ 𝒳, f = 𝒳.fromSpecStalk (genericPoint 𝒳) → ∀ h', f.appLE j.opensRange ⊤ h' ≫
        (Scheme.ΓSpecIso _).hom = 𝒳.presheaf.germ _ _ g := by
      rintro _ rfl h'
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app g, Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _ : _ ⟶ Opposite.op ⊤) (𝟙 _)]
      simp
    rw [← e1 _ h fun q _ => ⟨_, rfl⟩, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
  rw [← e]
  exact int _ ((integralClosure.isIntegral _).map_of_comp_eq φ χ rfl)

def IsSmoothIsSaturatedCondition (O : Type) [CommRing O] [Algebra O K] (x y : K) : Prop :=
  Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) ∧
    (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] existsCharZeroIsAlgClosed_2 O x)) ∧
    ∃ (δ : Derivation O (existsCharZeroIsAlgClosed_2 O x) (existsCharZeroIsAlgClosed_2 O x)) (m : x ∈ existsCharZeroIsAlgClosed_2 O x), (δ ⟨x, m⟩ : K) = -y ∧ IsDualising δ ∧
      IsNodal δ

theorem flat [IsDedekindDomain O] (inj : Function.Injective (algebraMap O K)) {x : K} (G : ArithmeticOrderCarrier O x) : Flat G.t := by
  have := G.isOpenImmersion
  have := G.isOpenImmersion_2
  have H : ∀ (S : Subalgebra O K) (j : Spec (.of S) ⟶ G.X) [IsOpenImmersion j], j ≫ G.t = spec (algebraMap O S) →
      Flat (j.opensRange.ι ≫ G.t) := fun S j _ h => by
    have : Module.IsTorsionFree O S := Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b e =>
      inj (congrArg Subtype.val e)
    have : Flat (spec (algebraMap O S)) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      exact RingHom.flat_algebraMap_iff.2 inferInstance
    rw [← j.isoOpensRange_inv_comp, Category.assoc, h]
    infer_instance
  have : IsZariskiLocalAtSource @Flat.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat.{0})
    (fun b : Bool => cond b G.a.opensRange G.b.opensRange)
    (top_le_iff.mp fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ?_) ?_
  · rcases G.cover.ge (Set.mem_univ y) with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  · rintro (_ | _)
    exacts [H _ _ G.hSpecIdentity, H _ _ G.wittVectorSingleLe]

theorem fieldEquivMatrixCondition (evalEqPow : SchemeBranchSmoothCurveIntegralData) (hB : IndependentGeneratorDimensionData) (hC : NodalFamilyLemmas.MatrixMvPolynomialCondition_2) [Field F] [NumberField F] [IsDedekindDomain O]
    [Algebra O F] [IsFractionRing O F] [Algebra F K] [IsScalarTower O F K] {x y : K} (hK : IsFunctionFieldImpl F K)
    (hx : Transcendental F x) (hy : y ≠ 0) (h1 : IsSmoothIsSaturatedCondition O x y) (h2 : IsSmoothIsSaturatedCondition O x⁻¹ (y / x ^ 4)) :
    ∃ (C : SmoothCurve F) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
      Nonempty (C.field ≃ₐ[F] K) ∧ IsStable C f i := by
  have hk := evalEqPow.toCMFieldPropertiesCentreSmoothCurve
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.dimensionInProof_9 O K x hx0
  obtain ⟨G', i, hi⟩ := detLogIff (F := F) hB.dimensionInProof_98 G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.dimensionInProof_11 F K x G' hK hx
  have hI := arrowInProof.valuationLeMul O K x G
  have hprop : IsProper G.t := (hB.dimensionInProof_10 O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.1, h2.1])
  have hred : GeometricallyReduced G.t := arrowInProof.geometricallyReduced O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.2.1 k, h2.2.1 k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom (algebraMap O F))) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have := G.isOpenImmersion
  have := G.isOpenImmersion_2
  obtain ⟨δ, m, d, hD, hN⟩ := h1.2.2
  obtain ⟨δ', m', d', hD', hN'⟩ := h2.2.2
  have d0 : δ ⟨x, m⟩ ≠ 0 := fun h => hy (neg_eq_zero.1 (d.symm.trans (congrArg Subtype.val h)))
  have ddImpl : (δ' ⟨x⁻¹, m'⟩ : K) * x ^ 4 = δ ⟨x, m⟩ := by rw [d, d']; field_simp
  have h0 : δ ≠ 0 := fun h => d0 (by simp [h])
  obtain ⟨θ, ι, c1, c2, c3Impl, ofNatCond, -⟩ := iteratedPreimage hC G.t G.a δ G.wittVectorSingleLe h0 hD hN
  obtain ⟨θ', ι', hCardEqGcongr, -, hDistEqBy, hValuationEqOne_5, -⟩ := iteratedPreimage hC G.t G.b δ' G.hSpecIdentity
    (fun h => d0 (Subtype.ext (by simp [← ddImpl, h]))) hD' hN'
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (G.meet.lift _ _ (c3Impl.trans hDistEqBy.symm))
  have natAddIdentity := G.meet.lift_fst _ _ (c3Impl.trans hDistEqBy.symm)
  have natAddIdentity_2 := G.meet.lift_snd _ _ (c3Impl.trans hDistEqBy.symm)
  rw [← hψ, ← Spec.map_comp, Spec.map_inj] at natAddIdentity natAddIdentity_2
  replace natAddIdentity : ∀ b, ι b = ψ.hom (Subalgebra.inclusion le_sup_left b) := fun b => (congrArg (·.hom b) natAddIdentity).symm
  replace natAddIdentity_2 : ∀ b, ι' b = ψ.hom (Subalgebra.inclusion le_sup_right b) := fun b => (congrArg (·.hom b) natAddIdentity_2).symm
  have e1 : ι' ⟨x⁻¹, m'⟩ * ι ⟨x, m⟩ = 1 := by
    rw [natAddIdentity, natAddIdentity_2, ← map_mul, ← map_one ψ.hom]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
  have e2 : ι' (δ' ⟨x⁻¹, m'⟩) * ι ⟨x, m⟩ ^ 4 = ι (δ ⟨x, m⟩) := by
    rw [natAddIdentity, natAddIdentity, natAddIdentity_2, ← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext ddImpl)
  have e3Impl : θ' = -ι ⟨x, m⟩ ^ 2 • θ := by
    have h := congrArg (D (Base G.t) _) e1
    rw [Derivation.leibniz, (ofNatCond _).2, (hValuationEqOne_5 _).2, Derivation.map_one_eq_zero, smul_smul, smul_smul,
      add_eq_zero_iff_neg_eq] at h
    refine smul_right_injective _ ((map_ne_zero_iff ι c2).2 d0) ?_
    calc ι (δ ⟨x, m⟩) • θ' = ι ⟨x, m⟩ ^ 3 • (ι ⟨x, m⟩ * ι' (δ' ⟨x⁻¹, m'⟩)) • θ' := by
          rw [smul_smul, ← e2]; congr 1; ring
      _ = ι (δ ⟨x, m⟩) • -ι ⟨x, m⟩ ^ 2 • θ := by
          rw [← h, ← neg_smul, smul_smul, smul_smul]
          congr 1
          linear_combination -(ι ⟨x, m⟩ ^ 2 * ι (δ ⟨x, m⟩)) * e1
  have ga := Scheme.germCondition.evalNeZero_2 c1
  have gb := Scheme.germCondition.evalNeZero_2 hCardEqGcongr
  have la : ∀ z ∈ G.a.opensRange, ∀ b, ι b ∈ localRing z := fun z hz b =>
    ((hk.sections O _ G.t _ ga).2.1 _).1 (ofNatCond b).1 z hz
  have lb : ∀ z ∈ G.b.opensRange, ∀ b, ι' b ∈ localRing z := fun z hz b =>
    ((hk.sections O _ G.t _ gb).2.1 _).1 (hValuationEqOne_5 b).1 z hz
  have evalEqFderiv : ∀ z ∉ G.a.opensRange, z ∈ G.b.opensRange := fun z => (G.cover.ge (Set.mem_univ z)).resolve_left
  have cc : ∀ a, ι' (algebraMap O _ a) = ι (algebraMap O _ a) := fun a => by
    rw [natAddIdentity, natAddIdentity_2, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨u, hu⟩ : ∃ u, u = -ι ⟨x, m⟩ ^ 2 := ⟨_, rfl⟩
  have u0 : u ≠ 0 := hu ▸ neg_ne_zero.2 (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one e1))
  have u1 : u⁻¹ = -ι' ⟨x⁻¹, m'⟩ ^ 2 := by rw [hu, eq_inv_of_mul_eq_one_left e1, inv_neg, inv_pow]
  have arithmeticActionDistBound : ∀ z, z ∈ G.a.opensRange ↔ u ∈ localRing z := fun z => ⟨fun h => hu ▸ neg_mem (pow_mem (la z h _) 2),
    fun h => by_contra fun hz => hz (rangeIffPresheaf hk G.t G.a ga c3Impl (neg_mem_iff.1 (hu ▸ h)) fun a =>
      cc a ▸ lb z (evalEqFderiv z hz) _)⟩
  have ub : ∀ z, z ∈ G.b.opensRange ↔ u⁻¹ ∈ localRing z := fun z => ⟨fun h => u1 ▸ neg_mem (pow_mem (lb z h _) 2),
    fun h => by_contra fun hz => hz (rangeIffPresheaf hk G.t G.b gb hDistEqBy (neg_mem_iff.1 (u1 ▸ h)) fun a =>
      cc a ▸ la z (by_contra fun h' => hz (evalEqFderiv z h')) _)⟩
  have one : ∀ z : G.X, IsUnitAt z 1 := fun z => ⟨one_ne_zero, one_mem _, by simp⟩
  rw [← hu] at e3Impl
  obtain ⟨c, caImpl, cbImpl⟩ : ∃ c : G.X → G.X.functionField, (∀ z ∈ G.a.opensRange, c z = 1) ∧ ∀ z ∉ G.a.opensRange, c z = u :=
    ⟨fun z => if z ∈ G.a.opensRange then 1 else u, fun z h => if_pos h, fun z h => if_neg h⟩
  have bMembership : FunctionFieldOpensCondition c := fun y => by
    by_cases hy : y ∈ G.a.opensRange
    · refine ⟨1, one_pos, 1, _, hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [caImpl z hz, one_pow, div_one]
        exact ⟨one_mem _, iff_of_true hz (one z)⟩
      · rw [cbImpl z hz, pow_one, one_div]
        exact ⟨(ub z).1 (evalEqFderiv z hz), iff_of_false hz fun h => hz ((arithmeticActionDistBound z).2 (inv_inv u ▸ h.2.2))⟩
    · refine ⟨1, one_pos, u, _, evalEqFderiv y hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [caImpl z hz, one_pow, div_one, ub]
        exact ⟨(arithmeticActionDistBound z).1 hz, fun h => ⟨u0, (arithmeticActionDistBound z).1 hz, h⟩, fun h => h.2.2⟩
      · rw [cbImpl z hz, pow_one, div_self u0]
        exact ⟨one_mem _, iff_of_true (evalEqFderiv z hz) (one z)⟩
  obtain ⟨U, hU⟩ : ∃ U : G.X → G.X.Opens, ∀ y, y ∈ U y ∧ IsNodalChart G.t (U y) (c y • θ) := by
    refine ⟨fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, fun y => ?_⟩
    dsimp only
    split_ifs with hy
    · rw [caImpl y hy, one_smul]
      exact ⟨hy, c1⟩
    · rw [cbImpl y hy, ← e3Impl]
      exact ⟨evalEqFderiv y hy, hCardEqGcongr⟩
  have hM : IsModel C G.t (e.hom ≫ i) := by
    refine ⟨hpb, hprop, flat ?_ G, hred, fun y => ?_⟩
    · rw [IsScalarTower.algebraMap_eq O F K]
      exact (algebraMap F K).injective.comp (IsFractionRing.injective O F)
    · obtain ⟨hy, V, h, g, hU, hV, δ, hD, hn, -⟩ := hU y
      exact ⟨U y, δ, hy, V, h, hU, hV, δ, fun _ => rfl, hD, hn⟩
  let : Algebra O C.field := ((algebraMap F C.field).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F C.field := .of_algebraMap_eq fun _ => rfl
  exact ⟨C, G.X, G.t, _, ⟨eK⟩, (isDiscreteValuationRingLocal.reduceInProof evalEqPow (fibreFlat evalEqPow) (hUHV evalEqPow) hM hU).1 bMembership⟩

end Arithmetic.Parshin.SchemeSetting.MonicityComputeDegreeTheory
