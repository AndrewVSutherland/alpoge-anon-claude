import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates
import P.ArithmeticHyperbolicity.ModelsAndBlowups.AwayCoordGenEquivMvPolynomial

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.HomogeneousLocalizationDirectSumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : Model k K)

lemma vMemPow_2 {v : K} (hvImpl : v ∈ submoduleInProof_337 Y) : v ∈ submoduleInProof_337 Y ^ 1 := by
  rwa [pow_one]

lemma directSumMemIdeal_2 {w : K} (hw : w ∈ submoduleInProof_337 Y) (h : w ∈ submoduleInProof_337 Y ^ 1) :
    DirectSum.of (fun d => ↥(submoduleInProof_337 Y ^ d)) 1 ⟨w, h⟩ ∈
      Ideal.span (Set.range (coordImpl Y)) := by
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Ideal.subset_span ⟨i, rfl⟩
  | zero =>
    rw [show (⟨0, h⟩ : ↥(submoduleInProof_337 Y ^ 1)) = 0 from rfl, map_zero]
    exact zero_mem _
  | add x y hx hy h1 h2 =>
    rw [show (⟨x + y, h⟩ : ↥(submoduleInProof_337 Y ^ 1)) =
      ⟨x, vMemPow_2 Y hx⟩ + ⟨y, vMemPow_2 Y hy⟩ from rfl, map_add]
    exact add_mem (h1 _) (h2 _)
  | smul c x hx h1 =>
    rw [show (⟨c • x, h⟩ : ↥(submoduleInProof_337 Y ^ 1)) = c • ⟨x, vMemPow_2 Y hx⟩ from rfl,
      ← DirectSum.lof_eq_of k, LinearMap.map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h1 _)

lemma vMemPow {n : ℕ} {v : K} (hvImpl : v ∈ submoduleInProof_337 Y ^ n * submoduleInProof_337 Y) :
    v ∈ submoduleInProof_337 Y ^ (n + 1) := by
  rwa [pow_succ]

lemma directSumMemIdeal (n : ℕ) {v : K} (hvImpl : v ∈ submoduleInProof_337 Y ^ (n + 1)) :
    DirectSum.of (fun d => ↥(submoduleInProof_337 Y ^ d)) (n + 1) ⟨v, hvImpl⟩ ∈
      Ideal.span (Set.range (coordImpl Y)) := by
  have hv' : v ∈ submoduleInProof_337 Y ^ n * submoduleInProof_337 Y := by rwa [← pow_succ]
  refine Submodule.mul_induction_on' (C := fun v hvImpl =>
    DirectSum.of (fun d => ↥(submoduleInProof_337 Y ^ d)) (n + 1) ⟨v, vMemPow Y hvImpl⟩ ∈
      Ideal.span (Set.range (coordImpl Y))) ?_ ?_ hv'
  · intro u hu w hw
    have e : DirectSum.of (fun d => ↥(submoduleInProof_337 Y ^ d)) (n + 1)
        ⟨u * w, vMemPow Y (Submodule.mul_mem_mul hu hw)⟩ =
        DirectSum.of _ n ⟨u, hu⟩ * DirectSum.of _ 1 ⟨w, vMemPow_2 Y hw⟩ := by
      rw [DirectSum.of_mul_of]
      rfl
    rw [e]
    exact Ideal.mul_mem_left _ _ (directSumMemIdeal_2 Y hw _)
  · intro x hx y hy h1 h2
    rw [show (⟨x + y, vMemPow Y (add_mem hx hy)⟩ : ↥(submoduleInProof_337 Y ^ (n + 1))) =
      ⟨x, vMemPow Y hx⟩ + ⟨y, vMemPow Y hy⟩ from rfl, map_add]
    exact add_mem h1 h2

lemma homogeneousIdealLeIdeal :
    (HomogeneousIdeal.irrelevant (addLeSubmodule Y)).toIdeal ≤ Ideal.span (Set.range (coordImpl Y)) := by
  classical
  intro a ha
  have ha' := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha
  rw [GradedRing.proj_apply] at ha'
  rw [← DirectSum.sum_support_decompose (addLeSubmodule Y) a]
  refine Ideal.sum_mem _ fun i _ => ?_
  cases i with
  | zero => rw [ha']; exact zero_mem _
  | succ n =>
    obtain ⟨v, hvImpl⟩ := aEqDirectSum Y (DirectSum.decompose (addLeSubmodule Y) a (n + 1)).2
    rw [hvImpl]
    exact directSumMemIdeal Y n v.2

def projSpec_3 : Proj (addLeSubmodule Y) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (addLeSubmodule Y) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (addLeSubmodule Y 0)))

def specCommRingCat_5 (b : Fin (Y.M + 1)) : Spec (CommRingCat.of (Y.chartImpl b)) ⟶ Proj (addLeSubmodule Y) :=
  Spec.map (CommRingCat.ofHom (awayCoordGenEquivMvPolynomial Y b).toRingHom) ≫
    Proj.awayι (addLeSubmodule Y) (coordImpl Y b) (coord_mem Y b) one_pos

instance (b : Fin (Y.M + 1)) : IsIso (Spec.map (CommRingCat.ofHom (awayCoordGenEquivMvPolynomial Y b).toRingHom)) := by
  have : IsIso (CommRingCat.ofHom (awayCoordGenEquivMvPolynomial Y b).toRingHom) :=
    (awayCoordGenEquivMvPolynomial Y b).toCommRingCatIso.isIso_hom
  infer_instance

lemma fromZeroRingHomEqValue {f : SubmoduleCarrier Y} (h0 : valueImpl Y f ≠ 0) (a : addLeSubmodule Y 0) :
    mvPolynomialFractionRing Y h0 (fromZeroRingHom (addLeSubmodule Y) _ a) = valueImpl Y a := by
  rw [mvPolynomialFractionRing, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  have : (fromZeroRingHom (addLeSubmodule Y) (Submonoid.powers f) a).val =
      algebraMap (SubmoduleCarrier Y) (Localization.Away f) a := by
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  rw [this, IsLocalization.lift_eq]
  rfl

lemma specIdentity_44 (b : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom) ≫ specCommRingCat_5 Y b =
      Spec.map (CommRingCat.ofHom (awayMvPolynomial Y b)) ≫
        Proj.awayι (addLeSubmodule Y) (coordImpl Y b) (coord_mem Y b) one_pos := by
  rw [specCommRingCat_5, ← Category.assoc, ← Spec.map_comp]
  rfl

lemma valueNeZero_498 (b c : Fin (Y.M + 1)) : valueImpl Y (coordImpl Y b * coordImpl Y c) ≠ 0 := by
  rw [map_mul]
  exact mul_ne_zero (valueNeZero_203 Y b) (valueNeZero_203 Y c)

lemma specIdentity_54 (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (awayMvPolynomial Y b)) ≫
        Proj.awayι (addLeSubmodule Y) (coordImpl Y b) (coord_mem Y b) one_pos =
      Spec.map (CommRingCat.ofHom (awayMvPolynomial Y c)) ≫
        Proj.awayι (addLeSubmodule Y) (coordImpl Y c) (coord_mem Y c) one_pos := by
  have e1 := awayMapIdentity Y (coord_mem Y b) (coord_mem Y c) rfl (valueNeZero_203 Y b)
    (valueNeZero_498 Y b c)
  have e2 := awayMapIdentity Y (coord_mem Y c) (coord_mem Y b) (mul_comm _ _)
    (valueNeZero_203 Y c)
    (valueNeZero_498 Y b c)
  rw [show awayMvPolynomial Y b = _ from e1.symm, show awayMvPolynomial Y c = _ from e2.symm,
    CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

lemma awayCoordGenEquivMvPolynomialEq (b c : Fin (Y.M + 1)) :
    awayCoordGenEquivMvPolynomial Y b (Away.isLocalizationElem (coord_mem Y b) (coord_mem Y c)) =
      ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ := by
  apply Subtype.ext
  rw [awayCoordGenEquivMvPolynomial_2, idealEqAeval]
  simp

theorem projSpec_2 : SpecCommRingCatCondition Y (projSpec_3 Y) := by
  refine ⟨specCommRingCat_5 Y, Spec.map (CommRingCat.ofHom (awayMvPolynomial Y 0)) ≫
    Proj.awayι (addLeSubmodule Y) (coordImpl Y 0) (coord_mem Y 0) one_pos, fun b => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [specCommRingCat_5]
    infer_instance
  · rw [specCommRingCat_5, projSpec_3, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
    ext r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, awayCoordGenEquivMvPolynomial_2, fromZeroRingHomEqValue, Subalgebra.coe_algebraMap]
    rw [SetLike.GradeZero.coe_algebraMap, AlgHom.commutes]
  · rw [specIdentity_44, specIdentity_54 Y b 0]
  · intro z
    have hz : z ∈ ⨆ b, Proj.basicOpen (addLeSubmodule Y) (coordImpl Y b) := by
      rw [Proj.iSup_basicOpen_eq_top _ _ (homogeneousIdealLeIdeal Y)]
      trivial
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    rw [← Proj.opensRange_awayι _ _ (coord_mem Y b) one_pos] at hb
    obtain ⟨p, rfl⟩ := hb
    obtain ⟨q, rfl⟩ :=
      (Spec.map (CommRingCat.ofHom (awayCoordGenEquivMvPolynomial Y b).toRingHom)).homeomorph.surjective p
    exact ⟨b, q, rfl⟩
  · intro b c q
    have hr : Set.range (specCommRingCat_5 Y c).base =
        (Proj.basicOpen (addLeSubmodule Y) (coordImpl Y c) : Set (Proj (addLeSubmodule Y))) := by
      ext y
      constructor
      · rintro ⟨q', rfl⟩
        rw [← Proj.opensRange_awayι _ _ (coord_mem Y c) one_pos]
        exact ⟨_, rfl⟩
      · intro hy
        rw [← Proj.opensRange_awayι _ _ (coord_mem Y c) one_pos] at hy
        obtain ⟨p, rfl⟩ := hy
        obtain ⟨q', rfl⟩ :=
          (Spec.map (CommRingCat.ofHom (awayCoordGenEquivMvPolynomial Y c).toRingHom)).homeomorph.surjective p
        exact ⟨q', rfl⟩
    have key := SetLike.ext_iff.mp (Proj.awayι_preimage_basicOpen (addLeSubmodule Y) (coord_mem Y b) one_pos
      (coord_mem Y c) one_pos) ((Spec.map (CommRingCat.ofHom (awayCoordGenEquivMvPolynomial Y b).toRingHom)).base q)
    change (specCommRingCat_5 Y b).base q ∈ Set.range (specCommRingCat_5 Y c).base ↔ _
    rw [hr, ← awayCoordGenEquivMvPolynomialEq]
    exact key.trans ((PrimeSpectrum.mem_basicOpen _ _).trans Iff.rfl)

end Arithmetic.Hyperbolic.HomogeneousLocalizationDirectSumTheory

namespace Arithmetic.Hyperbolic

theorem projSpec : ModelSchemeCondition := fun _ _ _ _ _ Y =>
  ⟨_, HomogeneousLocalizationDirectSumTheory.projSpec_3 Y, HomogeneousLocalizationDirectSumTheory.projSpec_2 Y⟩

end Arithmetic.Hyperbolic
