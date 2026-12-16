import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Points
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry SmoothCurve

namespace existsIsAffineOpenMemAndSubsetMv

lemma specEqIdeal {R S : CommRingCat} (φ : R ⟶ S) (p : Spec S) :
    (Spec.map φ p).asIdeal = Ideal.comap φ.hom p.asIdeal := by
  rw [Spec.map_base]
  rfl

end existsIsAffineOpenMemAndSubsetMv

open existsIsAffineOpenMemAndSubsetMv in
theorem existsIsAffineOpenMemAndSubsetMv : IntegralPointsCondition_6 := by
  intro A _ 𝒳 f U hU _ y b hf
  constructor
  · rintro ⟨Y, u, v, z, hu, hvImpl, huv, hz, hX⟩
    have hzUImpl : z ∈ u ⁻¹ᵁ U := by
      change u z ∈ U
      rw [hz]; exact y.2
    obtain ⟨W, hW, hzWImpl, hAffineBasicOpenEqTransLe⟩ := exists_isAffineOpen_mem_and_subset hzUImpl
    have hWU : W ≤ u ⁻¹ᵁ U := hAffineBasicOpenEqTransLe
    let mvPolynomialInProof_95 : Γ(𝒳, U) ⟶ Γ(Y, W) := u.appLE U W hWU
    let dfInProof : CommRingCat.of (NodeRing b) ⟶ Γ(Y, W) := Spec.preimage (hW.fromSpec ≫ v)
    have aevalPderiv_4 : Spec.map dfInProof = hW.fromSpec ≫ v := Spec.map_preimage _
    have hSpecEqFromSpec : Spec.map mvPolynomialInProof_95 ≫ hU.fromSpec = hW.fromSpec ≫ u := IsAffineOpen.SpecMap_appLE_fromSpec u hU hW hWU
    let realInProof_5 : W := ⟨z, hzWImpl⟩
    let pW : Spec Γ(Y, W) := hW.primeIdealOf realInProof_5
    have hpW : hW.fromSpec pW = z := hW.fromSpec_primeIdealOf realInProof_5
    have e1 : Spec.map mvPolynomialInProof_95 ≫ spec (algebraMap A Γ(𝒳, U)) = hW.fromSpec ≫ u ≫ f := by
      rw [← hf, ← Category.assoc, hSpecEqFromSpec, Category.assoc]
    have key : Spec.map (CommRingCat.ofHom (mvPolynomialInProof_95.hom.comp (algebraMap A Γ(𝒳, U)))) =
        Spec.map (CommRingCat.ofHom (dfInProof.hom.comp (algebraMap A (NodeRing b)))) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        CommRingCat.ofHom_hom, CommRingCat.ofHom_hom, aevalPderiv_4, Category.assoc, ← huv]
      exact e1
    have h1 : Spec.map mvPolynomialInProof_95 pW = hU.primeIdealOf y := by
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, hSpecEqFromSpec, Scheme.Hom.comp_apply, hpW]
      exact hz
    have h2 : v z = Spec.map dfInProof pW := by
      rw [aevalPderiv_4, Scheme.Hom.comp_apply, hpW]
    have := hu
    refine ⟨Γ(Y, W), inferInstance, mvPolynomialInProof_95.hom, dfInProof.hom, pW.asIdeal,
      Etale.etale_appLE u hU hW hWU, ?_, ?_, inferInstance, ?_, ?_⟩
    · have := hvImpl
      have : Etale (Spec.map dfInProof) := by rw [aevalPderiv_4]; infer_instance
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
    · simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective key)
    · exact (specEqIdeal mvPolynomialInProof_95 pW).symm.trans (congrArg PrimeSpectrum.asIdeal h1)
    · intro j
      have h3 := specEqIdeal dfInProof pW
      have := hX j
      rw [h2, h3] at this
      exact this
  · rintro ⟨B', _, mvPolynomialInProof_95, dfInProof, q', hu, hvImpl, huv, hq', hcomap, hX⟩
    let zzImpl : Spec (.of B') := (show PrimeSpectrum B' from ⟨q', hq'⟩)
    have hzzImpl : zzImpl.asIdeal = q' := rfl
    refine ⟨Spec (.of B'), spec mvPolynomialInProof_95 ≫ hU.fromSpec, spec dfInProof, zzImpl, ?_, ?_, ?_, ?_, ?_⟩
    · have : Etale (spec mvPolynomialInProof_95) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hu
      infer_instance
    · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hvImpl
    · rw [Category.assoc, hf]
      simp only [spec, ← Spec.map_comp]
      congr 1
      ext1
      exact huv
    · rw [Scheme.Hom.comp_apply]
      have : spec mvPolynomialInProof_95 zzImpl = hU.primeIdealOf y :=
        PrimeSpectrum.ext (by rw [spec, specEqIdeal, hzzImpl]; exact hcomap)
      rw [this, hU.fromSpec_primeIdealOf]
    · intro j
      rw [spec, specEqIdeal, hzzImpl]
      exact hX j

end Arithmetic.Parshin.SchemeSetting
