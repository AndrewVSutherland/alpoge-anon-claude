import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldCondition
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.XMemRange

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization GaloisIsCommMonObjOfIsProperOfTheory Matrix CategoryTheory AlgebraicGeometry NumberField SubgroupRingAutMatrixActionData

namespace PrimeAsIdealCondition

theorem injectiveRingHom {K R R' : Type} [Field K] [Field R] [Field R'] (A : OverSpecGrpGaloisData K) {i : K →+* R}
    {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : Function.Injective (Pt.map A ψ h) := by
  intro P Q e
  have : Flat (specMapImpl ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specMapImpl ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specMapImpl ψ)
  exact Pt.ext ((cancel_epi (specMapImpl ψ)).mp (congrArg Pt.xIdentity_2 e))

theorem specMapIdentity_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    specMapImpl g ≫ specMapImpl f = specMapImpl (g.comp f) := by
  simp [specMapImpl, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end PrimeAsIdealCondition

theorem submoduleMatrixMem : PrimeAsIdealCondition := by
  intro K _ A e m c U t u hu k Z X S w hL hS hw γ ⟨E, f⟩ n P hn hP
  obtain ⟨ψ, hψ⟩ := ComplexTori.T.existsRingAut_2 e γ.1
  let σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) := ⟨ψ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hψ, γ.2 z hz]⟩
  have pS : E.p ∉ S := fun mem => hw E.p mem E.prime.out (by
    have := (valuationIff_4 E E.p).2 dvd_rfl
    simpa [Dv] using this)
  have fix := hS e E.p E.e σ γ.1 pS (fun z => hψ z) f
  have n₀ : n ≠ 0 := by
    rintro rfl
    exact hn ((valuationIff_4 E 0).2 (dvd_zero _))
  obtain ⟨a, ha⟩ : ∃ a, Z.cover a = Pt.map A e rfl P := by
    obtain ⟨v, hvImpl⟩ := hu.surj (Pt.map A e rfl P)
    obtain ⟨w', rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.pNeEval.algebraMapEqAeval
    obtain ⟨x, rfl⟩ := R.surjective w'
    exact ⟨x, by rw [Z.baseIdentity, ← hR]; exact hvImpl⟩
  obtain ⟨b, hb, hba⟩ := SubgroupRingAutMatrixActionData.latticeIff.1 ((hL.periods (n • a)).2 (by
    rw [map_nsmul, ha, ← map_nsmul, hP, map_zero]))
  set y : ZmultiplesCarrier (Fin (dim A)) := (n : ℚ)⁻¹ • b with hy
  have ry : existsEncArr y = a := by
    have nR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    ext i
    · have := congrFun (congrArg Prod.fst hba) i
      simp [existsEncArr, y] at this ⊢
      rw [this]
      field_simp
    · have := congrFun (congrArg Prod.snd hba) i
      simp [existsEncArr, y] at this ⊢
      rw [this]
      field_simp
  have ny : n • (y : ZmultiplesCarrier (Fin (dim A)) ⧸ X.lattice) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, hy, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 n₀), one_smul]
    exact (QuotientAddGroup.eq_zero_iff b).2 hb
  have mv := (hL.action σ y y).1 (fix n _ (fun d => hn ((valuationIff_4 E n).2 d)) ny)
  rw [ry] at mv
  refine PrimeAsIdealCondition.injectiveRingHom A e rfl ?_
  apply Pt.ext
  have e₁ : (Pt.map A e rfl P).xIdentity_2 = specMapImpl e ≫ P.xIdentity_2 := rfl
  have e₂ : (Pt.map A e rfl (γ • P)).xIdentity_2 = specMapImpl e ≫ specMapImpl (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.xIdentity_2 := rfl
  rw [e₂, ← ha, mv, ha, e₁, ← Category.assoc, ← Category.assoc, PrimeAsIdealCondition.specMapIdentity_2, PrimeAsIdealCondition.specMapIdentity_2]
  congr 2
  exact (RingHom.ext fun z => hψ z).symm

end ExplicitAbelianVarieties.ThetaHeights
