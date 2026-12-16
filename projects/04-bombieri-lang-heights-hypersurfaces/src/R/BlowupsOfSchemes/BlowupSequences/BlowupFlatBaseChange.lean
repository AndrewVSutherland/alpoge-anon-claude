import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace FunctorialResolution

private theorem map_mem_nonZeroDivisors_of_flat {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : φ.Flat) {s : R} (hs : s ∈ nonZeroDivisors R) :
    φ s ∈ nonZeroDivisors S := by
  let _ : Algebra R S := φ.toAlgebra
  have : Module.Flat R S := hφ
  have hmul : ∀ x : S, φ s * x = s • x := by
    intro x
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have hs1 : ∀ x : R, s * x = 0 → x = 0 := (mem_nonZeroDivisors_iff.mp hs).1
  have hL : Function.Injective (LinearMap.mulLeft R s) := by
    intro a b hab
    have h1 : s * a = s * b := by
      simpa only [LinearMap.mulLeft_apply] using hab
    have h2 : s * (a - b) = 0 := by rw [mul_sub, h1, sub_self]
    exact sub_eq_zero.mp (hs1 _ h2)
  have hinj : Function.Injective ((LinearMap.mulLeft R s).rTensor S) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := S) _ hL
  have key : ∀ t : S, φ s * t = 0 → t = 0 := by
    intro t ht
    have hsmulImpl : s • t = 0 := by rw [← hmul t]; exact ht
    have e1 : TensorProduct.tmul R s t = (0 : TensorProduct R R S) := by
      have h3 : TensorProduct.tmul R s t = TensorProduct.tmul R (1 : R) (s • t) := by
        rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      rw [h3, hsmulImpl, TensorProduct.tmul_zero]
    have e0 : ((LinearMap.mulLeft R s).rTensor S) (TensorProduct.tmul R (1 : R) t)
        = ((LinearMap.mulLeft R s).rTensor S) 0 := by
      rw [LinearMap.rTensor_tmul, map_zero, LinearMap.mulLeft_apply, mul_one]
      exact e1
    have h1 : TensorProduct.tmul R (1 : R) t = (0 : TensorProduct R R S) := hinj e0
    have h2 : (TensorProduct.lid R S) (TensorProduct.tmul R (1 : R) t)
        = (TensorProduct.lid R S) 0 := by rw [h1]
    rwa [TensorProduct.lid_tmul, one_smul, map_zero] at h2
  exact mem_nonZeroDivisors_iff.mpr
    ⟨key, fun t ht => key t (by rw [mul_comm]; exact ht)⟩

private theorem exists_affineOpen_mem_le {Y : Scheme.{u}} (y : Y) (W : Y.Opens) (hy : y ∈ W) :
    ∃ V : Y.affineOpens, y ∈ (V : Y.Opens) ∧ (V : Y.Opens) ≤ W := by
  obtain ⟨V, hVmemImpl, hyV, hVleImpl⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hy
  exact ⟨⟨V, hVmemImpl⟩, hyV, hVleImpl⟩

theorem IsLocallyGeneratedByNonZeroDivisor.comap_of_flat {X Y : Scheme.{u}} {D : X.IdealSheafData}
    (hD : IsLocallyGeneratedByNonZeroDivisor D) (f : Y ⟶ X) [AlgebraicGeometry.Flat f] :
    IsLocallyGeneratedByNonZeroDivisor (D.comap f) := by
  unfold IsLocallyGeneratedByNonZeroDivisor at hD ⊢
  intro y
  obtain ⟨U, s, hxU, hs, hUs⟩ := hD (f.base y)
  obtain ⟨V, hyV, hVleImpl⟩ :=
    exists_affineOpen_mem_le y (f ⁻¹ᵁ (U : X.Opens))
      (show y ∈ f ⁻¹ᵁ (U : X.Opens) from hxU)
  have hU2Impl : IsAffineOpen (U : X.Opens) := U.2
  have hV2 : IsAffineOpen (V : Y.Opens) := V.2
  have hflatImpl : (Scheme.Hom.appLE f (U : X.Opens) (V : Y.Opens) hVleImpl).hom.Flat := by
    apply AlgebraicGeometry.Scheme.Hom.flat_appLE <;> assumption
  refine ⟨V, (Scheme.Hom.appLE f (U : X.Opens) (V : Y.Opens) hVleImpl).hom s, hyV, ?_, ?_⟩
  · exact map_mem_nonZeroDivisors_of_flat _ hflatImpl hs
  · rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE D f U V hVleImpl, hUs, Ideal.map_span,
      Set.image_singleton]

theorem IsBlowupAlongIdealSheaf.pullback_snd_of_flat {X Y B : Scheme.{u}} {π : B ⟶ X}
    {J : X.IdealSheafData} (h : IsBlowupAlongIdealSheaf π J) (g : Y ⟶ X) [AlgebraicGeometry.Flat g] :
    IsBlowupAlongIdealSheaf (pullback.snd π g) (J.comap g) := by
  have e1 : (J.comap g).comap (pullback.snd π g)
      = (J.comap π).comap (pullback.fst π g) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      pullback.condition]
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact h.1.comap_of_flat (pullback.fst π g)
  · intro W m hm
    have hm' : IsLocallyGeneratedByNonZeroDivisor (J.comap (m ≫ g)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hm
    obtain ⟨b, hb, hbuniq⟩ := h.2 W (m ≫ g) hm'
    refine ⟨pullback.lift b m hb, ?_, ?_⟩
    · exact pullback.lift_snd b m hb
    · intro a ha
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst]
        refine hbuniq _ ?_
        show (a ≫ pullback.fst π g) ≫ π = m ≫ g
        rw [Category.assoc, pullback.condition, ← Category.assoc, ha]
      · rw [pullback.lift_snd, ha]

theorem IsBlowupAlongIdealSheaf.of_isPullback_of_flat {X Y B P : Scheme.{u}} {π : B ⟶ X}
    {J : X.IdealSheafData} (h : IsBlowupAlongIdealSheaf π J) (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    {p : P ⟶ B} {q : P ⟶ Y} (hsq : IsPullback p q π g) :
    IsBlowupAlongIdealSheaf q (J.comap g) := by
  have h3 : IsBlowupAlongIdealSheaf (pullback.snd π g) (J.comap g) := h.pullback_snd_of_flat g
  have h4 := h3.iso_hom_comp hsq.isoPullback
  rwa [hsq.isoPullback_hom_snd] at h4

theorem IsBlowupAlongIdealSheaf.exists_isPullback_of_flat {X Y B B' : Scheme.{u}} {π : B ⟶ X}
    {J : X.IdealSheafData} (h : IsBlowupAlongIdealSheaf π J) (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    {π' : B' ⟶ Y} (h' : IsBlowupAlongIdealSheaf π' (J.comap g)) :
    ∃ q : B' ⟶ B, q ≫ π = π' ≫ g ∧ IsPullback q π' π g := by
  obtain ⟨e, he⟩ := h'.exists_iso (h.pullback_snd_of_flat g)
  have hc : (e.hom ≫ pullback.fst π g) ≫ π = π' ≫ g := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  exact ⟨e.hom ≫ pullback.fst π g, hc, IsPullback.of_iso_pullback ⟨hc⟩ e rfl he⟩

end FunctorialResolution
