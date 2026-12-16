import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



theorem divNeZeroDivEqMulInv {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {z : X} {a b : X.functionField} (ha : IsUnitAt z a) (hb : IsUnitAt z b) :
    IsUnitAt z (a / b) := by
  refine ⟨div_ne_zero ha.1 hb.1, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_mem ha.2.1 hb.2.2
  · rw [inv_div, div_eq_mul_inv]
    exact mul_mem hb.2.1 ha.2.2

theorem chartDivZero : TangentCondition_5 := by
  intro hG hU Φ y
  obtain ⟨U, e, hyU, ⟨V, hle, g, hPowLeQ_3, hVa, δ, -, -, hδ⟩, hu⟩ := Φ.chart y
  have hValueNonneg_46 : IsUnitAt y (e / Φ.c y) := hu y hyU
  have hcyImpl : Φ.c y ≠ 0 := fun h => hValueNonneg_46.1 (by rw [h, div_zero])
  have he : e ≠ 0 := fun h => hValueNonneg_46.1 (by rw [h, zero_div])
  have hO : IsOpen ((U : Set Φ.X) ∩ {z | IsUnitAt z (e / Φ.c y)}) :=
    U.isOpen.inter ((hU Φ.X).1 (e / Φ.c y)).2.1
  have hyO : y ∈ (U : Set Φ.X) ∩ {z | IsUnitAt z (e / Φ.c y)} := ⟨hyU, hValueNonneg_46⟩
  have key : ∀ z ∈ (U : Set Φ.X) ∩ {z | IsUnitAt z (e / Φ.c y)},
      IsUnitAt z (Φ.c y / Φ.c z) := by
    rintro z ⟨hzUImpl, hz⟩
    have hValueEqZero_24 : IsUnitAt z (e / Φ.c z) := hu z hzUImpl
    have hcz : Φ.c z ≠ 0 := fun h => hValueEqZero_24.1 (by rw [h, div_zero])
    have hq : Φ.c y / Φ.c z = e / Φ.c z / (e / Φ.c y) := by
      field_simp
    rw [hq]
    exact divNeZeroDivEqMulInv hValueEqZero_24 hz
  refine ⟨hcyImpl, Filter.mem_of_superset (hO.mem_nhds hyO) key,
    fun z hz => key z (hz.mem_open hO hyO), ?_⟩
  intro f hf
  obtain ⟨-, -, hS⟩ := hG.sections' ℚ Φ.X (CategoryTheory.CategoryStruct.comp Φ.π Φ.b) U g
  obtain ⟨s, ⟨valuationLtIsAlgebraic, S, hsS⟩, hs0, hLeSupRightIdentity, ⟨gAImpl, A, hA⟩⟩ := (hS hPowLeQ_3).1 y hyU f hf
  have hA' : (Φ.X.presheaf.germ U _ g A : Φ.K) = s * f := hA
  have hPresheafIdentity_3 : (Φ.X.presheaf.germ U _ g S : Φ.K) = s := hsS
  have hmAImpl : (Φ.X.presheaf.germ U _ g (δ A) : Φ.K) ∈ localRing y :=
    ((hU Φ.X).2.2 U g (δ A) y hyU).1
  have hmSImpl : (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) ∈ localRing y :=
    ((hU Φ.X).2.2 U g (δ S) y hyU).1
  have hDA := hδ A
  have hDS := hδ S
  rw [hA'] at hDA
  rw [hPresheafIdentity_3] at hDS
  refine ⟨s⁻¹ * ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) -
    f * Φ.X.presheaf.germ U _ g (δ S)) * (e / Φ.c y),
    mul_mem (mul_mem hLeSupRightIdentity (sub_mem hmAImpl (mul_mem hf hmSImpl))) hValueNonneg_46.2.1, ?_⟩
  have hl := (KaehlerDifferential.D (Base Φ.π) Φ.K).leibniz s f
  rw [hDA, hDS] at hl
  unfold NodalFamily.SubgroupEquivBoxPminData
  rw [mul_assoc _ (e / Φ.c y), div_mul_cancel₀ _ hcyImpl]
  calc KaehlerDifferential.D (Base Φ.π) Φ.K f
      = s⁻¹ • (s • KaehlerDifferential.D (Base Φ.π) Φ.K f) :=
        (inv_smul_smul₀ hs0 _).symm
    _ = s⁻¹ • ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) • e • Φ.θ -
          f • (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) • e • Φ.θ) := by
        rw [hl, add_sub_cancel_right]
    _ = _ := by
        simp only [smul_smul, ← sub_smul]
        congr 1
        ring

end Arithmetic.SmoothCurve.NodalFamilyLemmas
