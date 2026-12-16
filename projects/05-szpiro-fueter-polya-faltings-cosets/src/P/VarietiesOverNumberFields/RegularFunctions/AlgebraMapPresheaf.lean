module
public import P.VarietiesOverNumberFields.RegularFunctions.PointConditionCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section

namespace Arithmetic.CompleteVarieties.IdealSheafDataDimCondition
open AlgebraicGeometry Arithmetic.V.SchemeSetting

variable {k : Type} [Field k] {V : SchemeToBaseSpecToBaseData k}

private theorem algebraMapInProof_137 {x : V.X} {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (h : V.PresheafStalkCondition_2 x ω) : Variety.PresheafStalkCondition_2 (V := toBaseDim_2 V) x ω := by
  obtain ⟨T, c, z, rfl⟩ := h
  exact ⟨T, fun τ => algebraMap _ V.K (c τ), fun τ i => algebraMap _ V.K (z τ i),
    fun τ => ⟨c τ, rfl⟩, fun τ i => ⟨z τ i, rfl⟩, rfl⟩

private theorem powIdentity_986 {F : Type} [Field F] {g t f κ d e : F} (n : ℕ) (hg : g ≠ 0)
    (ht : t ≠ 0) : f * (κ * d * e ^ n) = g * t ^ n * f * κ * (g / d)⁻¹ * ((t / e)⁻¹) ^ n := by
  rw [inv_div, inv_div, div_pow]
  field_simp

end Arithmetic.CompleteVarieties.IdealSheafDataDimCondition

namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry Arithmetic.V.SchemeSetting IdealSheafDataDimCondition

theorem algebraMapPresheaf_3 : IdealSheafDataDimCondition := by
  intro k _ V D K D' A ω a f hK hD hA hω x
  obtain ⟨b, hxb, U, hxU, h, hMem_28, hreg⟩ := hω x
  have hu := hD U h x hxU hMem_28
  have hvImpl := hA b x hxb
  set g := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU h)
  set t := V.coord 0 / V.coord b
  have hRegAtEqBy_2 : RegAt x (g * t ^ a * f * K.eqn x) := by
    refine (hK.2 x _).1 ?_
    have := algebraMapInProof_137 hreg
    rwa [smul_smul] at this
  have hg0 : g ≠ 0 := fun h0 => hu.1 (by rw [h0, zero_div])
  have ht0Impl : t ≠ 0 := fun h0 => hvImpl.1 (by rw [h0, zero_div])
  rw [powIdentity_986 a hg0 ht0Impl]
  exact (localRingImpl x).mul_mem ((localRingImpl x).mul_mem hRegAtEqBy_2 hu.2.2) ((localRingImpl x).pow_mem hvImpl.2.2 a)

end Arithmetic.CompleteVarieties
