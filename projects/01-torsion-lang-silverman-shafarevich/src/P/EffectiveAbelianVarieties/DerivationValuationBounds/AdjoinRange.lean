module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm.DualAdjoinLeIffTheory
open Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra AlgebraicClosureCarrier ℂ] {K L : GroundImpl} {A : AbelianVariety K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ}

theorem matrixIdentity_892 (𝒞 : UniformlyEncardCondition A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent AlgebraicClosureCarrier (vEqAlgebraicIndependent 𝒞.p 𝒞.f b)) (i : ι) : MvPolynomialBoundedDegreeCondition_4 (vEqAlgebraicIndependent 𝒞.p 𝒞.f b) (matrixIdentity_3 𝒞.p 𝒞.f b i) := by
  obtain ⟨u₀, l, Φ, hE⟩ := 𝒞.equations
  obtain ⟨hEqImpl, oneLeExpExp⟩ := hE i
  set u := vEqAlgebraicIndependent 𝒞.p 𝒞.f b
  set F : IntermediateField AlgebraicClosureCarrier ℂ := adjoin AlgebraicClosureCarrier (Set.range u)
  let v : Fin G → F := fun j => ⟨u j, subset_adjoin AlgebraicClosureCarrier _ ⟨j, rfl⟩⟩
  have hvalImpl : ∀ P : MvPolynomial (Fin G) AlgebraicClosureCarrier,
      MvPolynomial.aeval u P = algebraMap F ℂ (MvPolynomial.aeval v P) := fun P =>
    MvPolynomial.aeval_algebraMap_apply ℂ v P
  have hl : l i ≠ 0 := by
    intro h
    obtain ⟨c, -, hc⟩ := hEqImpl.leading
    rw [h, map_zero, zero_mul] at hc
    exact 𝒞.ne (Nat.cast_eq_zero.mp hc.symm)
  have hc : MvPolynomial.aeval u (l i) ≠ 0 := fun h =>
    hl (algebraicIndependent_iff_injective_aeval.mp hu (h.trans (map_zero _).symm))
  have hcomp : (algebraMap F ℂ).comp (MvPolynomial.aeval v).toRingHom = (MvPolynomial.aeval u).toRingHom :=
    RingHom.ext fun P => (hvalImpl P).symm
  have hz : IsIntegral F (MvPolynomial.aeval u (l i) * matrixIdentity_3 𝒞.p 𝒞.f b i) := by
    refine ⟨(Φ i).map (MvPolynomial.aeval v).toRingHom, hEqImpl.monic.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact oneLeExpExp b hb
  have hA : MvPolynomial.aeval u (l i) ∈ algebraicClosure F ℂ := by
    rw [hvalImpl]
    exact (algebraicClosure F ℂ).algebraMap_mem _
  have hr : matrixIdentity_3 𝒞.p 𝒞.f b i = MvPolynomial.aeval u (l i) * matrixIdentity_3 𝒞.p 𝒞.f b i / MvPolynomial.aeval u (l i) :=
    (mul_div_cancel_left₀ _ hc).symm
  change IsAlgebraic F _
  rw [← mem_algebraicClosure_iff, hr]
  exact div_mem (mem_algebraicClosure_iff'.mpr hz) hA

theorem adjoinRange_4 (𝒞 : UniformlyEncardCondition A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent AlgebraicClosureCarrier (vEqAlgebraicIndependent 𝒞.p 𝒞.f b)) :
    ∀ y ∈ adjoin AlgebraicClosureCarrier (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2), MvPolynomialBoundedDegreeCondition_4 (vEqAlgebraicIndependent 𝒞.p 𝒞.f b) y := by
  set F : IntermediateField AlgebraicClosureCarrier ℂ := adjoin AlgebraicClosureCarrier (Set.range (vEqAlgebraicIndependent 𝒞.p 𝒞.f b))
  have hle : adjoin AlgebraicClosureCarrier (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2) ≤
      (algebraicClosure F ℂ).restrictScalars AlgebraicClosureCarrier := by
    rw [adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    simp only [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    rw [← div_div_div_cancel_right₀ hb (𝒞.p b a.1) (𝒞.p b a.2)]
    exact div_mem (mem_algebraicClosure_iff.mpr (matrixIdentity_892 𝒞 hb hu a.1))
      (mem_algebraicClosure_iff.mpr (matrixIdentity_892 𝒞 hb hu a.2))
  intro y hy
  have h := hle hy
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at h
  exact h

end Arithmetic.AbelianHeights.RelativeForm.DualAdjoinLeIffTheory
