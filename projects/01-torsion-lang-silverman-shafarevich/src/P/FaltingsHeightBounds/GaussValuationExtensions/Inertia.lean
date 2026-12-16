import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
import P.FaltingsHeightBounds.GaussValuationResidues.ToOverSpec
import P.FaltingsHeightBounds.HeightBaseChange.DimAbelianVariety
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldCondition
import P.EffectiveAbelianVarieties.ComplexTori.AllData

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open NumberField IsDedekindDomain

namespace MatrixDerivationCondition

theorem dimImpToOver (K : IntermediateField ℚ AlgebraicClosureCarrier) (A : AbelianVariety K)
    (hd : A.dim = 0) : A.MatrixDimCondition_2 := by
  obtain ⟨c⟩ := AllData.dimImp K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  let σ : K →+* ℂ := (IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] ℂ).toRingHom.comp (algebraMap K AlgebraicClosureCarrier)
  obtain ⟨u, hu⟩ := c.exp σ
  have h0 : ∀ v : Fin A.dim → ℂ, v = 0 := fun v ↦ funext fun i ↦ absurd i.2 (by omega)
  have himImpl : (Complex.I • (1 : Matrix (Fin A.dim) (Fin A.dim) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨σ, Complex.I • 1, ⟨Matrix.isSymm_one.smul _, himImpl ▸ Matrix.PosDef.one⟩, c.U, c.t, u, 1,
    ⟨hu.1, hu.2, hu.3, hu.4⟩, by simp, fun v ↦ ⟨fun _ ↦ ⟨0, (h0 _).trans (h0 _).symm⟩, fun _ ↦ ?_⟩⟩
  rw [h0 v, Matrix.mulVec_zero]
  exact u.map_zero

theorem surjectiveAlgebraMap_3 {F : Type} [Field F] (A : AbelianVariety F)
    (hd : A.dim = 0) : Function.Surjective (algebraMap F A.functionField) := by
  have h := dimAbelianVariety F A
  rw [hd, Nat.cast_zero, nonpos_iff_eq_zero, trdeg_eq_zero_iff] at h
  exact fun x ↦ toOverSpec F A x (h.isAlgebraic x).isIntegral

theorem existsHeightOneSpectrum (K : IntermediateField ℚ AlgebraicClosureCarrier) [NumberField K] (A : AbelianVariety K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w := by
  obtain ⟨-, S, good⟩ := ExplicitAbelianVarieties.grpProper_2 K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  exact ⟨S, fun w hw γ hγ ⟨p, _, e, above, inertia⟩ m P hm hP ↦
    good w hw ⟨γ.toRingEquiv, fun z hz ↦ hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz ↦ by simpa using inertia z hz⟩ m P
      (by simpa [GaloisIsCommMonObjOfIsProperOfTheory.Dv] using hm) hP⟩

end MatrixDerivationCondition

theorem inertiaInProof : CharZeroValuationSubringCondition_6 := by
  intro K _ A
  exact ⟨fun hd ↦ ⟨MatrixDerivationCondition.dimImpToOver K A hd,
    MatrixDerivationCondition.surjectiveAlgebraMap_3 A hd⟩, MatrixDerivationCondition.existsHeightOneSpectrum K A⟩

end Arithmetic.AbelianHeights.Dual
