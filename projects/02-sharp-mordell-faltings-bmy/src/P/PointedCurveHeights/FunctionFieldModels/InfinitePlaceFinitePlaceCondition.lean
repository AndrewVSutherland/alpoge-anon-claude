import P.PointedCurveHeights.FunctionFieldModels.NumberFieldFinrankConditionConst
import P.PointedCurveHeights.FunctionFieldModels.HahnSeriesCoeffSmulEq

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field
open GenusImpl GenusImpl.NormalForms

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace NumberFieldFinrankCondition
variable (D : NumberFieldFinrankCondition F K g)

def InfinitePlaceFinitePlaceCondition (j : K →ₐ[F] F⸨X⸩) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) : Prop :=
  ∀ f : D.V, ValuationSubringAlgebraMapCondition j f.1 → ValuationSubringAlgebraMapCondition j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

variable {D} {j : K →ₐ[F] F⸨X⸩} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} {τ : D.O →+* D.κ} {j' : D.L →ₐ[D.κ] D.κ⸨X⸩}

variable (D) in
private theorem valuationIdentity_67 (coeffIffRange : RegularImpl) {f : K} (hf : ValuationSubringAlgebraMapCondition j f) (h0 : f ≠ 0) :
    ∃ a ≠ (0 : F), ∃ h : D.V, h.1 = a • f ∧ D.V.valuation h.1 = 1 ∧ ValuationSubringAlgebraMapCondition j h.1 := by
  obtain ⟨a, ha⟩ := (coeffIffRange F K g D).2.2.1 f
  have hvImpl : D.V.valuation f ≠ 0 := (map_ne_zero _).2 h0
  have h1 : D.V.valuation (a⁻¹ • f) = 1 := by
    rw [Algebra.smul_def, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ hvImpl]
  refine ⟨a⁻¹, inv_ne_zero (by rintro rfl; simp [ha] at hvImpl), ⟨_, (D.V.valuation_le_one_iff _).1 h1.le⟩, rfl, h1,
    fun P hP h => ?_⟩
  change a⁻¹ • f ∈ P
  rw [Algebra.smul_def]
  exact P.mul_mem _ _ (hP _) (hf P hP h)

theorem InfinitePlaceFinitePlaceCondition.existsAlgebraMapRange (hE : D.InfinitePlaceFinitePlaceCondition j Φ τ j') (coeffIffRange : RegularImpl) {f : K} (hf : ValuationSubringAlgebraMapCondition j f) :
    ∃ a ≠ (0 : F), LowStepFtopData (algebraMap D.O F).range (a • Φ (j f)) := by
  obtain rfl | h0 := eq_or_ne f 0
  · exact ⟨1, one_ne_zero, fun n => ⟨0, by simp⟩⟩
  obtain ⟨a, ha, h, e, -, hh⟩ := valuationIdentity_67 D coeffIffRange hf h0
  obtain ⟨-, y, hy, -⟩ := hE h hh
  refine ⟨a, ha, fun n => ⟨y.coeff n, ?_⟩⟩
  rw [← mapMulAlgEquivEq, ← hahnSeriesCoeffSmulEq, ← e, ← hy]
  rfl

theorem InfinitePlaceFinitePlaceCondition.tensorProductMemAdjoin (hE : D.InfinitePlaceFinitePlaceCondition j Φ τ j') (coeffIffRange : RegularImpl) (hτ : Function.Surjective τ) {f : K} (hf : ValuationSubringAlgebraMapCondition j f)
    {y : D.O⸨X⸩} (hy : y.map D.O.subtype = Φ (j f)) : y.map τ ∈ regularOff j' := by
  by_cases hV : f ∈ D.V
  · obtain ⟨h1, z, hz, e⟩ := hE ⟨f, hV⟩ hf
    obtain rfl : y = z := HahnSeries.ext (funext fun n =>
      Subtype.ext (congrArg (fun x : F⸨X⸩ => x.coeff n) (hy.trans hz.symm)))
    exact e ▸ Algebra.subset_adjoin ⟨_, h1, rfl⟩
  obtain ⟨a, ha, h, e, h1, hh⟩ := valuationIdentity_67 D coeffIffRange hf (by rintro rfl; exact hV D.V.zero_mem)
  have hn : a⁻¹ ∉ D.O := fun H => hV <| by
    have := D.V.mul_mem _ _ ((D.algebraMapMembership _).2 H) h.2
    rwa [e, ← Algebra.smul_def, inv_smul_smul₀ ha] at this
  have haO : a ∈ D.O := (D.algebraMapMembership a).1 <| (D.V.mem_or_inv_mem _).resolve_right fun H =>
    hn ((D.algebraMapMembership _).1 (by rwa [map_inv₀]))
  have valuationInProof_89 : τ ⟨a, haO⟩ = 0 := by_contra fun H => by
    obtain ⟨b, hb⟩ := ((isUnitIff_3 hτ _).1 H).exists_right_inv
    exact hn (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hb) ▸ b.2)
  obtain ⟨-, z, hz, e'⟩ := hE h hh
  rw [e, hahnSeriesCoeffSmulEq, mapMulAlgEquivEq, ← hy] at hz
  refine absurd ((D.valuationIff_12 h).1 ((map_eq_zero j').1 (e' ▸ HahnSeries.ext (funext fun n => ?_)))) h1.not_lt
  have : z.coeff n = ⟨a, haO⟩ * y.coeff n := Subtype.ext (congrArg (fun x : F⸨X⸩ => x.coeff n) hz)
  change τ (z.coeff n) = 0
  rw [this, map_mul, valuationInProof_89, zero_mul]

end NumberFieldFinrankCondition

end Arithmetic.MilnorWood.Field
