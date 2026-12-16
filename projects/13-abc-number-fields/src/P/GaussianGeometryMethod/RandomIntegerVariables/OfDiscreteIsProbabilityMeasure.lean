import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule
import P.GaussianGeometryMethod.RandomIntegerVariables.LocProductSubmodules
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.elimInr
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E

namespace SubmoduleZModCondition_19
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def updateInProof_8 (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
def zMod_72 (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
def zMod_41 (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ :=
  fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
def zMod_9 (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (zMod_41 α (0, c.2)), c.2)

theorem zModEqX_7 (α : σ) (x : σ → ℤ) : zMod_41 α (zMod_72 α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [zMod_41, zMod_72]
  · simp [zMod_41, zMod_72, hβ]

theorem updateEqZMod (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    zMod_72 α (updateInProof_8 α f x) = zMod_9 α f (zMod_72 α x) := by
  refine Prod.ext ?_ ?_
  · show updateInProof_8 α f x α = x α + f (zMod_41 α (0, fun b => x b))
    rw [updateInProof_8, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [zMod_41, hi']
  · funext b
    show updateInProof_8 α f x b = x b
    rw [updateInProof_8, Function.update_of_ne b.2]

theorem haveIIsProbabilityMeasureLe (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    fderivEqAdd μ ν ≤ fderivEqAdd (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) := by
  haveI : IsProbabilityMeasure (μ.map (zMod_72 α)) :=
      isProbabilityMeasureInProof_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (zMod_72 α)) :=
      isProbabilityMeasureInProof_2 Measurable.of_discrete
  have h := ciSupLeMapMeasureRealApplyLe (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) (zMod_41 α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : zMod_41 α ∘ zMod_72 α = id := funext fun x => zModEqX_7 α x
  rwa [e, Measure.map_id, Measure.map_id] at h

theorem measureIdentity_38 (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => measureInProof_4 (z β)).map (zMod_72 α) =
      (measureInProof_4 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => measureInProof_4 (z b)) := by
  have h := ArithmeticAbelianHeightsCondition_6.measureIdentity_18 (fun β => measureInProof_4 (z β)) α
      (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => measureInProof_4 (z β)).map (fun x => x α) = measureInProof_4 (z α) :=
    (measurePreserving_eval (fun β => measureInProof_4 (z β)) α).map_eq
  have h2 : (Measure.pi fun β => measureInProof_4 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => measureInProof_4 (z b) :=
    ArithmeticAbelianHeightsCondition_6.measureIdentity_11 (fun β => measureInProof_4 (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h

theorem measureEqZero_3 {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => measureInProof_4 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => measureInProof_4 (w b)) (ArithmeticAbelianHeightsCondition_6.measureEqZero_2 (w b))]
  simp

end SubmoduleZModCondition_19
open SubmoduleZModCondition_19

theorem inlInrAbsNonneg : SubmoduleDependsOnCondition_2 := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := measurableGt_2 h.1
  have inlInr : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (ResidueGeometry.Loc.productSubmodules h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hPowEqMatrix : castGtNeSec (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (castGtNeSec Z).map (updateInProof_8 α f) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [updateInProof_8]
    · simp [updateInProof_8, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureInProof_2 hl
  haveI : IsProbabilityMeasure ((castGtNeSec Z).map (updateInProof_8 α f)) :=
    isProbabilityMeasureInProof_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => measureInProof_4 (z β)).map (updateInProof_8 α f)) :=
    isProbabilityMeasureInProof_2 Measurable.of_discrete
  rw [hPowEqMatrix]
  have h1 : fderivEqAdd ((castGtNeSec Z).map (updateInProof_8 α f)) ((Measure.pi fun β => measureInProof_4 (z β)).map (updateInProof_8 α f)) ≤ π :=
    (ciSupLeMapMeasureRealApplyLe _ _ _).trans h.2
  have h2 : fderivEqAdd ((Measure.pi fun β => measureInProof_4 (z β)).map (updateInProof_8 α f))
      (Measure.pi fun β => measureInProof_4 (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (haveIIsProbabilityMeasureLe α _ _).trans ?_
    have e : ((Measure.pi fun β => measureInProof_4 (z β)).map (updateInProof_8 α f)).map (zMod_72 α) =
        ((Measure.pi fun β => measureInProof_4 (z β)).map (zMod_72 α)).map (zMod_9 α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (updateEqZMod α f hf)
    rw [e, measureIdentity_38]
    have hb : (Measure.pi fun b : {b // b ≠ α} => measureInProof_4 (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 :=
            measureEqZero_3 _
    have hs := prodLeReal (measureInProof_4 (z α)) (measureInProof_4 (z α))
        (Measure.pi fun b : {b // b ≠ α} => measureInProof_4 (z b))
      (fun w x => x + f (zMod_41 α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) :=
            fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (zMod_41 α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [zMod_41, (Real.exp_pos _).le]
          · simpa [zMod_41, hβ] using hw' ⟨β, hβ⟩
        refine (measureLeExp_2 (z α) (f (zMod_41 α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (addBound_17 _ _ _).trans (add_le_add h1 h2)

end Arithmetic.E.elimInr
