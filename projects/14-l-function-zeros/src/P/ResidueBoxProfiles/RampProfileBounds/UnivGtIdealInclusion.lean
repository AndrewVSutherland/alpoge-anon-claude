module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod
import P.WittLinearExtension.TeichmullerFibres.AddIdentity
import P.ResidueConePoints.GaloisConjugateShifts.MeasurableCondition
import P.ResidueBoxProfiles.ShiftedFamilyCores.LocLeMul
import P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

private theorem idealInclusionEqU (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : SpecAlgebraicClosureCarrier, s.idealInclusion p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [SpecAlgebraicClosureCarrier.idealInclusion]⟩

private theorem idealInclusionDistinct {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    SpecAlgebraicClosureCarrier.idealInclusion p (some x) ≠ SpecAlgebraicClosureCarrier.idealInclusion p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem injectiveGtIdealInclusion {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion p (some (onePointZMod_3 v)) := by
  intro a b hab
  have hsmImpl : ∀ a b : Fin 3, |onePointZMod_3 b - onePointZMod_3 a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, onePointZMod_3 b - onePointZMod_3 a = 0 → a = b := by decide
  by_contra hNeInProof
  exact idealInclusionDistinct hp (fun h => hNeInProof (hinj a b h)) (hsmImpl a b) hab

open Classical in
theorem idealInclusionIdentity_30 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) :
    (Finset.univ.image fun i : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 i))).card = 3 ∧
      ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (0, 1) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some 0) ∧
      ∃ ℓ : OnePoint (ZMod (P : ℕ)) → SpecAlgebraicClosureCarrier, (∀ v, (ℓ v).idealInclusion (P : ℕ) = v) ∧
        ∀ i, ℓ (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 i))) = some (onePointZMod_3 i) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : Fact (1 < (P : ℕ)) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (injectiveGtIdealInclusion h7)]
    simp
  · simp [ShiftedCoefficientFamilies.onePointZMod_21, SpecAlgebraicClosureCarrier.idealInclusion]
  · refine ⟨fun u => if hu : ∃ v : Fin 3, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v)) = u then some (onePointZMod_3 hu.choose)
      else (idealInclusionEqU (P : ℕ) u).choose, fun u => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs with hu
      · exact hu.choose_spec
      · exact (idealInclusionEqU (P : ℕ) u).choose_spec
    · have hex : ∃ v : Fin 3, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 i)) := ⟨i, rfl⟩
      dsimp only
      rw [dif_pos hex, injectiveGtIdealInclusion h7 hex.choose_spec]

open Classical in
theorem univGtIdealInclusion {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) (t c ρ₀ : ℝ≥0) (g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0) (hg : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (g α))
    {E : MixedSampleSpace → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) (ℓ : OnePoint (ZMod (P : ℕ)) → SpecAlgebraicClosureCarrier)
    (hℓ : ∀ i, ℓ (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 i))) = some (onePointZMod_3 i)) (x : OnePoint (ZMod (P : ℕ))) :
    fibZMod (P : ℕ) (Finset.univ.image fun i : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 i)))
             (ShiftedCoefficientFamilies.onePointZMod_20 (w := w) P n onePointZMod_3 (fun i => some (onePointZMod_3 i)) t (fun _ => c) (fun _ => ρ₀) (fun _ => g) E) x =
      fibZMod (P : ℕ) (Finset.univ.image fun i : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 i)))
        (fun v => boxSum Finset.univ fun φ =>
          coneRev (w.sys P h7) n ((t * c) • ShiftedCoefficientFamilies.mulVecInProof ρ₀ g φ) (fun o l => E o (φ, l)) (ℓ v)) x := by
  have mulLeAdd : ∀ φ, MeasurableConditionCondition n (ShiftedCoefficientFamilies.mulVecInProof ρ₀ g φ) := fun φ l => GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory.measurableCondition_11 (hg (φ, l)) _
  refine DupNamespaceIsDenseTheory.memMapInvFunEq _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v')) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v)) := ⟨v, rfl⟩
  have hcvImpl : hex.choose = v := injectiveGtIdealInclusion h7 hex.choose_spec
  simp only [ShiftedCoefficientFamilies.onePointZMod_20]
  rw [dif_pos hex, hℓ v, hcvImpl]
  unfold ShiftedCoefficientFamilies.coreInProof_5
  rw [dif_pos h7, ZeroFreeHalfPlane.spanIdentity_3]
  congr 1
  funext φ
  exact (coneRevEq (w.sys P h7) (mulLeAdd φ) (t * c) (TableGenTheory.addGt_30 P n hE φ) _).symm

end ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory
