module

public import P.GaloisResidueFamilies.GaloisStepSchedules.Submodule
import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance.ProdMapInjectiveIdTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private theorem monoLeRfl_13 {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {ν ν' : Type} [Fintype ν] [Fintype ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, MeasurableCondition sc.n (a' p))
    {V : ν → MixedSampleSpace → 𝓞 L} {V' : ν' → MixedSampleSpace → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.SubmoduleZModCondition sc a V x) : w.SubmoduleZModCondition sc a' V' x := by
  obtain ⟨hm, hA, hOrderOfEqP⟩ := h
  refine ⟨hm, hA, TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) hOrderOfEqP le_rfl fun P _ hP E' hEImpl => ?_⟩
  let e₀ : ν × (L ≃ₐ[ℚ] L) → ν' × (L ≃ₐ[ℚ] L) := fun p => (e p.1, p.2)
  have he₀ : Function.Injective e₀ := he.prodMap Function.injective_id
  have hU : IsUniformLocal fun o p => E' (e₀ p) o := by
    let f : (ν' × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) →+ (ν × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x β => x (e₀ β), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y =>
      ⟨Function.extend e₀ y 0, funext fun β => he₀.extend_apply y 0 β⟩
    exact hEImpl.1.comp (cardEqFintypeCardCardSubtype f hf)
  have hE : w.ScCondition P sc.n sc.τ (fun p => E' (e₀ p)) V := by
    refine ⟨hU, fun α τ' => ?_⟩
    have h1 := hEImpl.2 (e α) τ'
    rw [hV α] at h1
    exact h1
  have hIdealEqHa : ∀ β, (∀ p ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), e₀ p ≠ β) → a' β = 0 := by
    rintro ⟨j, τ⟩ hβ
    refine ha0 j (fun i hi => hβ (i, τ) (Finset.mem_univ _) ?_) τ
    simp only [e₀, hi]
  have hsum : (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a' i) (E' i)) =
      boxSum Finset.univ fun p => w.derivationInProof.coneImpl P sc.n (a p) (E' (e₀ p)) := by
    rw [← w.spanIdentity_20 P sc.n a' hs E' hEImpl.1 Finset.univ e₀ (fun i _ j _ hij => he₀ hij) hIdealEqHa]
    refine congrArg (boxSum Finset.univ) (funext fun p => ?_)
    obtain ⟨i, τ⟩ := p
    simp only [e₀, hae]
  exact (le_of_eq (congrArg (dist (w.polynomialIdentity P x)) hsum)).trans (hP _ hE)

theorem artinLSeries_50 {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν']
    [DecidableEq ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, MeasurableCondition sc.n (a' p))
    {V : ν → MixedSampleSpace → 𝓞 L} {V' : ν' → MixedSampleSpace → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.SubmoduleZModCondition sc a V x) : w.SubmoduleZModCondition sc a' V' x :=
  monoLeRfl_13 e he hae ha0 hs hV h

end ArtinLSeries.ResidueInvariance.ProdMapInjectiveIdTheory
