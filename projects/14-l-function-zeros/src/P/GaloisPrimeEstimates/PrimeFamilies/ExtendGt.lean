module

public import P.GaloisPrimeEstimates.TowerConstants.Restrict
public import P.GaloisPrimeEstimates.TowerConstants.FinitePlaceLeInfinitePlace
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono
public import P.ResidueConePoints.PrimewiseSpans.PolynomialIdentityIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.SumComplSumCongrTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ₀ σ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ] [DecidableEq σ]

theorem posGt_5 (q : σ → ℕ) [∀ β, NeZero (q β)] (pos : σ₀ → σ) (hpos : Function.Injective pos)
    (X : (β : σ) → MixedSampleSpace → ZMod (q β)) (h : IsUniformLocal (fun o β => X β o)) : IsUniformLocal (fun o α => X (pos α) o) := by
  let f : ((β : σ) → ZMod (q β)) →+ ((α : σ₀) → ZMod (q (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun β => if hβ : ∃ a, pos a = β then
      cast (congrArg (fun β => ZMod (q β)) hβ.choose_spec) (y hβ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : σ₀) (e : pos a = pos α),
        cast (congrArg (fun β => ZMod (q β)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hβ : ∃ a, pos a = pos α then
      cast (congrArg (fun β => ZMod (q β)) hβ.choose_spec) (y hβ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact IsUniformLocal.comp h (cardEqFintypeCardCardSubtype f hf)

theorem extendGt_3 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} (hS : 0 ≤ S) (emb : σ₀ ↪ σ)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableConditionCardCondition ω S n a) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    ZeroFreeHalfPlane.MeasurableConditionCardCondition ω S n fun P => Function.extend emb (a P) 0 := by
  refine ⟨fun P hP => ⟨fun β => ?_, fun β m μ => ?_⟩, hσ, ha.2.2⟩ <;> beta_reduce
  · by_cases hβ : ∃ α, emb α = β
    · obtain ⟨α, rfl⟩ := hβ
      rw [emb.injective.extend_apply]
      exact (ha.1 P hP).1 α
    · rw [Function.extend_apply' _ _ _ hβ]
      exact ZeroFreeHalfPlane.measurableCondition_3 n
  · by_cases hβ : ∃ α, emb α = β
    · obtain ⟨α, rfl⟩ := hβ
      rw [emb.injective.extend_apply]
      exact (ha.1 P hP).2 α m μ
    · rw [Function.extend_apply' _ _ _ hβ]
      simpa using hS

theorem extendGt_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} (emb : σ₀ ↪ σ) {q₀ : σ₀ → ℕ} {q : σ → ℕ}
    [∀ α, NeZero (q₀ α)] [∀ β, NeZero (q β)] (hqe : ∀ α, q (emb α) = q₀ α)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableConditionCardCondition ω S n a) (hσ : (Fintype.card σ : ℝ) ≤ S) {B e : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n a q₀ B e) : w.SrcCompatAevalIffTgtData ω S n (fun P => Function.extend emb (a P) 0) q B e := by
  classical
  obtain rfl : q₀ = fun α => q (emb α) := funext fun α => (hqe α).symm
  intro X hX
  have hX' : IsUniformLocal (fun o α => X (emb α) o) := posGt_5 q emb emb.injective X hX
  have h1 := h (fun α => X (emb α)) hX'
  let τ := {b : σ // b ∈ (Set.range emb)ᶜ}
  have h2 := PairMemDomUpperData.FamilyCondition.elimGt_5 ha h1 (fun x : τ => lieLeNorm (X x.1))
  let eq : σ₀ ⊕ τ ≃ σ :=
    (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl τ)).trans (Equiv.Set.sumCompl _)
  have hInlEqEmb : ∀ α, eq (Sum.inl α) = emb α := fun α => rfl
  have hInrIdentity_57 : ∀ x : τ, eq (Sum.inr x) = x.1 := fun x => rfl
  have hcard : (Fintype.card (σ₀ ⊕ τ) : ℝ) ≤ S := by rw [Fintype.card_congr eq]; exact hσ
  have hst : ZeroFreeHalfPlane.MeasurableConditionCardCondition ω S n (fun P => Sum.elim (a P) (0 : τ → ℕ → ℝ → ℝ≥0)) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, hcard, ha.2.2⟩
    · rintro (α | x)
      · exact (ha.1 P hP).1 α
      · exact ZeroFreeHalfPlane.measurableCondition_3 n
    · rintro (α | x) m μ
      · exact (ha.1 P hP).2 α m μ
      · have : (0 : ℝ) ≤ S := le_trans (Nat.cast_nonneg _) hcard
        simpa using this
  have h3 := PairMemDomUpperData.FamilyCondition.reindexImpl hst h2 eq
  have e1 : (fun P => Sum.elim (a P) (0 : τ → ℕ → ℝ → ℝ≥0) ∘ eq.symm) =
      fun P => Function.extend emb (a P) 0 := by
    funext P β
    obtain ⟨x, rfl⟩ := eq.surjective β
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with α | x
    · rw [hInlEqEmb, emb.injective.extend_apply]; rfl
    · rw [hInrIdentity_57, Function.extend_apply']
      · rfl
      · rintro ⟨α, hα⟩
        exact x.2 ⟨α, hα⟩
  have e2 : (Sum.elim (fun α => lieLeNorm (X (emb α))) (fun x : τ => lieLeNorm (X x.1))) ∘ eq.symm = fun β => lieLeNorm (X β) := by
    funext β
    obtain ⟨x, rfl⟩ := eq.surjective β
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with α | x
    · rw [hInlEqEmb]; rfl
    · rw [hInrIdentity_57]; rfl
  rw [e1, e2] at h3
  exact h3

end ArtinLSeries.GaloisConjugateShifts.SumComplSumCongrTheory
