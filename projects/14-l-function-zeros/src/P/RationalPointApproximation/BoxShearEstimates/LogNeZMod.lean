module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum
public import P.GaloisPrimeEstimates.ParameterInequalities.CardGtInjOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem unfoldMeasureRealMonoLe_3 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono fun o ho => h o ho

theorem addBound_71 (A B : MixedSampleSpace → Prop) : eventProbability (fun o => A o ∨ B o) ≤ eventProbability A + eventProbability B := by
  unfold eventProbability
  exact measureReal_union_le (μ := productUniformMeasure) {o | A o} {o | B o}

theorem submoduleHASubmodule {M N : ℕ} [NeZero M] [NeZero N] {E₁ : MixedSampleSpace → ZMod M} {E₂ : MixedSampleSpace → ZMod N}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) : IsUniformLocal E₂ :=
  ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule hE

theorem zModGt_6 {M : ℕ} [NeZero M] {E₁ E₂ : MixedSampleSpace → ZMod M} (hE : IsUniformLocal (pairVariables E₁ E₂)) {c₁ : ZMod M} (c₂ : ZMod M)
    (hc : IsUnit c₁) : IsUniformLocal fun o => c₁ * E₁ o + c₂ * E₂ o := by
  let f : ZMod M × ZMod M →+ ZMod M :=
    { toFun := fun p => c₁ * p.1 + c₂ * p.2
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨u, hu⟩ := hc
    refine ⟨(↑u⁻¹ * y, 0), ?_⟩
    show c₁ * (↑u⁻¹ * y) + c₂ * 0 = y
    rw [mul_zero, add_zero, ← hu, Units.mul_inv_cancel_left]
  exact hE.comp (cardEqFintypeCardCardSubtype f hf)

theorem zModLeSubmodule_7 {M : ℕ} [NeZero M] {E₁ E₂ : MixedSampleSpace → ZMod M} {V₁ V₂ W : MixedSampleSpace → ℤ} (c₁ c₂ : ℤ) :
    eventProbability (fun o => (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ submoduleInProof_2 M W o) ≤
      eventProbability (fun o => E₁ o ≠ submoduleInProof_2 M V₁ o) + eventProbability (fun o => E₂ o ≠ submoduleInProof_2 M V₂ o) +
        eventProbability (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) := by
  have h1 : ∀ o, (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ submoduleInProof_2 M W o →
      (E₁ o ≠ submoduleInProof_2 M V₁ o ∨ E₂ o ≠ submoduleInProof_2 M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o := by
    intro o h
    by_contra hc
    push_neg at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    apply h
    rw [h₁, h₂]
    simp only [submoduleInProof_2, h₃]
    push_cast
    ring
  calc _ ≤ eventProbability (fun o => (E₁ o ≠ submoduleInProof_2 M V₁ o ∨ E₂ o ≠ submoduleInProof_2 M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        unfoldMeasureRealMonoLe_3 h1
    _ ≤ eventProbability (fun o => E₁ o ≠ submoduleInProof_2 M V₁ o ∨ E₂ o ≠ submoduleInProof_2 M V₂ o) + eventProbability (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        addBound_71 _ _
    _ ≤ _ := by linarith [addBound_71 (fun o => E₁ o ≠ submoduleInProof_2 M V₁ o) (fun o => E₂ o ≠ submoduleInProof_2 M V₂ o)]

theorem logNeZMod (ω : TotalDegreeRegularCondition) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (expInProof_149 : 1 ≤ Hn)
    (realInProof_57 : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) {a : ℕ} (ha1Impl : 1 ≤ a) (ha2Impl : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hoff : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) :
    ω.EvalGtNcardCondition (((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / ω.Λ) fun P =>
      (Function.Injective fun v => ((ν v : ℤ) : AlgebraicClosureZMod P)) ∧ ((a : ℕ) : AlgebraicClosureZMod P) ≠ 0 ∧
        ∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : AlgebraicClosureZMod P) ≠ 0 := by
  classical
  set N : Finset ℤ := Finset.univ.image fun v => (a : ℤ) * ν v with hN
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha1Impl
  have hinj : Function.Injective fun v => (a : ℤ) * ν v := fun v v' h => hν (mul_left_cancel₀ ha0.ne' h)
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have haR : (a : ℝ) ≤ 2 := by exact_mod_cast ha2Impl
  have hHbound : (1 : ℝ) ≤ a := by exact_mod_cast ha1Impl
  have hCoeInsert : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have hMulIdentityEqSqrt : ∀ x ∈ N, |(x : ℝ)| ≤ 3 * Hn := by
    intro x hx
    rw [hN, Finset.mem_image] at hx
    obtain ⟨v, -, rfl⟩ := hx
    have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (realInProof_57 v).1
    have h2 := (realInProof_57 v).2
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsN : (a : ℤ) * wi + 1 ∉ N := by
    intro hs
    rw [hN, Finset.mem_image] at hs
    obtain ⟨v, -, hvImpl⟩ := hs
    apply hoff v
    linear_combination -hvImpl
  have hsbImpl : |(((a : ℤ) * wi + 1 : ℤ) : ℝ)| ≤ 3 * Hn := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hM := cardGtInjOn ω (N := N) (s := (a : ℤ) * wi + 1) (Hn := 3 * Hn) (by linarith) hMulIdentityEqSqrt hsN hsbImpl
  rw [hcard] at hM
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hM (by rw [show (2 : ℝ) * (3 * Hn) = 6 * Hn by ring]) ?_
  intro P hP hI
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 := ω.naturalInProof P hP
  have hc : ∀ x y : ℤ, ((x : AlgebraicClosureZMod P) = (y : AlgebraicClosureZMod P)) ↔ ((x : ZMod (P : ℕ)) = (y : ZMod (P : ℕ))) := by
    intro x y
    rw [← map_intCast (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)) x,
      ← map_intCast (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)) y]
    exact (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)).injective.eq_iff
  have hmem : ∀ v, (a : ℤ) * ν v ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    intro v
    rw [Finset.coe_insert]
    exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)))
  have hsmemImpl : (a : ℤ) * wi + 1 ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    rw [Finset.coe_insert]
    exact Set.mem_insert _ _
  refine ⟨fun v v' h => ?_, fun h0 => ?_, fun v h0 => ?_⟩
  · have h1 := (hc _ _).1 h
    apply hinj
    apply hI (hmem v) (hmem v')
    show (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v' : ℤ) : ZMod (P : ℕ))
    push_cast
    rw [h1]
  · have h1 : ((a : ℕ) : ZMod (P : ℕ)) = 0 := by
      apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)).injective
      rw [map_natCast, h0, map_zero]
    have h2 := (CharP.cast_eq_zero_iff (ZMod (P : ℕ)) (P : ℕ) a).1 h1
    have := Nat.le_of_dvd (by omega) h2
    omega
  · have h1 := (hc _ 0).1 (by rw [h0]; simp)
    apply hsN
    have h2 := hI hsmemImpl (hmem v) (by
      show (((a : ℤ) * wi + 1 : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ))
      push_cast at h1 ⊢
      linear_combination h1)
    rw [h2]
    exact Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)

end ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2
