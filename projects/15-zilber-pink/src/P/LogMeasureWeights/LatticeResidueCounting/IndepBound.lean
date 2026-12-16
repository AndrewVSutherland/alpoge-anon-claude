module
public import P.LogMeasureWeights.LatticeResidueCounting.AbsNormEqHP

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.DvdModIffTrueTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem indepBound {Γ Δ Θ ρ : Type} [Fintype Γ] [Fintype Δ] [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    {W : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hW : Loc W) (hX : IsUniformLocal X) (hi : Indep X W) (hZImpl : IsDeterminedBy Z W)
    (G : Γ → Δ → ρ) {τ : ℝ}
    (hG : ∀ (w : Γ) (S : Finset ρ), ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ ≤
      (S.card : ℝ) / Fintype.card ρ + τ) :
    ∃ E : MixedSampleSpace → ρ, IsUniformLocal E ∧ Indep E Z ∧ eventProbability (fun o => E o ≠ G (W o) (X o)) ≤ τ := by
  classical
  have locInProof_66 : Loc Z := by
    obtain ⟨I, hI⟩ := hW
    exact ⟨I, fun x y h => hZImpl x y (hI h)⟩
  have hV : Loc fun o => G (W o) (X o) := AbsSubLeExpectEqSumDivCardTheory.locGt hW hX.1 G
  refine AbsSubLeExpectEqSumDivCardTheory.disjointIdentity locInProof_66 hV fun A => ?_
  have key : ∀ w : Γ, eventProbability (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) ≤
      (𝔼 c : ρ, eventProbability fun o => (Z o, c) ∈ A ∧ W o = w) + τ * eventProbability (fun o => W o = w) := by
    intro w
    by_cases hw : ∃ o, W o = w
    · obtain ⟨finiteIndexInProof_14, hONonneg_3⟩ := hw
      set S : Finset ρ := Finset.univ.filter fun r => (Z finiteIndexInProof_14, r) ∈ A with hS
      have hz : ∀ o, W o = w → Z o = Z finiteIndexInProof_14 := fun o ho => hZImpl o finiteIndexInProof_14 (ho.trans hONonneg_3.symm)
      have h1 : eventProbability (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) =
          eventProbability (fun o => G w (X o) ∈ S ∧ W o = w) := by
        apply AbsSubLeExpectEqSumDivCardTheory.propextSubmoduleEq
        intro o
        constructor
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h', ← h']
          exact h
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at h
          rw [hz o h', h']
          exact h
      have h2 : eventProbability (fun o => G w (X o) ∈ S ∧ W o = w) =
          eventProbability (fun o => G w (X o) ∈ S) * eventProbability (fun o => W o = w) :=
        AbsSubLeExpectEqSumDivCardTheory.mulIdentity_206 hi (fun x => G w x ∈ S) w
      have h3 : eventProbability (fun o => G w (X o) ∈ S) =
          ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ := by
        rw [AbsSubLeExpectEqSumDivCardTheory.indepGtExpectCongrGt hX (fun x => G w x ∈ S), Fintype.expect_eq_sum_div_card]
        congr 1
        convert Finset.sum_boole (R := ℝ) (fun i => G w i ∈ S) Finset.univ using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : G w i ∈ S <;> simp [h]
      have h4 : ∀ c : ρ, eventProbability (fun o => (Z o, c) ∈ A ∧ W o = w) =
          if c ∈ S then eventProbability (fun o => W o = w) else 0 := by
        intro c
        by_cases hc : c ∈ S
        · simp only [hc, ↓reduceIte]
          apply AbsSubLeExpectEqSumDivCardTheory.propextSubmoduleEq
          intro o
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨by rw [hz o h]; exact hc, h⟩
        · simp only [hc, ↓reduceIte]
          apply AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28
          rintro o ⟨h, h'⟩
          apply hc
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h']
          exact h
      have h5 : (𝔼 c : ρ, eventProbability fun o => (Z o, c) ∈ A ∧ W o = w) =
          (S.card : ℝ) / Fintype.card ρ * eventProbability (fun o => W o = w) := by
        simp_rw [h4]
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [h1, h2, h3, h5]
      have hp := AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 (fun o => W o = w)
      calc ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ * eventProbability (fun o => W o = w)
          ≤ ((S.card : ℝ) / Fintype.card ρ + τ) * eventProbability (fun o => W o = w) :=
            mul_le_mul_of_nonneg_right (hG w S) hp
        _ = (S.card : ℝ) / Fintype.card ρ * eventProbability (fun o => W o = w) + τ * eventProbability (fun o => W o = w) := by ring
    · push Not at hw
      have e1 : eventProbability (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) = 0 :=
        AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 fun o h => hw o h.2
      have e2 : ∀ c : ρ, eventProbability (fun o => (Z o, c) ∈ A ∧ W o = w) = 0 := fun c =>
        AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 fun o h => hw o h.2
      have e3Impl : eventProbability (fun o => W o = w) = 0 := AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 hw
      simp [e1, e2, e3Impl]
  have hlocA : Loc fun o => (Z o, G (W o) (X o)) ∈ A := AbsSubLeExpectEqSumDivCardTheory.locGt locInProof_66 hV fun a b => (a, b) ∈ A
  have hLocIdentity_25 : ∀ c : ρ, Loc fun o => (Z o, c) ∈ A := fun c =>
    AbsSubLeExpectEqSumDivCardTheory.locGt locInProof_66 (AbsSubLeExpectEqSumDivCardTheory.locGtC c) fun a b => (a, b) ∈ A
  rw [AbsSubLeExpectEqSumDivCardTheory.sumIdentity_43 hlocA hW (s := Finset.univ) (fun _ => Finset.mem_univ _)]
  have hC : ∀ c : ρ, eventProbability (fun o => (Z o, c) ∈ A) = ∑ w, eventProbability (fun o => (Z o, c) ∈ A ∧ W o = w) := fun c =>
    AbsSubLeExpectEqSumDivCardTheory.sumIdentity_43 (hLocIdentity_25 c) hW (fun _ => Finset.mem_univ _)
  have honeImpl : ∑ w, eventProbability (fun o => W o = w) = 1 := by
    have h := AbsSubLeExpectEqSumDivCardTheory.sumIdentity_43 (A := fun _ => True) (AbsSubLeExpectEqSumDivCardTheory.locGtC True) hW (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [AbsSubLeExpectEqSumDivCardTheory.oneIdentity_55] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro w _
    apply AbsSubLeExpectEqSumDivCardTheory.propextSubmoduleEq
    intro o
    simp
  calc ∑ w, eventProbability (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w)
      ≤ ∑ w, ((𝔼 c : ρ, eventProbability fun o => (Z o, c) ∈ A ∧ W o = w) + τ * eventProbability (fun o => W o = w)) :=
        Finset.sum_le_sum fun w _ => key w
    _ = (𝔼 c : ρ, eventProbability fun o => (Z o, c) ∈ A) + τ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, honeImpl, mul_one]
        congr 1
        simp_rw [hC]
        rw [Finset.expect_sum_comm]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.DvdModIffTrueTheory
