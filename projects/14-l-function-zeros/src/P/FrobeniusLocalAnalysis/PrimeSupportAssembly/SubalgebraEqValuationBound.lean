module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.RpowPosOfPosNEqTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}

section Helpers

theorem polyNonneg_2 (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) :
    0 ≤ polyInProof η (fun j => (ψ j : ℝ)) s u := by
  simp only [polyInProof]; split_ifs <;> positivity

theorem polyLeM {η : ℝ} {ψ : ℕ → ℕ} {m : ℕ} (h : ∀ j, ψ j ≤ m) (s : ℕ) (u : ℝ) :
    polyInProof η (fun j => (ψ j : ℝ)) s u ≤ m := by
  simp only [polyInProof]; split_ifs
  · exact_mod_cast h _
  · positivity

theorem addNeZero_46 {η β₀ : ℝ} (hη : 0 < η) {ψ : ℕ → ℕ} {s : ℕ}
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) {u : ℝ}
    (h : polyInProof η (fun j => (ψ j : ℝ)) s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  simp only [polyInProof] at h
  split_ifs at h with hs
  · have hj : ψ ⌊(u - s * η) / η⌋₊ ≠ 0 := by exact_mod_cast h
    refine ⟨hs, ?_, ⟨_, hj⟩⟩
    have h1 : ((⌊(u - s * η) / η⌋₊ : ℝ) + 1) * η ≤ β₀ := by
      by_contra hc; exact hj (hz _ (not_le.1 hc))
    have h2 : (u - s * η) / η < ⌊(u - s * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hη] at h2
    linarith
  · exact absurd rfl h

theorem polyIdentity_9 {η : ℝ} (hη : 0 < η) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / η⌋ = ⌊u' / η⌋) : polyInProof η ψ s u = polyInProof η ψ s u' := by
  have key : ∀ v : ℝ, polyInProof η ψ s v =
      if (s : ℤ) ≤ ⌊v / η⌋ then ψ (⌊v / η⌋ - s).toNat else 0 := by
    intro v
    have h1 : ((s : ℝ) * η ≤ v) ↔ (s : ℤ) ≤ ⌊v / η⌋ := by
      rw [Int.le_floor, le_div_iff₀ hη, Int.cast_natCast]
    simp only [polyInProof]
    by_cases hvImpl : (s : ℝ) * η ≤ v
    · simp only [hvImpl, h1.1 hvImpl, ite_true]
      congr 1
      rw [show (v - s * η) / η = v / η - s by field_simp, ← Int.floor_toNat, Int.floor_sub_natCast]
    · have h2 : ¬ ((s : ℤ) ≤ ⌊v / η⌋) := fun h' => hvImpl (h1.2 h')
      simp only [hvImpl, h2, ite_false]
  rw [key u, key u', h]

theorem hMFloorLeEq (y : ℝ) {M : ℕ} (hM : 0 < M) : ⌊y / M⌋ = ⌊(⌊y⌋ : ℝ) / M⌋ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((⌊(⌊y⌋ : ℝ) / M⌋ : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) / M := Int.floor_le _
  have h2 : (⌊y⌋ : ℝ) / M < ⌊(⌊y⌋ : ℝ) / M⌋ + 1 := Int.lt_floor_add_one _
  have h3 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have h4 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  rw [le_div_iff₀ hM'] at h1
  rw [div_lt_iff₀ hM'] at h2
  have h5 : ⌊y⌋ < (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast h2
  have h6Impl : ((⌊y⌋ : ℝ) + 1) ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * M := by
    exact_mod_cast (show ⌊y⌋ + 1 ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) by omega)
  rw [Int.floor_eq_iff, le_div_iff₀ hM', div_lt_iff₀ hM']
  constructor <;> linarith

theorem addIdentity_954 {M : ℕ} (hM : 0 < M) {k : ℤ} (h : ⌊(k : ℝ) / M⌋ ≠ ⌊((k : ℝ) + 1) / M⌋) :
    k + 1 = ⌊((k : ℝ) + 1) / M⌋ * M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have cardInProof_128 : (0 : ℤ) < M := by exact_mod_cast hM
  have a := Int.floor_le ((k : ℝ) / M)
  have b := Int.lt_floor_add_one ((k : ℝ) / M)
  have c := Int.floor_le (((k : ℝ) + 1) / M)
  have d := Int.lt_floor_add_one (((k : ℝ) + 1) / M)
  rw [le_div_iff₀ hM'] at a c
  rw [div_lt_iff₀ hM'] at b d
  have a' : ⌊(k : ℝ) / M⌋ * (M : ℤ) ≤ k := by exact_mod_cast a
  have b' : k < (⌊(k : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast b
  have c' : ⌊((k : ℝ) + 1) / M⌋ * (M : ℤ) ≤ k + 1 := by exact_mod_cast c
  have d' : k + 1 < (⌊((k : ℝ) + 1) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast d
  rcases lt_trichotomy ⌊(k : ℝ) / M⌋ ⌊((k : ℝ) + 1) / M⌋ with hl | hl | hl
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊(k : ℝ) / M⌋ + 1 ≤ ⌊((k : ℝ) + 1) / M⌋ by omega) cardInProof_128.le
    linarith
  · exact absurd hl h
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊((k : ℝ) + 1) / M⌋ + 1 ≤ ⌊(k : ℝ) / M⌋ by omega) cardInProof_128.le
    linarith

end Helpers

theorem subalgebraEqValuationBound (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (hx : 1 ≤ subalgebraInProof.x) (b : Fin subalgebraInProof.I) :
    (∀ τ u, 0 ≤ subalgebraInProof.repEqZero b τ u) ∧ (∀ τ u, subalgebraInProof.repEqZero b τ u ≤ subalgebraInProof.sc.n) ∧
      (∀ τ u, u < 0 ∨ Real.log subalgebraInProof.x ≤ u → subalgebraInProof.repEqZero b τ u = 0) ∧ (∀ τ, LiftIndicatorBaseCondition R.valuationBound_2 (subalgebraInProof.repEqZero b τ)) ∧
      ∀ τ, valuationConditionEffectiveForm R.valuationBound_2 (subalgebraInProof.repEqZero b τ) (-1) (⌈Real.log subalgebraInProof.x / R.valuationBound_2⌉ + 1) ≤ subalgebraInProof.K + 2 := by
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hη : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
  have hM : 0 < R.M₀ := R.hValuePos_9
  have hM' : (0 : ℝ) < R.M₀ := by exact_mod_cast hM
  have modelInProof_49 : ∀ τ u, subalgebraInProof.repEqZero b τ u = ∑ ν ∈ Finset.univ.filter (fun ν => subalgebraInProof.detEqFromCols ν = b),
      polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u := fun τ u => rfl
  have hpres : ∀ ν τ u, polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u ≠ 0 →
      (subalgebraInProof.start ν : ℝ) * subalgebraInProof.η ≤ u ∧ u < subalgebraInProof.start ν * subalgebraInProof.η + β₀ ∧ ∃ j, subalgebraInProof.ψ ν τ j ≠ 0 :=
    fun ν τ u h => addNeZero_46 hη (subalgebraInProof.ψ_zero ν τ) h
  have hcong : ∀ τ u u', ⌊u / subalgebraInProof.η⌋ = ⌊u' / subalgebraInProof.η⌋ → subalgebraInProof.repEqZero b τ u = subalgebraInProof.repEqZero b τ u' := by
    intro τ u u' h
    rw [modelInProof_49, modelInProof_49]
    exact Finset.sum_congr rfl fun ν _ => polyIdentity_9 hη _ _ h
  have sinInProof_4 : R.valuationBound_2 = subalgebraInProof.η / R.M₀ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ u
    rw [modelInProof_49]
    exact Finset.sum_nonneg fun ν _ => polyNonneg_2 _ _ _ _
  · intro τ u
    rw [modelInProof_49]
    have hn : subalgebraInProof.x ≤ (subalgebraInProof.sc.n : ℝ) := by rw [subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq]; exact Nat.le_ceil _
    by_cases hallImpl : ∀ ν ∈ Finset.univ.filter (fun ν => subalgebraInProof.detEqFromCols ν = b),
        polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u = 0
    · rw [Finset.sum_eq_zero hallImpl]; positivity
    · push Not at hallImpl
      obtain ⟨measureInProof_22, hDivPosIdentity_3, h0⟩ := hallImpl
      rw [Finset.sum_eq_single_of_mem measureInProof_22 hDivPosIdentity_3]
      · calc _ ≤ (subalgebraInProof.num measureInProof_22 : ℝ) := polyLeM (subalgebraInProof.hNumBound measureInProof_22 τ) _ _
          _ ≤ subalgebraInProof.x := subalgebraInProof.num_le measureInProof_22
          _ ≤ _ := hn
      · intro ν hν hNeInProof
        by_contra h1
        obtain ⟨a1, a2, a3⟩ := hpres ν τ u h1
        obtain ⟨b1Impl, b2Impl, b3Impl⟩ := hpres measureInProof_22 τ u h0
        have hb : subalgebraInProof.detEqFromCols ν = subalgebraInProof.detEqFromCols measureInProof_22 := by
          rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 hDivPosIdentity_3).2]
        rcases subalgebraInProof.matrixInProof_15 ν measureInProof_22 hNeInProof hb τ a3 b3Impl with h | h <;> linarith
  · intro τ u hu
    rw [modelInProof_49]
    refine Finset.sum_eq_zero fun ν _ => ?_
    by_contra h
    obtain ⟨a1, a2, -⟩ := hpres ν τ u h
    have h0 : (0 : ℝ) ≤ subalgebraInProof.start ν * subalgebraInProof.η := by positivity
    have h2 := subalgebraInProof.powBoundInProof_61 ν
    rcases hu with hu | hu <;> linarith
  · intro τ u
    apply hcong
    rw [sinInProof_4]
    have e1 : u / subalgebraInProof.η = u / (subalgebraInProof.η / R.M₀) / R.M₀ := by field_simp
    have e2 : subalgebraInProof.η / R.M₀ * ⌊u / (subalgebraInProof.η / R.M₀)⌋ / subalgebraInProof.η = (⌊u / (subalgebraInProof.η / R.M₀)⌋ : ℝ) / R.M₀ := by
      field_simp
    rw [e1, e2]
    exact hMFloorLeEq _ hM
  · intro τ
    have hvImpl : Real.log subalgebraInProof.x / R.valuationBound_2 = ((subalgebraInProof.K * R.M₀ : ℕ) : ℝ) := by
      rw [sinInProof_4, ← subalgebraInProof.valuationIdentityIdentity_5]; push_cast; field_simp
    have he : ∀ t : ℝ, t * (subalgebraInProof.η / R.M₀) / subalgebraInProof.η = t / R.M₀ := fun t => by field_simp
    have cardInProof_128 : (0 : ℤ) < R.M₀ := by exact_mod_cast hM
    rw [valuationConditionEffectiveForm, hvImpl, Int.ceil_natCast]
    have hkeyImpl : ∀ k ∈ (Finset.Ico (-1 : ℤ) ((subalgebraInProof.K * R.M₀ : ℕ) + 1)).filter
        (fun k : ℤ => subalgebraInProof.repEqZero b τ (k * R.valuationBound_2) ≠ subalgebraInProof.repEqZero b τ ((k + 1) * R.valuationBound_2)),
        k + 1 = ⌊((k : ℝ) + 1) / R.M₀⌋ * R.M₀ := by
      intro k hk
      apply addIdentity_954 hM
      intro h
      apply (Finset.mem_filter.1 hk).2
      apply hcong
      rw [sinInProof_4, he, he]
      exact h
    calc _ ≤ (Finset.Icc (0 : ℤ) (subalgebraInProof.K + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun k : ℤ => ⌊((k : ℝ) + 1) / R.M₀⌋)
          · intro k hk
            have h1 := hkeyImpl k hk
            have h2 := (Finset.mem_filter.1 hk).1
            rw [Finset.mem_Ico] at h2
            push_cast at h2
            simp only [Finset.mem_coe, Finset.mem_Icc]
            constructor
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show ⌊((k : ℝ) + 1) / R.M₀⌋ ≤ -1 by omega) cardInProof_128.le
              linarith
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show (subalgebraInProof.K : ℤ) + 2 ≤ ⌊((k : ℝ) + 1) / R.M₀⌋ by omega) cardInProof_128.le
              linarith
          · intro k hk k' hk' heImpl
            have h1 := hkeyImpl k hk
            have h2 := hkeyImpl k' hk'
            simp only at heImpl
            rw [heImpl] at h1
            linarith
      _ = subalgebraInProof.K + 2 := by rw [Int.card_Icc]; omega

end ArtinLSeries.RpowPosOfPosNEqTheory
