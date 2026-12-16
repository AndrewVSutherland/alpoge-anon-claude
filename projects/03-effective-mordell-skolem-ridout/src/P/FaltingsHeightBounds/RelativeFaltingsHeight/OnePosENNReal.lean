module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MatrixSiegelCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

private theorem intermediateFieldEqBot {M : ℕ} (hM : 0 < M) {L : Type} [Field L]
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData 0 M) L →ₐ[L] F)
    (h0 : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0) : intermediateFieldInProof_4 hM ρ = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [intermediateFieldInProof_4, IntermediateField.adjoin_le_iff]
  rintro _ ⟨c, rfl⟩
  change ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM)) ∈ ((⊥ : IntermediateField L F) : Set F)
  rw [Subsingleton.elim c (arithmeticAbelianHeights_5 hM), div_self h0]
  exact one_mem _

private theorem surjectiveAlgebraMap_2 {M : ℕ} (hM : 0 < M) {L : Type}
    [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData 0 M) L →ₐ[L] F) (h0 : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0) :
    Function.Surjective (algebraMap L (intermediateFieldInProof_4 hM ρ)) := by
  intro k
  have hk : (k : F) ∈ (⊥ : IntermediateField L F) :=
    intermediateFieldEqBot hM ρ h0 ▸ k.2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hk
  exact ⟨a, Subtype.ext ha⟩

private def topFormModel_6 {L K : Type} [Field L] [Field K] [Algebra L K]
    (h : Function.Surjective (algebraMap L K)) : TopFormModel L K 0 where
  ring := ⊤
  ring_fg := by
    have htop : (⊤ : Subalgebra L K) = ⊥ :=
      eq_bot_iff.mpr fun x _ => Algebra.mem_bot.mpr (h x)
    rw [htop]
    exact Subalgebra.fg_bot
  isFractionRing := by
    have : FaithfulSMul (⊤ : Subalgebra L K) K :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    exact IsFractionRing.of_field _ _ fun z => ⟨⟨z, Algebra.mem_top⟩, 1, by simp⟩
  coord := Fin.elim0
  isTranscendenceBasis := by
    have : Algebra.IsAlgebraic L K := ⟨fun x => by
      obtain ⟨a, rfl⟩ := h x
      exact isAlgebraic_algebraMap a⟩
    refine ⟨algebraicIndependent_empty_type, fun s hs _ => ?_⟩
    have hempty := hs.isEmpty_of_isAlgebraic
    rw [Set.range_eq_empty, Set.isEmpty_coe_sort.mp hempty]
  coeff := 1
  coeff_ne_zero := one_ne_zero

private theorem eNNRealEqOne {L K : Type} [Field L] [Field K] [Algebra L K]
    (h : Function.Surjective (algebraMap L K)) (s : L →+* ℂ) :
    (topFormModel_6 h).eNNReal s = 1 := by
  set m := topFormModel_6 h
  have hsurj : Function.Surjective (algebraMap L m.ring) := fun y => by
    obtain ⟨a, ha⟩ := h y.1
    exact ⟨a, Subtype.ext ha⟩
  have hinj : Function.Injective (algebraMap L m.ring) := fun a b hab =>
    (algebraMap L K).injective (congrArg Subtype.val hab)
  let e : L ≃+* m.ring := RingEquiv.ofBijective (algebraMap L m.ring) ⟨hinj, hsurj⟩
  have honeImpl : ∀ z : Fin 0 → ℂ,
      ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
        (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 = 1 := by
    intro z
    let φ₀ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
      ⟨s.comp e.symm.toRingHom, RingHom.ext fun a => congrArg s (e.symm_apply_apply a),
        fun j => j.elim0⟩
    have huniq : ∀ φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧
        ∀ j, φ (m.coord j) = z j}, φ = φ₀ := fun φ =>
      Subtype.ext <| RingHom.ext fun x => by
        obtain ⟨a, rfl⟩ := hsurj x
        exact (RingHom.congr_fun φ.2.1 a).trans (RingHom.congr_fun φ₀.2.1 a).symm
    rw [tsum_eq_single φ₀ fun φ hφ => (hφ (huniq φ)).elim]
    change (‖φ₀.1 1‖₊ : ENNReal) ^ 2 = 1
    simp
  simp only [TopFormModel.eNNReal, honeImpl, lintegral_const, one_mul]
  rw [volume_pi, Measure.pi_univ]
  simp

theorem onePosENNReal : MvPolynomialTopFormModelCondition_2 := by
  intro M hM L _ F _ _ ρ h0
  refine ⟨topFormModel_6 (surjectiveAlgebraMap_2 hM ρ h0), fun s => ?_⟩
  rw [eNNRealEqOne]
  exact ⟨one_pos, ENNReal.one_lt_top⟩

end Arithmetic.AbelianHeights
