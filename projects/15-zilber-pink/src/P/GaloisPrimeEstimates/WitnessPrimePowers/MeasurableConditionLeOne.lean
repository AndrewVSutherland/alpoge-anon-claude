module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.OneLtPowTwoLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem memIocSuccLeOfLt {g : TendstoFinsetSumCondition} {i j : ℕ} (h : i < j) {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i)
    (hj : μ ∈ g.tendstoGtElimDistinct j) : False := by
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hi hj
  have hij : (i : ℝ) + 1 ≤ j := by
    have := Nat.succ_le_of_lt h
    exact_mod_cast this
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hij g.hValuePos_2.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.hValuePos.le
  linarith [hi.2, hj.1]

private theorem ltOfLtOfLe_4 {g : TendstoFinsetSumCondition} (T : ℝ) {a : ℕ → ℝ → ℝ≥0} (h : g.LamCondition a) :
    (logLeFloor g T).LamCondition a := by
  obtain ⟨h1, h2⟩ := h
  have hz : ∀ m μ i, g.K ≤ i → μ ∈ g.tendstoGtElimDistinct i → a m μ = 0 := by
    intro m μ i hi hμ
    refine h2 m μ fun j hj hFinsuppIdentity => ?_
    exact memIocSuccLeOfLt (lt_of_lt_of_le hj hi) hFinsuppIdentity hμ
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i ?_⟩
  · by_cases hK : i < g.K
    · exact h1 m i hK μ hμ μ' hμ'
    · rw [hz m μ i (not_lt.mp hK) hμ, hz m μ' i (not_lt.mp hK) hμ']
  · exact lt_of_lt_of_le hi (Nat.le_add_right _ _)

theorem measurableConditionLeOne_3 (g : TendstoFinsetSumCondition) (T : ℝ) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (hn : 1 ≤ n) (κ : Type) (Ps : Finset (valuationSubringInProof L))
    (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (primeCondition_24 : ∀ α i, (S α).f i ≤ n)
    (hbelow : ∀ α i, iA α ≤ i → (S α).f i = 0) (i : QuantitativeCarrier κ Ps n × (L ≃ₐ[ℚ] L)) :
    MeasurableCondition n (inlLeRfl g σ n iA tA S i) ∧ (logLeFloor g T).LamCondition (inlLeRfl g σ n iA tA S i) ∧
      ∀ m μ, inlLeRfl g σ n iA tA S i m μ ≤ 1 := by
  have hgen : ∀ submoduleInProof_7 : DepTauCardDepData g, (∀ k, submoduleInProof_7.f k ≤ n) →
      MeasurableCondition n submoduleInProof_7.of_applyInProof ∧ (logLeFloor g T).LamCondition submoduleInProof_7.of_applyInProof ∧ ∀ m μ, submoduleInProof_7.of_applyInProof m μ ≤ 1 :=
    fun submoduleInProof_7 h => ⟨submoduleInProof_7.measurableConditionOfApply h, ltOfLtOfLe_4 T submoduleInProof_7.ofApply_2, submoduleInProof_7.ofApplyLeOne⟩
  obtain ⟨γ, τ'⟩ := i
  cases γ with
  | inl α =>
    simp only [inlLeRfl]
    refine hgen _ fun k => ?_
    simp only [leRfl_2, TendstoFinsetSumCondition.leRfl]
    have h1 := primeCondition_24 α k
    rcases Nat.lt_or_ge k (iA α) with hk | hk
    · split_ifs <;> omega
    · have h2 := hbelow α k hk
      split_ifs <;> omega
  | inr x =>
    by_cases hσ : σ = 1
    · simp only [inlLeRfl, if_pos hσ]
      refine ⟨⟨fun _ => ?_, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
      exact measurable_const
    · simp only [inlLeRfl, if_neg hσ]
      refine hgen _ fun k => ?_
      obtain ⟨h1, h2, h3⟩ := univEqZero g hσ n (iA x.2.1) (tA x.2.1) (logInProof_30 g (iA x.2.1) (quantitativeInProof x.1.1))
        (S x.2.1) (primeCondition_24 x.2.1) (x.2.2.1 + 1) k
      by_cases e1 : τ' = σ
      · rw [e1]; exact h1
      · by_cases e2 : τ' = 1
        · rw [e2]; exact h2.trans hn
        · rw [h3 τ' e2 e1]; exact Nat.zero_le n

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.OneLtPowTwoLeTheory
