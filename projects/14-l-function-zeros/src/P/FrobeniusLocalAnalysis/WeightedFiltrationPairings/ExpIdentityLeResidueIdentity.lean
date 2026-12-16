module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ExpIdentityMemToExt
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ArtinLSeriesLocalResolutionData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityLeResidueIdentity (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : MixedSampleSpace → expIdentity E.w.D F.q,
      IsUniformLocal (fun ω => (X₀ ω, fun k => F.elimInProof_4 k ω)) →
      E.S.b (E.ℛ.fractionRingAlgebraMap F.y F.q X₀) (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀)) + E.S.b F.spanUniv_3 (E.mLeN_2 (spanUniv_13 F)) -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (spanUniv_25 F X₀) (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀ ⊞₂ spanUniv_13 F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := ToExtFixTheory.expIdentityMemToExt hH κ
  obtain ⟨c₂, h₂⟩ := ToExtFixTheory.expIdentityLeMul hH κ
  refine ⟨max (max c₁ c₂) (k + 2), fun E hE F hM X₀ hU => ?_⟩
  obtain ⟨hyuImpl, hap⟩ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) F hM X₀ hU
  obtain ⟨hz, hw, hd⟩ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) F hM X₀ hU
  set y := E.ℛ.fractionRingAlgebraMap F.y F.q X₀ with hy
  set u := E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀ with hu
  have hToExtEqBy_8 : OrderDualCondition E.w.toExt {y} {F.spanUniv_3} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v hvImpl => hA v (by rw [Set.mem_singleton_iff.1 hvImpl]; exact Set.mem_insert _ _),
      fun v hvImpl => hB v (by rw [Set.mem_singleton_iff.1 hvImpl]; exact Set.mem_insert _ _)⟩
  have hToExtEqBy_9 : OrderDualCondition E.w.toExt {u} {F.spanUniv_3, spanUniv_13 F} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v hvImpl => hA v (by
      rw [Set.mem_singleton_iff.1 hvImpl]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)), hB⟩
  have hvol : E.S.integralIdentity (E.mLeN_2 (u ⊞₂ spanUniv_13 F)) = 0 := (E.S.surjectiveIffValuation.integralIdentityIdentity (E.A • (u ⊞₂ spanUniv_13 F)) (E.A • (u ⊞₂ spanUniv_13 F))).2.1
  have hsup : E.S.b y (E.mLeN_2 (u ⊞₂ spanUniv_13 F)) + E.S.b F.spanUniv_3 (E.mLeN_2 (u ⊞₂ spanUniv_13 F)) - E.A * E.γ ≤
      E.S.b (y ⊞₂ F.spanUniv_3) (E.mLeN_2 (u ⊞₂ spanUniv_13 F)) :=
    E.indep.sup y u hyuImpl F.spanUniv_3 hz hToExtEqBy_8 _ hvol hd
  have hFinitePlace_17 : |E.S.b y (E.mLeN_2 (u ⊞₂ spanUniv_13 F)) - E.S.b y (E.mLeN_2 u)| ≤ E.A * E.γ :=
    E.indep.toExtInProof_4 y u hyuImpl F.spanUniv_3 (spanUniv_13 F) hz hw hap
  have hdrop : |E.S.b F.spanUniv_3 (E.mLeN_2 (u ⊞₂ spanUniv_13 F)) - E.S.b F.spanUniv_3 (E.mLeN_2 (spanUniv_13 F))| ≤ E.A * E.γ :=
    E.indep.drop y u hyuImpl F.spanUniv_3 (spanUniv_13 F) hz hw hToExtEqBy_9
  obtain ⟨-, hZc, hγ⟩ := hE
  have hZBound_4 : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hc : k + 2 ≤ max (max c₁ c₂) (k + 2) := le_max_right _ _
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := by
    refine hγ.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (k + 2) ≤ E.Z ^ max (max c₁ c₂) (k + 2) := pow_le_pow_right₀ hZ1 hc
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ max (max c₁ c₂) (k + 2) := le_self_pow₀ coefficientNormInProof (by omega)
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold LocalResolutionData.A; exact Real.coe_toNNReal _ (by positivity)
  have he : E.Z * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    field_simp
    ring
  have hAlgebraicIndependentGt : 3 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hZ0]; linarith
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have hErrBound : 3 * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc 3 * (E.g.β * E.Z * E.γ) ≤ 3 * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ * (3 * E.Z⁻¹) := by rw [mul_assoc E.g.β, he]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_of_le_one_right hpos hAlgebraicIndependentGt
  have h₁' := (abs_le.1 hFinitePlace_17).1
  have h₂' := (abs_le.1 hdrop).1
  show E.S.b y (E.mLeN_2 u) + E.S.b F.spanUniv_3 (E.mLeN_2 (spanUniv_13 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.b (y ⊞₂ F.spanUniv_3) (E.mLeN_2 (u ⊞₂ spanUniv_13 F))
  linarith

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory

end
