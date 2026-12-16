module

public import P.GaussianGeometryEstimates.Ultralimits.FinBound
public import P.GaussianGeometryEstimates.Ultralimits.FinIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction RealValuedLattice

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.subalgebraInProof_3}
variable {w w' Θ : S.X}

theorem matrixInProof_24.valueNonpos_14 (h : S.matrixInProof_24 T) (hz : S.valuationLePow_3.Top (P₀ R) z) : S.matrixPowerSeries z T ≤ 0 := by
  unfold matrixPowerSeries indepCondition; linarith [hz (S.isAlgClosedIsLocalRing T), h.inlConditionTransEqLe]

theorem valuationPrimes.valuationPrimesEqZero (hz : S.valuationLePow_3.Top (P₀ R) z) (h : S.valuationPrimes z T) (h' : S.valuationPrimes z T') :
    S.valuationPrimes z (T ⊔ T') ∧ S.valuationPrimes z (T ⊓ T') ∧ S.withZeroMultiplicative T T' = 0 := by
  have hs := h.1.addBound_204 h'.1 z
  have h₁ := (h.1.submoduleEqTop h'.1).valueNonpos_14 hz
  have h₂ := (h.1.degreeOfLeN h'.1).valueNonpos_14 hz
  have h₃ := h.1.valueNonneg_75 h'.1
  rw [h.2, h'.2] at hs
  exact ⟨⟨h.1.submoduleEqTop h'.1, by linarith⟩, ⟨h.1.degreeOfLeN h'.1, by linarith⟩, by linarith⟩

theorem valuationPrimesIff (e : S.valuationLePow_3.ν (P₀ R) w = S.valuationLePow_3.ν (P₀ R) w') :
    S.valuationPrimes w T ↔ S.valuationPrimes w' T := by
  unfold valuationPrimes matrixPowerSeries indepCondition; rw [e]

theorem relBound_45 (hw : S.valuationLePow_3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricSpaceZeroMulActionCombClass.matrixInProof w Θ)
    (r : S.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) w Θ) (r' : S.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.valuationPrimes w' T) (h' : S.valuationPrimes w T') {c₀ c₁ : ℝ} (lo : S.idealInclusion T ≤ (S.supIdentity Θ).step c₀)
    (hi' : (S.idealInclusion T ⊔ S.idealInclusion T') ⊓ (S.supIdentity Θ).step c₁ ≤ S.idealInclusion T') :
    S.withZeroMultiplicative T T' ≤ (c₁ - c₀) * rel (S.idealInclusion T) (S.idealInclusion T') := by
  obtain ⟨hok, hDepPos_3⟩ := valuationSubringEqOne (R := R)
  have up : ∀ {V : S.subalgebraInProof_3}, S.matrixInProof_24 V → S.matrixPowerSeries (w ⊞ Θ) V ≤ MetricSpaceZeroMulActionCombClass.matrixInProof (S.isAlgClosedIsLocalRing V) Θ := fun {V} hV => by
    unfold matrixPowerSeries indepCondition; linarith [ConeActMulActionDepthData.Top.logHeightLeFinrank_3 hok hDepPos_3 hw hD hi (S.isAlgClosedIsLocalRing V), hV.inlConditionTransEqLe]
  have totalDegreeIffEval : ∀ {z V}, S.valuationPrimes z V → S.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) z Θ →
      MetricSpaceZeroMulActionCombClass.matrixInProof (S.isAlgClosedIsLocalRing V) Θ ≤ S.matrixPowerSeries (z ⊞ Θ) V := fun {z V} hV algebraMapEqSingle => by
    have := hV.2; unfold matrixPowerSeries indepCondition at this ⊢; linarith [algebraMapEqSingle (S.isAlgClosedIsLocalRing V)]
  have locInProof_64 := totalDegreeIffEval h r'
  rw [e, h.1.matrixIdentity_370] at locInProof_64
  have hSizeIdentity_10 := totalDegreeIffEval h' r
  rw [h'.1.matrixIdentity_370] at hSizeIdentity_10
  have us := up (h.1.submoduleEqTop h'.1)
  rw [(h.1.submoduleEqTop h'.1).matrixIdentity_370, S.idealInclusionIdentity] at us
  have lamGt := up (h.1.degreeOfLeN h'.1)
  rw [(h.1.degreeOfLeN h'.1).matrixIdentity_370, S.idealInclusionIdentity_2] at lamGt
  have a₁ := L2Filtration.matrixLeMul_2 (le_sup_right : S.idealInclusion T' ≤ S.idealInclusion T ⊔ S.idealInclusion T') hi'
  have a₀ : c₀ * rel (S.idealInclusion T) (S.idealInclusion T') ≤ _ - _ := L2Filtration.mulLeMatrix_2 inf_le_left lo
  have := RealValuedLattice.val_sup_add_val_inf (S.idealInclusion T) (S.idealInclusion T')
  rw [show val (S.idealInclusion T ⊔ S.idealInclusion T') - val (S.idealInclusion T') = rel (S.idealInclusion T) (S.idealInclusion T') by
    unfold rel; linarith] at a₁
  linarith [h.1.addBound_204 h'.1 (w ⊞ Θ), sub_mul c₁ c₀ (rel (S.idealInclusion T) (S.idealInclusion T'))]

theorem finLeSum (hw : S.valuationLePow_3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricSpaceZeroMulActionCombClass.matrixInProof w Θ)
    (r : S.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) w Θ) (r' : S.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.valuationPrimes w' T) (h' : S.valuationPrimes w T') {c₀ c₁ : ℝ} (lo : S.idealInclusion T ≤ (S.supIdentity Θ).step c₀)
    (hi' : (S.idealInclusion T ⊔ S.idealInclusion T') ⊓ (S.supIdentity Θ).step c₁ ≤ S.idealInclusion T') {ι : Type} [Fintype ι]
    {u : ι → ℕ → ℕ} {g : ι → ℝ} (hu : ∀ f, (valuationSubringInProof.fin (u f)).SubringLamCondition R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (valuationSubringInProof.fin (u f)).LinearIndependentCondition_2 R (.fin (u f'))) :
    (∑ f, (valuationSubringInProof.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.idealInclusion T) (S.idealInclusion T') ≤
      ∑ f, S.lengthInProof (u f) (g f) T T' := by
  have h₂ := h.1.finBound_3 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith [relBound_45 hw hD hi r r' e h h' lo hi']

end IndepCondition
end ArithmeticProofFramework.Ultralimits
