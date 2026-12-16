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
  have h₁ : S.indepCondition (S.isAlgClosedIsLocalRing T) z ≤ S.D (S.isAlgClosedIsLocalRing T) := hz _
  have h₂ := h.inlConditionTransEqLe
  rw [matrixPowerSeries]
  linarith

theorem valuationPrimes.valuationPrimesEqZero (hz : S.valuationLePow_3.Top (P₀ R) z) (h : S.valuationPrimes z T) (h' : S.valuationPrimes z T') :
    S.valuationPrimes z (T ⊔ T') ∧ S.valuationPrimes z (T ⊓ T') ∧ S.withZeroMultiplicative T T' = 0 := by
  have h₁ := h.1.addBound_204 h'.1 z
  have h₂ := (h.1.submoduleEqTop h'.1).valueNonpos_14 hz
  have h₃ := (h.1.degreeOfLeN h'.1).valueNonpos_14 hz
  have h₄ := h.1.valueNonneg_75 h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.submoduleEqTop h'.1, by linarith⟩, ⟨h.1.degreeOfLeN h'.1, by linarith⟩, by linarith⟩

theorem valuationPrimesIff (e : S.valuationLePow_3.ν (P₀ R) w = S.valuationLePow_3.ν (P₀ R) w') : S.valuationPrimes w T ↔ S.valuationPrimes w' T := by
  unfold valuationPrimes matrixPowerSeries indepCondition
  rw [e]

theorem relBound_45 (hw : S.valuationLePow_3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricSpaceZeroMulActionCombClass.matrixInProof w Θ)
    (r : S.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) w Θ) (r' : S.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.valuationPrimes w' T)
    (h' : S.valuationPrimes w T') {c₀ c₁ : ℝ} (lo : S.idealInclusion T ≤ (S.supIdentity Θ).step c₀)
    (hi' : (S.idealInclusion T ⊔ S.idealInclusion T') ⊓ (S.supIdentity Θ).step c₁ ≤ S.idealInclusion T') :
    S.withZeroMultiplicative T T' ≤ (c₁ - c₀) * rel (S.idealInclusion T) (S.idealInclusion T') := by
  have up : ∀ {V : S.subalgebraInProof_3}, S.matrixInProof_24 V → S.matrixPowerSeries (w ⊞ Θ) V ≤ RadialMetricAction.conePairing (L2Filtration.ofLatticeElement (S.idealInclusion V)) (S.supIdentity Θ) := fun {V} hV => by
    have h₁ : S.indepCondition (S.isAlgClosedIsLocalRing V) (w ⊞ Θ) ≤ S.D (S.isAlgClosedIsLocalRing V) + MetricSpaceZeroMulActionCombClass.matrixInProof (S.isAlgClosedIsLocalRing V) Θ :=
      hw.logHeightLeFinrank_3 valuationSubringEqOne.1 valuationSubringEqOne.2 hD hi (S.isAlgClosedIsLocalRing V)
    have h₂ := hV.inlConditionTransEqLe
    rw [matrixPowerSeries, ← hV.matrixIdentity_370]
    linarith
  have low : ∀ {v : S.X} {V : S.subalgebraInProof_3}, S.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) v Θ → S.valuationPrimes v V →
      RadialMetricAction.conePairing (L2Filtration.ofLatticeElement (S.idealInclusion V)) (S.supIdentity Θ) ≤ S.matrixPowerSeries (v ⊞ Θ) V := fun {v V} hr hV => by
    have h₁ : S.indepCondition (S.isAlgClosedIsLocalRing V) v + MetricSpaceZeroMulActionCombClass.matrixInProof (S.isAlgClosedIsLocalRing V) Θ ≤ S.indepCondition (S.isAlgClosedIsLocalRing V) (v ⊞ Θ) := hr _
    have h₂ := hV.2
    rw [matrixPowerSeries] at h₂ ⊢
    rw [← hV.1.matrixIdentity_370]
    linarith
  have h₁ := h.1.addBound_204 h'.1 (w ⊞ Θ)
  have h₂ := up (h.1.submoduleEqTop h'.1)
  have h₃ := up (h.1.degreeOfLeN h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := L2Filtration.matrixLeMul_2 le_sup_right hi'
  have h₇ := L2Filtration.mulLeMatrix_2 (inf_le_left (b := S.idealInclusion T')) lo
  rw [e] at h₄
  rw [idealInclusionIdentity] at h₂
  rw [idealInclusionIdentity_2] at h₃
  rw [← relEqSub_2] at h₆
  rw [← rel] at h₇
  linarith

theorem finLeSum (hw : S.valuationLePow_3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricSpaceZeroMulActionCombClass.matrixInProof w Θ)
    (r : S.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) w Θ) (r' : S.valuationLePow_3.SubmoduleMatrixCondition_3 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.valuationPrimes w' T)
    (h' : S.valuationPrimes w T') {c₀ c₁ : ℝ} (lo : S.idealInclusion T ≤ (S.supIdentity Θ).step c₀)
    (hi' : (S.idealInclusion T ⊔ S.idealInclusion T') ⊓ (S.supIdentity Θ).step c₁ ≤ S.idealInclusion T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (valuationSubringInProof.fin (u f)).SubringLamCondition R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valuationSubringInProof.fin (u f)).LinearIndependentCondition_2 R (.fin (u f'))) :
    (∑ f, (valuationSubringInProof.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.idealInclusion T) (S.idealInclusion T') ≤ ∑ f, S.lengthInProof (u f) (g f) T T' := by
  have h₁ := relBound_45 hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.finBound_3 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith

end IndepCondition
end ArithmeticProofFramework.Ultralimits
