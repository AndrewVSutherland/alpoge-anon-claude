module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation
public import P.Framework.PointHyperplaneModels.ModelConstruction.DownActSmul
import P.Framework.PointHyperplaneModels.SpectralRepresentations.Shift
import P.Framework.PointHyperplaneModels.SpectralRepresentations.TsubEqZeroOfLeCoeSubDef
import P.Framework.PointHyperplaneModels.SpectralRepresentations.FinrankBoundEqSetoid

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
namespace SpectralRepresentation
open PointHyperplaneModel CompatPerfectRingTheory
variable [IsAlgClosed K] (hM : M.mass = 1) {X : PointHyperplaneModel a} (B : SpectralRepresentation X)
include hM
private theorem indicatorIdentityEqv (γ : BoundedWeight) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ}
    (h : A ⊆ γ.idealInclusion n) : (B.ofWeight (γ.on hA)).IsStarExtremal := by
  refine ((B.isStarExtremal_indicator A _ fun _ => rfl).powGe_2 hM n).congr hM
    (eqvInProof (B.eqvInProof_26 (γ := (BoundedWeight.idImpl (p := p)).on hA) fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    exact NNReal.eq <| by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by linarith [hμ.1]), h hμA]; push_cast; ring
  · simp [hμA]
private theorem measurableSetBiUnionGt (γ : BoundedWeight) (s : Finset ℤ)
    (hs : MeasurableSet (⋃ n ∈ s, γ.idealInclusion n)) : (B.ofWeight (γ.on hs)).IsStarExtremal := by
  induction s using Finset.induction_on with
  | empty =>
    refine (mulZeroValueNonnegGe hM (B.ofWeight γ)).congr hM (eqvInProof (B.eqvInProof_26 fun μ _ => ?_))
    simp [BoundedWeight.on]
  | insert n s hn ih =>
    have hA := s.measurableSet_biUnion fun n _ => γ.measurableSetIdealInclusion n
    have hd : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ ∉ γ.idealInclusion n ∩ ⋃ m ∈ s, γ.idealInclusion m := fun μ hμ ⟨hn', hs⟩ => by
      obtain ⟨m, hm, hs⟩ := Set.mem_iUnion₂.1 hs
      have hp := BoundedWeight.pStrictBound (p := p)
      refine hn (zpow_right_injective₀ (by linarith) hp.ne' (mul_left_cancel₀ ?_
        ((hn' : _ = _).symm.trans hs)) ▸ hm)
      linarith [hμ.1]
    revert hs
    rw [Finset.set_biUnion_insert]
    refine fun _ => IsStarExtremal.mprInProof hM (B.boxCondition_5 (γ := γ.on (γ.measurableSetIdealInclusion n))
      (γ' := γ.on hA) fun μ hμ => Set.indicator_union_of_notMem_inter (hd μ hμ) γ.1) ?_
      (indicatorIdentityEqv hM B γ _ subset_rfl) (ih _)
    rw [B.pairing_ofWeight_eq_integral, ← integral_zero ℝ ℝ]
    refine B.integralIdentity_9 fun μ hμ => ?_
    change ((Set.indicator _ γ.1 μ : ℝ≥0) : ℝ) * (Set.indicator _ γ.1 μ : ℝ≥0) = 0
    by_cases h : μ ∈ γ.idealInclusion n
    · simp [Set.indicator_of_notMem fun h' => hd μ hμ ⟨h, h'⟩]
    · simp [h]
omit [IsAlgClosed K] hM in
private theorem limTendstoGt (γ : BoundedWeight) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    subfieldInProof_3 (fun n => B.ofWeight (γ.on (hA n))) (B.ofWeight γ) := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  have hI := tendsto_integral_of_dominated_convergence (f := 0) (fun _ => (C : ℝ) ^ 2)
    (fun n => (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const
      2).aestronglyMeasurable) (integrable_const _) (fun n => B.aevalMemAdjoin_2.mono fun μ hμ => ?_)
    (B.aevalMemAdjoin_2.mono fun μ hμ => ?_)
  · have hs := hI.sqrt
    simp only [Pi.zero_apply, integral_zero, Real.sqrt_zero] at hs
    exact ⟨tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.distEqSubmodule (γ.on (hA n)) γ).1).symm.trans (Real.sqrt_sq dist_nonneg)),
      tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.distEqSubmodule (γ.on (hA n)) γ).2).symm.trans (Real.sqrt_sq dist_nonneg))⟩
  · have h₁ : (((A n).indicator γ.1 μ : ℝ≥0) : ℝ) ≤ γ.1 μ :=
      NNReal.coe_le_coe.2 (Set.indicator_le_self _ _ μ)
    have h₂ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (((A n).indicator γ.1 μ : ℝ≥0) - γ.1 μ : ℝ) ^ 2 ≤ _
    nlinarith [((A n).indicator γ.1 μ).2]
  · rcases h μ hμ with h0 | logHeightLeFinrank
    · simp [BoundedWeight.on, Set.indicator, h0]
    · exact tendsto_const_nhds.congr' (logHeightLeFinrank.mono fun n hn => by simp [BoundedWeight.on, hn])
theorem limIcc (γ : BoundedWeight)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.ofWeight γ).IsStarExtremal := by
  have hA := fun N : ℕ =>
    (Finset.Icc (-(N : ℤ)) N).measurableSet_biUnion fun n _ => γ.measurableSetIdealInclusion n
  have hl := limTendstoGt B γ hA fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ =>
    (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hn⟩
  exact IsStarExtremal.ecInProof hM (fun N => measurableSetBiUnionGt hM B γ _ _) hl.1 hl.2
theorem limIccStar (γ : BoundedWeight) : (B.ofWeight γ.primeLogbPrime).IsStarExtremal :=
  limIcc hM B γ.primeLogbPrime fun _ => γ.powIdentity_121
theorem starEqSmul (γ : BoundedWeight) (s) :
    (B.ofWeight γ).star 1 (onePointEmbedding p s) = (B.ofWeight ((γ.logbPrimeSmul.add γ.smulLogbPrime).smul 2)).pointFiltration s := by
  have le : ∀ {δ δ' : BoundedWeight} {c : ℝ≥0}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.ofWeight δ) (c • B.ofWeight δ') := fun {δ δ' c} h =>
    (B.logbPrimeBoxCondition (γ' := δ'.smul c) h).congr (eqvInProof_2 _) (B.eqvInProof_26 fun _ _ => rfl)
  rw [(B.boxCondition_5 (γ := γ.smulLogbPrime.smul 2) (γ' := γ.logbPrimeSmul.smul 2) (bsInProof_2 := (γ.logbPrimeSmul.add γ.smulLogbPrime).smul 2)
    fun _ _ => (mul_add _ _ _).trans (add_comm _ _)).setoidInProof s]
  refine starEqSetoid hM (limIccStar hM B γ) (B.logbPrimeBoxCondition fun _ => γ.nNRealCoeLeCoeLe)
    (le fun _ => γ.lamBound_12) (le fun _ => γ.mulLeAdd_12) (le fun μ _ => γ.mulLeAdd_20 μ)
    (B.topBoxCondition _ _) ?_ (boxCondition_2 (B.add _ _ _ fun _ => rfl) (B.smul _ γ _ fun _ => rfl)
      (eqvInProof_2 _) (eqvInProof_2 _))
    (boxCondition_2 (B.boxCondition_5 (γ := γ.primeLogbPrime.smul 2) (γ' := γ.smulLogbPrime.smul 2)
      (bsInProof_2 := (γ.smul ((p : ℝ≥0) + 1)).add (γ.logbPrimeSmul.smul 2)) fun _ => γ.evalEqUniv_2)
      (B.smul _ _ _ fun _ => rfl) (eqvInProof_2 _) (eqvInProof_2 _)) s
  rw [B.pairing_ofWeight_eq_integral, ← integral_zero ℝ ℝ]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  change ((2 * γ.smulLogbPrime.1 μ : ℝ≥0) : ℝ) * ((2 * γ.logbPrimeSmul.1 μ : ℝ≥0) : ℝ) = 0
  rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.mulEqZero_15, mul_zero, NNReal.coe_zero]
theorem powIdentity_49 (γ : BoundedWeight) : (B.ofWeight γ).S ^ 2 = γ.measureLogbPrime B.m := by
  rw [PointHyperplaneModel.S, show (OnePoint.infty : OnePoint K) = onePointEmbedding p OnePoint.infty by simp [onePointEmbedding],
    starEqSmul hM B, setoidEqPow, ← tendstoGtAtTop_9, B.pairing_ofWeight_eq_integral, BoundedWeight.measureLogbPrime, ← integral_div]
  refine B.integralIdentity_9 fun μ hμ => ?_
  dsimp only [BoundedWeight.smul, BoundedWeight.add]
  push_cast
  linear_combination 2 * γ.powEqLogbPrime_2 hμ
private theorem sqEqSqValueNonneg_2 {γ δ : BoundedWeight} (hδ : (B.ofWeight δ).IsStarExtremal) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - BoundedWeight.logbPrime_2 p (γ.1 μ) μ) ^ 2) :
    ExpSymCondition (B.ofWeight γ) (B.ofWeight δ) := by
  refine ⟨B.topBoxCondition γ δ, hδ, (sq_eq_sq₀ (valueNonneg _) dist_nonneg).1 ?_⟩
  have hx : γ.measureLogbPrime B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [BoundedWeight.measureLogbPrime, ← integral_div]
    exact B.integralIdentity_9 fun μ hμ => by rw [← h μ hμ]; ring
  change (B.ofWeight γ).S ^ 2 = completionIdentity (B.ofWeight γ) (B.ofWeight δ) ^ 2
  rw [powIdentity_49 hM B, hx, B.constMul, completionIdentityEqPow (B.topBoxCondition γ δ), ← tendstoGtAtTop_9, ← tendstoGtAtTop_9]
  ring
theorem unusedSectionVarsSubMembership (γ : BoundedWeight) : ExpSymCondition (B.ofWeight γ) (B.ofWeight γ.primeLogbPrime) :=
  sqEqSqValueNonneg_2 hM B (limIccStar hM B γ) fun μ hμ => by rw [γ.logbPrimeIdentity_3 hμ]
set_option linter.unusedSectionVars false in
theorem subMembershipIdentity_10 (γ : BoundedWeight) (i) : radius (B.subMembership γ.logbPrimeSmul γ.smulLogbPrime i) ^ 2 = γ.measureLogbPrime B.m / 2 := by
  rw [B.subMembershipEqIntegral, BoundedWeight.measureLogbPrime, ← integral_div]
  exact B.integralIdentity_9 fun μ hμ => by rw [← γ.subEqLogbPrime hμ]; ring
theorem constInProof_7 {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    ExpSymCondition (B.ofWeight (BoundedWeight.const l).primeLogbPrime) (B.ofWeight (BoundedWeight.const l').primeLogbPrime) := by
  refine sqEqSqValueNonneg_2 hM B (limIccStar hM B _) fun μ hμ => ?_
  have hμ0 : (0 : ℝ) < μ := one_pos.trans_le hμ.1
  have hl : (0 : ℝ) < l := h0
  rw [BoundedWeight.logbPrimeIdentity_3 _ hμ, BoundedWeight.logbPrimeIdentity_3 _ hμ]
  dsimp only [BoundedWeight.const]
  rw [BoundedWeight.logbPrimeIdentity_4 hl hμ0]
  rcases BoundedWeight.logbPrimeIdentity_5 (t' := l') hl hμ0 (by exact_mod_cast h) (by exact_mod_cast h') with e | e
    <;> rw [e]; ring
theorem starEqLogb (l : ℝ≥0) (hl : 0 < l) : radius (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [starIdentity_9 hM X l, ← (B.constEqv l).star hM]
  change (B.ofWeight (BoundedWeight.const l)).S ^ 2 = _
  rw [powIdentity_49 hM B, BoundedWeight.measureLogbPrime]
  exact integral_congr_ae (.of_forall fun μ => by
    dsimp only [BoundedWeight.const]; rw [BoundedWeight.logbPrime_2, ite_eq_right (by exact_mod_cast hl.ne')])
end SpectralRepresentation
end ArithmeticProofFramework.ResidueGeometry
