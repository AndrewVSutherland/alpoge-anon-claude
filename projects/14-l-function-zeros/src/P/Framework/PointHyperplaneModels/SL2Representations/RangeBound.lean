module
public import P.Framework.PointHyperplaneModels.SL2Representations.SubBound
public import P.Framework.PointHyperplaneModels.SL2Representations.ExistsStab
public import P.Framework.PointHyperplaneModels.SL2Representations.RangeConditionGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointFlagTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section CoprimeCardCondition
omit [CharP K p] [IsAlgClosed K]
theorem zModEqOnePoint : onePointEmbedding (K := K) p (0 : ZMod p) = (0 : K) :=
  congrArg _ (map_zero _)
theorem evalIdentity_34 : onePointEmbedding (K := K) p (1 : ZMod p) = (1 : K) :=
  congrArg _ (map_one _)
theorem onePointIdentity_4 : onePointEmbedding (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def rangeBound : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem onePointIdentity : (rangeBound p).card = 3 := by
  simp [rangeBound]

open Classical in
theorem rangeBound_61 : (rangeBound p).map (onePointEmbedding (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  simp [rangeBound, zModEqOnePoint, evalIdentity_34, onePointIdentity_4]
end CoprimeCardCondition

theorem stepEqOnePoint {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (ha : OnePointCondition_2 p L) (j : ℕ) :
    ∃ S : SpecialLinearGroupSubalgebraEndOne M, (∀ y, OnePointInftyCondition L y → ∀ a, S.DerivationIntermediateFieldCondition (y.step a)) ∧
      (∀ i : ℤ, S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i).subInProof_3 (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have a₀ := zModEqOnePoint (K := K) p ▸ ha (0 : ZMod p)
  have a₁ := evalIdentity_34 (K := K) p ▸ ha (1 : ZMod p)
  have finiteIndexInProof_14 := zModEqOnePoint (K := K) p ▸ hL.topInProof (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ := evalIdentity_34 (K := K) p ▸ hL.topInProof (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have hEvalIdentityIdentity_7 := zModEqOnePoint (K := K) p ▸ evalIdentity_34 (K := K) p ▸ hL.topInProof (1 : ZMod p) (0 : ZMod p) (by simp)
  obtain ⟨G, ge, lt, adjoinLeSubmodule⟩ := existsStepStab finiteIndexInProof_14
    (one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j))
  simp only [mul_one_div] at ge lt
  have nonnegativeLtOne := fun i : ℤ => lt i (a₀ _)
  let P : ℤ → M.Sub Unit := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := (L (1 : K)).anti.comp_monotone fun _ _ h => by gcongr
  have k := hL.stepBoundInProof_2 p ha j G fun i => ⟨ge i, nonnegativeLtOne i⟩
  obtain ⟨k₁, k₂⟩ := subBound_24 G P anti fun n i => by
    simpa [P, sub_div] using k n (i / p ^ j)
  obtain ⟨S, hSLeSubmoduleCompletion, hu, hst⟩ := existsStab G P anti (fun i => by rw [nonnegativeLtOne]; exact o₁.isComplLinearMap (a₁ _))
    (fun i => by rw [ge, Int.cast_neg, neg_div]; exact hEvalIdentityIdentity_7.isComplLinearMap (a₁ _)) k₁ k₂
  obtain ⟨S', rfl⟩ := S.stepLePow
  subst hSLeSubmoduleCompletion
  refine ⟨S', fun y hy a => hst _ (fun i => adjoinLeSubmodule _ (hy.2.1 a) i) (fun i => ?_) (fun i => ?_), ge, hu, nonnegativeLtOne⟩
  · rw [nonnegativeLtOne]
    exact (o₁.sEqStep_2 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge, Int.cast_neg, neg_div]
    exact (hEvalIdentityIdentity_7.sEqStep_2 _).1 (hy.1 a).symm _ (a₁ _)

theorem distLeMul_57 {L : Type*} [CompleteRankLattice L] {x w : L2Filtration L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(totalRank L) / Q := by
  have hQ' : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [L2Filtration.stepBoundInProof (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  have e : ∀ a : ℝ, (a - 1 / (2 * Q)) * Q = a * Q - 1 / 2 := fun a => by field_simp
  refine (L2Filtration.distLeMul_4 (δ := 1 / (2 * Q)) (by positivity) (fun a => ?_) (fun a => ?_)).trans_eq (by ring)
  all_goals simp only [step, L2Filtration.natAbsEqStep]
  · refine x.anti ((le_div_iff₀ hQ').2 ?_)
    linarith [e a, Int.le_ceil (a * Q - 1 / 2)]
  · refine x.anti ((div_le_iff₀ hQ').2 ?_)
    linarith [e a, Int.ceil_lt_add_one ((a - 1 / (2 * Q)) * Q - 1 / 2)]

omit [IsAlgClosed K] in
theorem stepInProof_13 (S : SubalgebraEndUZeroStabData M) (a : ℝ) : S.DerivationIntermediateFieldCondition ((0 : OneCoordFiltration M).step a) := by
  rw [L2Filtration.stepEqBot]
  split_ifs <;> simp [SubalgebraEndUZeroStabData.DerivationIntermediateFieldCondition, Stab, SubmoduleSystem.Sub.subEqBot_5]

theorem rangeBoundIdentity_8 (S : SpecialLinearGroupSubalgebraEndOne M) (s : OnePoint (ZMod p)) :
    frobeniusLimit p ((rangeBound p).map (onePointEmbedding p)) S.isWeightedHomogeneousIffFilter (onePointEmbedding p s) = S.isWeightedHomogeneousIffFilter (onePointEmbedding p s) := by
  have h := S.rangeConditionGt p (rangeBound p) (fun _ => 0) (fun _ _ a => stepInProof_13 S.toSubalgebraEndUZeroStabData a) (fun _ => 1) (fun _ => 1)
    (fun _ _ => rfl) s
  obtain ⟨d, φ⟩ := cardInProof_21 (rangeBound p) 1 (by norm_num [onePointIdentity]) le_rfl
  have d₁ : onePointZMod_7 (rangeBound p) (fun _ => (1 : ℝ≥0)) = 1 := by norm_num [onePointIdentity] at d; exact d
  rw [d₁, show onePointZMod_14 (rangeBound p) (fun _ => (1 : ℝ≥0)) = id from
    φ (by rw [show onePointZMod_10 (rangeBound p) 1 = 1 from d₁]; exact one_pos)] at h
  simpa only [one_smul, boxEqTop, valueEqZero_45, id_eq] using h

theorem rangeBoundEqPow (S : SpecialLinearGroupSubalgebraEndOne M) (j : ℕ) (s : OnePoint (ZMod p)) :
    frobeniusLimit p ((rangeBound p).map (onePointEmbedding p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter v) (onePointEmbedding p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter (onePointEmbedding p s) := by
  have hq : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h := powIdentity_16 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter v) (onePointEmbedding p s) (rangeBound p) j
  simp only [smul_inv_smul₀ hq, (inftyMapPow p j s).1, rangeBoundIdentity_8] at h
  rw [h, inv_smul_smul₀ hq]

theorem stepLePow {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (ha : OnePointCondition_2 p L) (j : ℕ) :
    ∃ S : SpecialLinearGroupSubalgebraEndOne M, (∀ y, OnePointInftyCondition L y → ∀ a, S.DerivationIntermediateFieldCondition (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter (onePointEmbedding p s)) (L (onePointEmbedding p s)) ≤ 3 / 2 * √M.mass / p ^ j := by
  obtain ⟨S, intermediateFieldAlgebraicNumbers, ge, u, lt⟩ := stepEqOnePoint p hL ha j
  refine ⟨S, intermediateFieldAlgebraicNumbers, fun s => ?_⟩
  have flag : ∀ x w : OneCoordFiltration M, (∀ a, w.step a = x.step (⌈a - 1 / 2⌉ / p ^ j)) →
      dist (((p : ℝ≥0) ^ j)⁻¹ • w) x ≤ 1 / 2 * √M.mass / p ^ j := fun x w hw => by
    have := distLeMul_57 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) fun a => by simpa using hw a
    rwa [show totalRank (OneCoordSub M) = M.mass from FiniteMassSubmoduleSystem.matrixEqRange, NNReal.coe_pow, NNReal.coe_natCast] at this
  have node : ∀ v ∈ (rangeBound p).map (onePointEmbedding (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter v) (L v) ≤ 1 / 2 * √M.mass / p ^ j := fun v hvImpl => by
    simp only [rangeBound_61, Finset.mem_insert, Finset.mem_singleton] at hvImpl
    rcases hvImpl with rfl | rfl | rfl <;> refine flag _ _ fun a => ?_
    · rw [S.valuationIdentity_37]; exact ge _
    · rw [S.stepEqSub_4, u]
    · rw [S.onePointIdentity_13]
      show S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-⌈a - 1 / 2⌉) = _
      rw [lt, Int.cast_neg, neg_div, neg_neg]
  have e₂ := hL.placeInProof s
  rw [← rangeBound_61 (K := K) p] at e₂
  rw [← rangeBoundEqPow, ← e₂]
  refine (distBound_8 p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ node).trans_eq ?_)
  rw [Finset.card_map, onePointIdentity, nsmul_eq_mul]
  push_cast
  ring
end ArithmeticProofFramework.ResidueGeometry.OnePointFlagTheory
