module
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.InlIdentity
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open RadialMetricAction BinaryForms SubmoduleSystem FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem onePointZMod_33 (a : ZMod p) : onePointEmbedding (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem zModEqOnePoint : onePointEmbedding (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by
  rw [onePointZMod_33, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem evalIdentity_34 : onePointEmbedding (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by
  rw [onePointZMod_33, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem onePointIdentity_4 : onePointEmbedding (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev rangeBound (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem rangeBoundIdentity_9 : rangeBound K = (rangeBound (ZMod p)).map (onePointEmbedding p) := by
  classical
  ext v
  simp [rangeBound, zModEqOnePoint, evalIdentity_34, onePointIdentity_4]

theorem onePointIdentity (K : Type) [Field K] : (rangeBound K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem powGt_12 {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (i : ℕ) :
    OnePointTopPlaceData p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s := by
  have hp : ((p : ℝ≥0) ^ i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨fun s s' h => (hL.topInProof s s' h).smul _, fun s => ?_⟩
  have h := powIdentity_16 p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (onePointEmbedding p s) (rangeBound (ZMod p)) i
  simp only [smul_smul, mul_inv_cancel₀ hp, one_smul, (inftyMapPow p i s).1, ← rangeBoundIdentity_9] at h
  rw [← hL.placeInProof s, h, smul_smul, inv_mul_cancel₀ hp, one_smul]

omit [Algebra (ZMod p) K] in
theorem rangeBoundEqTop {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (frobeniusLimit p (rangeBound K) (fun v => L2Filtration.ofLatticeElement (Λ v)) s).step 1 = ⊤ := by
  classical
  let Λ' v := if v = ((1 : K) : OnePoint K) then ⊥ else Λ v
  have h0 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  have h1 : ((1 : K) : OnePoint K) ≠ .infty := by simp
  have hValueNonneg_27 : Λ' (0 : K) = Λ (0 : K) ∧ Λ' .infty = Λ .infty :=
      ⟨by simp [Λ', h0], by simp [Λ', h1.symm]⟩
  have hle := stepBoundInProof_9 p (rangeBound K) (fun v => L2Filtration.ofLatticeElement (Λ' v)) (fun v => L2Filtration.ofLatticeElement (Λ v)) s
      (fun v _ a => by
    by_cases hvImpl : v = ((1 : K) : OnePoint K) <;> simp only [Λ', hvImpl, ↓reduceIte, L2Filtration.stepEqBot_2] <;>
      split_ifs <;> simp) 1
  rw [offRangeConditionEq p _ s (N := {((0 : K) : OnePoint K), .infty})
      (by simp [rangeBound, Finset.insert_subset_iff])
    (fun v hvImpl hv' =>
        by simp_all [rangeBound, Λ', L2Filtration.botEqZero]), injInjectiveEq p _ s (by simp), L2Filtration.stepEqIcc] at hle
  refine eq_top_iff.2 (le_trans (le_iInf₂ fun c hc => ?_) hle)
  rw [← h, ← hValueNonneg_27.1, ← hValueNonneg_27.2]
  have hc1 : c ≤ 1 := le_of_lt hc
  refine sup_le (le_trans ?_ (le_iSup _ 1)) (le_trans ?_ (le_iSup _ (c - 1)))
  · norm_num [L2Filtration.stepEqBot_2, hc1]
  · norm_num [L2Filtration.stepEqBot_2, hc1]

variable (hM : M.mass = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem rangeBoundEqNatAbs (s : OnePoint K) :
    frobeniusLimit p (rangeBound K) (fun v => L2Filtration.ofLatticeElement (aevalNeIdeal M v)) s = (L2Filtration.ofLatticeElement (aevalNeIdeal M s)).shift 1 := by
  have h0 : ((0 : K) : OnePoint K) ≠ .infty := by simp
  have top : aevalNeIdeal M (0 : K) ⊔ aevalNeIdeal M .infty = ⊤ := CompleteRankLattice.aEqTop (le_of_eq (by
    have := RealValuedLattice.val_sup_add_val_inf (aevalNeIdeal M (0 : K)) (aevalNeIdeal M .infty)
    rw [botIdentity_20 h0, CompleteRankLattice.val_bot, add_zero] at this
    rw [this]
    change (finsuppEqAdd M).mass = rank (aevalNeIdeal M _) + rank (aevalNeIdeal M _)
    rw [oneIdentity_43 hM, flatSubEq hM, flatSubEq hM]
    norm_num))
  refine (L2Filtration.xEqY_5 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [L2Filtration.natAbsEqStep, L2Filtration.stepEqBot_2]
    split_ifs with h1 h2
    · rw [← rangeBoundEqTop p top s]
      exact (frobeniusLimit p _ _ s).anti (by linarith : a ≤ 1)
    · have := stepBoundInProof_25 p (rangeBound K) (aevalNeIdeal M) (X := subInProof_138 M) (fun v _ => le_rfl) s
      rw [onePointIdentity] at this
      exact le_trans this ((frobeniusLimit p _ _ s).anti (by norm_num; linarith))
    · exact bot_le
  · rw [sumIdentity_12, L2Filtration.natAbsEqAdd, L2Filtration.matrixIdentityEq, Finset.sum_congr rfl fun v _ => L2Filtration.matrixIdentityEq _]
    change ∑ v ∈ rangeBound K, rank (aevalNeIdeal M v) = rank (aevalNeIdeal M s) + 1 * (finsuppEqAdd M).mass
    simp [flatSubEq hM, oneIdentity_43 hM]
    norm_num

omit hM in
def normLeN (M : FiniteMassSubmoduleSystem.{0} K) (s : OnePoint K) : OneCoordFiltration (finsuppEqAdd M) := mulMemOfReal (aevalNeIdeal M s)

omit [IsAlgClosed K] in
theorem valBotOneIdentity {s s' : OnePoint K} (h : s ≠ s') : L2Filtration.IsOpposite (normLeN M s) (normLeN M s') :=
  valBot (L := OneCoordSub (finsuppEqAdd M)) (oneIdentity_43 hM) (flatSubEq hM s) (flatSubEq hM s') (botIdentity_20 h)

theorem topInjective : OnePointTopPlaceData p (normLeN M) := by
  refine ⟨fun s s' h => valBotOneIdentity hM ((onePointEmbedding p).injective.ne h), fun s => ?_⟩
  change frobeniusLimit p (rangeBound K) (fun v => (L2Filtration.ofLatticeElement (aevalNeIdeal M v)).shift (-(1 / 2))) _ = _
  rw [natAbsIdentity_7, rangeBoundEqNatAbs p hM, L2Filtration.natAbsIdentity, Finset.sum_const, onePointIdentity]
  simp only [normLeN, mulMemOfReal]
  norm_num

omit [IsAlgClosed K] in
theorem indepEqStep : Indep (Set.range ((zMod_33 M).app Unit)) {U | ∃ s a, U = (normLeN M s).step a} := by
  refine indepRange hM fun f U hU => ?_
  obtain ⟨s, a, rfl⟩ := hU
  rw [normLeN, stepEqBot_8]
  split_ifs
  · exact fun x _ => by simp
  · exact compLeftInProof f s
  · exact fun x hx => by simp_all; exact funext fun _ => map_zero _

omit [IsAlgClosed K] in
theorem zMod_98 (s s' : OnePoint K) (x : OneCoordFiltration M) :
    L2Filtration.PairingsCancelOnSteps (normLeN M s) (normLeN M s') (mapFiltration (zMod_33 M) zModApp x) := fun a => by
  have h t : val ((zMod_33 M).app Unit (x.step a) ⊓ aevalNeIdeal M t) =
      val ((zMod_33 M).app Unit (x.step a)) / 2 := by
    have := mulIdentity_194 (S := (zMod_33 M).app Unit (x.step a)) (T := aevalNeIdeal M t) (indepEqStep hM)
      ⟨_, rfl⟩ ⟨t, 1 / 2, by rw [normLeN, stepEqBot_8]; norm_num⟩
    rw [flatSubEq hM] at this
    change rank _ = rank _ / 2
    rw [this]
    ring
  exact matrixIdentity_286 (h s) (h s')
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
