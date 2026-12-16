module

public import P.Framework.GaussianModels.StepRankIntegrals.OfApply
public import P.Framework.SubmoduleSystems.FiniteMassSystems.UnivTopIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R}
open RadialMetricAction

private theorem cBound_16 {L : Type*} [CompleteRankLattice L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [Or.inr le_top, Or.inl bot_le, h]

namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem matrixIdentity_371 (x : M.F) : conePairing (C.stepCondition_4 x) (C.stepCondition_4 V) = conePairing x V := by
  refine C.matrixIdentity_335 x fun j a => ?_
  rcases hC j with h | h | ⟨b, h⟩ <;> rw [h]
  exacts [Or.inr le_top, Or.inl bot_le, (le_total a b).imp (V.anti ·) (V.anti ·)]

private theorem distGe_3 {x : M.F} {A : ℝ≥0} (hx : L2Filtration.LowStepFtopData x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.stepCondition_4 x) (C.stepCondition_4 y) := by
  have hg : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a := fun j => by
    rcases hC j with h | h | ⟨a, h⟩
    exacts [⟨0, .inl h⟩, ⟨0, .inr (.inl h)⟩, ⟨a, .inr (.inr h)⟩]
  choose g hg using hg
  set s := Finset.univ.image g
  set W := L2Filtration.comp _ (L2Filtration.ofApply_4 s (2 * A)) V
  have hxW : ∀ j a, C.c j ≤ (x ⊞₂ W).step a ∨ (x ⊞₂ W).step a ≤ C.c j := fun j a =>
    cBound_16 (hg j) (L2Filtration.stepLeOfApply s hx V (by simp [s]) a)
  have hW : ∀ j a, C.c j ≤ W.step a ∨ W.step a ≤ C.c j := fun j a =>
    cBound_16 (hg j) (L2Filtration.stepBoundInProof_33 _ V (g j) a)
  have prodMulDistribHprod (z : M.F) : C.stepCondition_4 (z ⊞₂ W) = C.stepCondition_4 z ⊞₂ C.stepCondition_4 W := by
    simpa [appGt] using
      C.valueNonnegPolynomialLe.continuousContinuousEq (x := z) (y := W) (by simpa [appGt] using C.matrixIdentity_335 z hW)
  have hn (z : M.F) : radius (C.stepCondition_4 z) = radius z := by simpa [appGt] using C.valueNonnegPolynomialLe.matrixIdentityEq_3 z
  have hdist : dist (x ⊞₂ W) (y ⊞₂ W) = dist (C.stepCondition_4 (x ⊞₂ W)) (C.stepCondition_4 (y ⊞₂ W)) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, integrableOnEqIoi, integrableOnEqIoi, hn, hn, matrixIdentity (C.stepCondition_4 _),
      C.matrixIdentity_335 _ hxW, matrixIdentity]
  refine (L2Filtration.distGe_2 s (2 * A) V x y).trans ?_
  rw [hdist, prodMulDistribHprod, prodMulDistribHprod]
  simpa using distBound (C.stepCondition_4 x) (C.stepCondition_4 W) (C.stepCondition_4 y) (C.stepCondition_4 W)

theorem distGe (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.stepCondition_4 x) (C.stepCondition_4 y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, A, -, hz, hxz⟩ := L2Filtration.rangeStrictBound x (half_pos hε)
  have hshift : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x z ≤
      ⨅ t : ℝ≥0, dist (z ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have h := distBound x (t • V) z (t • V)
    rw [dist_self, add_zero] at h
    refine sub_le_iff_le_add.2 ((ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ t).trans ?_)
    linarith [dist_triangle (x ⊞₂ t • V) (z ⊞₂ t • V) (y ⊞₂ t • V)]
  linarith [C.distGe_3 hC hz y, dist_triangle (C.stepCondition_4 z) (C.stepCondition_4 x) (C.stepCondition_4 y),
    dist_comm x z, (by simpa [appGt] using C.valueNonnegPolynomialLe.lipschitzWithInProof_2.dist_le_mul z x :
      dist (C.stepCondition_4 z) (C.stepCondition_4 x) ≤ dist z x)]
end SubAntiAntitoneCastSuccLeSuccData

theorem stepIdentity_70 {W : M.F} (hW : (Set.range W.step).Finite) :
    ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.stepCondition_4 W = C.univTopIdentity v := by
  obtain ⟨n, β, hβ, htop, hrep⟩ := L2Filtration.strictMonoEqStep hW
  let c : Fin (n + 2) → M.Sub Unit := fun k => ⨆ i : Fin (n + 1), ⨆ _ : (k : ℕ) ≤ i, W.step (β i)
  have addBound_15 : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (k : ℕ) ≤ i → W.step (β i) ≤ c k :=
    fun k i h => le_iSup₂ (f := fun (i : Fin (n + 1)) (_ : (k : ℕ) ≤ i) => W.step (β i)) i h
  have valuationSubringIdentity_7 : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (i : ℕ) ≤ k → c k ≤ W.step (β i) :=
    fun k i h => iSup₂_le fun i' h' => W.anti (hβ.monotone (Fin.le_def.2 (h.trans h')))
  let C : M.SubAntiAntitoneCastSuccLeSuccData :=
    { n := n + 1, c := c
      anti := fun k k' h =>
        iSup₂_mono' fun i hi => ⟨i, (Fin.le_def.1 h).trans hi, le_rfl⟩
      first := top_unique (htop ▸ addBound_15 0 0 (by simp))
      last := bot_unique (iSup₂_le fun i hi => by simp at hi; omega) }
  refine ⟨C, β, fun k => ?_, C.stepConditionIdentity_4 (fun j => valuationSubringIdentity_7 _ j (by simp)) fun j a h => ?_⟩
  · by_cases hk : (k : ℕ) ≤ n
    · refine Or.inr ⟨β ⟨k, by omega⟩, le_antisymm (valuationSubringIdentity_7 _ _ le_rfl) ?_⟩
      rw [hrep]
      exact iSup₂_le fun i hi => addBound_15 k i (hβ.le_iff_le.1 hi)
    · exact Or.inl (bot_unique (iSup₂_le fun i hi => by omega))
  · rw [hrep a]
    exact iSup₂_le fun i hi => addBound_15 _ i (by simpa using hβ.lt_iff_lt.1 (h.trans_le hi))

theorem stepStrictBound (V : M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.stepCondition_4 V) (C.univTopIdentity v) < ε := by
  obtain ⟨W, hfin, hW, hVW⟩ := L2Filtration.rangeStrictBound_2 V hε
  obtain ⟨C, v, hC, hgr⟩ := stepIdentity_70 hfin
  refine ⟨C, v, fun j => (hC j).elim (.inr ∘ .inl) fun ⟨a, h⟩ => h ▸ hW a, ?_⟩
  rw [← hgr]
  simpa [SubAntiAntitoneCastSuccLeSuccData.appGt] using (C.valueNonnegPolynomialLe.lipschitzWithInProof_2.dist_le_mul V W).trans_lt (by simpa using hVW)
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
