module
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.OrTrueTrueOrTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem foldrIdentity_7 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} [DecidableEq ι] (u : ι → X) {a b : ι}
    (hab : a ≠ b) : ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ≠ a → i ≠ b → u i = 0) →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if a ∈ l then u a else 0) ⊞₂ (if b ∈ l then u b else 0) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons i l ih =>
    intro hnd hz
    have hni : i ∉ l := (List.nodup_cons.1 hnd).1
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.1 hnd).2 fun j hj => hz j (List.mem_cons_of_mem _ hj)]
    by_cases hia : i = a
    · subst hia
      simp [hni, hab, Ne.symm hab]
    · by_cases hib : i = b
      · subst hib
        simp only [hni, if_false, boxEqTop, List.mem_cons, true_or, if_true]
        by_cases ha' : a ∈ l
        · simp only [ha', or_true, if_true]
          exact boxMidIdentityEq _ _
        · simp only [ha', hab, or_false, if_false]
          exact boxMidIdentityEq _ _
      · rw [hz i List.mem_cons_self hia hib, xIdentity]
        simp [List.mem_cons, Ne.symm hia, Ne.symm hib]

theorem spanIdentity_109 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → X)
    {a b : ι} (hab : a ≠ b) (hz : ∀ i, i ≠ a → i ≠ b → u i = 0) : boxSum Finset.univ u = u a ⊞₂ u b := by
  unfold boxSum
  rw [foldrIdentity_7 u hab _ (Finset.nodup_toList _) fun i _ => hz i]
  simp [Finset.mem_toList]

theorem evalEqZero_40 (W : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (n : ℕ) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    W.coneImpl P n 0 E = 0 := by
  have h0 : (0 : ℕ → ℝ → ℝ≥0) = fun m μ =>
      ∑ i ∈ (∅ : Finset Unit), (fun _ => (1 : ℝ≥0)) i * (fun _ => (0 : ℕ → ℝ → ℝ≥0)) i m μ := by
    funext m μ
    simp
  rw [h0, W.sumEqY P ∅ _ _ (by simp) hE]
  simp [boxSum]

theorem ofApplyEqZero_6 {g : TendstoFinsetSumCondition} (σ : L ≃ₐ[ℚ] L) (A B : DepTauCardDepData g) {τ : L ≃ₐ[ℚ] L} (h1 : τ ≠ 1)
    (hσ : τ ≠ σ) : (leRfl_2 σ A B τ).of_applyInProof = 0 := by
  funext m μ
  simp [DepTauCardDepData.of_applyInProof, leRfl_2, h1, hσ]

theorem ofApplyIdentity_12 (g : TendstoFinsetSumCondition) {Lp : ℕ} (finiteTypeEqSpec : TowerConstantsImpl g Lp) (iA tA : ℕ) :
    (leRfl_2 (1 : L ≃ₐ[ℚ] L) (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) 1).of_applyInProof =
      (g.leRfl iA tA).of_applyInProof + (finiteTypeEqSpec.cardBoundLeRfl iA).of_applyInProof := by
  funext m μ
  simp only [DepTauCardDepData.of_applyInProof, leRfl_2, TendstoFinsetSumCondition.leRfl, TowerConstantsImpl.cardBoundLeRfl, if_true, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i < iA
  · have hn : ¬ (iA ≤ i ∧ i < tA) := fun h' => absurd h'.1 (not_le.2 h)
    simp [h, hn]
  · simp [h]

theorem spanEqDerivation (P : Nat.Primes) (n : ℕ) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (finiteTypeEqSpec : TowerConstantsImpl g Lp)
    (iA tA : ℕ) (hIABound : iA ≤ tA) (htA : tA ≤ g.K) (hA : MeasurableCondition n (g.icoIndicator iA tA))
    (hB : MeasurableCondition n (finiteTypeEqSpec.rangeCardBound iA)) (E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : ∀ i, IsUniformLocal (E i)) :
    (boxSum Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) =>
        w.derivationInProof.coneImpl P n (leRfl_2 σ (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) i.2).of_applyInProof (E i)) =
      w.derivationInProof.coneImpl P n (g.icoIndicator iA tA) (E ((), 1)) ⊞₂ w.derivationInProof.coneImpl P n (finiteTypeEqSpec.rangeCardBound iA) (E ((), σ)) := by
  classical
  have hILeK : iA ≤ g.K := hIABound.trans htA
  by_cases hσ : σ = 1
  · subst hσ
    rw [LevelLift.spanIdentity_9 (a := ((), 1)) (Finset.mem_univ _) fun i _ hi => ?_]
    · show w.derivationInProof.coneImpl P n (leRfl_2 1 (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) 1).of_applyInProof (E ((), 1)) = _
      rw [ofApplyIdentity_12, TendstoFinsetSumCondition.leRflEqIcoIndicator g htA, TowerConstantsImpl.ofApplyIdentity finiteTypeEqSpec hILeK]
      have hsum : g.icoIndicator iA tA + finiteTypeEqSpec.rangeCardBound iA = fun m μ =>
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), (fun _ => (1 : ℝ≥0)) i *
            (![g.icoIndicator iA tA, finiteTypeEqSpec.rangeCardBound iA] : Fin 2 → ℕ → ℝ → ℝ≥0) i m μ := by
        funext m μ
        simp [Fin.sum_univ_two]
      rw [hsum, w.derivationInProof.sumEqY P Finset.univ _ _ (fun i _ => by fin_cases i <;> simpa) (hE _),
        LevelLift.spanIdentity_6]
      simp
    · have h1 : i.2 ≠ 1 := fun h => hi (Prod.ext rfl h)
      show w.derivationInProof.coneImpl P n (leRfl_2 1 (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) i.2).of_applyInProof (E i) = 0
      rw [ofApplyEqZero_6 _ _ _ h1 h1]
      exact evalEqZero_40 _ P n (hE i)
  · have hab : ((), (1 : L ≃ₐ[ℚ] L)) ≠ ((), σ) := fun h => hσ (congrArg Prod.snd h).symm
    rw [spanIdentity_109 _ hab fun i h1 h2 => ?_]
    · have e1 : (leRfl_2 σ (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) 1).of_applyInProof = (g.leRfl iA tA).of_applyInProof := by
        funext m μ
        simp [DepTauCardDepData.of_applyInProof, leRfl_2, TendstoFinsetSumCondition.leRfl, Ne.symm hσ]
      have e2 : (leRfl_2 σ (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) σ).of_applyInProof = (finiteTypeEqSpec.cardBoundLeRfl iA).of_applyInProof := by
        funext m μ
        simp [DepTauCardDepData.of_applyInProof, leRfl_2, TowerConstantsImpl.cardBoundLeRfl, hσ]
      show w.derivationInProof.coneImpl P n (leRfl_2 σ (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) 1).of_applyInProof (E ((), 1)) ⊞₂
          w.derivationInProof.coneImpl P n (leRfl_2 σ (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) σ).of_applyInProof (E ((), σ)) = _
      rw [e1, e2, TendstoFinsetSumCondition.leRflEqIcoIndicator g htA, TowerConstantsImpl.ofApplyIdentity finiteTypeEqSpec hILeK]
    · have ha : i.2 ≠ 1 := fun h => h1 (Prod.ext rfl h)
      have hb : i.2 ≠ σ := fun h => h2 (Prod.ext rfl h)
      show w.derivationInProof.coneImpl P n (leRfl_2 σ (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) i.2).of_applyInProof (E i) = 0
      rw [ofApplyEqZero_6 _ _ _ ha hb]
      exact evalEqZero_40 _ P n (hE i)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.OrTrueTrueOrTheory
