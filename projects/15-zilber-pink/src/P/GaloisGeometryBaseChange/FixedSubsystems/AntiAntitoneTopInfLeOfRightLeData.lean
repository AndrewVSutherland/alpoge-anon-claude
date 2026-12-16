module
public import P.GaloisGeometryBaseChange.FixedSubsystems.SubCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace OneLtDivDivNonposOfNonposOfNonnegTheory
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def AntiAntitoneTopInfLeOfRightLeData {M : Type*} [CompleteRankLattice M] (x : L2Filtration M) (A : ℝ) : Prop :=
  (∀ a ≤ 0, x.step a = ⊤) ∧ ∀ a, A < a → x.step a = ⊥

theorem ifPosIfNeg {M : Type*} [CompleteRankLattice M] : AntiAntitoneTopInfLeOfRightLeData (0 : L2Filtration M) 0 := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [L2Filtration.stepEqBot, if_pos ha]
  · rw [L2Filtration.stepEqBot, if_neg (not_le.mpr ha)]

theorem ltOfLeOfNeNNReal {M : Type*} [CompleteRankLattice M] (c : ℝ≥0) (T : M) :
    AntiAntitoneTopInfLeOfRightLeData (c • L2Filtration.ofLatticeElement T) (c : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    rw [RadialMetricAction.valueEqZero_3]
    simpa using (ifPosIfNeg : AntiAntitoneTopInfLeOfRightLeData (0 : L2Filtration M) 0)
  · have hpos : (0 : ℝ) < c := lt_of_le_of_ne c.2 (fun h => hc (NNReal.coe_eq_zero.mp h.symm))
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [L2Filtration.stepBoundInProof hc]
      exact L2Filtration.stepEqTop T (div_nonpos_of_nonpos_of_nonneg ha hpos.le)
    · rw [L2Filtration.stepBoundInProof hc]
      exact L2Filtration.stepEqBot_3 T ((one_lt_div hpos).mpr ha)

theorem leAntisymmLeTop {M : Type*} [CompleteRankLattice M] {x y : L2Filtration M} {A B : ℝ} (hx : AntiAntitoneTopInfLeOfRightLeData x A)
    (hy : AntiAntitoneTopInfLeOfRightLeData y B) : AntiAntitoneTopInfLeOfRightLeData (x ⊞₂ y) (A + B) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [L2Filtration.stepEqIcc]
    refine le_antisymm le_top (le_iInf₂ fun c' hc' => ?_)
    have hcImpl : c' < c := hc'
    refine le_trans ?_ (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) (c' / 2))
    rw [hx.1 _ (by linarith), hy.1 _ (by linarith), inf_top_eq]
  · rw [L2Filtration.stepEqIcc]
    refine le_antisymm ?_ bot_le
    have hm : (A + B + c) / 2 ∈ Set.Iio c := by
      show (A + B + c) / 2 < c
      linarith
    refine le_trans (iInf₂_le ((A + B + c) / 2) hm) (iSup_le fun a => ?_)
    by_cases ha : A < a
    · rw [hx.2 a ha, bot_inf_eq]
    · rw [hy.2 _ (by linarith), inf_bot_eq]

theorem foldrSum {M : Type*} [CompleteRankLattice M] {ι : Type} (u : ι → L2Filtration M) (r : ι → ℝ)
    (hu : ∀ j, AntiAntitoneTopInfLeOfRightLeData (u j) (r j)) (l : List ι) :
    AntiAntitoneTopInfLeOfRightLeData ((l.map u).foldr (· ⊞₂ ·) 0) (l.map r).sum := by
  induction l with
  | nil => simpa using (ifPosIfNeg : AntiAntitoneTopInfLeOfRightLeData (0 : L2Filtration M) 0)
  | cons j l ih =>
    simpa only [List.map_cons, List.foldr_cons, List.sum_cons] using leAntisymmLeTop (hu j) ih

theorem spanEqBot {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (c : Fin k → ℝ≥0) :
    (∀ a ≤ 0, (boxSum Finset.univ fun j => c j • L2Filtration.ofLatticeElement (T j)).step a = ⊤) ∧
      ∀ a, ∑ j, (c j : ℝ) < a → (boxSum Finset.univ fun j => c j • L2Filtration.ofLatticeElement (T j)).step a = ⊥ := by
  have key := foldrSum (fun j => c j • L2Filtration.ofLatticeElement (T j)) (fun j => (c j : ℝ))
    (fun j => ltOfLeOfNeNNReal (c j) (T j)) (Finset.univ : Finset (Fin k)).toList
  rw [Finset.sum_map_toList] at key
  exact key

end OneLtDivDivNonposOfNonposOfNonnegTheory

end ZeroFreeHalfPlane.Field
