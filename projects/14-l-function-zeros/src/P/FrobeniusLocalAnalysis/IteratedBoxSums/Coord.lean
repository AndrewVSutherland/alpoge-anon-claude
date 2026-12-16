module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.Spec
import P.FrobeniusLocalAnalysis.IteratedBoxSums.SurjectiveHZ

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

theorem posGt_2 (F : E.LocalLogConditionRLeTopLeData) {k : ℕ} (hk : k < F.r) :
    IsUniformLocal fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω) := by
  have hk' : k < F.S.r := by rw [F.r_eq]; exact hk
  have hfr := F.X.matrixZModZModGt k hk'.le
  have hp : IsUniformLocal (pairVariables (fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω)) F.X.U) := by
    refine surjectiveHZ hfr (fun ω ω' => ?_) ?_
    · simp only [pairVariables, T₀, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, hU⟩
        refine ⟨⟨by simpa using congrFun h2 ⟨0, by omega⟩, ⟨h1, funext fun i => congrFun h2 ⟨i + 2, by omega⟩⟩,
          congrFun h2 ⟨1, by omega⟩⟩, hU⟩
      · rintro ⟨⟨h0, ⟨h1, hh⟩, h1Impl⟩, hU⟩
        refine ⟨h1, funext fun i => ?_, hU⟩
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => simpa using h0
        | 1, _ => exact h1Impl
        | i + 2, hi => exact congrFun hh ⟨i, by omega⟩
    · have e1 : (∏ x : Fin (F.S.r + 1 - k), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + (x : ℕ))))) =
          (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N k))) * (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + 1)))) *
            ∏ x : Fin (F.S.r - k - 1), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + ((x : ℕ) + 2)))) := by
        rw [show F.S.r + 1 - k = F.S.r - k - 1 + 2 by omega, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, add_zero, zero_add, Nat.reduceAdd, add_assoc]
        ring
      simp only [Fintype.card_prod, Fintype.card_pi, ExpIdentityCarrier]
      rw [e1]
      ring
  exact ExportDependsOnTheory.submoduleSubmoduleHA hp

theorem coordInProof_6 (F : E.LocalLogConditionRLeTopLeData) {k : ℕ} (hk : k < F.r) : IsUniformLocal fun ω γ => sizeInProof_5 F k γ ω := by
  have h2 : IsUniformLocal (pairVariables (T₀ F k) (F.X.X (k + 1))) :=
    ExportDependsOnTheory.submoduleHASubmodule (E := F.X.X k) (posGt_2 F hk)
  refine surjectiveHZ h2 (fun ω ω' => ?_) ?_
  · simp only [pairVariables, T₀, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      funext γ
      rcases γ with (i | i) | u
      · rw [congrFun (sizeIdentity_10 F k i) ω, congrFun (sizeIdentity_10 F k i) ω']; exact congrFun ha i
      · rw [congrFun (sizeEqAdd_2 F k i) ω, congrFun (sizeEqAdd_2 F k i) ω']; exact congrFun hb i
      · rw [congrFun (sizeEqAdd F k) ω, congrFun (sizeEqAdd F k) ω']; exact hc
    · intro h
      refine ⟨⟨funext fun i => ?_, funext fun i => ?_⟩, ?_⟩
      · have := congrFun h (.inl (.inl i))
        rw [congrFun (sizeIdentity_10 F k i) ω, congrFun (sizeIdentity_10 F k i) ω'] at this
        exact this
      · have := congrFun h (.inl (.inr i))
        rw [congrFun (sizeEqAdd_2 F k i) ω, congrFun (sizeEqAdd_2 F k i) ω'] at this
        exact this
      · have := congrFun h (.inr ())
        rw [congrFun (sizeEqAdd F k) ω, congrFun (sizeEqAdd F k) ω'] at this
        exact this
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.prod_sum_type, Fintype.prod_unique, ExpIdentityCarrier]
    rfl

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3

end
