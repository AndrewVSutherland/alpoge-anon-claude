module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.MLeNRLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section mLeN_5

private theorem spanEqSum_9 (E : LocalResolutionData L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (boxSum s u).firstMoment = ∑ i ∈ s, (u i).firstMoment := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).firstMoment = (l.map L2Filtration.firstMoment).sum := by
    intro l
    induction l with
    | nil => simpa using L2Filtration.valueEqZero_6
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, L2Filtration.addIdentity, ih]
  unfold boxSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

private theorem valueEqZero_921 (E : LocalResolutionData L) {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} {X : MixedSampleSpace → expIdentity E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : MeasurableBddAboveCarrier.subringInProof_3 E.g m a) (hq : IntegralIdentityLogCondition E.w E.sc m q) (hX : IsUniformLocal X) :
    (E.ℛ.fractionRingAlgebraMap a q X).firstMoment = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

private theorem valueNonneg_360 (E : LocalResolutionData L) : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (Nat.cast_nonneg _).trans (E.sc.existsComputableEffectiveCase P hP).2

private theorem admSide (E : LocalResolutionData L) (F : E.NeZeroSubmoduleExpIdentityMLeNData) : IntegralIdentityLogCondition E.w E.sc F.m F.q₁ := by
  obtain ⟨hA1, hA2⟩ := F.adm
  obtain ⟨hS1, -, -⟩ := F.side
  have hOneLeIffNeZeroIdentity_6 : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hDivLeSelfIdentity_3 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  refine ⟨?_, ?_⟩
  · have hOneLeIffNeZeroIdentity : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    rcases Nat.lt_or_ge E.Υ 2 with hOneBound_29 | hOneBound_29
    · have h1 : E.Υ = 1 := by omega
      rw [F.q₁_eq, h1, Nat.div_one]
      exact hA1
    · have hPowEqPowLePowRight_11 : (2 : ℝ) ≤ E.Υ := by exact_mod_cast hOneBound_29
      have ht : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (valueNonneg_360 E) _
      have hlo : E.sc.lo ≤ (E.Υ : ℝ) :=   by
        rcases le_or_gt E.sc.lo 1 with    h | h
        · exact h.trans (by linarith)
        · have h2 : E.sc.lo ≤ E.sc.lo     ^ 2 := by nlinarith
          refine h2.trans (le_of_eq_of_le rfl ?_)
          have h3 := E.hPowBound_9
          have h4 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) :     ℝ) ^ E.υ := by
            simp only [LocalResolutionData.Υ, LocalResolutionData.P,         Nat.cast_pow]
          rw [h4]
          exact h3
      have hdivImpl : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        have h1 := Nat.lt_div_mul_add     (a := F.q) (b := E.Υ) (by omega)
        rw [← F.q₁_eq] at h1
        have h2 : ((F.q : ℕ) : ℝ) < ((F.q₁ * E.Υ + E.Υ : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      have hmainImpl : E.sc.Y ^ F.m * (E.Υ  : ℝ) ≤ F.q₁ := by
        rcases le_or_gt (E.sc.Y ^ F.m     * (E.Υ : ℝ)) 1 with h | h
        · exact h.trans hOneLeIffNeZeroIdentity_6
        · have h4 : E.sc.Y ^ F.m * (E.Υ   : ℝ) ^ 4 =
              (E.sc.Y ^ F.m * (E.Υ : ℝ))  * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) := by ring
          have h5 : (E.sc.Y ^ F.m * (E.Υ  : ℝ)) * (E.Υ : ℝ) ^ 2 < (F.q₁ : ℝ) + 1 := by
            have h6Impl : (E.sc.Y ^ F.m * (E.Υ : ℝ)) * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
              rw [← h4]
              exact lt_of_le_of_lt hS1    hdivImpl
            exact lt_of_mul_lt_mul_right  h6Impl (by linarith)
          nlinarith
      calc E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) := mul_le_mul_of_nonneg_left hlo ht
        _ ≤ F.q₁ := hmainImpl
  · refine le_trans ?_ hA2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by exact_mod_cast hDivLeSelfIdentity_3)) (Nat.cast_nonneg _)

end mLeN_5

theorem spanUnivEqZero_3 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, F.spanUniv_3.firstMoment = 0 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hon : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.y := by
    refine IsGaloisNeZeroTheory_2.subringIdealInclusion E fun τ j => ?_
    unfold artinLSeriesLocalResolutionData
    split_ifs
    · exact F.valuationLeOne_2.trans F.r_le
    · exact Nat.zero_le _
  have hXs : ∀ k, IsUniformLocal (F.elimInProof_4 k) :=
    (iffCardSubmoduleIndep.1 (ExportDependsOnTheory.submoduleHASubmodule F.valuationIdentity_2)).1
  show (boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 k)).firstMoment = 0
  rw [spanEqSum_9 E]
  exact Finset.sum_eq_zero fun k _ => valueEqZero_921 E F.hOneLeM F.m_le_n hon (admSide E F) (hXs k)

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.MLeNRLeTheory

end
