module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxProfiles.RationalPointProperty.SubmoduleValuationSubring
public import P.ResidueBoxProfiles.RationalPointProperty.AddLeT
import P.ResidueGeometry.UnipotentAveraging.RankFuncCarrier
import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.BoxOneLeSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem coeffCondition_7 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R D o : ℝ} (h : RationalPointInProof y R D o) :
    CoeffCondition_3 y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

theorem logBound_620 {mvPolynomialIdeal_2 S₁ δ : ℝ} (hr : ElimBoundHRData mvPolynomialIdeal_2 S₁ δ) (B P E : ℝ) (hP : 0 ≤ P) :
    ∃ S S₂ : ℝ, ElimBoundHRData S S₂ δ ∧ S₁ ≤ S₂ ∧ B ≤ S₂ ∧
      P * E + P * (S₂ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
  set S₂ : ℝ := max S₁ B with hS₂
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hPowBound_6
  have h1 : S₁ ≤ S₂ := le_max_left _ _
  have hOneLePowIdentity_2 : 1 ≤ S₂ := by linarith
  set A : ℝ := 10 ^ 10 * P * max E 0 + 2 * 10 ^ 10 * P * S₂ ^ 6 + S₂ ^ 4 + 10 ^ 6 with hA
  have hE0 : 0 ≤ max E 0 := le_max_right _ _
  have hPowIdentity_647 : 0 ≤ S₂ ^ 6 := by positivity
  have hpreimageSub : 0 ≤ P * max E 0 := mul_nonneg hP hE0
  have errInProof_14 : 0 ≤ P * S₂ ^ 6 := mul_nonneg hP hPowIdentity_647
  have hPowLeA_2 : (10 : ℝ) ^ 6 ≤ A := by rw [hA]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S₂) 4]
  have hA1 : 1 ≤ A := by linarith
  have frameInProof_4 : S₂ ^ 4 ≤ A := by rw [hA]; nlinarith
  have hPowEqBy_366 : S₂ ≤ S₂ ^ 4 := by
    calc S₂ = S₂ ^ 1 := (pow_one _).symm
      _ ≤ S₂ ^ 4 := pow_le_pow_right₀ hOneLePowIdentity_2 (by norm_num)
  refine ⟨A ^ 2, S₂, ⟨?_, ?_, ?_, ?_, ?_, hr.hOneBound, ?_⟩, h1, le_max_right _ _, ?_⟩
  · nlinarith
  · linarith
  · nlinarith
  · have : S₂ ^ 8 = (S₂ ^ 4) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) frameInProof_4 2
  · calc 1 / S₂ ≤ 1 / S₁ := one_div_le_one_div_of_le (by linarith) h1
      _ ≤ δ := hr.hLe_9
  · obtain ⟨ω, -, -, hω, -⟩ := ZeroFreeHalfPlane.mulIff_8 (x := max (10 ^ 6) ((A ^ 2) ^ 140)) (le_max_left _ _)
    exact ⟨ω, le_trans (le_max_right _ _) hω⟩
  · have hLogLeAdd_3 : Real.log A ≤ A := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < A)
      linarith
    have differentiableOnEqExp : Real.log (A ^ 2) ≤ 2 * A := by
      rw [Real.log_pow]; push_cast; linarith
    have hLogNonneg : 0 ≤ Real.log (A ^ 2) := Real.log_nonneg (by nlinarith)
    have e1 : P * E ≤ P * max E 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hP
    have e2 : P * (S₂ ^ 6 * Real.log (A ^ 2)) ≤ (P * S₂ ^ 6) * (2 * A) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left differentiableOnEqExp errInProof_14
    have e3Impl : 10 ^ 10 * (P * max E 0) ≤ A := by rw [hA]; nlinarith
    have e4 : 2 * 10 ^ 10 * (P * S₂ ^ 6) ≤ A := by rw [hA]; nlinarith
    have e5 : 10 ^ 10 * (P * max E 0) ≤ A ^ 2 := by nlinarith
    have e6 : 10 ^ 10 * ((P * S₂ ^ 6) * (2 * A)) ≤ A ^ 2 := by nlinarith
    nlinarith

theorem sumLeAdd (β : ℝ) (r : ℕ) : ∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ 1 := by
    intro l
    have hρ : (0 : ℝ) < (artinLSeriesCutOutInWeight_2 β r : ℝ) ∨ (artinLSeriesCutOutInWeight_2 β r : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos (artinLSeriesCutOutInWeight_2 β r) with h | h
      · right; simp [h]
      · left; exact_mod_cast h
    unfold artinLSeriesCutOutInWeight_4
    push_cast
    rcases hρ with hρ | hρ
    · rw [div_le_one hρ]
      have : (artinLSeriesCutOutInWeight β r - (l : ℕ) + r : ℕ) ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
      exact_mod_cast this
    · rw [hρ, div_zero]; norm_num
  calc ∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ ∑ _l : Fin (artinLSeriesCutOutInWeight β r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by simp

theorem pEqZero_19 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} (c : Γ) {p : w.A.M.F} (hm : p.firstMoment = 0)
    (hf : IsFixedByStabilizer (fun _ : MixedSampleSpace => c) p) : p = 0 := by
  have h1 : projFixedByStabilizer (fun _ : MixedSampleSpace => c) p = p :=
    DependsOnIndATheory.projEqU (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 hf (fun v _ => le_rfl) (matrixEqPow _).ge
  rw [polynomialIffIdentity_2] at h1
  rw [← h1]
  exact (matrixConditionIffPolynomialIff _).1 (matrixCondition_4 w.A.prod hm)

theorem coeffConditionSetoid {w : ZeroFreeHalfPlane.PairMemDomUpperData} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [IsEmpty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)}
    {R D o mvPolynomialIdeal_2 S₁ realInProof_39 z submoduleInProof_30 : ℝ} (hy : RationalPointInProof y R D o) (ho : 0 ≤ o) (hCardLeR : FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39)
    (sqrtCard_3 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ submoduleInProof_30)
    (v : SpecAlgebraicClosureCarrier) : CoeffCondition_3 (setoidInProof (β := β) v q' (valuationSubringInProof_9 (β := β) y)) submoduleInProof_30 (200 * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + realInProof_39))) := by
  obtain ⟨X₀, -, -, hValuationIdentity_3, -⟩ := finsuppIdentity (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have hR0Impl : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ hValuationIdentity_3
    exact ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.IsRat.rNonneg hu
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hCardLeR.hPowBound_6
  have hδ : 0 ≤ realInProof_39 := le_trans (by positivity) hCardLeR.hLe_9
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hs : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) := Real.sqrt_nonneg _
  have hW : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hUnivEqCardUniv : R ≤ submoduleInProof_30 := by
    have e1 : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := mul_nonneg hs hL
    have e2 : R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ ≤
        200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) := by
      have e3Impl : 0 ≤ R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := by linarith
      have e4 : (1 : ℝ) ≤ 200 * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by linarith
      nlinarith
    linarith
  have hoe : o ≤ 200 * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + realInProof_39)) := by
    have hn : 1 ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
    have e1 : o + realInProof_39 ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (o + realInProof_39) := le_mul_of_one_le_left (by linarith) hn
    linarith
  have hy' := FamilyOperations.rationalPoint hy hUnivEqCardUniv le_rfl hoe
  have hy0 : y.Y X₀ = 0 := by
    have hX : X₀ = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := y.mean X₀ hValuationIdentity_3
    have hf := y.fix X₀ hValuationIdentity_3
    rw [hX] at hm hf ⊢
    exact pEqZero_19 _ hm hf
  intro X hX
  have hAlgebraMapNeZero : (setoidInProof (β := β) v q' (valuationSubringInProof_9 (β := β) y)).Y X = 0 := by
    have hXc : X = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := (setoidInProof (β := β) v q' (valuationSubringInProof_9 (β := β) y)).mean X hX
    have hf := (setoidInProof (β := β) v q' (valuationSubringInProof_9 (β := β) y)).fix X hX
    rw [hXc] at hm hf ⊢
    exact pEqZero_19 _ hm hf
  obtain ⟨u, hu, hd⟩ := hy' X₀ hValuationIdentity_3
  refine ⟨u, hu.range, ?_⟩
  rw [hAlgebraMapNeZero, ← hy0]
  exact hd

theorem coeffConditionSetoid_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] [Nonempty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)} {R D o mvPolynomialIdeal_2 S₁ realInProof_39 z submoduleInProof_30 : ℝ}
    (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (hy : RationalPointInProof y R D o) (ho : 0 ≤ o) (hCardLeR : FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39)
    (hz : Real.log q ≤ z) (hz1Impl : 1 ≤ z)
    (hS : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ S₁)
    (sqrtCard_3 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ submoduleInProof_30)
    (i : Fin 3) : CoeffCondition_3 (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) y)) submoduleInProof_30
      (200 * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + realInProof_39))) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hPolynomialGtAlgebraMap : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hρ : ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by rw [hρ]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hCardLeR.hPowBound_6
  have hMulNonnegIdentity : 0 < S₁ := by linarith
  have hδ : 0 < realInProof_39 := lt_of_lt_of_le (by positivity) hCardLeR.hLe_9
  have hδ1 : realInProof_39 ≤ 1 := hCardLeR.hOneBound
  have hSBound_5 : 1 ≤ realInProof_39 * S₁ := by
    have := hCardLeR.hLe_9
    rw [div_le_iff₀ hMulNonnegIdentity] at this
    linarith
  have hL1Impl : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le hMulNonnegIdentity]
    have := Real.exp_one_lt_d9
    linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by
    have : 0 < Fintype.card (Φ × Fin (r + 1)) := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨X₀, -, -, hValuationIdentity_3, -⟩ := finsuppIdentity (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have hR0Impl : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ hValuationIdentity_3
    exact ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.IsRat.rNonneg hu
  have hMultisetEqNatDegree : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (artinLSeriesCutOutInWeight β r + 1)), Fintype.card_fin]; push_cast; ring
  obtain ⟨M, hMdefImpl⟩ : ∃ M : ℝ, M = (Fintype.card (Φ × Fin (r + 1)) : ℝ) := ⟨_, rfl⟩
  rw [← hMdefImpl] at hS sqrtCard_3 hM1 hMultisetEqNatDegree
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (M * z) := ⟨_, rfl⟩
  rw [← hsdef] at hS sqrtCard_3
  have hs2Impl : s ^ 2 = M * z := by rw [hsdef]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  obtain ⟨σ, hRoots_5⟩ : ∃ σ : ℝ, σ = Real.sqrt (M * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * z) := ⟨_, rfl⟩
  have hAddEqOneLeMulOfOneLeOfOneLe : 1 ≤ M * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hM1 (by linarith)
  have hσ2 : σ ^ 2 = M * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * z := by rw [hRoots_5]; exact Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ σ := by rw [hRoots_5, Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le hAddEqOneLeMulOfOneLeOfOneLe hz1Impl
  have sizedInProof_31 : σ ≤ s * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    have cardInProof_128 : 0 ≤ M * z := by positivity
    have e1 : σ ^ 2 ≤ (s * ((artinLSeriesCutOutInWeight β r : ℝ) + 1)) ^ 2 := by
      rw [hσ2, mul_pow, hs2Impl]
      have e2 : ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left e2 cardInProof_128
      linarith
    have algebraMapInProof_146 : 0 ≤ σ := by linarith
    have ht0Impl : 0 ≤ s * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by positivity
    nlinarith
  have hAddEqHSdef : s * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ≤ S₁ := by
    have e0 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0 hL1Impl
    have e : s * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ≤ 200 * (R + 1 + s * Real.log S₁) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have ballInProof_13 : σ ≤ S₁ := le_trans sizedInProof_31 hAddEqHSdef
  have hValueNonneg_25 : 0 ≤ Real.log (σ / realInProof_39) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hℓ : Real.log (σ / realInProof_39) ≤ 2 * Real.log S₁ := by
    have h1 : σ / realInProof_39 ≤ S₁ ^ 2 := by
      rw [div_le_iff₀ hδ]
      have e : S₁ ≤ S₁ * (realInProof_39 * S₁) := le_mul_of_one_le_right hMulNonnegIdentity.le hSBound_5
      have e' : S₁ * (realInProof_39 * S₁) = S₁ ^ 2 * realInProof_39 := by ring
      linarith
    calc Real.log (σ / realInProof_39) ≤ Real.log (S₁ ^ 2) := Real.log_le_log (div_pos (by linarith) hδ) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_pow]; push_cast; ring
  obtain ⟨S, S₂, hR2Impl, -, hLogBound_127, hFinrankIdentity⟩ := logBound_620 hCardLeR
    ((artinLSeriesCutOutInWeight_2 β r : ℝ) * (((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (R + 1)) + 1 +
      20 * ((artinLSeriesCutOutInWeight_2 β r : ℝ) + 1) * σ * (1 + Real.log (σ / realInProof_39)) + artinLSeriesCutOutInWeight β r + 2 + artinLSeriesCutOutInWeight_2 β r + σ)
    (((artinLSeriesCutOutInWeight_2 β r : ℝ) + 1) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1 + 1) * ((artinLSeriesCutOutInWeight β r : ℝ) + 4)) (max D 0) (by positivity)
  obtain ⟨f1, f2, f3Impl, f4, f5, pairIdentity_2, valueEqZero_24⟩ := addBound_298 hρ hr1 hPolynomialGtAlgebraMap hR0Impl hδ1 hσ1 hValueNonneg_25 hLogBound_127
  have hS0 : 0 ≤ S := by have := hR2Impl.hPowLeS; linarith
  have hMulNonnegIdentity_11 : 0 ≤ S₂ ^ 6 := by have := hR2Impl.hPowBound_6; positivity
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by have := hR2Impl.hPowLeS; linarith)
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := addLePow_64 (a := S₂ ^ 6) (b := Real.log S) algebraMapInProof_148 hPolynomialGtAlgebraMap (le_max_left D 0)
    (le_max_right D 0) hMulNonnegIdentity_11 hLogBound_40 hS0 hFinrankIdentity
  have h1 := CoeUnionCoeImageTheory.rationalPointValuationSubring (β := β) hR2Impl f1 g1 hy
  have hsum := sumLeAdd β r
  have hRangeEqSumNonneg : 0 ≤ ∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ) :=
    Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  have hDerivativeEqPos : (∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * D + ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * S₂ ^ 6 * Real.log S ≤
      ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * max D 0 + ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * S₂ ^ 6 * Real.log S := by
    have : (∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * D ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * max D 0 :=
      calc (∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * D
          ≤ (∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * max D 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hRangeEqSumNonneg
        _ ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * max D 0 := mul_le_mul_of_nonneg_right hsum (le_max_right _ _)
    linarith
  have h1Impl := FamilyOperations.rationalPoint h1 le_rfl hDerivativeEqPos le_rfl
  have h2 := FamilyOperations.rationalPointSmul hR2Impl (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact f3Impl) f2 g2 h1Impl
  simp only [NNReal.coe_natCast] at h2
  have hH : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2, hMultisetEqNatDegree]
    have hq0Impl : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ M * ((artinLSeriesCutOutInWeight β r : ℝ) + 1))
    linarith
  have h3 := ShiftedCoefficientFamilies.logLeSqrt (Φ := Φ × Fin (r + 1)) (r := artinLSeriesCutOutInWeight β r) (q := fun _ => q) (q' := fun _ => q')
    hR2Impl (some (onePointZMod_3 i)) (2 * r : ℝ≥0) (by push_cast; exact f4) hσ1 f5 hH
    (by push_cast; linarith [pairIdentity_2]) (by linarith [continuousLinearMapInProof]) h2
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] at h3
  have h4 := FamilyOperations.rationalPointSmul hR2Impl ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact valueEqZero_24)
    (by linarith [pairIdentity_2]) (by linarith [continuousLinearMapInProof]) h3
  have h5 := FamilyOperations.rationalPoint h4 (R' := submoduleInProof_30) (D' := _) (o' := 200 * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + realInProof_39)))
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact addLeSubmodule_2 hPolynomialGtAlgebraMap hr1 hR0Impl hδ1 hσ1 sizedInProof_31 hValueNonneg_25 hℓ hL1Impl hs0 sqrtCard_3)
    le_rfl
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact sqrtBound_51 hPolynomialGtAlgebraMap hr1 ho hδ.le)
  exact coeffCondition_7 h5

theorem oneLeSqrt_2 : ∃ C : ℝ, 0 < C ∧ ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)} {R D o mvPolynomialIdeal_2 S₁ realInProof_39 z submoduleInProof_30 : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → RationalPointInProof y R D o → 0 ≤ o → FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39 → Real.log q ≤ z → 1 ≤ z →
    C * artinLSeriesCutOutInWeight_2 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ →
    artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * D ≤ mvPolynomialIdeal_2 / 10 ^ 10 →
    C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ submoduleInProof_30 →
    ∀ i : Fin 3, CoeffCondition_3 (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) y)) submoduleInProof_30
      (C * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + realInProof_39))) := by
  refine ⟨200, by norm_num, ?_⟩
  intro w h η β r Φ _ _ q q' _ _ k₀ y R D o mvPolynomialIdeal_2 S₁ realInProof_39 z submoduleInProof_30 hN hy ho hCardLeR hz hz1Impl hS _ sqrtCard_3 i
  obtain ⟨X₀, -, -, hValuationIdentity_3, -⟩ := finsuppIdentity (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have hR0Impl : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ hValuationIdentity_3
    exact ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.IsRat.rNonneg hu
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hPolynomialGtAlgebraMap : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hρ : ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by rw [hρ]; linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hCardLeR.hPowBound_6])
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) ≤
      Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) := Real.sqrt_le_sqrt (by linarith)
  have hS0 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ :=
    addLeT algebraMapInProof_148 hsq (Real.sqrt_nonneg _) hL hR0Impl hPolynomialGtAlgebraMap hS
  have hSqrtCard_2 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (artinLSeriesCutOutInWeight β r + 1) ≤ submoduleInProof_30 :=
    addLeT (ρ := 1) le_rfl hsq (Real.sqrt_nonneg _) hL hR0Impl hPolynomialGtAlgebraMap (by linarith [sqrtCard_3])
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · exact coeffConditionSetoid hy ho hCardLeR hSqrtCard_2 _
  · exact coeffConditionSetoid_2 hN hy ho hCardLeR hz hz1Impl hS0 hSqrtCard_2 i

end ArtinLSeries.CutOutInWeightImpl.BoxOneLeSqrtTheory
