module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctElim
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
open AnalyticOnNhdBallMapsToKroneckerData
variable {A : ArithmeticGaussianGeometry} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem SubNilIsEmptyNilCases.reindexImpl {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y}
    (h : A.SubNilIsEmptyNilCases ι S a 0 X y)
    (e : ι ≃ κ) (hT : ArithmeticGaussianGeometry.reindexSubspace e S = T) (hb : ∀ i, b (e i) = a i) : A.SubNilIsEmptyNilCases κ T b 0 X y := by
  obtain rfl : b = fun k => a (e.symm k) := funext fun k => by simpa using hb (e.symm k)
  exact hT ▸ h.cardLeFactorial e

theorem equivBound (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.globalImageDefectENNReal (projLeftMatrix ι κ) S ≤
      A.globalImageDefectENNReal (projLeftMatrix (ι ⊕ μ) (κ ⊕ ν)) (reindexSubspace (Equiv.sumSumSumComm ι κ μ ν) (directSumSubspace S (directSumSubspace T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  rw [AnalyticOnNhdBallMapsToKroneckerData.matrixIdentity_368, submatrixIdentity_4, localImageDefectENNReal_blockDiagonal]
  exact le_self_add

theorem SubNilIsEmptyNilCases.addLeX {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ}
    {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'}
    (h' : A.SubNilIsEmptyNilCases (κ ⊕ ν) (directSumSubspace (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.SubNilIsEmptyNilCases (ι ⊕ μ) (directSumSubspace (firstProjection S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.globalImageDefectENNReal (projLeftMatrix ι κ) S + X ≤ X'' ∧
      A.SubNilIsEmptyNilCases ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (directSumSubspace S (directSumSubspace T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← AnalyticOnNhdBallMapsToKroneckerData.flatIdentity (V := T)] at h'
  rw [← AnalyticOnNhdBallMapsToKroneckerData.elimIdentity_33 (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := SubNilIsEmptyNilCases.primesENNRealLeX h' h
  rw [Sum.elim_zero_zero] at hc
  refine ⟨X'', le_trans (by gcongr; exact equivBound S T T') hX,
    hc.reindexImpl _ (AnalyticOnNhdBallMapsToKroneckerData.sIdentity_14 rfl) ?_⟩
  rintro ((_ | _) | _ | _) <;> rfl

variable (A) in
def AbsoluteValueCastCondition (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.SubNilIsEmptyNilCases ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.SubNilIsEmptyNilCases κ T b 0 X' y'

namespace AbsoluteValueCastCondition
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ}
  {d d' : ℝ}

theorem mono (h : A.AbsoluteValueCastCondition S a T b d) (hd : d' ≤ d) : A.AbsoluteValueCastCondition S a T b d' := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  exact ⟨X', y', h1, by linarith, h3⟩

theorem trans (h : A.AbsoluteValueCastCondition S a T b d) (h' : A.AbsoluteValueCastCondition T b V c d') : A.AbsoluteValueCastCondition S a V c (d + d') := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  obtain ⟨X'', y'', h1Impl, h2', h3Impl⟩ := h' X' y' h3
  exact ⟨X'', y'', h1.trans h1Impl, by linarith, h3Impl⟩

theorem reindexImpl (e : ι ≃ κ) (hT : reindexSubspace e S = T) (hb : ∀ i, b (e i) = a i) : A.AbsoluteValueCastCondition S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.reindexImpl e hT hb⟩

theorem elimInProof : A.AbsoluteValueCastCondition (directSumSubspace (directSumSubspace S T) V) (Sum.elim (Sum.elim a b) c)
    (directSumSubspace S (directSumSubspace T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  reindexImpl _ AnalyticOnNhdBallMapsToKroneckerData.equivIdentity_6 (by rintro ((_ | _) | _) <;> rfl)

theorem elimInProof_69 : A.AbsoluteValueCastCondition (directSumSubspace S (directSumSubspace T V)) (Sum.elim a (Sum.elim b c))
    (directSumSubspace (directSumSubspace S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  reindexImpl _ (AnalyticOnNhdBallMapsToKroneckerData.sIdentity_14 AnalyticOnNhdBallMapsToKroneckerData.equivIdentity_6) (by rintro (_ | _ | _) <;> rfl)

theorem swap : A.AbsoluteValueCastCondition (directSumSubspace S (directSumSubspace T V)) (Sum.elim a (Sum.elim b c))
    (directSumSubspace T (directSumSubspace S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  reindexImpl _ AnalyticOnNhdBallMapsToKroneckerData.sIdentityInlIffEq (by rintro (_ | _ | _) <;> rfl)

theorem left (e : ι ≃ κ) (hT : reindexSubspace e S = T) (hb : ∀ i, b (e i) = a i) :
    A.AbsoluteValueCastCondition (directSumSubspace S V) (Sum.elim a c) (directSumSubspace T V) (Sum.elim b c) 0 :=
  reindexImpl (e.sumCongr (Equiv.refl μ)) (by rw [AnalyticOnNhdBallMapsToKroneckerData.sumCongrIdentity, hT, AnalyticOnNhdBallMapsToKroneckerData.equivEqS])
    (by rintro (i | _); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : reindexSubspace e S = T) (hb : ∀ i, b (e i) = a i) :
    A.AbsoluteValueCastCondition (directSumSubspace V S) (Sum.elim c a) (directSumSubspace V T) (Sum.elim c b) 0 :=
  reindexImpl ((Equiv.refl μ).sumCongr e) (by rw [AnalyticOnNhdBallMapsToKroneckerData.sumCongrIdentity, hT, AnalyticOnNhdBallMapsToKroneckerData.equivEqS])
    (by rintro (_ | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.AbsoluteValueCastCondition S a S a' (α * FiniteMassSubmoduleSystem.rank S) := by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact fun X y hc => ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem evalDistinctElim {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.AbsoluteValueCastCondition (directSumSubspace (rationalImage g S) V) (Sum.elim b c) (directSumSubspace (directSumSubspace S ⊥) V) (Sum.elim (Sum.elim a b) c)
      (-logRowSupportCost g) := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := SubNilIsEmptyNilCases.evalDistinctElim hg hab hc
  exact ⟨X', y', le_self_add.trans h1, by linarith, h3⟩

private theorem cardSub {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)) :
    ∃ X, A.SubNilIsEmptyNilCases (ι ⊕ κ) S (Sum.elim 0 0) 0 X 0 := by
  obtain ⟨X, h⟩ := SubNilIsEmptyNilCases.mulGt_3 S 0
  rw [zero_mul] at h
  exact ⟨X, by rw [Sum.elim_zero_zero]; exact h⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) :
    A.AbsoluteValueCastCondition (directSumSubspace (flat Q) V) (Sum.elim 0 c) (directSumSubspace Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨xNeZeroIsHomogeneousXNotMem, h0⟩ := cardSub (directSumSubspace (firstProjection Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := hc.addLeX h0
  refine ⟨X'', _, le_self_add.trans (le_self_add.trans hX), by simp, hn.reindexImpl
    ((Equiv.refl _).sumCongr ((Equiv.sumComm Empty μ).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [AnalyticOnNhdBallMapsToKroneckerData.sumCongrIdentity, AnalyticOnNhdBallMapsToKroneckerData.equivEqS, AnalyticOnNhdBallMapsToKroneckerData.sIdentityEq, AnalyticOnNhdBallMapsToKroneckerData.equivIdentity_14, AnalyticOnNhdBallMapsToKroneckerData.equivEqS_2]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

theorem elimInProof_3 (Q : A.M.Sub (ι ⊕ κ)) :
    A.AbsoluteValueCastCondition (directSumSubspace (firstProjection Q) V) (Sum.elim 0 c) (directSumSubspace Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨xNeZeroIsHomogeneousXNotMem, h0⟩ := cardSub (directSumSubspace (ArithmeticGaussianGeometry.flat Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := h0.addLeX hc
  refine ⟨X'', _, le_add_self.trans hX, le_rfl, hn.reindexImpl
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [AnalyticOnNhdBallMapsToKroneckerData.sumCongrIdentity, AnalyticOnNhdBallMapsToKroneckerData.equivEqS, AnalyticOnNhdBallMapsToKroneckerData.equivEqS_2]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

end AbsoluteValueCastCondition

theorem elimEqAdd_2 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.binEntropyInProof (Sum.elim U U') (Sum.elim a a') = A.binEntropyInProof U a + A.binEntropyInProof U' a' := by
  simp [binEntropyInProof, Fintype.sum_sum_type]

theorem sumCompBinEntropyEq (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.binEntropyInProof (U ∘ e) (a ∘ e) = A.binEntropyInProof U a :=
  e.sum_comp fun i => a i * FiniteMassSubmoduleSystem.rank (U i) + Real.binEntropy (FiniteMassSubmoduleSystem.rank (U i))

theorem binEntropyEqZero_2 (a : ι → ℝ) : A.binEntropyInProof (fun _ => ⊥) a = 0 := by
  simp [binEntropyInProof, FiniteMassSubmoduleSystem.rank_bot]

theorem binEntropyEqZero [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.binEntropyInProof U a = 0 := by
  simp [binEntropyInProof]

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
