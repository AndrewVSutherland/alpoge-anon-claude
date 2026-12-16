module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Reindex

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
open AnalyticOnNhdBallMapsToKroneckerData
variable {A : ArithmeticGaussianGeometry} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def SubElimCondition (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.stepSubspaces) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.AbsoluteValueCastCondition (directSumSubspace S S') (Sum.elim 0 a') (directSumSubspace (BinaryForms.piSubspace U) S') (Sum.elim a₀ a')
        (A.binEntropyInProof U a₀ - B)

namespace SubElimCondition
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem polynomialIdentity_2 {U : A.M.Sub Unit} (hU : U ∈ A.stepSubspaces) :
    A.SubElimCondition U (A.binEntropyInProof (fun _ : Unit => U) 0) :=
  ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun _ _ => by
    rw [sub_self, AnalyticOnNhdBallMapsToKroneckerData.uIdentity]
    exact AbsoluteValueCastCondition.reindexImpl (Equiv.refl _) AnalyticOnNhdBallMapsToKroneckerData.equivEqS fun _ => rfl⟩

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.SubElimCondition S 0 :=
  ⟨ι, inferInstance, fun _ => ⊥, 0, fun _ => A.subMembership_3, fun _ _ => by
    rw [binEntropyEqZero, sub_zero, AnalyticOnNhdBallMapsToKroneckerData.sIdentity_2 (BinaryForms.piSubspace _) S]
    exact AbsoluteValueCastCondition.reindexImpl (Equiv.refl _) AnalyticOnNhdBallMapsToKroneckerData.equivEqS fun _ => rfl⟩

theorem monoInProof_22 (h : A.SubElimCondition S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.AbsoluteValueCastCondition (directSumSubspace T S') (Sum.elim 0 a') (directSumSubspace S S') (Sum.elim 0 a') 0) : A.SubElimCondition T B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' =>
    ((hT S' a').trans (hL S' a')).mono (zero_add _).ge⟩

theorem cardLeFactorial (h : A.SubElimCondition S B) (e : ι ≃ κ) : A.SubElimCondition (reindexSubspace e S) B :=
  h.monoInProof_22 fun _ _ => AbsoluteValueCastCondition.left e.symm (AnalyticOnNhdBallMapsToKroneckerData.sIdentity_14 rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.SubElimCondition Q B) : A.SubElimCondition (flat Q) B :=
  h.monoInProof_22 fun _ _ => AbsoluteValueCastCondition.flat Q

theorem elimInProof_3 {Q : A.M.Sub (ι ⊕ κ)} (h : A.SubElimCondition Q B) : A.SubElimCondition (firstProjection Q) B :=
  h.monoInProof_22 fun _ _ => AbsoluteValueCastCondition.elimInProof_3 Q

theorem subInProof_5 (h : A.SubElimCondition S B) (h' : A.SubElimCondition T B') : A.SubElimCondition (directSumSubspace S T) (B + B') := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨ν', _, U', subringInProof_504, hU', hL'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim subringInProof_504 a₀, ?_, fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU' j, hU j]
  · rw [AnalyticOnNhdBallMapsToKroneckerData.elimIdentity_5, elimEqAdd_2, ← Sum.elim_zero_zero]
    refine ((((AbsoluteValueCastCondition.elimInProof.trans (hL _ _)).trans AbsoluteValueCastCondition.swap).trans (hL' _ _)).trans
      AbsoluteValueCastCondition.elimInProof_69).mono ?_
    linarith

theorem existsMatrixDiagonal (h : A.SubElimCondition S B) (n : ℕ) : A.SubElimCondition (existsMatrixDiagonal n S) (n * B) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact empty _
  | succ n ih =>
    rw [← AnalyticOnNhdBallMapsToKroneckerData.addIdentity_242, Nat.cast_succ, add_one_mul, add_comm (_ * B)]
    exact (h.subInProof_5 ih).cardLeFactorial _

theorem evalDistinct (h : A.SubElimCondition S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ B', A.SubElimCondition (rationalImage g S) B' := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  refine ⟨A.binEntropyInProof (Sum.elim U fun _ : κ => ⊥) (Sum.elim (fun j => a₀ j + r) 0) -
      (-logRowSupportCost g - r * FiniteMassSubmoduleSystem.rank S + (A.binEntropyInProof U a₀ - B) + r * FiniteMassSubmoduleSystem.rank (BinaryForms.piSubspace U)),
    ν ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, Sum.elim (fun j => a₀ j + r) 0, ?_,
    fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU j, A.subMembership_3]
  rw [sub_sub_cancel, AnalyticOnNhdBallMapsToKroneckerData.elimIdentity_5, AnalyticOnNhdBallMapsToKroneckerData.subEqBot_6]
  refine ((((((AbsoluteValueCastCondition.evalDistinctElim (a := fun _ => r) hg fun k i _ => by simpa using hr (k, i)).trans
    AbsoluteValueCastCondition.elimInProof).trans
    (AbsoluteValueCastCondition.shift (-r) (a' := Sum.elim 0 (Sum.elim (fun _ => -r) fun m => a' m - r)) ?_)).trans
    (hL _ _)).trans (AbsoluteValueCastCondition.shift r ?_)).trans AbsoluteValueCastCondition.elimInProof_69).mono (le_of_eq ?_)
  iterate 2 rintro (_ | _ | _) <;> simp [sub_eq_add_neg]
  simp only [FiniteMassSubmoduleSystem.rank_directSum]
  ring

theorem bound (h : A.SubElimCondition S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.stepSubspaces) {c : μ → ℝ} {X y}
    (hc : A.SubNilIsEmptyNilCases (ι ⊕ μ) (ArithmeticGaussianGeometry.directSumSubspace S (BinaryForms.piSubspace V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.binEntropyInProof V c ≤ B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hL (BinaryForms.piSubspace V) c X y hc
  rw [← AnalyticOnNhdBallMapsToKroneckerData.elimIdentity_5] at hc'
  obtain ⟨hNeInProof, hle⟩ := hc'.logBound_24 (by rintro (j | j); exacts [hU j, hV j])
  rw [elimEqAdd_2] at hle
  have := ENNReal.toReal_mono hNeInProof hX
  exact ⟨ne_top_of_le_ne_top hNeInProof hX, by linarith⟩

theorem primesENNRealDistinct {Q : A.M.Sub (ι ⊕ κ)} (h : A.SubElimCondition Q B) : A.globalImageDefectENNReal (projLeftMatrix ι κ) Q ≠ ∞ := by
  obtain ⟨X₁, h₁⟩ := SubNilIsEmptyNilCases.mulGt_3 (ArithmeticGaussianGeometry.flat Q) 0
  obtain ⟨X₂, h₂⟩ := SubNilIsEmptyNilCases.mulGt_3 (ArithmeticGaussianGeometry.firstProjection Q) 0
  obtain ⟨X, hX, hQ⟩ := h₁.primesENNRealLeX h₂
  rw [Sum.elim_zero_zero] at hQ
  have hc := hQ.reindexImpl (Equiv.sumEmpty (ι ⊕ κ) Empty).symm
    (AnalyticOnNhdBallMapsToKroneckerData.sIdentity_14 (AnalyticOnNhdBallMapsToKroneckerData.equivEqS_2 (S := Q) (T := BinaryForms.piSubspace fun _ : Empty => ⊥)))
    (b := Sum.elim 0 0) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound (fun j : Empty => j.elim) hc).1
    ((le_add_self.trans le_self_add).trans hX)

end SubElimCondition

theorem existsPolynomialIdentityEvalDistinct {S : A.M.Sub ι} (h : A.IsStepGenerated S) : ∃ B, A.SubElimCondition S B :=
  closedSub (P := fun _ _ S => ∃ B, A.SubElimCondition S B) (fun _ hU => ⟨_, SubElimCondition.polynomialIdentity_2 hU⟩)
    (fun _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.subInProof_5 h'⟩) (fun e _ _ ⟨B, h⟩ => ⟨B, h.cardLeFactorial e⟩)
    (fun _ _ _ hg ⟨_, h⟩ => h.evalDistinct hg) (fun _ _ ⟨B, h⟩ => ⟨⟨B, h.flat⟩, ⟨B, h.elimInProof_3⟩⟩) h

theorem primesENNRealBound [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal t S ≤ A.globalImageDefectENNReal (projLeftMatrix κ ι) (rationalImage (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  have hs : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  have := A.localImageDefectENNReal_mul_le ℓ (projLeftMatrix κ ι) (Matrix.fromRows t 1) S
  rwa [AnalyticOnNhdBallMapsToKroneckerData.matrixEqT, A.localImageDefectENNReal_eq_zero_of_leftInverse ℓ hs, add_zero] at this

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
