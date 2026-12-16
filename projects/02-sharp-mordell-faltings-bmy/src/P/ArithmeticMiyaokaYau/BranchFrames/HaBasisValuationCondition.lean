import P.ArithmeticMiyaokaYau.BranchFrames.ParFrame
import P.ArithmeticMiyaokaYau.BranchFrames.MatrixIdentityStarIdentity
import P.ArithmeticMiyaokaYau.BranchFrames.SchemeSettingToFinset
import P.ArithmeticMiyaokaYau.BranchFrames.CharZeroAlgebraRat
import P.ArithmeticMiyaokaYau.BranchFrames.HcardHunit

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition
open scoped Classical

theorem haBasisValuationCondition : FilterConditionFreeRingCondition := by
  intro o minAnalyticAt k K _ _ _ _ z g n₀ n₁ N s
  have re := hcardHunit o.evalEqPow.aevalEqAlgebraMap o.val.cardIffValuationIdentity
  have finsuppAntidiagIffDegree := matrixIdentityStarIdentity o.term.mvPolynomialIffEval (schemeSettingToFinset o.evalEqPow.aevalEqAlgebraMap o.val.cardIffValuationIdentity re)
    (charZeroAlgebraRat o.evalEqPow.aevalEqAlgebraMap o.val o.val.valuationInProof_7 re)
  refine ⟨?_, fun X => ⟨?_, fun b => ?_⟩⟩
  · simp only [Set.ofPred_exists]
    exact Set.countable_iUnion fun j => Set.countable_iUnion fun l => Set.countable_iUnion fun l' =>
      Set.Subsingleton.countable fun X hX Y hY => (minAnalyticAt.form k K).ext X Y (hX.trans hY.symm)
  · refine Set.Countable.mono ?_ (Set.countable_univ_pi fun _ : Fin s => (Set.countable_range (Nat.cast : ℕ → k)).union
      (X.K.support.countable_toSet.image fun y => y.val X.x))
    intro b hb i _
    rcases hb i with ⟨n, -, h⟩ | ⟨y, -, h1, h2⟩
    exacts [.inl ⟨n, h.symm⟩, .inr ⟨y, Finsupp.mem_support_iff.mpr h1, h2⟩]
  · refine (Set.countable_iUnion fun J : ∀ w : toNNRealIdentity n₀ n₁, Fin (dim g w) → ℕ × ℕ × ℕ =>
      Set.Subsingleton.countable (s := {f : IntermediateFieldAlgebraicClosure g n₀ n₁ → K | AnalyticOnNhdSubfieldCondition X b ∧ ∀ w : toNNRealIdentity n₀ n₁,
        BijectiveOfRealCondition X w (fun i => f ⟨w, i⟩) ∧ (∀ j, ((J w j).1 : k) ∉ Set.range b) ∧
          ∀ i j, schemeSetting X z (J w j) (f ⟨w, i⟩) = if i = j then 1 else 0}) ?_).mono ?_
    · rintro f ⟨hb, hf⟩ f' ⟨-, hf'⟩
      funext ⟨w, i⟩
      obtain ⟨h1, h2, h3⟩ := hf w
      have : (Matrix.of fun i j => schemeSetting X z (J w j) (f ⟨w, i⟩)) = 1 := by
        ext i j
        rw [Matrix.of_apply, h3, Matrix.one_apply]
      exact ((finsuppAntidiagIffDegree k K X s b hb z w _ _ h1).2 (J w) h2 (by rw [this]; simp)).2.2 _ (BijectiveOfRealCondition.zModIff h1 i) _
        (BijectiveOfRealCondition.zModIff (hf' w).1 i) fun j => (h3 i j).trans ((hf' w).2.2 i j).symm
    · rintro _ ⟨e, he, rfl⟩
      choose J h1 h2 using fun w : toNNRealIdentity n₀ n₁ => (he.basis w w.2).2
      exact Set.mem_iUnion.mpr ⟨J, he.branch, fun w => ⟨(he.basis w w.2).1, fun j => (h1 w j).2, h2 w⟩⟩

end Arithmetic.EffectiveFormImpl
