import P.BombieriLangHeights.GeneralTypeModels.LiftLogConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality.LocMeasureCondition
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

variable {d : ℕ} (X : LocMeasureCondition d)

theorem valueNeZero_531 (i : Fin X.n) : X.T i ≠ 0 := fun h => X.basis.1.ne_zero i (by simp [h, X.zero])

theorem succNeZero (b : Fin (d + 1)) : X.y b.succ ≠ 0 := fun h => Fin.succ_ne_zero b (X.injective (h.trans X.zero.symm))

abbrev abcStatementPair {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e)
    (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0) : Pair where
  K := X.K
  M := d
  x := X.y ∘ Fin.succ
  x_zero := X.one
  x_ne := X.succNeZero
  hIntermediateFieldEqTop := by
    refine top_unique (X.top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [X.zero]
    exact zero_mem _
  n := X.n
  aevalEqPolynomial := X.D
  r := 1
  g _ := g
  deg _ := e
  homogeneous _ := hg
  proper := ⟨0, h₀⟩

def index (i : Fin X.n) : Fin (d + 1) := (X.T i).pred (X.valueNeZero_531 i)

theorem succIdentity_7 {F : Type} (y : Fin (d + 2) → F) : (y ∘ Fin.succ) ∘ X.index = y ∘ X.T := by
  ext i
  simp [index]

variable {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e) (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0)

theorem indexInProof {s : ℕ} (h : X.FamImpl s X.y) (hs : Bounded s g) : AlgebraicIndependentAlgOfSize s (X.abcStatementPair hg h₀) X.index := by
  refine ⟨(Nat.le_succ _).trans h.1, ?_, fun b => ?_, fun _ => hs⟩ <;> simp only [X.succIdentity_7]
  exacts [X.basis.1, h.2 _]

theorem derivationInProof_14 : HeightBounds.ArithmeticEffectiveFormCondition (X.abcStatementPair hg h₀) X.index := fun i j => by
  simpa [index, @eq_comm _ i j] using X.dual j i

theorem pairIdentity_4 (u : Fin X.n → X.K) : (X.abcStatementPair hg h₀).matrixDet u = eNNReal_2 X.D u :=
  (Matrix.det_transpose _).symm

end Arithmetic.MilnorWood.TupleHeightInequality.LocMeasureCondition
