module
public import P.ThetaNullHeights.SizedThetaPresentations.Specialise

public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open MvPolynomial Matrix Arithmetic.AbelianHeights.UniformCechExactness

private structure MatMatrixMvPolynomialMatData (c B : Type) [CommRing B] where
  mvPolynomialIffEval : ℕ
  detNeZero_2 : ℕ
  finiteIndexInProof_9 : Fin mvPolynomialIffEval → ℤ
  finiteIndexInProof_10 : Fin detNeZero_2 → ℤ
  mat : Matrix (Fin mvPolynomialIffEval) (Fin detNeZero_2) (MvPolynomial c B)
  isHomogeneous : IsHomogeneousCondition_8 finiteIndexInProof_9 finiteIndexInProof_10 mat

namespace MatMatrixMvPolynomialMatData

variable {c B : Type} [CommRing B] {r : ℕ}
  {P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) → Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop}
  (hP : ∀ j a b ta tb D, P j a b ta tb D → IsHomogeneousCondition_8 ta tb D)
  (hstepImpl : ∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n algebraMapIdentity_3 D', P (j + 1) b n tb algebraMapIdentity_3 D' ∧
    ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v)

include hP hstepImpl in
private theorem finrankEqSpan (j : ℕ) (M : MatMatrixMvPolynomialMatData c B) :
    ∃ (n : ℕ) (algebraMapIdentity_3 : Fin n → ℤ) (D' : Matrix (Fin M.detNeZero_2) (Fin n) (MvPolynomial c B)),
      IsHomogeneousCondition_8 M.finiteIndexInProof_10 algebraMapIdentity_3 D' ∧ M.mat * D' = 0 ∧
        (j < r → P j M.mvPolynomialIffEval M.detNeZero_2 M.finiteIndexInProof_9 M.finiteIndexInProof_10 M.mat →
          P (j + 1) M.detNeZero_2 n M.finiteIndexInProof_10 algebraMapIdentity_3 D' ∧ ∀ v, M.mat *ᵥ v = 0 → ∃ z, D' *ᵥ z = v) := by
  by_cases h : j < r ∧ P j M.mvPolynomialIffEval M.detNeZero_2 M.finiteIndexInProof_9 M.finiteIndexInProof_10 M.mat
  · obtain ⟨n, algebraMapIdentity_3, D', hD', hkerImpl⟩ := hstepImpl j h.1 _ _ _ _ _ h.2
    refine ⟨n, algebraMapIdentity_3, D', hP _ _ _ _ _ _ hD', ext_of_mulVec_single fun l => ?_,
      fun _ _ => ⟨hD', fun v => (hkerImpl v).1⟩⟩
    rw [← mulVec_mulVec, (hkerImpl _).2 ⟨_, rfl⟩, zero_mulVec]
  · exact ⟨0, Fin.elim0, 0, fun _ l => l.elim0, Matrix.ext fun _ l => l.elim0,
      fun hj hPj => (h ⟨hj, hPj⟩).elim⟩

private def next (j : ℕ) (M : MatMatrixMvPolynomialMatData c B) : MatMatrixMvPolynomialMatData c B where
  mvPolynomialIffEval := M.detNeZero_2
  detNeZero_2 := (finrankEqSpan hP hstepImpl j M).choose
  finiteIndexInProof_9 := M.finiteIndexInProof_10
  finiteIndexInProof_10 := (finrankEqSpan hP hstepImpl j M).choose_spec.choose
  mat := (finrankEqSpan hP hstepImpl j M).choose_spec.choose_spec.choose
  isHomogeneous := (finrankEqSpan hP hstepImpl j M).choose_spec.choose_spec.choose_spec.1

private theorem hstepIdentity (j : ℕ) (M : MatMatrixMvPolynomialMatData c B) :
    M.mat * (show Matrix (Fin M.detNeZero_2) (Fin (next hP hstepImpl j M).detNeZero_2) (MvPolynomial c B) from
      (next hP hstepImpl j M).mat) = 0 ∧
      (j < r → P j M.mvPolynomialIffEval M.detNeZero_2 M.finiteIndexInProof_9 M.finiteIndexInProof_10 M.mat →
        P (j + 1) M.detNeZero_2 (next hP hstepImpl j M).detNeZero_2 M.finiteIndexInProof_10 (next hP hstepImpl j M).finiteIndexInProof_10
          (next hP hstepImpl j M).mat ∧
        ∀ v, M.mat *ᵥ v = 0 → ∃ z, (next hP hstepImpl j M).mat *ᵥ z = v) :=
  (finrankEqSpan hP hstepImpl j M).choose_spec.choose_spec.choose_spec.2

private def hstepInProof (M : MatMatrixMvPolynomialMatData c B) : ℕ → MatMatrixMvPolynomialMatData c B
  | 0 => M
  | j + 1 => next hP hstepImpl j (hstepInProof M j)

private theorem hstepMat (M : MatMatrixMvPolynomialMatData c B)
    (hM : P 0 M.mvPolynomialIffEval M.detNeZero_2 M.finiteIndexInProof_9 M.finiteIndexInProof_10 M.mat) :
    ∀ j ≤ r, P j (hstepInProof hP hstepImpl M j).mvPolynomialIffEval (hstepInProof hP hstepImpl M j).detNeZero_2
      (hstepInProof hP hstepImpl M j).finiteIndexInProof_9 (hstepInProof hP hstepImpl M j).finiteIndexInProof_10
      (hstepInProof hP hstepImpl M j).mat
  | 0, _ => hM
  | j + 1, hj => ((hstepIdentity hP hstepImpl j _).2 hj (hstepMat M hM j (by omega))).1

private def toAffinePoint_29 (M : MatMatrixMvPolynomialMatData c B) : RankTwistDiffVertexData c B where
  rank j := (hstepInProof hP hstepImpl M j).mvPolynomialIffEval
  twist j := (hstepInProof hP hstepImpl M j).finiteIndexInProof_9
  diff j := (hstepInProof hP hstepImpl M j).mat
  homogeneous j := (hstepInProof hP hstepImpl M j).isHomogeneous
  diff_mul_diff j := (hstepIdentity hP hstepImpl j _).1

end MatMatrixMvPolynomialMatData

open MatMatrixMvPolynomialMatData in
theorem hstepHstepMat : MatrixMvPolynomialCondition_24 := by
  intro c B _ r P hP hstepImpl a b ta tb D hD
  let M : MatMatrixMvPolynomialMatData c B := ⟨a, b, ta, tb, D, hP 0 a b ta tb D hD⟩
  refine ⟨toAffinePoint_29 hP hstepImpl M, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun j hj v hvImpl => ?_,
    hstepMat hP hstepImpl M hD⟩
  exact ((hstepIdentity hP hstepImpl j _).2 hj (hstepMat hP hstepImpl M hD j hj.le)).2 v hvImpl

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
