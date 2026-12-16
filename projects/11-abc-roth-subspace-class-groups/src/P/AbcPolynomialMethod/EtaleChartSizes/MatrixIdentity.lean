import P.AbcPolynomialMethod.EtaleChartSizes.ArithmeticVariantsCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic MvPolynomial Arithmetic.V.EffectiveForm Matrix
open Fintype (card)

namespace MatrixMvPolynomialCondition_2

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem aevalEqMatrix (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem boundedDegreeUpdateCol {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, Bounded g (M i k)) (hb : ∀ i, Bounded g (b i)) (i k : ι) :
    Bounded g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem boundedDegreeCard (hL : MvPolynomialBoundedDegreeCondition) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (hM : ∀ i k, Bounded g (M i k)) :
    Bounded ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem matrixNeZero_4 (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, hvImpl, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact hvImpl (hA v hAv)

theorem detEqUpdateCol (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0)
    (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end MatrixMvPolynomialCondition_2

open MatrixMvPolynomialCondition_2 in
theorem matrixIdentity_53 : MatrixMvPolynomialCondition_2 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, boundedDegreeCard hL _ (boundedDegreeUpdateCol M b j hM hb),
      boundedDegreeCard hL M hM, ?_, ?_⟩
  · rw [aevalEqMatrix]
    exact matrixNeZero_4 A hA
  · rw [aevalEqMatrix, aevalEqMatrix, Matrix.map_updateCol]
    exact detEqUpdateCol A _ y hA (by rw [hmul]; ext i; exact hy i) j

end ExplicitBounds.NumberFieldAbc.ChartSizes
