import P.AbcPolynomialMethod.EffectiveAlgebraBounds.ArithmeticVariantsCondition
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.ExtendSingle

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra
open Arithmetic MvPolynomial Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps
open Fintype (card)

namespace MvPolynomialCardCondition_10

theorem addBound_9 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticInProof
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (Nat.one_le_pow _ _ (by omega))

theorem bLePow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (addBound_9 hG _)

theorem addBound_252 (a g : ℕ) : g * (g + g) ≤ arithmeticInProof a g := by
  unfold arithmeticInProof
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem mulBoundInProof_105 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have h9Impl : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (bLePow h.1 8 g)
  exact (addBound_252 a g).trans ((h.1.2 g).trans (h9Impl.trans (h.2 g)))

end MvPolynomialCardCondition_10

open MvPolynomialCardCondition_10 in
theorem aevalHspan : ArithmeticVariantsCondition_6 := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA aevalElim_16
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, hdetImpl, hspanImpl⟩ := JacobianCriterionHeights.BallEtaleSizedIteratesData.CardNatAbsCondition.MatrixMvPolynomialCondition_2.matrixNeSubmodule M
  have he := JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_12.injectiveInProof_16 M hdetImpl
  obtain ⟨l₀, hl₀⟩ := JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_12.rangeNotMem M hdetImpl aevalElim_16
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_12.extendSingle e l₀
        (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have hmapImpl : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_12.extendSingle e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_12.extendSingleIdentity]
    congr 1
    · funext k
      simp only [Function.comp_apply, hmapImpl]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, hmapImpl]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (mulBoundInProof_105 hS g)
  have hdetP : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, Bounded g (N i j)) →
      Bounded (G' g) N.det := fun N hN =>
    JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
        (by simpa using hsize) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeCard N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have hNeInProof : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_12.extendSingle, Pi.add_apply, he.extend_apply,
          Pi.single_apply, hNeInProof, ↓reduceIte,
          add_zero]
      refine hdetP _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_12.extendSingle, Pi.add_apply,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩), Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_5 (hdetP _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_12.extendSingle, Pi.add_apply, Function.extend_apply'
        _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact hdetImpl
  · have h := JacobianCriterionHeights.TopologicalSpaceENNRealCondition.LiftCondition_12.extendSingleEqZero M he l₀ hspanImpl m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra
