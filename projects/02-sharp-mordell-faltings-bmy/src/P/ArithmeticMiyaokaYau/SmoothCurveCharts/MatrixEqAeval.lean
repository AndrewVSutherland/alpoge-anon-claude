import P.ArithmeticMiyaokaYau.SmoothCurveCharts.IntegralField
import P.ArithmeticMiyaokaYau.FinitePlaceHeights.InfinitePlaceSumFiberwise
import P.ArithmeticMiyaokaYau.FinitePlaceHeights.MaximalIdealMkFinitePlace
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open Module NumberField KaehlerDifferential SmoothCurve
open Scheme (CoeffEvalCondition)
open scoped ENNReal NNReal
namespace hdHD
theorem finitePlaceEqFinrank (hB : NumberFieldFinitePlaceCondition_24) (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] :
    ∃ f : FinitePlace L → FinitePlace E, (∀ w, (tailGt w).comap (algebraMap E L) = tailGt (f w)) ∧
      ∀ β : FinitePlace E → E, {v : FinitePlace E | v (β v) ≠ 1}.Finite →
        {w : FinitePlace L | w (algebraMap E L (β (f w))) ≠ 1}.Finite ∧
        ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E L (β (f w)))) =
          finrank E L * ∑ᶠ v : FinitePlace E, Real.log (v (β v)) := by
  classical
  obtain ⟨f, t, ht, hft, hS⟩ := PluricanonicalDegree.arithmeticCondition_41 E L
  choose S hS hLogIdentity_10 using hS
  refine ⟨f, fun w => ?_, fun β hβ => ?_⟩
  · ext a
    rw [ValuationSubring.mem_comap, (hB L).1, (hB E).1, hft,
      pow_le_one_iff_of_nonneg (apply_nonneg _ _) (ht w).ne']
  have hsub : {w : FinitePlace L | w (algebraMap E L (β (f w))) ≠ 1} ⊆ ↑(hβ.toFinset.biUnion S) := by
    intro w hw
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset]
    refine ⟨f w, fun h => hw ?_, (hS _ w).2 rfl⟩
    rw [hft, h, one_pow]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hβ.toFinset.biUnion S) _
      (fun w hw => hsub fun h => hw (by simp only [h, Real.log_one])),
    finsum_eq_sum_of_support_subset (s := hβ.toFinset) _
      (fun v hvImpl => by
        rw [Set.Finite.coe_toFinset]
        exact fun h => hvImpl (by simp only [h, Real.log_one])), Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : ∀ w ∈ S l, Real.log (w (algebraMap E L (β (f w)))) = t w * Real.log (l (β l)) := fun w hw => by
      rw [hft, Real.log_pow, (hS l w).1 hw]
    rw [Finset.sum_congr rfl hl, ← Finset.sum_mul, ← Nat.cast_sum, hLogIdentity_10 l]
  · intro l _ l' _ hNeInProof
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    exact hNeInProof (((hS l v).1 h1).symm.trans ((hS l' v).1 h2))
theorem algebraMapIdentity_56 {E K L K' : Type} [Field E] [Field K] [Field L] [Field K'] [Algebra E K] [Algebra E L]
    [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K'] {n : ℕ}
    (c : Fin n → E) (s : Fin n → K) :
    ∑ j, algebraMap E L (c j) • algebraMap K K' (s j) = algebraMap K K' (∑ j, c j • s j) := by
  simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
theorem matrixEqAeval_4 {E L : Type} [Field E] [Field L] (σ : E →+* L) {n : ℕ} (γ : Matrix (Fin n) (Fin n) E) :
    (γ.map σ).det = σ γ.det := (σ.map_det γ).symm
end hdHD
end Arithmetic.Parshin.SchemeSetting
