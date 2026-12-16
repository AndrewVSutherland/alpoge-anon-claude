module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgOfSizeGtAlgebraMap2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hx
  exact ⟨H, hH0, ValuationConditionPointCondition.boundedDegree h boundedDegree_138, hAevalIdentity_5⟩

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using ValuationConditionPointCondition.boundedDegreeMvPolynomial_4 (σ := σ) (g := g) 1 (by simpa using Nat.one_le_two_pow)

private theorem injectiveAeval_2 {ν K : Type} [Field K] [CharZero K] {v : ν → K} (hvImpl : AlgebraicIndependent ℚ v) :
    Function.Injective (aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) := by
  intro p q hpq
  refine map_injective (algebraMap ℤ ℚ) (fun a b h => by simpa using h)
    (algebraicIndependent_iff_injective_aeval.1 hvImpl ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

theorem algOfSize_35 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) {K τ ν : Type} [Field K] [CharZero K] [Finite τ]
    (y : τ → K) (hy : AlgebraicIndependent ℚ y) (v : ν → K) (hvImpl : AlgebraicIndependent ℚ v) {g m : ℕ}
    (hgm : g ≤ m) (hvs : ∀ t, AlgOfSize m y (v t)) (x : K)
    (hx : AlgOfSize g v x) : AlgOfSize (G^[4] m) y x := by
  classical
  have := Fintype.ofFinite τ
  have toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.2.1
  let E : FieldCharZeroCharZeroQuotData := { K := K, τ := τ, y := y, indep := hy }
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hx
  let φ : MvPolynomial ν ℤ →+* K := ((aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) : MvPolynomial ν ℤ →+* K)
  let Q := optionEquivLeft ℤ ν H
  have hQb : NatDegreeBoundedDegreeCondition g Q := ValuationConditionPointCondition.optionEquivLeftInProof boundedDegree_138
  let R : Polynomial K := Q.map φ
  have hR0Impl : R ≠ 0 := by
    intro h
    refine hH0 ((optionEquivLeft ℤ ν).injective ?_)
    rw [map_zero]
    exact Polynomial.map_injective φ (injectiveAeval_2 hvImpl) (h.trans (Polynomial.map_zero φ).symm)
  have hdegImpl : R.natDegree ≤ G m := Polynomial.natDegree_map_le.trans (hQb.1.trans (hgm.trans (hG.valuationStrictBound_2 m).le))
  have logHeightLeFinrank : R.eval x = 0 := by
    rw [Polynomial.eval_map, ValuationConditionPointCondition.optionEquivLeftEqAeval_4]
    exact hAevalIdentity_5
  have hcoefImpl : ∀ i, AlgOfSize (G m) E.y (R.coeff i) := by
    intro i
    rw [Polynomial.coeff_map]
    refine (toSInProof E m ν).1 v (φ (Q.coeff i)) hvs
      ⟨Q.coeff i, 1, ValuationConditionPointCondition.boundedDegree hgm (hQb.2 i), boundedDegreeMvPolynomial_2 m, ?_, ?_⟩
    · simp
    · simp [φ]
  have oneLeExpExp := algOfSizeGtAlgebraMap_2 hT E (G m) R x hR0Impl hdegImpl hcoefImpl logHeightLeFinrank
  refine algOfSize ?_ oneLeExpExp
  have h1 : 2 * G m + 2 ≤ G^[2] m := by
    have h := hG.powBoundInProof_33 (i := 1) (b := m) (x := G^[1] m + 2) (y := 2) le_rfl (by omega)
    rw [Function.iterate_one] at h
    nlinarith
  exact (hG.powBoundInProof_4 h1).trans (hG.powLeSize (by norm_num) le_rfl)

end Corollaries.LogCotangent.GPointConditionCondition_3
