module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.ToFinsetMembership
public import P.EffectiveFaltingsCosets.FiniteRankCosets.HlengthHpreimageSub

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionGCondition
open MvPolynomial LiftCondition_5

theorem polynomialMembership (S : UltrafilterTendstoTendstoCharZero) (isOfFinAddOrderInProof_5 : ValuationSubringAddSubgroupCondition) (hlength : SubringGeneratesReducedActionData)
    {O : ValuationSubring S.E}
    (hgood : S.MvPolynomialSubtypeCondition O) {p : ℕ} (hp : p.Prime) (hpvImpl : O.valuation (p : S.E) < 1) (R : ValuationSubringEtaleCoordinatesMv S O)
    (hG₀ : R.G₀ = ⊤) (hunit : O.valuation (R.n : S.E) = 1) (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (valuationCondition_94 : ValuationCondition_17 O p I) (σ : S.E ≃ₐ[S.k] S.E) (Φ₀ : Polynomial ℤ)
    (pointIsOfFinAddOrder : ∀ u : S.G.Point S.E, IsOfFinAddOrder u → S.ArithmeticActionToGrpCondition O (Polynomial.aeval
        (S.arithmeticActionImpl σ) Φ₀ u) 0)
    {A : Set (S.G.Point S.E)} (hArithmeticActionMemA_2 : ∀ x ∈ A, S.arithmeticActionImpl σ x ∈ A) (hinImpl : ∀ τ ∈ I, ∀ x ∈ A,
        S.arithmeticActionImpl τ x - x ∈ R.S₀)
    {x x' : S.G.Point S.E} (hx : x ∈ A) (hx' : x' ∈ A) (isOfFinAddOrderInProof_6 : IsOfFinAddOrder (x' - x)) :
    Polynomial.aeval (S.arithmeticActionImpl σ) ((R.n * p ^ valuationCondition_94.toFinset.card) • Φ₀) (x' - x) ∈ R.S₀ := by
  obtain ⟨-, H₁, -, hH₁, -⟩ := isOfFinAddOrderInProof_5 S O hgood
  set y := Polynomial.aeval (S.arithmeticActionImpl σ) Φ₀ (x' - x) with hy
  have hyc : S.ArithmeticActionToGrpCondition O y 0 := pointIsOfFinAddOrder _ isOfFinAddOrderInProof_6
  have hytImpl : IsOfFinAddOrder y := by
    obtain ⟨m, hm, mulRightInProof⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 isOfFinAddOrderInProof_6
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, by rw [hy, ← map_nsmul, mulRightInProof, map_zero]⟩
  obtain ⟨a, ha⟩ := PointConditionCondition_5.powEqZero_13 S hp hpvImpl (hlength S O hgood).2 hH₁
      ((hH₁ y).2 hyc)
    hytImpl.addOrderOf_pos.ne' (addOrderOf_nsmul_eq_zero y)
  have hFinrankIdentity_5 : ∀ j : ℕ, ∀ t ∈ A, (S.arithmeticActionImpl σ ^ j) t ∈ A := by
    intro j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hArithmeticActionMemA_2 t ht)
  have homogeneousComponentMemMove : ∀ τ ∈ I, S.arithmeticActionImpl τ y - y ∈ R.S₀ := by
    intro τ hτ
    let M : AddSubgroup (S.G.Point S.E) :=
      R.S₀.comap (S.arithmeticActionImpl τ - 1 : Module.End ℤ (S.G.Point S.E)).toAddMonoidHom
    have hArithmeticActionIff_2 : ∀ z, z ∈ M ↔ S.arithmeticActionImpl τ z - z ∈ R.S₀ := fun z => Iff.rfl
    have hMulVecEqZero : ∀ i : ℕ, ((S.arithmeticActionImpl σ) ^ i) (x' - x) ∈ M := by
      intro i
      rw [hArithmeticActionIff_2, map_sub, map_sub, show ∀ a b : S.G.Point S.E, S.arithmeticActionImpl τ a - S.arithmeticActionImpl τ b - (a - b) =
        (S.arithmeticActionImpl τ a - a) - (S.arithmeticActionImpl τ b - b) from fun a b => by abel]
      exact sub_mem (hinImpl τ hτ _ (hFinrankIdentity_5 i _ hx')) (hinImpl τ hτ _ (hFinrankIdentity_5 i _ hx))
    have hvImpl : y ∈ M := by
      rw [hy, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (hMulVecEqZero i) _
    exact (hArithmeticActionIff_2 _).1 hvImpl
  have h := toFinsetMembership_2 R hunit p hp hpvImpl I hI valuationCondition_94 y a (by rw [hG₀]; trivial)
    (EtaleCoordinates.valuationValuationLeOneIff_2 R.toEtaleCoordinates hyc) ha homogeneousComponentMemMove
  rw [map_nsmul, LinearMap.smul_apply]
  exact h

end Corollaries.LogCotangent.PointConditionGCondition
