module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.FiniteRankCosets.HlengthHpreimageSub

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionGCondition
open MvPolynomial

variable (S : UltrafilterTendstoTendstoCharZero)

theorem integralInProof_34 (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E)
    (a : S.G.Point S.E) :
    S.Integral O a := by
  classical
  have hx := LogForms.Point.repInProof a
  obtain ⟨o, -, ho⟩ := hx.interiorInProof
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_max_image Finset.univ (fun l => O.valuation (a.1.rep l)) ⟨o, Finset.mem_univ _⟩
  have hm0 : a.1.rep m ≠ 0 := by
    intro h
    have := hm o (Finset.mem_univ _)
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact ho this
  refine (PointConditionCondition_5.integralIffEmpty S O a).2 ⟨_, hx, m, hΛ m, hm0, fun l => ?_⟩
  refine (O.valuation_le_one_iff _).1 ?_
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hm0)]
  exact hm l (Finset.mem_univ _)

theorem arithmeticActionMemH (isOfFinAddOrderInProof_5 : ValuationSubringAddSubgroupCondition) (hlength : SubringGeneratesReducedActionData) (shiftInProof_6 : EndPrimeCondition)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {O : ValuationSubring S.E} (hgood : S.MvPolynomialSubtypeCondition O) {p : ℕ} (hp : p.Prime)
    (valuationInProof_92 : O.valuation (p : S.E) < 1) {H : AddSubgroup (S.G.Point S.E)} (hdivImpl : NumberFieldCondition H)
    {A : Set (S.G.Point S.E)} {τ : S.E ≃ₐ[S.k] S.E} (hnposInProof : RootExplicitBoundsCondition O 1 τ)
    (hArithmeticActionIff : ∀ b, b ∈ H ↔ S.arithmeticActionImpl τ b ∈ H) (hτ2 : ∀ u : S.G.Point S.E, p ^ 2 • u = 0 → S.arithmeticActionImpl τ u = u)
    (hArithmeticActionMemA : ∀ x ∈ A, S.arithmeticActionImpl τ x ∈ A) (isOfFinAddOrderInProof_6 : ∀ x ∈ A, IsOfFinAddOrder (S.arithmeticActionImpl τ x - x))
    (hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.Point S.E, p • u = 0 → x' - x - u ∈ H → u ∈ H) :
    ∀ x ∈ A, S.arithmeticActionImpl τ x - x ∈ H := by
  classical
  obtain ⟨H', H₁, hH, hH₁, hHgood_2⟩ := isOfFinAddOrderInProof_5 S O hgood
  obtain ⟨-, hL⟩ := hlength S O hgood
  have hMultipliersMembership_2 : ∀ b ∈ H, S.arithmeticActionImpl τ b ∈ H := fun b hb => (hArithmeticActionIff b).1 hb
  have h2 : ∀ y, p ^ 2 • y ∈ H → S.arithmeticActionImpl τ y - y ∈ H := by
    intro y hy
    obtain ⟨h, hh, hph⟩ := hdivImpl (p ^ 2) (pow_ne_zero 2 hp.ne_zero) _ hy
    have hfix := hτ2 (y - h) (by rw [smul_sub, hph, sub_self])
    have e : S.arithmeticActionImpl τ y - y = S.arithmeticActionImpl τ h - h := by
      rw [map_sub] at hfix
      rw [← sub_eq_zero] at hfix ⊢
      rw [← hfix]; abel
    rw [e]
    exact sub_mem (hMultipliersMembership_2 h hh) hh
  have hFinrankIdentity_5 : ∀ j : ℕ, ∀ x ∈ A, (S.arithmeticActionImpl τ ^ j) x ∈ A := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hArithmeticActionMemA x hx)
  intro x hx
  have hxi := integralInProof_34 S hΛ O x
  have hd : S.arithmeticActionImpl τ x - x ∈ H₁ :=
    (hHgood_2 _ ((hH _).2 (PointConditionCondition_5.integralArithmeticAction S hnposInProof hxi)) x ((hH _).2 hxi)).2
      (PointConditionCondition_5.arithmeticActionInProof_14 S hnposInProof hxi)
  obtain ⟨n, hnpos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (isOfFinAddOrderInProof_6 x hx)
  obtain ⟨e, he⟩ := PointConditionCondition_5.powEqZero_13 S hp valuationInProof_92 hL hH₁ hd hnpos.ne' hn
  by_contra hns
  obtain ⟨j, hj1, hj2⟩ :=
    PointConditionCondition_5.powNotMem_4 shiftInProof_6 H (S.arithmeticActionImpl τ) hMultipliersMembership_2 hp h2
      (by rw [he]; exact zero_mem _) hns
  obtain ⟨h, hh, hph⟩ := hdivImpl p hp.ne_zero _ hj2
  have hu : (S.arithmeticActionImpl τ ^ j) x - x - h ∈ H :=
    hsep x hx _ (hFinrankIdentity_5 j x hx) _ (by rw [smul_sub, hph, sub_self]) (by simpa using hh)
  exact hj1 (by simpa using add_mem hu hh)

end Corollaries.LogCotangent.PointConditionGCondition
