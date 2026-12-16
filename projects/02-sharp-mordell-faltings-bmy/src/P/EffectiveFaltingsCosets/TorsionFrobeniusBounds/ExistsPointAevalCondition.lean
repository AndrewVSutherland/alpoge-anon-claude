module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero
open MvPolynomial Arithmetic.V.EffectiveForm

variable (S : UltrafilterTendstoTendstoCharZero)

theorem evalNeZero_38 {σ : Type} [Finite σ] {A : MvPolynomial σ ℤ} (hA : A ≠ 0) {N : ℕ}
    (hN : A.totalDegree ≤ N) : ∃ c : σ → ℕ, (∀ i, c i ≤ N) ∧ eval (fun i => (c i : ℤ)) A ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  refine hA (eq_zero_of_eval_zero_at_prod_finset A (fun _ => (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree A i).trans hN)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (c i : ℤ) := funext fun i => (hcx i).symm
    subst hx'
    exact h c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem CharZeroPointLamGData.existsPointAevalCondition {G : ℕ → ℕ} (hG : ValuationCondition G) (hspecInProof : MvPolynomialTotalDegreeCondition_14 G) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.CharZeroPointLamGData g θ P o ξ C) :
    ∃ (Q : S.G.Point C) (η : Fin (S.r + 1) → C), S.ω.AevalCondition o η ∧ Q.SrcCompatAevalIffTgtData η ∧
      (∀ l, AlgOfSize (G (G (2 * g))) Γ.u (η l)) ∧ MvPolynomialAevalCondition_3 C ξ η := by
  classical
  have hcard : Fintype.card (Fin Γ.a) + Fintype.card Γ.T + Fintype.card (Fin (S.r + 1)) ≤ 2 * g := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨A, hA0Impl, hAevalEqMulLeMulRight, hA⟩ := hspecInProof (2 * g) Ω C (Fin Γ.a) Γ.T (Fin (S.r + 1)) Γ.u (fun t : Γ.T => ξ t) ξ hcard
    Γ.basis.1 Γ.closure fun l => (Γ.size l).mono (by omega)
  obtain ⟨c, hc, hCNotMemAdjoin⟩ := evalNeZero_38 hA0Impl hAevalEqMulLeMulRight
  obtain ⟨η, hSupportMembership_2, hspImpl⟩ := hA _ c (hG.valuationStrictBound_2 _).le hc hCNotMemAdjoin
  have hspec : MvPolynomialAevalCondition_3 C ξ η := fun q hq => by
    simpa [aeval_rename] using hspImpl (rename Sum.inr q) (by simpa [aeval_rename] using hq)
  obtain ⟨hΛ, applyNonneg_2, hρ⟩ := Γ.mvPolynomialInProof_35
  have hEtaEqAeval : η o = 1 := by
    have h := hspec (X o - 1) (by simp [applyNonneg_2])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have hLe_114 : ∀ i, aeval η (S.ρ i) = 0 := fun i => by
    have := hspec (map (algebraMap S.k C) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact hρ i)
    rwa [aeval_map_algebraMap] at this
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.Point C, Q.SrcCompatAevalIffTgtData η :=
    LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hLe_114 ⟨o, hΛ, by rw [hEtaEqAeval]; exact one_ne_zero⟩
  exact ⟨Q, η, ⟨hΛ, hEtaEqAeval, hLe_114⟩, hQ, hSupportMembership_2, hspec⟩

end Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero
