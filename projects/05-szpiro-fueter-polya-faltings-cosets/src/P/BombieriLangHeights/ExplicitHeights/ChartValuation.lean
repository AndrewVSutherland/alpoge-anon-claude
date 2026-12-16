module
public import P.BombieriLangHeights.ExplicitHeights.MatrixDetNeValuation
public import P.BombieriLangHeights.ExplicitHeights.ValuationEqOne

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairLiftCondition
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

theorem chartValuation {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : PairForm.UniformlyEncardCondition P m k f)
    {t : ℕ} (u : Fin t → P.K) (hcov : ∀ p a l i, ∃ j, u j = 𝒞.u p a l i)
    (hchart : ∀ i b, (∃ j, u j = P.x i / P.x b) ∧ ∃ j, u j = 1 + P.x i / P.x b) :
    EqnCondition_2 P m k u f := by
  classical
  intro O b hQ hb
  obtain ⟨p, hpb, hps⟩ := chartEqValuation 𝒞 O b hQ hb
  subst hpb
  set b := 𝒞.chartImpl p
  let valuationAeval_2 : Prop := ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  let Q : (Fin P.n → Fin t) → Prop := fun I =>
    P.matrixDet (u ∘ I) ≠ 0 ∧ (valuationAeval_2 → ∀ l, O.valuation (u (I l)) = 1)
  obtain ⟨S, e, hSneImpl, hCNeAdd⟩ := matrixDetNeValuation P O b hb
  choose j₁ hj₁ using fun i => (hchart i b).1
  choose j₂ hj₂ using fun i => (hchart i b).2
  set I₀ : Fin P.n → Fin t := fun l => if e l then j₂ (S l) else j₁ (S l)
  have hI₀ : u ∘ I₀ = fun l => if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b := by
    funext l
    simp only [Function.comp_apply, I₀]
    split_ifs
    · exact hj₂ _
    · exact hj₁ _
  have inrInProof_38 : Q I₀ := by
    refine ⟨hI₀ ▸ hSneImpl, fun _ l => ?_⟩
    have := congrFun hI₀ l
    simp only [Function.comp_apply] at this
    rw [this]
    exact hCNeAdd l
  obtain ⟨I, hIQ, hIsMaximalEqIdeal_2⟩ := Finset.exists_max_image (Finset.univ.filter Q)
    (fun I => O.valuation (P.matrixDet (u ∘ I))) ⟨I₀, by simp [inrInProof_38]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIQ hIsMaximalEqIdeal_2
  set J := P.matrixDet (u ∘ I)
  have hJ0Impl : J ≠ 0 := hIQ.1
  have hs0 : PairForm.specIdentity_3 P b (𝒞.s p) ≠ 0 := by
    intro h
    rw [h, map_zero] at hps
    exact zero_ne_one hps
  refine ⟨I, hJ0Impl, fun i => ?_, hIQ.2⟩
  have infinitePlaceInProof_41 : ∀ a l, P.matrixDet (𝒞.u p a l) / J ∈ O := by
    intro a l
    by_cases hL : P.matrixDet (𝒞.u p a l) = 0
    · rw [hL, zero_div]
      exact O.zero_mem
    choose I' hI' using hcov p a l
    have hcomp : u ∘ I' = 𝒞.u p a l := funext hI'
    have hQ' : Q I' := by
      refine ⟨hcomp ▸ hL, fun ⟨j, hj⟩ l' => ?_⟩
      rw [hI']
      exact valuationEqOne_102 𝒞 O p hb hps j hj a l l'
    have hle := hIsMaximalEqIdeal_2 I' hQ'
    rw [hcomp] at hle
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hle zero_le
  have hexpImpl := 𝒞.expand p i
  have hf : f i / P.x b ^ k =
      (PairForm.specIdentity_3 P b (𝒞.s p))⁻¹ *
        ∑ a, PairForm.specIdentity_3 P b (𝒞.c p i a) * ∏ l, P.matrixDet (𝒞.u p a l) := by
    rw [← hexpImpl, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have hkeyImpl : f i / (P.x b ^ k * J ^ m) = (PairForm.specIdentity_3 P b (𝒞.s p))⁻¹ *
      ∑ a, PairForm.specIdentity_3 P b (𝒞.c p i a) * ∏ l, (P.matrixDet (𝒞.u p a l) / J) := by
    rw [← div_div, hf, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_div_assoc]
  rw [hkeyImpl]
  refine mul_mem ?_
    (sum_mem fun a _ => mul_mem (chartMembership_3 P O b hb _) (prod_mem fun l _ => infinitePlaceInProof_41 a l))
  rw [← O.valuation_le_one_iff, map_inv₀, hps, inv_one]

end Arithmetic.ExplicitHeights.PairLiftCondition
