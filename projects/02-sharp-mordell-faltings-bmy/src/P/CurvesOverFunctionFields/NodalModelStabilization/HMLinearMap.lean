import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem hMLinearMap : GroundCoreConditionCondition := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' e he x
  have hC := G.aevalEqAlgebraMap
  let φ : (S.ι → L) →ₗ[L] ∀ i, S.K i := .pi fun i => Algebra.linearMap L (S.K i) ∘ₗ .proj i
  let D : EqnLocallyOpensToBaseData Ω F := Finsupp.single x (S.n + genusImpl Ω F : ℤ)
  have hD : D.asIdealEqP = S.n + genusImpl Ω F := Finsupp.sum_single_index rfl
  have h1 := hC.saturationInProof Ω F X D
  have h2 := φ.finrank_range_le
  rw [finrank_fintype_fun_eq_card] at h2
  obtain ⟨q, hq, q1Impl, q2Impl⟩ : ∃ q ∈ pImpl Ω D, (∀ i, M.v i q ≤ 1) ∧ (fun i => M.red i q) ∉ LinearMap.range φ := by
    by_contra h
    have := (W.reduce L Ω F t hB X b S M hM 1 (pImpl Ω D) (LinearMap.range φ)
      (fun h => one_ne_zero (congrFun h S.pos.some)) (hC.ratFunc_5 _ _ _) inferInstance fun q hq h1 => by
        simp only [Pi.one_apply, mul_one] at h1 ⊢
        exact not_not.mp fun h2 => h ⟨q, hq, h1, h2⟩).1
    change _ ≤ S.n at h2
    omega
  obtain ⟨γ, hγ⟩ : ∃ γ : S.endInProof, ¬γ.2.oneLeFinrank 0 (M.red γ.1 q) := by
    by_contra h
    choose c hc using fun i => hC.ratFunc_15 L (S.K i) (M.red i q) fun P => not_not.mp fun h' => h ⟨⟨i, P⟩, h'⟩
    exact q2Impl ⟨c, funext fun i => (hc i).symm⟩
  have reg : ∀ y, y ≠ x → y.oneLeFinrank 0 q := fun y hy => by
    simpa [D, Finsupp.single_eq_of_ne hy] using (hC.placeCondition _ _ _ q).mp hq y
  refine ⟨γ, not_not.mp fun h => hγ ((K.fill L Ω F t hB X b S M hM).value γ q
    ⟨fun y hy => reg y fun e => h (e ▸ hy), q1Impl _, q1Impl _⟩).1, not_not.mp fun h => hγ (.inr ?_)⟩
  obtain ⟨δ, hδ⟩ := e.surjective (S'.topInProof (e γ))
  rw [← ((he γ).2 q (q1Impl _)).1]
  rcases ((K.fill L Ω F t hB X b S' M' hM').value (e γ) q ⟨fun y hy => reg y fun e => h (e ▸ hy), (he γ).1 ▸ q1Impl _, by
    rw [← hδ, (he δ).1]
    exact q1Impl _⟩).1 with h | h
  · rw [h, PlaceImpl.valuationEqWithZero]
  · exact h

end Arithmetic.FunctionFieldCurves.SkelParTheory
