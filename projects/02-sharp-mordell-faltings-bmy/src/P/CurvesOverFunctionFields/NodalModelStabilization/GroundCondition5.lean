import P.CurvesOverFunctionFields.NodalModelStabilization.Approx
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem groundCondition_16 : GroundCondition_12 := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  have oneMemPow := S.other β (S.rangeBoundIffOnePoint.mp hβ)
  refine ⟨fun hg => ?_, fun s s' hs hs' => ?_⟩
  · obtain ⟨y, hy⟩ := approx hC S S.rangeBound (fun δ => δ.2.aevalIff_4) fun _ => 2
    have y1Impl : ∀ δ ∈ S.rangeBound, δ.2.valuationIdentity (y δ.1) = 1 := fun δ hδ => by
      have p := δ.2.evalIdentity_6 hC.ratFunc_3
      rcases hy δ hδ with h | h
      · rwa [sub_eq_zero.mp h]
      · rw [← add_sub_cancel δ.2.aevalIff_4 (y δ.1), δ.2.valuationIdentityIdentity_9 hC (δ.2.aevalIffNeZero hC.ratFunc_3) (by omega), p]
    let y' : ∀ i, S.K i := fun i => if i = (S.topInProof β).1 then 0 else y i
    have y2 : ∀ δ ∈ S.rangeBound, δ.2.oneLeFinrank 0 (y' δ.1) ∧ δ.2.val (y' δ.1) = 0 := fun δ hδ => cIdentity_16 hC _ (by
      simp only [y', map_zero, sub_zero]
      split_ifs
      exacts [.inl rfl, .inr (y1Impl δ hδ).ge])
    have grpOver : ∀ δ, M.grpOver (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
      rw [EtaleCoordinates.grpOver, inv_one, one_smul, hV.redEqOne]
    obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) {(S.topInProof β).1} ∅ y'
      (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩)
      (fun γ hγ h1 h2 => S.other γ (S.rangeBoundIffOnePoint.mp hγ) (h2.trans h1.symm))
      (by
        rintro _ rfl
        rw [hg, Finset.sum_eq_zero fun δ _ => by rw [grpOver, δ.2.valuationIdentityIffExp hC.unfoldVAdd]]
        norm_num)
      (fun δ hδ => by
        rw [grpOver, grpOver, mul_one, mul_one, (y2 δ hδ).2, (y2 _ (S.topMemRangeBound.mpr hδ)).2]
        exact ⟨(y2 δ hδ).1, rfl⟩)
      fun δ _ h => .inl (if_pos (h.resolve_right (Finset.notMem_empty δ)))
    simp only [one_smul, mul_one] at a1 a2
    have a4Impl : β.2.valuationIdentity (M.red β.1 a) = 1 := by rw [(a1 _).2, show y' β.1 = y β.1 from if_neg oneMemPow.symm, y1Impl β hβ]
    refine ⟨a, fun x ⟨γ, h1, h2⟩ => ?_, (hV.redIff (a1 _).1).mpr fun h => ?_, a4Impl⟩
    · by_cases hγ : γ ∈ S.rangeBound
      exacts [a2 γ hγ x h2, a3 γ hγ (.inl h1) x h2]
    · rw [h, PlaceImpl.valuationEqWithZero] at a4Impl
      exact zero_ne_one a4Impl
  have small : ∀ r : Ω, r ≠ 0 → b.1 r < 1 → ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.topInProof β).1 g = b.1 r := by
    intro r tendstoGtAtTop r1
    obtain ⟨-, -, x1, x2Impl⟩ := K.coord L Ω F t hB X b S M hM β
    have powBoundInProof_2 := (iffUnfoldNegPos ((map_ne_zero (M.v (S.topInProof β).1)).mpr fun h => by simp [h] at x1)).mp (x2Impl hβ).1
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((map_ne_zero b.1).mpr tendstoGtAtTop)) powBoundInProof_2
    have mvPolynomialInProof : k ≠ 0 := by
      rintro rfl
      exact r1.not_gt (by simpa using hk)
    obtain ⟨ξ, rfl⟩ := hB.sIdentity_4 r (Nat.pos_of_ne_zero mvPolynomialInProof)
    rw [map_pow] at hk r1
    obtain ⟨d1, -, d3⟩ := (K.clear L Ω F t hB X b S M hM β).1 ξ
      ⟨(pow_lt_one_iff mvPolynomialInProof).mp r1, fun _ => lt_of_pow_lt_pow_left₀ k zero_le hk⟩
    exact ⟨_ ^ k, by rw [map_pow, d1, one_pow], by rw [map_pow, map_pow, d3 hβ]⟩
  obtain ⟨g, g1, g2⟩ : ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.topInProof β).1 g = b.1 (s' / s) := by
    rcases lt_trichotomy (b.1 (s' / s)) 1 with h | h | h
    · exact small _ (div_ne_zero hs' hs) h
    · exact ⟨1, map_one _, (map_one _).trans h.symm⟩
    · obtain ⟨g, g1, g2⟩ := small (s' / s)⁻¹ (inv_ne_zero (div_ne_zero hs' hs))
        (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
      exact ⟨g⁻¹, by rw [map_inv₀, g1, inv_one], by rw [map_inv₀, g2, map_inv₀, inv_inv]⟩
  exact ⟨s • g, by rw [hV.mulIdentity_27, g1, mul_one], by rw [hV.mulIdentity_27, g2, ← map_mul, mul_div_cancel₀ _ hs]⟩

end Arithmetic.FunctionFieldCurves.SkelParTheory
