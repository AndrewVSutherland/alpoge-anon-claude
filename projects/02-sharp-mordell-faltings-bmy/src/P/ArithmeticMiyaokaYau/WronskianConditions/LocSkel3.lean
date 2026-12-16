import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem locSkel_4 : GenConditionCondition_6 := by
  intro T h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS n
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have sk := T.loc.skel L S
  have key : 2 ≤ n → ∀ y ∈ S.mvPowerSeries_2 n 0, ∃ s ∈ tailGt X b.1 n, ∀ β : S.endInProof, β.2.oneLeFinrank 0 (y β.1 * S.gen β ^ (n : ℤ)) ∧
      ∃ u, u ≠ 0 ∧ β.2.valuationIdentity u = 0 ∧ (β ∈ S.rangeBound → β.2.val u = 1) ∧ idealIdentity_6 X M n β s = y β.1 * S.gen β ^ (n : ℤ) * u :=
    fun hn y hy => by
    obtain ⟨q, q1Impl, q2Impl, rfl⟩ := T.evalEqPow.form.gEqInl L Ω F t₀ hB hg X b S M hM hS n (by omega) y hy
    refine ⟨q, ⟨q1Impl, q2Impl⟩, fun β => ⟨?_, ?_⟩⟩
    · have := β.2.algebraMapInProof_3 hC.unfoldVAdd ((hC.placeCondition _ _ _ _).mp (((sk.2.2.2.2.2.1 n 0 _ fun _ _ => rfl).mp hy).1 β.1) β.2)
        (.inr (β.2.valuationIdentityIdentity hC.unfoldVAdd (sk.2.2.1 β).1 n).ge)
      refine β.2.leTransInProof (le_of_eq ?_) this
      simp [(sk.2.2.1 β).2, mul_add]
    · obtain ⟨u, u0, u1, primrecGtUnpair, wittVector⟩ := (T.evalEqPow.form.redInProof L Ω F t₀ hB X b S M hM.pre β n q).2.2.2
      rw [(T.evalEqPow.form.sSupInProof L Ω F t₀ hB X b S M hM.pre n (by omega) q q1Impl).2, Finset.sup_le_iff] at q2Impl
      exact ⟨u, u0, u1, primrecGtUnpair, by rw [idealIdentity_6, ← zpow_natCast, wittVector (q2Impl _ (Finset.mem_univ _))]⟩
  have zModMatrix := fun (β : S.endInProof) {a a'} => β.2.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (a := a) (b := a')
  refine ⟨fun hn γ => ?_, fun hn E e1 e2 l => ?_, fun hn γ hγ => ?_⟩
  · obtain ⟨y, y1Impl, y2⟩ := h3 L S γ n hS (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y y1Impl
    obtain ⟨g, u, u0, u1, -, e⟩ := s2 γ
    refine ⟨s, s1, ?_⟩
    rw [e, zModMatrix γ g (.inr u1.ge)]
    exact mul_ne_zero y2 ((γ.2.valuationIdentityIff_2 hC u0 (.inr u1.ge)).mpr u1)
  · obtain ⟨y, y1Impl, y2⟩ := h1 L S E n l hS e1 e2 (by omega)
    obtain ⟨s, s1, s2⟩ := key hn y y1Impl
    refine ⟨s, s1, fun β h => ?_⟩
    obtain ⟨g, u, -, u1, primrecGtUnpair, e⟩ := s2 β
    rw [e, zModMatrix β g (.inr u1.ge), primrecGtUnpair (Finset.mem_filter.mp (e1 h)).1, mul_one, y2 β h]
  · obtain ⟨y, y1Impl, y2, hRLeY⟩ := (h2 L S γ n hγ).2 (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y y1Impl
    refine ⟨s, s1, ?_, fun β h h' => ?_⟩
    · obtain ⟨-, u, u0, u1, -, e⟩ := s2 γ
      rw [e, hC.unfoldVAdd _ _ _ _ _ (fun h => by simp only [h, PlaceImpl.valuationEqWithZero, zero_ne_one] at y2) u0, y2, u1, add_zero]
    · obtain ⟨-, u, -, u1, -, e⟩ := s2 β
      rw [e]
      exact β.2.leTransInProof (by omega) (β.2.algebraMapInProof_3 hC.unfoldVAdd (hRLeY β h h') (.inr u1.ge))

end Arithmetic.Parshin.Loc
