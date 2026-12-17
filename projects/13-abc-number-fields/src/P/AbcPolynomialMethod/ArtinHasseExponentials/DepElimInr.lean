import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory

theorem depElimInr_3 : PrimeDepCondition_29 := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ
  have hR : AddCommMonoidData fun (m : ℕ) (w : elimInr dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (rangeLePow_5 D β.1.2), hw.2⟩) (F.prodMemDep_2 hR _ fun i _ => ?_)
  obtain ⟨g, -, hg⟩ := toRingHomIdentity hc.zero (β.1.2 + 1) (-wittVector_28 p i ξ) (n β i)
  rw [hg]
  refine aevalMemAdjoin (fun s => ?_) g
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.comapLinearMap β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
