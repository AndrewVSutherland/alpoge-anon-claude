import P.NumberFieldHouses.SlopeTwoReduction.PrimeMvPolynomialCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private lemma finsuppIdentity_5 (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : elimInr (fun _ : ι => n) → elimInr (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p ω' (a.mapDomain e) = c * asIdealEqP p ω a := by
  unfold asIdealEqP
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [natDegreeBound, he, hω, nsmul_eq_mul]
  ring

private lemma bEqMapDomain {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem memRestrictSupportIffFinsupp : PrimeSubmoduleDepCondition_2 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := bEqMapDomain _ G hd
    have h : asIdealEqP p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (finsuppIdentity_5 p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := bEqMapDomain _ G hd
    have h : γ ≤ asIdealEqP p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (finsuppIdentity_5 p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
