import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace trdegCentre

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem comapIffValuation_28 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a : E) :
    (O.comap φ).valuation a = 1 ↔ O.valuation (φ a) = 1 := by
  have h1 := comapIffValuation_11 φ O a 1
  have h2 := comapIffValuation_11 φ O 1 a
  simp only [map_one] at h1 h2
  constructor
  · intro h
    exact le_antisymm (h1.1 h.le) (h2.1 h.ge)
  · intro h
    exact le_antisymm (h1.2 h.le) (h2.2 h.ge)

end trdegCentre

theorem trdegCentre : ArithmeticCondition_396 := by
  intro baseFieldInProof_4 trdeg centre explicitInequalities_2 finiteSupport restriction refine cellsInProof_3 arithmeticCondition_46
  rintro L K _ _ _ _ X E hX ⟨Y₀⟩
  classical
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨p, hp⟩ := trdeg L E ⟨Y₀⟩
  obtain ⟨T, hMultiset, hT⟩ := arithmeticCondition_46 L K X E Y₀ n p hn hp hX
  have hS : {O : ValuationSubring K | LocalRingCondition X O ∧ ∃ a ∈ T, O.valuation a ≠ 1}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet fun a ha =>
      finiteSupport L K X a fun h0 => hMultiset (h0 ▸ ha)) ?_
    rintro O ⟨hO, a, ha, hvImpl⟩
    exact Set.mem_biUnion (x := a) ha ⟨hO, hvImpl⟩
  let valuationSubringValuation : ValuationSubring K → Fin (p - 1) → E := fun O =>
    if h : IsDivisorial L p (O.comap (algebraMap E K)) then Classical.choose h.2.2 else 0
  have hzf : ∀ O, IsDivisorial L p (O.comap (algebraMap E K)) →
      LinearIndependentCondition L (O.comap (algebraMap E K)) (valuationSubringValuation O) := by
    intro O h
    have hs := (Classical.choose_spec h.2.2).2
    have he : valuationSubringValuation O = Classical.choose h.2.2 := by simp only [valuationSubringValuation, h, dite_true]
    rw [he]
    exact hs
  let ExpCondition_3 : Finset E := hS.toFinset.biUnion fun O => Finset.univ.image (valuationSubringValuation O)
  obtain ⟨Y₁, hExpCondition_2, hCoeffMemExpBound_2⟩ := refine L E Y₀ ExpCondition_3
  obtain ⟨Y, hY, hBaseField⟩ := baseFieldInProof_4 L E Y₁
  refine ⟨Y, hY, fun O hO => ?_⟩
  by_cases htop : O.comap (algebraMap E K) = ⊤
  · exact Or.inl htop
  right
  have hdivImpl := explicitInequalities_2 L K X n O hn hX hO
  have hL : ∀ a : L, algebraMap L E a ∈ O.comap (algebraMap E K) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hdivImpl.1 a
  obtain ⟨b, q, -, hq⟩ := centre L E Y (O.comap (algebraMap E K)) hL
  have hchart : ∀ a ∈ Y.chartImpl b, a ∈ O.comap (algebraMap E K) := fun a ha =>
    hq (aMemLocalRing q ha)
  obtain ⟨b₁, hb₁⟩ := hBaseField b
  by_cases hgen : ∀ a ∈ T, O.valuation a = 1
  ·
    obtain ⟨hx, σ, transcendentalAlgebraMap_9⟩ := hT O hO hgen
    obtain ⟨b₀, hb₀⟩ := hExpCondition_2 b₁
    have hunit : ∀ i, (O.comap (algebraMap E K)).valuation (Y₀.x i) = 1 := fun i =>
      (trdegCentre.comapIffValuation_28 (algebraMap E K) O (Y₀.x i)).2 (hx i)
    refine cellsInProof_3 L E Y p b _ (fun i => Y₀.x (σ i)) hp hY htop hchart ?_ ?_
    · intro P hP
      rw [trdegCentre.comapIffValuation_28, ← MvPolynomial.aeval_algebraMap_apply]
      exact transcendentalAlgebraMap_9 P hP
    · intro i
      refine ⟨Y₀.x (σ i) / Y₀.x b₀, hb₁ (hb₀ (chartMembership_2 Y₀ b₀ _)), Y₀.x 0 / Y₀.x b₀,
        hb₁ (hb₀ (chartMembership_2 Y₀ b₀ _)), ?_, ?_⟩
      · rw [map_div₀, hunit 0, hunit b₀, div_one]
      · have := Y₀.x_ne b₀
        rw [Y₀.x_zero]
        field_simp
  ·
    simp only [not_forall] at hgen
    obtain ⟨a, ha, hva⟩ := hgen
    have hordBound : O ∈ {O : ValuationSubring K | LocalRingCondition X O ∧ ∃ a ∈ T, O.valuation a ≠ 1} :=
      ⟨hO, a, ha, hva⟩
    have transcendentalAlgebraMap_9 := hzf O (restriction L K E n p O hn hp hdivImpl htop)
    refine cellsInProof_3 L E Y p b _ (valuationSubringValuation O) hp hY htop hchart transcendentalAlgebraMap_9 fun i => ?_
    have hmem : valuationSubringValuation O i ∈ ExpCondition_3 := Finset.mem_biUnion.2
      ⟨O, hS.mem_toFinset.2 hordBound, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hunit : (O.comap (algebraMap E K)).valuation (valuationSubringValuation O i) = 1 := by
      have := transcendentalAlgebraMap_9 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      rwa [MvPolynomial.aeval_X] at this
    rcases hCoeffMemExpBound_2 b₁ _ hmem with h | h
    · exact ⟨valuationSubringValuation O i, hb₁ h, 1, one_mem _, map_one _, (div_one _).symm⟩
    · refine ⟨1, one_mem _, (valuationSubringValuation O i)⁻¹, hb₁ h, ?_, ?_⟩
      · rw [map_inv₀, hunit, inv_one]
      · rw [one_div, inv_inv]

end Arithmetic.GeneralTypeModels
