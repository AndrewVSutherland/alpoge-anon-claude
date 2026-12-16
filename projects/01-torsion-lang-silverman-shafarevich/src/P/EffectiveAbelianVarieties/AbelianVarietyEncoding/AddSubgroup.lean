import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.InjOnDistinct
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.FieldBGt

namespace ExplicitAbelianVarieties.AckCondition

open GaloisIsCommMonObjOfIsProperOfTheory NumberField Module

theorem MatrixCondition_6.addSubgroupInProof_10 {β n S : ℕ} (s : MatrixCondition_6 β n S) : BoundedDegreeImpl β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  have key (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (hd : finrank ℚ K ≤ min β n) (metricStrictBound : (discr K).natAbs ≤ n)
      (good : DimCondition_2 β n A) (F : AlgebraicNumbersChartOpensComplex A e (dim A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (algebraMapAlgebraicNumbers K).1
    have ⟨_, hE, inv⟩ := s.singleEqMul_2 K A e _ F d₁ good.1 ⟨d₃, metricStrictBound⟩ good.2 χ hχ
    show ∃ X, F.ChartMvPolynomialChartAtSourceData X ∧ _ from (F.spaceNeZero hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.mulIdentity_79 (framesInProof β (factorialInProof_12 β S).factorial) K A e _ F d₁ good.1 ⟨d₃, metricStrictBound⟩ good.2 _
        (framesInProof (dim A) (factorialInProof_12 β S).factorial) X (by unfold framesInProof denseInProof; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mulLeMulPowLePowLeftLe (by positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.singleEqMul_2, fun K _ A hd metricStrictBound good => ?_, fun K _ A hn hd metricStrictBound good => ?_, s.injOnDistinct⟩
  all_goals
    obtain ⟨F⟩ := ((algebraMapAlgebraicNumbers K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd metricStrictBound good F
  · unfold factorialInProof_59
    exact cover.logHeightBound_24 algebraMapAlgebraicNumbers linearUnit good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ := existsComputableNumberField algebraMapAlgebraicNumbers linearUnit lowInfinitePlace keyIntermediateField cover good.1 hn
      (le_min_iff.1 hd).2 ((numberFieldDiscrDivisibility K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans metricStrictBound)) ⟨le_rfl, good.2⟩ c₀ h low rfl rfl
    simp only [factorialInProof_22]
    exact ⟨m, C, p, q, u⟩

theorem factorialDivisibility_3 (b S : ℕ) : 9 ∣ (factorialInProof_12 b S).factorial := by
  unfold factorialInProof_12 factorialInProof_43 factorialInProof_42
  generalize factorialInProof_30 _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem addSubgroupInProof_18 : BoundedDegreeCondition_9 := fun e _ h _ _ _ p =>
  (submoduleMvPolynomial_4 (mulNeZeroTwoNeZeroGt h) (factorialDivisibility_2 e) p).addSubgroupInProof_10

end ExplicitAbelianVarieties.AckCondition
