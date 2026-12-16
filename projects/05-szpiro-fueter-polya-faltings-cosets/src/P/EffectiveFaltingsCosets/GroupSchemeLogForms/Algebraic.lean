import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MvPolynomialIsHomogeneousCondition

namespace AbelianSetting

namespace SubgroupOfCondition

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent

variable {K : Ground} {A : AbelianVariety K} {r n : ℕ} {c : A.Charts (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : LogForms ρ} {G : ω.GroupLaw}
  {f : Additive (A.Point (algebraMap K Algebraic)) ≃+ G.Point Algebraic}

theorem etaleCoordinatesIffAevalCondition (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).SrcCompatAevalIffTgtData x ↔ c.EtaleCoordinates_2 P x) (y : Fin (r + 1) → Algebraic) :
    (∃ P, c.EtaleCoordinates_2 P y) ↔ AevalCondition_5 ρ y := by
  constructor
  · rintro ⟨P, hP⟩
    have h := (hf P y).2 hP
    exact ⟨LogForms.Point.SrcCompatAevalIffTgtData.lamNeZero h, LogForms.Point.SrcCompatAevalIffTgtData.aevalIffEval hρ h⟩
  · rintro ⟨hy, hSubmoduleEqBy⟩
    obtain ⟨o, ho⟩ := Function.ne_iff.1 hy
    obtain ⟨Q, hQ⟩ := LogForms.Point.existsPoint (ω := ω) hρ hSubmoduleEqBy ⟨o, hΛ o, ho⟩
    refine ⟨(f.symm Q).toMul, (hf _ y).1 ?_⟩
    have e : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
    rw [e]
    exact hQ

theorem factorialBound_3 (hf : ∀ P x, (f (.ofMul P)).SrcCompatAevalIffTgtData x ↔ c.EtaleCoordinates_2 P x)
    (P : A.Point (algebraMap K Algebraic)) : ∃ y, c.EtaleCoordinates_2 P y :=
  ⟨_, (hf P _).1 (LogForms.Point.repInProof (f (.ofMul P)))⟩

theorem algebraicInProof_2 (abelianSetting : SpaceIsOpenCondition_5) (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).SrcCompatAevalIffTgtData x ↔ c.EtaleCoordinates_2 P x) {Y : Set A.X.left} (hY : IsClosed Y)
    (hBallMembership_6 : IsIrreducible Y) (S : Set (MvPolynomial (Fin (r + 1)) K))
    (hRangeIffAeval : ∀ P y, c.EtaleCoordinates_2 P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0)) :
    MvPolynomialIsHomogeneousCondition_28 ρ S Algebraic := by
  obtain ⟨hzeroImpl, hdenseImpl⟩ := abelianSetting K A r c
  have hptImpl : ∀ y : Fin (r + 1) → Algebraic, AevalConditionAevalCondition_2 ρ S y → ∃ P, c.EtaleCoordinates_2 P y ∧ Set.range P.left ⊆ Y := by
    intro y hy
    obtain ⟨P, hP⟩ := (etaleCoordinatesIffAevalCondition hρ hΛ hf y).2 hy.1
    exact ⟨P, hP, (hRangeIffAeval P y hP).2 hy.2⟩
  refine ⟨?_, fun p q a b hp hq hpq => ?_⟩
  · by_contra hno
    push_neg at hno
    obtain ⟨x, hx⟩ := hBallMembership_6.nonempty
    have := hdenseImpl Y ∅ hY isClosed_empty fun P hP => by
      obtain ⟨y, hy⟩ := factorialBound_3 hf P
      exact absurd ⟨(etaleCoordinatesIffAevalCondition hρ hΛ hf y).1 ⟨P, hy⟩, (hRangeIffAeval P y hy).1 hP⟩ (hno y)
    exact this hx
  · obtain ⟨MvPolynomialAevalCondition_8, hZp, hp'⟩ := hzeroImpl p a hp
    obtain ⟨addSubgroupInProof_12, hAevalIdentity_10, hq'⟩ := hzeroImpl q b hq
    have hsub : Y ⊆ MvPolynomialAevalCondition_8 ∪ addSubgroupInProof_12 := hdenseImpl Y _ hY (hZp.union hAevalIdentity_10) fun P hP => by
      obtain ⟨y, hy⟩ := factorialBound_3 hf P
      have h0 := hpq y ⟨(etaleCoordinatesIffAevalCondition hρ hΛ hf y).1 ⟨P, hy⟩, (hRangeIffAeval P y hy).1 hP⟩
      rw [map_mul] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact ((hp' P y hy).2 h).trans Set.subset_union_left
      · exact ((hq' P y hy).2 h).trans Set.subset_union_right
    rcases isPreirreducible_iff_isClosed_union_isClosed.1 hBallMembership_6.isPreirreducible MvPolynomialAevalCondition_8 addSubgroupInProof_12 hZp hAevalIdentity_10 hsub with h | h
    · refine .inl fun y hy => ?_
      obtain ⟨P, hP, hPY⟩ := hptImpl y hy
      exact (hp' P y hP).1 (hPY.trans h)
    · refine .inr fun y hy => ?_
      obtain ⟨P, hP, hPY⟩ := hptImpl y hy
      exact (hq' P y hP).1 (hPY.trans h)

theorem isIrreducibleUniv (A : AbelianVariety K) : IsIrreducible (Set.univ : Set A.X.left) := by
  haveI := A.integral
  haveI := GeometricallyIrreducible.irreducibleSpace_of_subsingleton A.X.hom
  exact IrreducibleSpace.isIrreducible_univ _

theorem algebraicInProof (abelianSetting : SpaceIsOpenCondition_5) (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).SrcCompatAevalIffTgtData x ↔ c.EtaleCoordinates_2 P x) : MvPolynomialIsHomogeneousCondition_28 ρ ∅ Algebraic :=
  algebraicInProof_2 abelianSetting hρ hΛ hf isClosed_univ (isIrreducibleUniv A) ∅ fun _ _ _ => by simp

end SubgroupOfCondition

end AbelianSetting
