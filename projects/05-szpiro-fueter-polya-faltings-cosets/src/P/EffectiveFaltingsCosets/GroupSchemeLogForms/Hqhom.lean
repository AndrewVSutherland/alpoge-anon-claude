import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Algebraic
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalEqZero
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalEqZero2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.PowEqZeroIffMemSpanSingleton

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

namespace SubgroupOfCondition

variable {K : Ground} {A : AbelianVariety K} {r n : ℕ} {c : A.Charts (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : LogForms ρ} {G : ω.GroupLaw}
  {f : Additive (A.Point (algebraMap K Algebraic)) ≃+ G.Point Algebraic}

theorem formsInProof_4 (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅) {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [Algebra K FractionRingMvPolynomialCarrier]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → FractionRingMvPolynomialCarrier} (applyNonneg_2 : ξ o = 1) (aevalInProof_92 : ∀ i, aeval ξ (ρ i) = 0)
    (hadj : IntermediateField.adjoin K (Set.range ξ) = ⊤)
    (mvPolynomialInProof_1029 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic, AevalCondition_5 ρ y → aeval y q = 0)) :
    ω.IntermediateFieldAdjoinCondition_4 o ξ := by
  refine ⟨⟨hΛ o, applyNonneg_2, aevalInProof_92⟩, hadj, fun L _ _ P q m hq h0 => ?_⟩
  obtain ⟨o', x, hx, hPx⟩ := LogForms.Point.existsPointSmul hρ P
  have hxq : aeval x q = 0 := by
    refine aevalEqZero_17 (E := Algebraic) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      refine (mvPolynomialInProof_1029 q m hq).1 h0 y ⟨fun h => ?_, fun i => hy _ (.inl ⟨i, rfl⟩)⟩
      simp [h] at hyo
  obtain ⟨u, -, hu⟩ := hPx.existsAlgebraMapRange (LogForms.Point.repInProof P)
  rw [hu, aevalEqAlgebraMap_2 hq, hxq, mul_zero]

end SubgroupOfCondition

open SubgroupOfCondition_2 SubgroupOfCondition in
theorem hqhomInProof : SubgroupOfCondition := by
  intro aevalAevalInProof presentation abelianSetting formsMvPolynomial elimInProof_3 K _ A r c s e hs hNeInProof hred ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvPolynomialIffEtaleCoordinates aevalAevalInProof presentation c
  have hirr := algebraicInProof abelianSetting hρ hΛ hf
  obtain ⟨FractionRingMvPolynomialCarrier, _, _, o, ξ, applyNonneg_2, aevalInProof_92, hadj, hξ⟩ := ncardEqAlgebraMap (E := Algebraic) hρ hirr
  have mvPolynomialInProof_1029 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic, AevalCondition_5 ρ y → aeval y q = 0) :=
    fun q m hq => aevalEqZero_10 hρ hirr applyNonneg_2 hξ hq
  have hgen := formsInProof_4 (ω := ω) hρ hΛ applyNonneg_2 aevalInProof_92 hadj mvPolynomialInProof_1029
  have hcoImpl := etaleCoordinatesIffAevalCondition hρ hΛ hf
  have hEvalDistinct_6 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := hNeInProof
    exact fun h => hsy ((mvPolynomialInProof_1029 s e hs).1 h y ((hcoImpl y).1 ⟨P, hy⟩))
  have hCompInProof_13 : ω.MatrixIsSymmHermiteHermiteData ξ s := fun b _ hb => ringHomGtMvPolynomial_2 hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := hred g m hg (fun P y hy hsy => hgs y ((hcoImpl y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy hyjImpl => by obtain ⟨P, hP⟩ := (hcoImpl y).2 hy; exact ht P y hP hyjImpl⟩
  have hSpanIdentity_7 := formsMvPolynomial K r (Fin n) ρ hρ ω G span closed FractionRingMvPolynomialCarrier o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), hEvalDistinct_6⟩
  obtain ⟨q, m, A₀, B₀, hq, hAevalIdentity_21, h⟩ := elimInProof_3 K r (Fin n) ρ hρ ω G span closed FractionRingMvPolynomialCarrier o ξ hgen s e hs hCompInProof_13 hSpanIdentity_7 ε hε
  obtain ⟨Z, hZImpl, hAevalIdentity_10⟩ := (abelianSetting K A r c).1 q m hq
  refine ⟨Z, B₀, hZImpl, fun hZu => hAevalIdentity_21 ((mvPolynomialInProof_1029 q m hq).2 fun y hy => ?_), fun F _ hKLeF P z hz => ?_⟩
  · obtain ⟨P, hP⟩ := (hcoImpl y).2 hy
    exact (hAevalIdentity_10 P y hP).1 (hZu ▸ Set.subset_univ _)
  letI : Algebra K F := (IntermediateField.inclusion hKLeF).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨preimageImpl f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_preimageImpl, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_preimageImpl f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (hAevalIdentity_10 _ _ ((hf _ _).1 (LogForms.Point.repInProof _))).2 (hPb ())
  · rw [valueEqZero_145 hΛ, mul_zero, add_zero] at hz'
    exact .inr hz'

end AbelianSetting
