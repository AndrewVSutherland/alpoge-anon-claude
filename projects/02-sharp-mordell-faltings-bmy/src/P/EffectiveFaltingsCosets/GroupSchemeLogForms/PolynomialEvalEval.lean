import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Hqhom
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.TrdegBound

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

namespace SubgroupOfCondition_3

open SubgroupOfCondition

variable {K : Ground} {A : AbelianVariety K} {r n : ℕ} {c : A.Charts (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : LogForms ρ} {G : ω.GroupLaw}
  {f : Additive (A.Point (algebraMap K Algebraic)) ≃+ G.Point Algebraic}

theorem isIrreducibleRange (P : A.Point (algebraMap K Algebraic)) : IsIrreducible (Set.range P.left) := by
  rw [← Set.image_univ]
  have h : IsIrreducible (Set.univ : Set (Spec (.of Algebraic))) := IrreducibleSpace.isIrreducible_univ _
  exact h.image _ P.left.continuous.continuousOn

noncomputable def polynomialEvalEval (abelianSetting : SpaceIsOpenCondition_5) (c : A.Charts (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    Set A.X.left :=
  open Classical in
  if h : ∃ m, p.IsHomogeneous m then Classical.choose ((abelianSetting K A r c).1 p _ (Classical.choose_spec h)) else ∅

theorem isClosedInProof_19 (abelianSetting : SpaceIsOpenCondition_5) (c : A.Charts (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    IsClosed (polynomialEvalEval abelianSetting c p) := by
  unfold polynomialEvalEval
  split_ifs with h
  · exact (Classical.choose_spec ((abelianSetting K A r c).1 p _ (Classical.choose_spec h))).1
  · exact isClosed_empty

theorem rangeIffAeval_3 (abelianSetting : SpaceIsOpenCondition_5) {p : MvPolynomial (Fin (r + 1)) K} (hp : ∃ m, p.IsHomogeneous m)
    {P : A.Point (algebraMap K Algebraic)} {y} (hy : c.EtaleCoordinates_2 P y) :
    Set.range P.left ⊆ polynomialEvalEval abelianSetting c p ↔ aeval y p = 0 := by
  unfold polynomialEvalEval
  rw [dif_pos hp]
  exact (Classical.choose_spec ((abelianSetting K A r c).1 p _ (Classical.choose_spec hp))).2 P y hy

theorem existsTopBound (cut : GroundAbelianVarietyCondition_2) (abelianSetting : SpaceIsOpenCondition_5) (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).SrcCompatAevalIffTgtData x ↔ c.EtaleCoordinates_2 P x) {n' : ℕ} (σ : Fin n' → MvPolynomial (Fin (r + 1)) K)
    {W : Set A.X.left} (hW : IsClosed W) (etaleCoordinatesAeval : ∀ P y, c.EtaleCoordinates_2 P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W)
    (hWcImpl : ∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ)
    (S : Set (MvPolynomial (Fin (r + 1)) K)) (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (isIntegralInProof_185 : MvPolynomialIsHomogeneousCondition_28 ρ S Algebraic)
    (hValueNonneg_75 : ∀ y : Fin (r + 1) → Algebraic, AevalConditionAevalCondition_2 ρ S y → ∀ i, aeval y (σ i) = 0) :
    ∃ S' : Set (MvPolynomial (Fin (r + 1)) K), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ MvPolynomialIsHomogeneousCondition_28 ρ S' Algebraic ∧
      (∀ y : Fin (r + 1) → Algebraic, AevalConditionAevalCondition_2 ρ S y → AevalConditionAevalCondition_2 ρ S' y) ∧
      (∃ y : Fin (r + 1) → Algebraic, AevalConditionAevalCondition_2 ρ S' y ∧ ¬ AevalConditionAevalCondition_2 ρ S y) ∧
      ∃ y : Fin (r + 1) → Algebraic, AevalCondition_5 ρ y ∧ ¬ AevalConditionAevalCondition_2 ρ S' y := by
  have hdenseImpl := (abelianSetting K A r c).2
  have hcoImpl := etaleCoordinatesIffAevalCondition hρ hΛ hf
  set Y := ⋂ p ∈ S, polynomialEvalEval abelianSetting c p with hAlgebraMapEqAeval
  have hLocGt : IsClosed Y := isClosed_biInter fun p _ => isClosedInProof_19 abelianSetting c p
  have hRangeIffAeval : ∀ P y, c.EtaleCoordinates_2 P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0) := by
    intro P y hy
    simp only [hAlgebraMapEqAeval, Set.subset_iInter_iff]
    exact forall₂_congr fun p hp => rangeIffAeval_3 abelianSetting (hS p hp) hy
  have hon : ∀ P y, c.EtaleCoordinates_2 P y → Set.range P.left ⊆ Y → AevalConditionAevalCondition_2 ρ S y := fun P y hy hPY =>
    ⟨(hcoImpl y).1 ⟨P, hy⟩, (hRangeIffAeval P y hy).1 hPY⟩
  have hYW : Y ⊆ W := hdenseImpl Y W hLocGt hW fun P hPY => by
    obtain ⟨y, hy⟩ := factorialBound_3 hf P
    exact etaleCoordinatesAeval P y hy (hValueNonneg_75 y (hon P y hy hPY))
  have hBallMembership_6 : IsIrreducible Y := by
    refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.2 fun C₁ C₂ hC₁ hC₂ hsub => ?_⟩
    · obtain ⟨y, hy⟩ := isIntegralInProof_185.1
      obtain ⟨P, hP⟩ := (hcoImpl y).2 hy.1
      obtain ⟨x, hx⟩ := (isIrreducibleRange P).nonempty
      exact ⟨x, (hRangeIffAeval P y hP).2 hy.2 hx⟩
    obtain ⟨a₁, τ₁, hτ₁, h₁⟩ := cut K A r c C₁ hC₁
    obtain ⟨a₂, τ₂, hτ₂, h₂⟩ := cut K A r c C₂ hC₂
    have hprodImpl : ∀ j l, ∀ y : Fin (r + 1) → Algebraic, AevalConditionAevalCondition_2 ρ S y → aeval y (τ₁ j * τ₂ l) = 0 := by
      intro j l y hy
      obtain ⟨P, hP⟩ := (hcoImpl y).2 hy.1
      rcases isPreirreducible_iff_isClosed_union_isClosed.1 (isIrreducibleRange P).isPreirreducible C₁ C₂ hC₁ hC₂
        (((hRangeIffAeval P y hP).2 hy.2).trans hsub) with h | h
      · rw [map_mul, (h₁ P y hP).1 h j, zero_mul]
      · rw [map_mul, (h₂ P y hP).1 h l, mul_zero]
    have key : (∀ j, ∀ y : Fin (r + 1) → Algebraic, AevalConditionAevalCondition_2 ρ S y → aeval y (τ₁ j) = 0) ∨
        ∀ l, ∀ y : Fin (r + 1) → Algebraic, AevalConditionAevalCondition_2 ρ S y → aeval y (τ₂ l) = 0 := by
      by_contra hno
      push_neg at hno
      obtain ⟨⟨j, y, hy, hj⟩, ⟨l, y', hy', hl⟩⟩ := hno
      obtain ⟨d₁, hd₁⟩ := hτ₁ j
      obtain ⟨d₂, hd₂⟩ := hτ₂ l
      rcases isIntegralInProof_185.2 _ _ _ _ hd₁ hd₂ (hprodImpl j l) with h | h
      · exact hj (h y hy)
      · exact hl (h y' hy')
    rcases key with h | h
    · refine .inl (hdenseImpl Y C₁ hLocGt hC₁ fun P hPY => ?_)
      obtain ⟨y, hy⟩ := factorialBound_3 hf P
      exact (h₁ P y hy).2 fun j => h j y (hon P y hy hPY)
    · refine .inr (hdenseImpl Y C₂ hLocGt hC₂ fun P hPY => ?_)
      obtain ⟨y, hy⟩ := factorialBound_3 hf P
      exact (h₂ P y hy).2 fun l => h l y (hon P y hy hPY)
  obtain ⟨Y', hHYHX, hAlgebraMapIdentity_103, hUnionEqBy_2, hIsIrreducible_2⟩ := hWcImpl Y hYW hLocGt hBallMembership_6
  obtain ⟨a, τ, hτ, hY'⟩ := cut K A r c Y' hHYHX
  have hRangeIdentity_52 : ∀ P y, c.EtaleCoordinates_2 P y → (Set.range P.left ⊆ Y' ↔ ∀ p ∈ Set.range τ, aeval y p = 0) :=
    fun P y hy => (hY' P y hy).trans (Set.forall_mem_range (p := fun p => aeval y p = 0)).symm
  refine ⟨Set.range τ, (Set.forall_mem_range (p := fun p : MvPolynomial (Fin (r + 1)) K => ∃ m, p.IsHomogeneous m)).2 fun i => hτ i, algebraicInProof_2 abelianSetting hρ hΛ hf hHYHX hAlgebraMapIdentity_103 _ hRangeIdentity_52,
    fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := (hcoImpl y).2 hy.1
    exact ⟨hy.1, (hRangeIdentity_52 P y hP).1 (((hRangeIffAeval P y hP).2 hy.2).trans hUnionEqBy_2.1)⟩
  · by_contra hno
    push_neg at hno
    refine hUnionEqBy_2.2 (hdenseImpl Y' Y hHYHX hLocGt fun P hP => ?_)
    obtain ⟨y, hy⟩ := factorialBound_3 hf P
    exact (hRangeIffAeval P y hy).2 (hno y ⟨(hcoImpl y).1 ⟨P, hy⟩, (hRangeIdentity_52 P y hy).1 hP⟩).2
  · by_contra hno
    push_neg at hno
    refine hIsIrreducible_2 (Set.eq_univ_of_univ_subset (hdenseImpl _ Y' isClosed_univ hHYHX fun P _ => ?_))
    obtain ⟨y, hy⟩ := factorialBound_3 hf P
    exact (hRangeIdentity_52 P y hy).2 (hno y ((hcoImpl y).1 ⟨P, hy⟩)).2

end SubgroupOfCondition_3

open SubgroupOfCondition_2 SubgroupOfCondition SubgroupOfCondition_3 in
theorem univFilter_32 : SubgroupOfCondition_3 := by
  intro aevalAevalInProof cut presentation abelianSetting formsMvPolynomial elimInProof_3 K _ A r c n' σ e hσ W hW etaleCoordinatesAeval hWcImpl ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvPolynomialIffEtaleCoordinates aevalAevalInProof presentation c
  have hirr := algebraicInProof abelianSetting hρ hΛ hf
  obtain ⟨FractionRingMvPolynomialCarrier, _, _, o, ξ, applyNonneg_2, aevalInProof_92, hadj, hξ⟩ := ncardEqAlgebraMap (E := Algebraic) hρ hirr
  have mvPolynomialInProof_1029 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic, AevalCondition_5 ρ y → aeval y q = 0) :=
    fun q m hq => aevalEqZero_10 hρ hirr applyNonneg_2 hξ hq
  have hgen := formsInProof_4 (ω := ω) hρ hΛ applyNonneg_2 aevalInProof_92 hadj mvPolynomialInProof_1029
  have hcoImpl := etaleCoordinatesIffAevalCondition hρ hΛ hf
  have hEqInvOfMulEqOneLeftIdentity : Homogeneous σ := fun i => ⟨e, hσ i⟩
  have aevalInProof_87 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hIsUnitEqBy : Set.univ ⊆ W := (abelianSetting K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := factorialBound_3 hf P
      exact etaleCoordinatesAeval P y hy fun i => (mvPolynomialInProof_1029 (σ i) e (hσ i)).1 (hno i) y ((hcoImpl y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := hWcImpl Set.univ hIsUnitEqBy isClosed_univ (isIrreducibleUniv A)
    exact hY'.2 (Set.subset_univ _)
  have hSpanIdentity_7 := formsMvPolynomial K r (Fin n) ρ hρ ω G span closed FractionRingMvPolynomialCarrier o ξ hgen hΛ (Fin n') σ hEqInvOfMulEqOneLeftIdentity aevalInProof_87
  have hResize : ω.AevalTrdegCondition FractionRingMvPolynomialCarrier σ := fun L _ _ b x hx aevalInProof_84 =>
    trdegBound (E := Algebraic) hρ hirr aevalInProof_92 hξ mvPolynomialInProof_1029 σ hEqInvOfMulEqOneLeftIdentity
      (fun S hS isIntegralInProof_185 hValueNonneg_75 => existsTopBound cut abelianSetting hρ hΛ hf σ hW etaleCoordinatesAeval hWcImpl S hS isIntegralInProof_185 hValueNonneg_75) L b x hx.2.1 hx.2.2 aevalInProof_84
  obtain ⟨q, m, A₀, B₀, hq, hAevalIdentity_21, h⟩ :=
    elimInProof_3 K r (Fin n) ρ hρ ω G span closed FractionRingMvPolynomialCarrier o ξ hgen (Fin n') σ e hσ hResize hSpanIdentity_7 ε hε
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
