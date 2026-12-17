import P.CanonicalClassInequality.WeightedNodeInequality.AddMemSupHG
import P.CanonicalClassInequality.NodeLengthInequality.RangeBoundTopConditionBoth
import P.CanonicalClassInequality.NodeLengthInequality.ExistsSubringClosure
import P.CanonicalClassInequality.NodeLengthInequality.Submodule4

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

open LamFramesCondition (idealIdentity_3)

namespace SubmoduleLiftCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}
  {P : Finset S.endInProof} {t : Ω} {b : FieldPointAbsoluteValueStrictData L t} {ε : F} {β : S.endInProof} {V : ValuationSubring F}

theorem idealIdentityEqOne_2 (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (hP : P ⊆ S.rangeBound) (hε : ε = 1 ∨ ε = -1) (β : S.endInProof) :
    M.v β.1 (idealIdentity_3 M P ε β) = 1 := by
  unfold idealIdentity_3
  split_ifs with h
  exacts [RangeBoundTopCondition.parEqOne_2 hM (RangeBoundTopCondition.rangeBoundMembership_2 hP h) hε, map_one _]

theorem matrixLogEqOne (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (β : S.endInProof) : M.v β.1 (matrixLog M P β) = 1 := by
  unfold matrixLog
  split_ifs
  exacts [RangeBoundTopCondition.parEqOne hM β, map_one _]

theorem matrixLogNeZero (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (β : S.endInProof) : matrixLog M P β ≠ 0 := fun h => by simpa [h] using matrixLogEqOne (P := P) hM β

theorem idealIdentityMemV (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (hε : ε = 1 ∨ ε = -1) (h : ContainsNodeRingAndRatio M P β V) : idealIdentity_3 M P ε β / matrixLog M P β ∈ V := by
  have h0 := matrixLogNeZero (P := P) hM β
  have h1 := h.2
  simp only [idealIdentity_3, matrixLog, RangeBoundTopCondition.topIff_3] at h0 h1 ⊢
  split_ifs at h0 h1 ⊢
  · rw [add_div, div_self h0, mul_div_assoc]
    exact add_mem V.one_mem (mul_mem (h.1 _ (RangeBoundTopCondition.placeOneMemMem M β hε)) h1)
  · exact h1

omit [Algebra L Ω] in
theorem zeroMembership : 0 ∈ M.idealMvPowerSeries β := ⟨fun _ _ => .inl rfl, by simp, by simp⟩

variable [hF : IrreducibleSubmoduleCondition Ω F]

theorem rangeMemNonunits (k : SchemeBranchSmoothCurveIntegralData) (a : F) : {x : PlaceImpl Ω F | ¬x.oneLeFinrank 0 a}.Finite := by
  by_cases h : a = 0
  · exact Set.finite_empty.subset fun x hx => hx (.inl h)
  · exact (k.aevalEqAlgebraMap.ratFunc_4 Ω F a h).subset fun x hx h0 => hx (.inr h0.ge)

theorem valuationLeMax_10 (k : SchemeBranchSmoothCurveIntegralData) (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (h : ContainsNodeRingAndRatio M P β V) :
    V.valuation (matrixLog M P β) ≤ max (V.valuation (idealIdentity_3 M P 1 β)) (V.valuation (idealIdentity_3 M P (-1) β)) := by
  have := hF.charZeroInProof
  have h0 : (2 : F) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero (algebraMap Ω F)).2 two_ne_zero
  have h2 : (2 : F)⁻¹ ∈ V := by
    simpa [map_ofNat] using h.1 (algebraMap Ω F (algebraMap L Ω 2⁻¹)) ⟨fun x _ => x.algebraMapInProof_4 k.aevalEqAlgebraMap.ratFunc _,
      (hM.ext _ _).trans_le (b.algebraMapLeOne_2 _), (hM.ext _ _).trans_le (b.algebraMapLeOne_2 _)⟩
  have e : matrixLog M P β = 2⁻¹ * (idealIdentity_3 M P 1 β + idealIdentity_3 M P (-1) β) := by
    unfold matrixLog idealIdentity_3
    split_ifs <;> field_simp <;> ring
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 h2)).trans (V.valuation.map_add _ _)

theorem evalEqZero (o : CramerGeneratesSolutionsGlobalData) (hB : ElimInrCondition L t) (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (G : S.endInProof → F) (k : S.endInProof → ℕ)
    (h : ∀ ε : F, ε = 1 ∨ ε = -1 → TopSizeFinModelData M (fun β => G β * idealIdentity_3 M P ε β ^ k β) ∧
      ∀ i, S.d i + 2 < arithmeticInProof_19 M (fun β => G β * idealIdentity_3 M P ε β ^ k β) i) : ∃ J : Finset F,
    (∀ a ∈ J, ∃ ε, (ε = 1 ∨ ε = -1) ∧ a ∈ arithmeticInProof_51 M fun β => G β * idealIdentity_3 M P ε β ^ k β) ∧
      ∀ β V, ContainsNodeRingAndRatio M P β V → J.sup V.valuation = V.valuation (G β * matrixLog M P β ^ k β) := by
  obtain ⟨X⟩ := o.k.derivationIdentity (Ω := Ω) (F := F)
  choose s h1 h2 using fun ε hε => o.span L Ω F t hB X b S M hM _ (h ε hε).1 (h ε hε).2
  refine ⟨s 1 (.inl rfl) ∪ s (-1) (.inr rfl), fun a ha => (Finset.mem_union.1 ha).elim
    (fun ha => ⟨_, .inl rfl, h1 _ _ a ha⟩) fun ha => ⟨_, .inr rfl, h1 _ _ a ha⟩, fun β V hV => ?_⟩
  have e : ∀ ε hε, (s ε hε).sup V.valuation = V.valuation (G β) * V.valuation (idealIdentity_3 M P ε β) ^ k β := fun ε hε => by
    obtain ⟨a, a1, a2, a3, -⟩ := h2 ε hε β
    rw [← map_pow, ← map_mul]
    exact le_antisymm (Finset.sup_le fun a ha => (comapIffValuation_5 V ((h ε hε).1.ne β)).2 (hV.1 _ (h1 ε hε a ha β)))
      (((comapIffValuation_5 V a2).2 (hV.1 _ a3)).trans (Finset.le_sup a1))
  have le := fun ε hε => (comapIffValuation_5 V (matrixLogNeZero hM β)).2 (idealIdentityMemV (ε := ε) hM hε hV)
  rw [Finset.sup_union, e, e, map_mul, map_pow]
  refine le_antisymm (sup_le (mul_le_mul_right (pow_le_pow_left' (le _ (.inl rfl)) _) _)
    (mul_le_mul_right (pow_le_pow_left' (le _ (.inr rfl)) _) _)) (le_sup_iff.2 ((le_max_iff.1 (valuationLeMax_10 o.k hM hV)).imp
      (fun h => mul_le_mul_right (pow_le_pow_left' h _) _) fun h => mul_le_mul_right (pow_le_pow_left' h _) _))

theorem matrixLogMemV (o : CramerGeneratesSolutionsGlobalData) (hB : ElimInrCondition L t) (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (hP : P ⊆ S.rangeBound) {G : S.endInProof → F} {k : S.endInProof → ℕ}
    (hR : ParWidthFactorialBoundTestData M P G k) (hε : ε = 1 ∨ ε = -1) (h : S.endInProof → F) (a : F) (h1 : ∀ β, h (S.topInProof β) = h β)
    (h2 : ∀ β, M.v β.1 (h β - a) ≤ M.v β.1 (G β)) (h3 : {x : PlaceImpl Ω F | ¬x.oneLeFinrank 0 (h (M.sp x))}.Finite) :
    ∃ φ, ∀ β V, ContainsNodeRingAndRatio M P β V → (φ - h β) / (G β * matrixLog M P β ^ k β) ∈ V := by
  obtain ⟨X⟩ := o.k.derivationIdentity (Ω := Ω) (F := F)
  obtain ⟨g1, g2⟩ := hR.2.2 ε hε (idealIdentity_3 M P ε) fun _ => rfl
  have le := fun β => (h2 β).trans (le_of_eq_of_le (by simp [idealIdentityEqOne_2 hM hP hε]) (LamFramesCondition_3.leCiSupSizeLe g1 β))
  obtain ⟨φ, hφ⟩ := o.prodEqZero.matrixLogMemV L Ω F t hB X b S M hM _ ∅ g1 ⟨fun β _ h => by simp at h, fun i hi => by simp at hi,
    fun i _ => by have := g2 i; omega⟩ h (fun β => by simpa [h1] using zeroMembership) (fun i Q Q' => by
      rw [← sub_sub_sub_cancel_right _ _ a]
      exact ((M.v i).map_sub _ _).trans (max_le (le ⟨i, Q⟩) (le ⟨i, Q'⟩))) h3
  refine ⟨φ, fun β V hV => ?_⟩
  have := mul_mem (hV.1 _ (hφ β)) (pow_mem (idealIdentityMemV hM hε hV) (k β))
  rwa [div_pow, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ (right_ne_zero_of_mul (g1.ne β))] at this

end SubmoduleLiftCondition

theorem preImp : LiftDimConditionCondition := by
  intro o L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP G k hR
  refine ⟨(SubmoduleLiftCondition.evalEqZero o hB hM.pre G k fun ε hε => hR.2.2 ε hε _ fun _ => rfl).imp fun _ h => h.2, fun β₀ =>
    SubmoduleLiftCondition.matrixLogMemV o hB hM.pre hP.sub hR (.inl rfl) _ 0 (fun β => by simp only [S.hTopIdentity, or_comm]) (fun β => ?_)
      ((SubmoduleLiftCondition.rangeMemNonunits o.k (G β₀)).subset fun x hx h => hx ?_)⟩
  · rw [sub_zero]
    split_ifs with h
    · rcases h with rfl | rfl
      · rfl
      · have := (hR.1.topInProof β).2.1
        rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using hR.1.ne β)] at this
    · simp
  · split_ifs
    exacts [h, .inl rfl]

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
