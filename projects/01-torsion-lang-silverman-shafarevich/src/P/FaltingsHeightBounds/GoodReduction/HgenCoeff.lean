module
public import P.FaltingsHeightBounds.GoodReduction.FilterCondition
public import P.FaltingsHeightBounds.GoodReduction.HaveIEssFiniteType2
public import P.FaltingsHeightBounds.GoodReduction.AsIdealAlgebraMap
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubring

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open NumberField IsDedekindDomain Neron Dual
open scoped NNReal ENNReal nonZeroDivisors

namespace TopFormModelCoeffCondition

theorem algebraMapIffValuation_4 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : Subalgebra (𝓞 L) K) (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) :
    (∀ c : L, algebraMap L K c ∈ O) ∨
      ∃ w : HeightOneSpectrum (𝓞 L), ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
  classical
  by_cases h : ∀ c : L, algebraMap L K c ∈ O
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨c₀, hc₀⟩ := h
  let V : ValuationSubring L := (ArithmeticAbelianHeightsCondition_12.valuationSubringInProof_16 O hO).comap (algebraMap L K)
  have hV : ∀ c, c ∈ V ↔ algebraMap L K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap]
    exact Iff.rfl
  have hint : ∀ r : 𝓞 L, (r : L) ∈ V := fun r => by
    rw [hV, ← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  let p : Ideal (𝓞 L) :=
    { carrier := {r | V.valuation (algebraMap (𝓞 L) L r) < 1}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, map_add] at hx hy ⊢
        exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at hx ⊢
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hint c))) hx }
  have hp : ∀ r : 𝓞 L, r ∈ p ↔ V.valuation (r : L) < 1 := fun r => Iff.rfl
  have hContinuousGt : ∀ x y : 𝓞 L, ((x * y : 𝓞 L) : L) = (x : L) * (y : L) := fun x y => map_mul (algebraMap (𝓞 L) L) x y
  have hprime : p.IsPrime := by
    refine ⟨fun h1 => ?_, fun {x y} hxy => ?_⟩
    · have := (hp 1).1 (h1 ▸ Submodule.mem_top)
      simp at this
    · rw [hp, hContinuousGt, map_mul] at hxy
      by_contra hNeInProof
      push_neg at hNeInProof
      rw [hp, hp, not_lt, not_lt] at hNeInProof
      have hx1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint x)) hNeInProof.1
      have hy1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint y)) hNeInProof.2
      rw [hx1, hy1, one_mul] at hxy
      exact lt_irrefl _ hxy
  have hNeInProof : p ≠ ⊥ := by
    intro hbot
    apply hc₀
    obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ c₀
    dsimp only at hrd
    rw [← hrd, ← hV, IsFractionRing.mk'_eq_div]
    have hd0Impl : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have hd1Impl : V.valuation ((d : 𝓞 L) : L) = 1 := by
      refine le_antisymm ((V.valuation_le_one_iff _).2 (hint _)) (not_lt.1 fun hlt => hd0Impl ?_)
      have : (d : 𝓞 L) ∈ p := (hp _).2 hlt
      rw [hbot] at this
      exact this
    rw [div_eq_mul_inv]
    refine V.mul_mem _ _ (hint r) ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, hd1Impl, inv_one]
  let w : HeightOneSpectrum (𝓞 L) := ⟨p, hprime, hNeInProof⟩
  refine ⟨w, fun c => ?_⟩
  rw [← hV]
  refine Neron.NumberFieldSubalgebraCondition_2.asIdealAlgebraMap L w V hint (fun r hr x hx hrx => ?_) c
  have h1 : V.valuation ((r : L) * x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hx)) ((hp r).1 hr)
  rw [hrx, map_one] at h1
  exact lt_irrefl _ h1

theorem regularOnAlgebraMap (hF : DualDualConeConditionFreeRingData) {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra AlgebraicClosureCarrier F] (a : L →+* AlgebraicClosureCarrier) (ψ : K →+* F) (hclImpl : IsCompositumAlgebraMapCondition a ψ) {g : ℕ} (m : TopFormModel L K g)
    (n : ℕ) (hn : ∀ s : FieldPointAbsoluteValueStrictData, s.v n * valuationInProof_3 s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1)
    (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (hO : IsSmoothPlace L O)
    (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) :
    RegularOn L (O : Set K) (algebraMap L K (n : L) • m.algebraMapCoeff L K) := by
  obtain ⟨hxb, -⟩ := (hF.dualInProof_8 L K g).1 m
  obtain ⟨T, hT⟩ := ArithmeticAbelianHeightsCondition_12.haveIEssFiniteType_2 L K g w O (fun j => (m.coord j : K))
    m.isTranscendenceBasis hO hw
  have hEqInProof_35 : BijectiveOfRealCondition L T := ((hF.dualInProof_6 L K g (fun j => (m.coord j : K))).2.2 hxb).2.1 T hT.indep
  obtain ⟨matrixInProof_953, hEvalEqZero_2, -⟩ := ((hF.dualInProof_6 L K g T).2.2 hEqInProof_35).1 (m.algebraMapCoeff L K)
  obtain ⟨s, hs⟩ := (hF.dualInProof_11 L a).1 w
  obtain ⟨v, hvp, hvf, elimInrSubfield⟩ := hF.dualInProof_28 L K F a ψ hclImpl g s w O T hs hT hEqInProof_35
  have hform : m.algebraMapCoeff L K = natDegreeIdentity L (m.coeff : K) (fun j => (m.coord j : K)) := by
    simp [TopFormModel.algebraMapCoeff, natDegreeIdentity]
  have hrel := (hF.dualInProof_13 L K AlgebraicClosureCarrier F a ψ g 2 ![(m.coeff : K), -matrixInProof_953] ![fun j => (m.coord j : K), T] hclImpl.1).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← hform, hEvalEqZero_2]
    simp [natDegreeIdentity, neg_smul])
  rw [Fin.sum_univ_two] at hrel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hrel
  have hCoeffIdentity_10 : natDegreeIdentity AlgebraicClosureCarrier (ψ m.coeff) (fun j => ψ (m.coord j)) = natDegreeIdentity AlgebraicClosureCarrier (ψ matrixInProof_953) (ψ ∘ T) := by
    rw [← sub_eq_zero, ← hrel]
    simp [natDegreeIdentity, neg_smul, sub_eq_add_neg]
  have hnorm : ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier (ψ m.coeff) (fun j => ψ (m.coord j))) (v (ψ matrixInProof_953)) :=
    ⟨hvp, ψ ∘ T, ψ matrixInProof_953, hvf, hCoeffIdentity_10, rfl⟩
  have hle : ((v (ψ matrixInProof_953) : ℝ≥0) : ℝ≥0∞) ≤ valuationInProof_3 s (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    unfold valuationInProof_3
    exact le_iSup_of_le v (le_iSup_of_le (v (ψ matrixInProof_953)) (le_iSup_of_le hnorm le_rfl))
  have hmul : ((s.v n * v (ψ matrixInProof_953) : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.coe_mul]
    exact (mul_le_mul' le_rfl hle).trans (hn s)
  have hv1 : v (ψ (algebraMap L K (n : L) * matrixInProof_953)) ≤ 1 := by
    have hAddBound_16 : ψ (algebraMap L K (n : L)) = algebraMap AlgebraicClosureCarrier F (n : AlgebraicClosureCarrier) := by simp
    rw [map_mul, hAddBound_16, map_mul, hvp.const]
    exact_mod_cast hmul
  have hmem : algebraMap L K (n : L) * matrixInProof_953 ∈ O := (elimInrSubfield _).2 hv1
  rw [hEvalEqZero_2, natDegreeIdentity, smul_smul]
  refine ⟨1, ![algebraMap L K (n : L) * matrixInProof_953], ![T], fun j => ⟨?_, fun i => ?_⟩, by simp⟩
  · fin_cases j
    simpa using hmem
  · fin_cases j
    simpa using hT.mem i

theorem regularOn {L K S : Type} [Field L] [Field K] [Algebra L K] [CommRing S] [Algebra S K] {g : ℕ}
    {O : Subalgebra S K} {t : K}
    (ht : t ∈ O) {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOn L (O : Set K) ω) : RegularOn L (O : Set K) (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨mul_mem ht (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem hgenCoeff_4 (hgen : TopFormModelSubalgebraCondition) : ValuationConditionFilterCondition_5 := by
  intro hF realInProof_33 L K F _ _ _ _ _ _ a ψ hclImpl g m hcov
  have hgen' := fun O hO hc => hgen hF L K F a ψ hclImpl g m O hcov hO hc
  by_cases hs : Nonempty FieldPointAbsoluteValueStrictData
  · obtain ⟨s⟩ := hs
    obtain ⟨n, hn, hnb⟩ := (realInProof_33 F s g (ψ m.coeff) (fun j => ψ (m.coord j))).2 hcov
    refine ⟨(n : L), fun O hO _ => ?_, by exact_mod_cast hn.ne'⟩
    rcases algebraMapIffValuation_4 O hO.1 with hc | ⟨w, hw⟩
    · exact regularOn (hc n) (hgen' O hO hc)
    · exact regularOnAlgebraMap hF a ψ hclImpl m n hnb w O hO hw
  · refine ⟨1, fun O hO _ => ?_, one_ne_zero⟩
    rcases algebraMapIffValuation_4 O hO.1 with hc | ⟨w, _⟩
    · rw [map_one, one_smul]
      exact hgen' O hO hc
    · exact absurd ⟨((hF.dualInProof_11 L a).1 w).choose⟩ hs

end TopFormModelCoeffCondition

public theorem hgenCoeff_3 : ValuationConditionFilterCondition_5 :=
  TopFormModelCoeffCondition.hgenCoeff_4 TopFormModelCoeffCondition.filterCondition_4

end Arithmetic.AbelianHeights.SmoothPlaces
