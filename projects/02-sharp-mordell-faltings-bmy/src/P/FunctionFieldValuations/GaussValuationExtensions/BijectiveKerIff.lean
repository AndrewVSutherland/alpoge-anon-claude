import P.FunctionFieldValuations.GaussValuationExtensions.CharZeroResidueField

noncomputable section
namespace Arithmetic.FunctionFieldValuations.ResidueFieldResidueTheory
open IsLocalRing Polynomial AlgebraicFunctionFields.V

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem uIdentity_25 {S : Set L} {U : ValuationSubring L} (h : (U : Set L) = S) : isGaloisLeFinrank S = U := by
  have e : ∃ U : ValuationSubring L, (U : Set L) = S := ⟨U, h⟩
  rw [isGaloisLeFinrank, dif_pos e]; exact SetLike.coe_injective (e.choose_spec.trans h.symm)

theorem polynomialIdentityIdentity_83 (b : AnalyticOnNhdSubfieldCondition L W) : ∃ U : ValuationSubring L, b.ring = U ∧ ∀ x,
    (x ∈ U ↔ x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) ≤ 1) ∧
      (U.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) < 1) := by
  obtain ⟨V, P⟩ := b
  obtain ⟨U, hU⟩ := valuationIff_26 V.V (residue V.V) (fun a ha => by
      rw [← V.polynomialIdentityEqResidue_4, V.aevalAevalEqZero a.2, valuationIffIsLocalRing]; exact ⟨a.2, .inr ha⟩) P.1
  have hm : ∀ x, (x ∈ U ↔ x ∈ V.V ∧ P.1 (V.polynomialIdentity x) ≤ 1) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.polynomialIdentityEqResidue_3 h]⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [V.polynomialIdentityEqResidue_3 h] at h'⟩⟩
  refine ⟨U, uIdentity_25 (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.polynomialIdentityEqResidue_3 h]⟩,
    fun ⟨h, h'⟩ => ⟨h, by rwa [V.polynomialIdentityEqResidue_3 h] at h'⟩⟩

theorem polynomialIdentityIff_2 [IsAlgClosed (ResidueField W)] (b : AnalyticOnNhdSubfieldCondition L W) [submoduleInProof_4 (ResidueField W) b.1.AlgebraicClosureMvPolynomialCarrier] :
    HermiteCondition W b.ring ∧ ∀ x, ¬ MatrixAlgCondition K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) < 1) := by
  obtain ⟨U, hb, hU⟩ := polynomialIdentityIdentity_83 b
  rw [hb]
  refine ⟨fun a => ⟨fun h => (b.1.above a).1 ((hU _).1.1 h).1, fun h => ?_⟩,
    fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · lift a to W using h
    refine (hU _).1.2 ⟨(b.1.above a).2 a.2, ?_⟩
    rw [b.1.polynomialIdentityEqAlgebraMap]; exact algebraMapLeOne b.2 _
  · obtain ⟨hxV, hxP⟩ := (hU x).1.1 hx
    obtain ⟨a, ha⟩ := residue_surjective (b.2.ev (b.1.polynomialIdentity x))
    have haVImpl := (b.1.above a).2 a.2
    have hlt : U.valuation (x - algebraMap K L a) < 1 := by
      refine (hU _).2.2 ⟨sub_mem hxV haVImpl, ?_⟩
      rw [b.1.redIdentity hxV haVImpl, b.1.polynomialIdentityEqAlgebraMap, ha]; exact b.2.specMapIdentity hxP
    exact absurd (hm a) (not_le.2 hlt)

theorem bijectiveKerEqValuation [IsAlgClosed K] [submoduleInProof_4 K L] (Q : valuationSubringInProof K L) : ∃ U : ValuationSubring L, bijectiveKer W Q = U ∧ ∀ x,
    (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
      (U.valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨φ, hφ⟩ := Q.homogeneousSubmoduleEqPow
  obtain ⟨U, hU⟩ := valuationIff_26 Q.1.valuationSubring φ (fun a ha => by
      rw [hφ, Q.valuationIff_7 ((Valuation.mem_valuationSubring_iff _ _).1 a.2)]
      have h1 : 1 < Q.1 (a : L)⁻¹ := not_le.1 fun h => ha ((Valuation.mem_valuationSubring_iff _ _).2 h)
      rw [map_inv₀] at h1
      rcases eq_or_ne (Q.1 a) 0 with h0 | h0
      · rw [h0]; exact zero_lt_one
      · exact (one_lt_inv₀ (zero_lt_iff.2 h0)).1 h1) W.valuation
  have hm : ∀ x, (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff] at h'⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff]⟩⟩
  refine ⟨U, uIdentity_25 (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ] at h'⟩, fun ⟨h, h'⟩ => ⟨h, by rwa [hφ]⟩⟩

theorem bijectiveKerIff_2 [IsAlgClosed K] [submoduleInProof_4 K L] (Q : valuationSubringInProof K L) : HermiteCondition W (bijectiveKer W Q) ∧ ∀ x, ¬ MatrixAlgCondition K (bijectiveKer W Q) x ∧
    (x ∈ bijectiveKer W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((bijectiveKer W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨U, hs, hU⟩ := bijectiveKerEqValuation (W := W) Q
  rw [hs]
  refine ⟨fun a => ?_, fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · rw [(hU _).1, Q.optionEquivLeftEqAeval (f := algebraMap K L a) (a := a) (by simp)]
    exact ⟨fun h => h.2, fun h => ⟨algebraMapLeOne Q a, h⟩⟩
  · obtain ⟨hxQ, -⟩ := (hU x).1.1 hx
    have hlt : U.valuation (x - algebraMap K L (Q.ev x)) < 1 := by
      refine (hU _).2.2 ⟨(Q.specMapIdentity hxQ).le, ?_⟩
      rw [(Q.valuationIff_7 (Q.specMapIdentity hxQ).le).2 (Q.specMapIdentity hxQ), map_zero]; exact zero_lt_one
    exact absurd (hm _) (not_le.2 hlt)

end Arithmetic.FunctionFieldValuations.ResidueFieldResidueTheory
