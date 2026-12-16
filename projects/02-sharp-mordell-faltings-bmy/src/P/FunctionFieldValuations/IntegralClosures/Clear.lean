import P.FunctionFieldValuations.IntegralClosures.Den

namespace Arithmetic.FunctionFieldValuations.MapOneSubOfLtMemMapIffOfSurjectiveTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IsMaxToLocalSubringMemOfIsMaxOfIsTheory

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem valuationIdentity_17 {C F : Type} [CommRing C] [Field F] (ρ : C →+* F) (I : Ideal C) (h : ∀ y ∈ I, ρ y ≠ 1) :
    ∃ O : ValuationSubring F, ∀ y, ρ y ∈ O ∧ (y ∈ I → O.valuation (ρ y) < 1) := by
  obtain ⟨O, h1, h2⟩ := (I.map ρ.rangeRestrict).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ ρ.rangeRestrict_surjective).1
      ((Ideal.eq_top_iff_one _).1 e)
    exact h y hy (congrArg Subtype.val e)
  exact ⟨O, fun y => ⟨h1 ⟨y, rfl⟩, fun hy => O.mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ hy, rfl⟩)⟩⟩

theorem valuationIff_30 {F : Type} [Field F] (O : ValuationSubring F) {y : F} : O.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ O := by
  rw [← O.mem_nonunits_iff, O.mem_nonunits_iff_or]

theorem valuationIff_14 (hU : HermiteCondition W U) {a : K} : U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [valuationIff_30, valuationIff_30, ← map_inv₀, hU, _root_.map_eq_zero]

theorem valuationIff_23 {F : Type} [Field F] (O : ValuationSubring F) {y z : F} (h : z ≠ 0) :
    y / z ∈ O ↔ O.valuation y ≤ O.valuation z := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using h)]

theorem evalIff {T : Set (OrderEmbOfFinCondition L W)} (hT : T.Finite) (ne : T.Nonempty) (x0 : x ≠ 0)
    (h : ∀ V : OrderEmbOfFinCondition L W, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) : ∃ a : K, a ≠ 0 ∧
      (∃ V ∈ T, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧ ∀ V ∈ T, x / algebraMap K L a ∈ V.V := by
  choose a ha using h
  obtain ⟨V, hV, valuationBound⟩ := T.exists_max_image (fun V => W.valuation (a V)) hT ne
  have a0 : a V ≠ 0 := fun e => x0 (by simpa [e] using ha V)
  have hRootIdentity : algebraMap K L (a V) ≠ 0 := by simpa using a0
  refine ⟨a V, a0, ⟨V, hV, ha V⟩, fun V' h' => ?_⟩
  rw [valuationIff_23 _ hRootIdentity, ha, ← valuationIff_23 _ hRootIdentity, ← map_div₀, V'.above, valuationIff_23 _ a0]
  exact valuationBound V' h'

theorem subringBound_5 {R R' : Subring K} (h : R ≤ R') : subringInProof_23 R φ ≤ subringInProof_23 R' φ := fun _ hy =>
  subringIffIsIntegral.2 (isIntegralInProof_17 (genBound_2 h subset_rfl) (subringIffIsIntegral.1 hy))

theorem finitePlaceEqAlgebraMap (hφ : φ ∈ U) (hB : subringInProof_23 W.toSubring φ ≤ U'.toSubring) (h : ¬ detLog W φ U ≤ U'.toSubring) :
    ∃ s ∈ den W U φ, U'.valuation s < 1 := by
  by_contra! c
  refine h fun y hy => (U'.valuation_le_one_iff _).1 ?_
  obtain ⟨s, a, b⟩ := (detLogIffSubring hφ).1 hy
  refine le_trans ?_ ((U'.valuation_le_one_iff _).2 (hB b))
  rw [map_mul]
  exact le_mul_of_one_le_left' (c s a)

theorem clear [IsAlgClosed K] [submoduleInProof_4 K L] (hφ : φ ∈ U)
    (top : ∀ x, x ∈ subringInProof_23 (⊤ : Subring K) φ ↔ ∀ Q : valuationSubringInProof K L, Q.1 φ ≤ 1 → Q.1 x ≤ 1)
    (h : ∀ Q : valuationSubringInProof K L, (∀ y ∈ detLog W φ U, Q.1 y ≤ 1) → Q.1 x ≤ 1) :
    ∃ s ∈ den W U φ, s * x ∈ subringInProof_23 (⊤ : Subring K) φ := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨1, one_mem _, by simp⟩
  have hB : ∀ Q : valuationSubringInProof K L, Q.1 φ ≤ 1 → subringInProof_23 W.toSubring φ ≤ Q.1.valuationSubring.toSubring := fun Q hQ y hy =>
    (top y).1 (subringBound_5 le_top hy) Q hQ
  obtain ⟨s, a, b⟩ := finrankEqWithTop (den W U φ) ((rangeStep_2 (k := K) x0).toFinset.filter fun Q => Q.1 φ ≤ 1)
    (fun Q => Q.1.valuationSubring.toSubring) (fun _ => x) (fun Q hQ s hs => hB Q (Finset.mem_filter.1 hQ).2 hs.1)
    fun Q hQ => by
      by_cases c : detLog W φ U ≤ Q.1.valuationSubring.toSubring
      · exact ⟨1, one_mem _, by rw [one_mul]; exact h Q c⟩
      obtain ⟨s, a, b⟩ := finitePlaceEqAlgebraMap hφ (hB Q (Finset.mem_filter.1 hQ).2) c
      obtain ⟨N, hN⟩ := (powLtWithZero Q (Q.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 b) x 0).exists
      exact ⟨s ^ N, pow_mem a N, by rw [mul_comm]; exact hN.le⟩
  refine ⟨s, a, (top _).2 fun Q hQ => ?_⟩
  by_cases c : Q.1 x = 1
  · rw [map_mul, c, mul_one]; exact hB Q hQ a.1
  · exact b Q (by simp [hQ, c])

theorem transcendentalEqDetLog (hU : HermiteCondition W U) (ci : isReducedCompleteOrthogonal W f⁻¹ = isReducedCompleteOrthogonal W f) (hf : Transcendental K f) (m : ¬ MatrixAlgCondition K U f) :
    ∃ φ ∈ U, Transcendental K φ ∧ ¬ MatrixAlgCondition K U φ ∧ isReducedCompleteOrthogonal W f = isReducedCompleteOrthogonal W φ ∧ ∀ T, detLog W f T = detLog W φ T := by
  obtain ⟨φ, hφ, rfl | rfl, e⟩ := comapEqValuation W U f
  · exact ⟨_, hφ, hf, m, rfl, e⟩
  · exact ⟨_, hφ, fun c => hf (by simpa using c.inv), fun c => m ((Set.ext_iff.1 ci ⟨U, hU, _, c⟩).1 c),
      ci.symm, e⟩

theorem subNeDetLog (hx : x ∈ detLog W f U) (h : U.valuation x < 1) : 1 - x ≠ 0 ∧ (1 - x)⁻¹ ∈ detLog W f U := by
  have := U.valuation.map_one_sub_of_lt h
  exact ⟨fun e => by simp [e] at this, detLogMembership (sub_mem (one_mem _) hx) this⟩

end Arithmetic.FunctionFieldValuations.MapOneSubOfLtMemMapIffOfSurjectiveTheory
