import P.PadicFrobeniusMethod.SenTheory.LinearIndependentEvalCondition
import P.PadicFrobeniusMethod.SenTheory.TotalDegreeEqAeval

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace PureShimura.SenOperators.MatrixDetCondition
open PureShimura.AffineHeightInlIdentityCondition.NormedFieldIsUltrametricDistTheory Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem isClosedInProof_14 (u : PadicPlaces.mvPolynomialInProof_6 p) : @IsClosed (LinearIndependentEvalCondition u) _ (u.K : Set ℂ) := isSeqClosed_iff_isClosed.1 fun x a hx t => by
  obtain ⟨b, b1Impl, b2Impl⟩ := u.tendstoGtCompletion x (((cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq).comp
    (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))
  have e : a = b := tendsto_nhds_unique t ((tendsto_iff_norm_sub_tendsto_zero (E := LinearIndependentEvalCondition u)).2 b1Impl)
  rw [e]
  exact b2Impl hx
theorem normBoundInProof_189 {C : Type} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C] {K : Subfield C}
    (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1) {a : C} (a1 : ‖a‖ ≤ 1) : ∃ b ∈ K, ‖b‖ ≤ 1 ∧ ‖a - b ^ p‖ < 1 := by
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
  have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
  obtain ⟨b, b0Impl, b1Impl⟩ := res t t1
  have b2Impl : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact coordLeWithZero t1 b1Impl.le
  refine ⟨b, b0Impl, b2Impl, lt_of_le_of_lt ?_ b1Impl⟩
  simpa using fderivEqMul (Finset.range p) (fun _ => t) (norm_nonneg _) b2Impl fun _ => ⟨t1, le_rfl⟩
theorem powDivisibility_38 (u : PadicPlaces.mvPolynomialInProof_6 p) (a : u.W) : ∃ b, (p : u.W) ∣ a - b ^ p := by
  obtain ⟨a0, a1⟩ := (u.hW a).1 a.2
  obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ : ∃ b ∈ u.K, u.v.ν b ≤ 1 ∧ u.v.ν (a - b ^ p) < 1 := normBoundInProof_189 (C := LinearIndependentEvalCondition u) u.existsMvPolynomialTotalDegree.2 a1
  have m := sub_mem a0 (pow_mem b0Impl p)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  refine ⟨⟨b, (u.hW b).2 ⟨b0Impl, b1Impl⟩⟩, ⟨_, (u.hW _).2 ⟨div_mem m (natCast_mem u.K p), ?_⟩⟩, Subtype.ext (mul_div_cancel₀ _ p0).symm⟩
  rw [map_div₀, div_le_one (u.v.ν.pos p0), u.v.hp.2]
  exact u.existsMvPolynomialTotalDegree.1 _ m b2Impl
theorem lieSubalgebra {u : PadicPlaces.mvPolynomialInProof_6 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {σ : PadicPlaces.valuationSubringArithmeticAction} (h : σ ∈ subgroupInProof_15 u e t) (c : PadicPlaces.ApprSubringCondition (p := p) σ 1) :
    ∀ a ∈ (e.range ∪ Set.range t ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), σ a = a := by
  rintro a ((⟨f, rfl⟩ | ⟨j, rfl⟩) | ⟨j, z⟩)
  exacts [h.1 f, h.2 j, (c j a z).trans (apprIdentity j a z).symm]

theorem valuationBoundTransEq : PolynomialNatDegreeCondition := fun p hp u e t O _ constantCoeffEqAlgebraMap rtImpl u' s b r valuationBound_15 ht r1 st h hG hχ mv => by
  obtain ⟨y, y0Impl, y1Impl, y2⟩ := totalDegreeEqAeval_2 (C := LinearIndependentEvalCondition u') hp.1 (valuationLtOne_10 u') (powDivisibility_38 u) e t rtImpl.1 rtImpl.2 s u'.K (isClosedInProof_14 u')
    (fun a ha x => (u'.existsMvPolynomialTotalDegree.1 a ha x).trans_eq u'.v.hp.2.symm) (fun f => ⟨(u'.hW _).1 (valuationBound_15 f).1, (valuationBound_15 f).2⟩) ht constantCoeffEqAlgebraMap.alg b r1 h
    (lieSubalgebra hG hχ) (fun a ha => ⟨st h hG a ha, st h.symm ⟨fun f => h.symm_apply_eq.2 (hG.1 f).symm,
      fun j => h.symm_apply_eq.2 (hG.2 j).symm⟩ a ha⟩) mv
  exact ⟨y, (constantCoeffEqAlgebraMap.int y).2 y1Impl, fun σ a c d => (Subfield.closure_le (t := RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ))).2
    (fun z hz => hz.elim (lieSubalgebra a c z) (d z)) y0Impl, y2⟩
theorem minpolySeparable_2 : CardConditionSubmonoidEndCondition_3 := fun _ _ _ => valuationBoundTransEq

end PureShimura.SenOperators.MatrixDetCondition
