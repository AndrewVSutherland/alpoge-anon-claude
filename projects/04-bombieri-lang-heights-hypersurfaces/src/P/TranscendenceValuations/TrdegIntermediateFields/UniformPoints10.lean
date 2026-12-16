import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.ExistsEvalValuation
import P.TranscendenceValuations.TrdegIntermediateFields.ValuationSurjectiveValuation
set_option autoImplicit false

namespace UniformPoints.ValueGroupPosIffTheory.C
open Set UniformBounds.ValuationSurjectivePosIffTheory.MatrixTranslateIsSymmPhaseCases
open UniformBounds (ht finrankBound)
open UniformBoundedness.ReductionModP.J (evalInProof)
theorem uniformPoints_38 (lim : UniformBounds.SubringCharZeroCondition_2) (hres : UniformBounds.MvPolynomialExpCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) : UniformPoints.C.ValuationSubringInsertCondition_2 := by
  intro L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ injectiveIdentity lo cs f natDegreeBound un hw f' 𝒱 I Θ y h F ι _ _ _ x valuationSubringInProof_2 uy valueNeZero_6 hF
  obtain ⟨t, etaleLam⟩ : ∃ t : ∀ U : ValuationSubring L, U.ValueGroup, t = ht fun i => (x i : L) := ⟨_, rfl⟩
  have t0 : ∀ U, 0 < t U := fun U => etaleLam ▸ one_pos.trans_le (le_max_left _ _)
  have matrixAddBoundGt : ∀ (U : ValuationSubring L) j, U.valuation (x j : L) ≤ t U ^ 1 := fun U j => by
    rw [pow_one, etaleLam]
    exact le_max_of_le_right (Finset.le_sup (f := fun i => U.valuation (x i : L)) (Finset.mem_univ j))
  rw [← etaleLam]
  have y1Impl : 1 < I.valuation y := by
    have := uy.2.1
    rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (mt inv_eq_zero.2 uy.1))] at this
  have hValueNeZero_37 : Θ ≠ 0 := fun e => valueNeZero_6 ((congrArg φ (Subtype.ext ((congrArg (u i * ·) e).trans (mul_zero _)))).trans (map_zero φ))
  refine ⟨fun c d => ⟨⟨⟨finrankBound φ {g | (∀ U ∈ 𝒱, U.valuation g ≤ t U ^ d) ∧ I.valuation g ≤ I.valuation y ^ c * t I ^ d}, ?_⟩, 0,
    ⟨fun U _ => (map_zero _).trans_le zero_le, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩,
    ⟨⟨⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, ((map_one _).trans (by rw [pow_zero, pow_zero, mul_one])).le⟩, map_one φ⟩,
      ⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, (map_one _).trans_le (y1Impl.le.trans_eq (by rw [pow_one, pow_zero, mul_one]))⟩, map_one φ⟩,
      fun j => ⟨x j, ⟨fun U _ => matrixAddBoundGt U j, (matrixAddBoundGt I j).trans_eq (by rw [pow_zero, one_mul])⟩, rfl⟩⟩, fun c d c' d' => Submodule.mul_le.2 ?_, ?_⟩,
    fun _ _ => rfl⟩
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, ⟨fun U m => U.valuation.map_add_le (p.1 U m) (q.1 U m), I.valuation.map_add_le p.2 q.2⟩, map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    obtain ⟨a', o, e⟩ := hF ⟨a, rfl⟩
    have s : ∀ U ∈ insert I 𝒱, U.valuation ((a' : L) * b) ≤ U.valuation (b : L) := fun U m => by
      rw [map_mul]
      exact mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (o U m))
    exact ⟨a' * b, ⟨fun U m => (s U (.inr m)).trans (q.1 U m), (s I (.inl rfl)).trans q.2⟩, by rw [map_mul, e, Algebra.smul_def]⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact ⟨a * b, ⟨fun U m => (map_mul U.valuation (a : L) b).trans_le ((mul_le_mul' (p.1 U m) (q.1 U m)).trans_eq (pow_add _ _ _).symm),
      (map_mul I.valuation (a : L) b).trans_le ((mul_le_mul' p.2 q.2).trans_eq (by rw [pow_add, pow_add, mul_mul_mul_comm]))⟩, map_mul φ a b⟩
  rintro v P g n r c c' d j0Impl n0 finrankIdentity_2 γ hγ ⟨a, p, singleIdentity⟩ ⟨b, q, evalIdentity⟩
  obtain ⟨e1, e2, e3Impl⟩ := vanishingIdealIff (v := v) (fun i e => j0Impl (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _)))
    γ g (MvPolynomial.aeval v P) (evalInProof Δ v) valueNeZero_6 r
  have singleInProof_12 : mvPowerSeries φ (u i * Θ) (φ ⟨_, h⟩) := ⟨h, rfl⟩
  have normLeC : mvPowerSeries φ (b : L) _ := ⟨b.2, evalIdentity⟩
  obtain ⟨m, hm, am⟩ := existsEvalValuation uniformBounds uniformBounds_2 lim hres ε injectiveIdentity lo cs f natDegreeBound un hw f' (A := g / ∏ i, v i) (g := a) (η := b * Θ) j0Impl n0 finrankIdentity_2 hγ
    (by rw [e1]; exact ⟨a.2, singleIdentity⟩) (by rw [e1, ← e2, mul_left_comm]; exact normLeC.mul singleInProof_12)
  have zMod_10 := isUnitExistsRightInv lo hm singleInProof_12 valueNeZero_6
  rw [mul_div_mul_left _ _ un.1, e3Impl] at zMod_10
  have memOfValuationLeOne_2 := valuationSubringInProof_2 I (.inl rfl)
  refine ⟨⟨_, zMod_10.1⟩, ⟨fun U k => ?_, b1Impl uniformBounds_2 f memOfValuationLeOne_2.1 hValueNeZero_37 memOfValuationLeOne_2.2 (am I memOfValuationLeOne_2.1) (mul_pos (pow_pos (one_pos.trans y1Impl) _) (pow_pos (t0 I) _)).ne'
    (lt_of_le_of_lt p.2 ?_)⟩, zMod_10.2⟩
  · have instIsUltrametricDistMatrix := valuationSubringInProof_2 U (.inr k)
    exact b2Impl uniformBounds_2 f instIsUltrametricDistMatrix.1 hValueNeZero_37 instIsUltrametricDistMatrix.2 (am U instIsUltrametricDistMatrix.1) valuationIff n0 (pow_pos (t0 U) d).ne' ((p.1 U k).trans_eq (pow_mul' _ _ _)) ((q.1 U k).trans_eq (pow_mul' _ _ _))
  · rw [mul_pow, ← pow_mul', ← pow_mul']
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ y1Impl (Nat.mul_lt_mul_of_pos_left c.lt_succ_self n0)) (pow_pos (t0 I) _)
end UniformPoints.ValueGroupPosIffTheory.C
