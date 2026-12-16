import P.ArithmeticMiyaokaYau.NodalCharts.SmoothCurveHeightOneSpectrum4
import P.ArithmeticMiyaokaYau.NodalCharts.Split
import P.ArithmeticMiyaokaYau.NodalCharts.Done2
import P.ArithmeticMiyaokaYau.PlaceIntegrality.ConeFintypeDecEqLabelDataDone

noncomputable section

namespace Arithmetic.Parshin.notInPrime

open SmoothCurve Polynomial IntermediateField NumberField DynamicalSetting ToLinearMapSmulEqZModAddRightData ToLinearMapSmulEqZModAddRightData.valuationSubringIsUnit

theorem maximalIdealIdentity_2 (pl : PluricanonicalDegree.NumberFieldPlaceCondition) :
    ∃ l : FinitePlace ℚ, l 5 < 1 ∧ valuationSubringInProof_15 = (l.maximalIdeal.valuation ℚ).valuationSubring := by
  obtain ⟨l, hl⟩ : ∃ l : FinitePlace ℚ, l ((5 : ℕ) : ℚ) ≠ 1 := by
    by_contra! h
    have := ((pl.plain ℚ).2.2.2.2 5 (by norm_num)).2
    simp only [h, Real.log_one, finsum_zero, Module.finrank_self, Nat.cast_one, one_mul] at this
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < (5 : ℕ))]
  have h1 : l ((5 : ℕ) : ℚ) < 1 := hl.lt_of_le (IsNonarchimedean.apply_natCast_le_one (f := fun x => l x) (by simp)
    (map_one l) fun a b => FinitePlace.add_le l a b)
  refine ⟨l, h1, ?_⟩
  rw [← l.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 ℚ) ℚ), FinitePlace.norm_lt_one_iff_mem,
    ← l.maximalIdeal.valuation_lt_one_iff_mem (K := ℚ)] at h1
  generalize l.maximalIdeal.valuation ℚ = w at h1
  replace h1 : w 5 < 1 := h1
  have int (n : ℤ) : w n ≤ 1 := intCast_mem w.valuationSubring n
  refine ValuationSubring.eq_of_le_of_ne_top _ (fun q hq => ?_) fun h => ?_
  · obtain ⟨⟨a, s, hs⟩, e⟩ := IsLocalization.surj isDedekindDomainHeightOneSpectrum.asIdeal.primeCompl (⟨q, hq⟩ : valuationSubringInProof_15)
    replace e : q * s = a := by simpa using congrArg valuationSubringInProof_15.subtype e
    obtain ⟨c, d, h⟩ : IsCoprime 5 s := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).irreducible.coprime_iff_not_dvd.mpr
      (by simpa [Ideal.primeCompl, asIdealEqIdeal_4, Ideal.mem_span_singleton] using hs)
    have h2 : w (1 - c * 5) = 1 :=
      w.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (int c)).trans_lt h1)
    have h3 : q * (1 - c * 5) = (d * a : ℤ) := by
      have : (c * 5 + d * s : ℚ) = 1 := by exact_mod_cast h
      push_cast
      linear_combination d * e - q * this
    have h4 := int (d * a)
    rwa [← h3, map_mul, h2, mul_one] at h4
  · have : w 5⁻¹ ≤ 1 := (h.ge (ValuationSubring.mem_top _) : (5⁻¹ : ℚ) ∈ w.valuationSubring)
    rw [map_inv₀, inv_le_one_iff₀] at this
    exact h1.not_ge (this.resolve_left (by simp))

theorem done (g : ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData) (derivationRatFunc_2 : FunctionFieldCurves.NodalReduction.FramePlaceCondition) (hb : IndependentGeneratorDimensionData) (hj : NodalFamilyLemmas.PresentationDerivationCondition)
    (hr : NodalFamilyLemmas.ComplexCarrier) (hc : NodalFamilyLemmas.MatrixMvPolynomialCondition_2) (hs : NodalFamilyLemmas.DerivationConditionIdealCondition) : SmoothCurveHeightOneSpectrum_3 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    adjoinRoot_2 hb (A.map valuationSubringInProof_15.subtype) valuationSubringSubtype.squarefree (by rw [monicInProof_8.natDegree_map, natDegreeIdentity_2])
  have isRelPrimeBind : IsCoprime A.reverse A.reverse.derivative := reverseEqB ▸ isCoprimeDerivative
  have hIsUnitEqFrame : IsUnit (A.coeff 8) := coeffEqOne_3 ▸ isUnit_one
  obtain ⟨C, 𝒳, hSubmoduleSubmoduleIdentity, t, i, ⟨e⟩, hiff⟩ := arrowInProof hb (pushNotInProof hr hc hs) (integralCondition hc) ℚ K valuationSubringInProof_15 x A A.reverse hK hd.1
    (presMvPolynomial hj letIHaveI ℚ K valuationSubringInProof_15 x y A isUnitInProof_5 hd (squarefreeInProof _ 8 hIsUnitEqFrame valuationSubringSubtype.squarefree)
      ⟨8, hIsUnitEqFrame⟩ formallyUnramifiedLocalization)
    (presMvPolynomial hj letIHaveI ℚ K valuationSubringInProof_15 x⁻¹ (y / x ^ 4) A.reverse isUnitInProof_5
      (reverseIdentity (f := valuationSubringInProof_15.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree isRelPrimeBind)
      ⟨0, by rw [reverseEqB, coeffEqOne_4]; exact isUnit_one⟩ (formallyUnramifiedIdeal_2 _ isRelPrimeBind)) isRelPrimeBind
  obtain ⟨l, addBound_3, hl⟩ := maximalIdealIdentity_2 g.place
  have h3 := genusBound_2 hb C K e hK _ hli hreg
  have h0 : ¬SchemeIsIntegralCondition_2 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := ConeFintypeDecEqLabelData.isAlgebraicField g.schemeInProof ℚ C
    obtain ⟨K', _, _, _, _, j, P, prodEqZero, gen, -, -, rat⟩ :=
      ConeFintypeDecEqLabelData.schemeTower g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_3 g.schemeInProof_6 g.towerImpl ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 5 * ι x ^ 6 - ι x ^ 2 + 5 := by
      rw [← map_pow, hd.2.2.1, valuationSubringEqPow]
      simp [map_ofNat]
    have top : adjoin AlgebraicClosureCarrier {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (prodEqZero.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin AlgebraicClosureCarrier {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin AlgebraicClosureCarrier {ι _, ι y} (by simp)
        · exact subset_adjoin AlgebraicClosureCarrier {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.aevalEqAlgebraMap.frameCondition AlgebraicClosureCarrier K' (ι x) fun c hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 5 * c ^ 6 - c ^ 2 + 5) two_pos
      have h1 : ι y ^ 2 = algebraMap AlgebraicClosureCarrier K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp [map_ofNat]
      obtain ⟨w, hw, -⟩ := FunctionFieldCurves.IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := AlgebraicClosureCarrier) (F := K')
      have h2 : adjoin AlgebraicClosureCarrier {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ c
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have submatrixInProof : P.RationalPointInProof ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact notFinNat g.aevalEqAlgebraMap derivationRatFunc_2 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr fun h => hd.2.2.2 (h ▸ zero_mem _)) e2 submatrixInProof addBound_3
      (ConeFintypeDecEqLabelData.fieldToAlgebra g.aevalEqAlgebraMap g.schemeInProof g.schemeInProof_5 g.valuationConditionIff g.schemeInProof_11 ℚ K' C j prodEqZero n P _ l 0 (by omega) rat submatrixInProof h)
  refine ⟨C, l.maximalIdeal, h3, hl ▸ ⟨𝒳, hSubmoduleSubmoduleIdentity, t, i, (hiff 1).mpr fun k _ _ => ?_⟩, h0,
    fun h => h0 (g.schemeInProof_7 ℚ C _ (hl ▸ comapAtTop) h)⟩
  rw [Nat.cast_one, Set.encard_le_one_iff]
  rintro c d ⟨c1, c2⟩ ⟨d1, d2⟩
  rw [aevalIdentity_13 k c c1 c2, aevalIdentity_13 k d d1 d2]

end Arithmetic.Parshin.notInPrime
