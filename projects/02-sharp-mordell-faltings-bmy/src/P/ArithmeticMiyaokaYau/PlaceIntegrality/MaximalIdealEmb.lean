import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace maximalIdealInProof

theorem instConjActToConjAct {c ε L D natStarIdentityGt d a a0 H htbImpl V h castInProof_2 hLink castSubmodule submoduleInProof_30 T κ e1 e2 : ℝ}
    (hc : 1 ≤ c) (hε : 0 < ε) (hL : 0 ≤ L) (hD : 0 ≤ D) (hHcoordEachIdentity : 0 < natStarIdentityGt) (hDBound_4 : natStarIdentityGt ≤ d)
    (ha : 0 ≤ a) (ha0 : 0 ≤ a0)
    (he1 : e1 * (a + 1) = ε / 4) (he2Impl : e2 * ((a0 + 1) * (a + 1)) = ε / 4)
    (hE1Nonneg : 0 ≤ e1) (hE2Nonneg_2 : 0 ≤ e2)
    (hQ : natStarIdentityGt * H ≤ a * (L + D + 1)) (hb : htbImpl ≤ a0 * (H + 1))
    (hV : natStarIdentityGt * V ≤ h + natStarIdentityGt * (e2 * htbImpl + castInProof_2)) (hR : castSubmodule ≤ submoduleInProof_30) (hT : T = submoduleInProof_30 + ε * L) :
    natStarIdentityGt * (V + c * ((castSubmodule + (κ + e1) * D) / natStarIdentityGt + e1 * H) + hLink) ≤
      h + (c * (T + (κ + ε) * D) + (c * ε + ε * d + d * |castInProof_2| + d * |hLink|)) := by
  have key : natStarIdentityGt * (V + c * ((castSubmodule + (κ + e1) * D) / natStarIdentityGt + e1 * H) + hLink) =
      natStarIdentityGt * V + c * (castSubmodule + (κ + e1) * D) + c * e1 * (natStarIdentityGt * H) + natStarIdentityGt * hLink := by
    field_simp
    ring
  rw [key, hT]
  have hc0 : 0 ≤ c := by linarith
  have hderivLift : 0 ≤ L + D + 1 := by linarith
  have hMulIdentity_315 : e1 * a ≤ ε / 4 := by nlinarith
  have hE1Bound : e1 ≤ ε / 4 := by nlinarith
  have hMulEqBy_154 : e2 * a0 * a ≤ ε / 4 := by
    have : a0 * a ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hE2Nonneg_2]
  have hMulEqBy_122 : e2 * a0 ≤ ε / 4 := by
    have : a0 ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hE2Nonneg_2]
  have colIdentityMemValuationSubring : natStarIdentityGt * e2 * htbImpl ≤ natStarIdentityGt * e2 * (a0 * (H + 1)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have BinaryPolynomialImpl : e2 * a0 * (natStarIdentityGt * H) ≤ e2 * a0 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have subIff : e2 * a0 * a * (L + D + 1) ≤ ε / 4 * (L + D + 1) :=
    mul_le_mul_of_nonneg_right hMulEqBy_154 hderivLift
  have ModelSpecCondition : e2 * a0 * natStarIdentityGt ≤ ε / 4 * d := mul_le_mul hMulEqBy_122 hDBound_4 hHcoordEachIdentity.le (by positivity)
  have ModelSpecCondition_2 : c * e1 * (natStarIdentityGt * H) ≤ c * e1 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have AlgebraicNumbersSubgroupCondition : c * (e1 * a) * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMulIdentity_315 hc0) hderivLift
  have logLeFinrank_2 : c * e1 * D ≤ c * (ε / 4) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1Bound hc0) hD
  have NumberFieldAlgebraicNumbersCondition_3 : natStarIdentityGt * castInProof_2 ≤ d * |castInProof_2| := (mul_le_mul_of_nonneg_left (le_abs_self castInProof_2) hHcoordEachIdentity.le).trans
    (mul_le_mul_of_nonneg_right hDBound_4 (abs_nonneg _))
  have hMulEqMulLeMulOfNonnegLeft : natStarIdentityGt * hLink ≤ d * |hLink| := (mul_le_mul_of_nonneg_left (le_abs_self hLink) hHcoordEachIdentity.le).trans
    (mul_le_mul_of_nonneg_right hDBound_4 (abs_nonneg _))
  have hMulEqMulLeMulOfNonnegLeft_20 : c * castSubmodule ≤ c * submoduleInProof_30 := mul_le_mul_of_nonneg_left hR hc0
  have hAddIdentity_414 : ε / 4 * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hderivLift
  have hMulEqMulNonneg_44 : 0 ≤ ε * d := mul_nonneg hε.le (hHcoordEachIdentity.le.trans hDBound_4)
  have hMulIdentity_33 : 0 ≤ c * ε * L := by positivity
  have hMulIdentity_403 : 0 ≤ c * ε * D := by positivity
  have hMulIdentity_457 : 0 ≤ c * ε := by positivity
  linarith

theorem evalIff {v submoduleZMod natStarIdentityGt iooCarrier X Y : ℝ} (hvImpl : v ≤ submoduleZMod * X) (hE : submoduleZMod = natStarIdentityGt * iooCarrier) (heF : 0 ≤ iooCarrier)
    (hk : natStarIdentityGt * X ≤ Y) : v ≤ iooCarrier * Y := by
  rw [hE] at hvImpl
  have := mul_le_mul_of_nonneg_left hk heF
  linarith

theorem sumMemAeval {E K : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K]
    (C : SmoothCurve E) (j : C.field →+* K) (hl : SrcSubMembershipConstSrcData C j) {N : ℕ} (c : Fin N → E)
    (f : Fin N → K) (hf : ∀ k, f k ∈ Set.range j) : (∑ k, up (c k) • f k) ∈ Set.range j := by
  rw [← RingHom.coe_range]
  refine Subring.sum_mem _ fun k _ => ?_
  obtain ⟨y, hy⟩ := hf k
  rw [Algebra.smul_def, ← hy, ← hl.1]
  exact j.range.mul_mem (j.mem_range_self _) (j.mem_range_self _)

theorem comapAtTop {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : (v.valuation F).valuationSubring ≠ ⊤ := by
  intro htop
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hmem : π⁻¹ ∈ (v.valuation F).valuationSubring := htop ▸ ValuationSubring.mem_top _
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
    WithZero.exp_le_one_iff] at hmem
  norm_num at hmem

theorem fin {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (m : ℕ) (B : ℝ)
    (hB : BddBelow (normLeEval C m)) (hN : (normLeEval C 1).Nonempty)
    (hmem : ∀ h ∈ normLeEval C 1, h + B ∈ normLeEval C m) : transcendentalEqFinrank C m - transcendentalEqFinrank C 1 ≤ B := by
  have : transcendentalEqFinrank C m - B ≤ transcendentalEqFinrank C 1 := by
    apply le_csInf hN
    intro h hh
    have := csInf_le hB (hmem h hh)
    unfold transcendentalEqFinrank
    linarith
  linarith

theorem maximalIdealEqLog {F : Type} [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (r : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℕ) : ∃ R : FinitePlace F →₀ ℕ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => (k : ℝ) * dNotMemAdjoin l) =
        ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
  let emb : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↪ FinitePlace F :=
    ⟨FinitePlace.mk, fun a a' h => by
      simpa [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h⟩
  let f : FinitePlace F → ℕ := fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0
  have hf : ∀ l, f l ≠ 0 → l ∈ S.map emb := by
    intro l hl
    by_cases h : l.maximalIdeal ∈ S
    · exact Finset.mem_map.2 ⟨_, h, FinitePlace.mk_maximalIdeal l⟩
    · simp [f, h] at hl
  refine ⟨Finsupp.onFinset _ f hf, fun l => Finsupp.onFinset_apply, ?_⟩
  rw [Finsupp.onFinset_sum hf (fun _ => by simp), Finset.sum_map]
  refine Finset.sum_congr rfl fun v hvImpl => ?_
  have he : emb v = FinitePlace.mk v := rfl
  rw [he]
  simp [f, dNotMemAdjoin, FinitePlace.maximalIdeal_mk, hvImpl]

end maximalIdealInProof

theorem maximalIdealInProof : SchemeBaseCondition := by
  intro maximalIdealInProof_3 encodeInProof_9 linkInProof_3 hTr baseInProof_25 locInProof_62 sumElimInProof_5 linkInProof_4 hDF hSP distCone g d m ε hg hm hε
  obtain ⟨n, hSingleIdentity_18, hspImpl⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := distCone g n hg
  have hpa : |hSingleIdentity_18| + 1 ≠ 0 := by positivity
  have hAddDistinct_3 : (|A₀| + 1) * (|hSingleIdentity_18| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|hSingleIdentity_18| + 1)) * (|hSingleIdentity_18| + 1) = ε / 4 := by field_simp
  have he2Impl : ε / (4 * ((|A₀| + 1) * (|hSingleIdentity_18| + 1))) * ((|A₀| + 1) * (|hSingleIdentity_18| + 1)) = ε / 4 := by
    field_simp
  have hE1Nonneg : 0 < ε / (4 * (|hSingleIdentity_18| + 1)) := by positivity
  have hE2Nonneg_2 : 0 < ε / (4 * ((|A₀| + 1) * (|hSingleIdentity_18| + 1))) := by positivity
  obtain ⟨hLink, hTranscendentalDistinct⟩ := hfb d m _ hm hE1Nonneg
  obtain ⟨castInProof_2, hc⟩ := linkInProof_4 N₀ g _ hE2Nonneg_2
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |castInProof_2| + d * |hLink|, ?_⟩
  intro F _ _ C S r hd hgen hgood hS
  obtain ⟨z, G, hplImpl, hFinrankIdentity⟩ := hspImpl F C S hd hgen hgood
  obtain ⟨K, _, _, _, _, j, P, zetaInProof_5, hsmoothInProof, hH, hH0, logHeightLeNum⟩ := baseInProof_25 F C n z G hplImpl
  have hg' : genusImpl AlgebraicClosureCarrier K = g := hsmoothInProof.trans hgen
  obtain ⟨Y, s, b, V, rankOneInProof, hHg_3, hHg_2, hvol⟩ := hTranscendentalDistinct F K P hd hg'
  have edgeInProof_8 : P.RationalPointInProof F Y.x := rankOneInProof.rat
  have hcmp := hc F K C j zetaInProof_5 n P Y s b V logHeightLeNum rankOneInProof hHg_2
  have hMaxEqAdd : 2 ≤ C.genus := hgen ▸ hg
  have hg2 : 2 ≤ genusImpl AlgebraicClosureCarrier K := hg' ▸ hg
  have hHcoordEachIdentity : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDBound_4 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, lastInProof_6, hSupportEqBy_6⟩ := maximalIdealInProof.maximalIdealEqLog S r
  have houseCoeff : ∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, DimSubmoduleCondition P Y g l ν ∧ 3 * ν ≤ R l := by
    intro l
    by_cases hl : l.maximalIdeal ∈ S
    · have hMaximalIdealIdentity_4 : R l = r l.maximalIdeal := by simp [lastInProof_6, hl]
      rw [hMaximalIdealIdentity_4]
      rcases hS _ hl with h | ⟨ν, hν, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨ν, ?_, h3⟩
        rw [← hg']
        exact locInProof_62 F K C j zetaInProof_5 n P Y l ν hg2 logHeightLeNum edgeInProof_8 hν
    · refine Or.inr ⟨0, ?_, by simp [lastInProof_6, hl]⟩
      rw [← hg']
      exact locInProof_62 F K C j zetaInProof_5 n P Y l 0 hg2 logHeightLeNum edgeInProof_8
        (encodeInProof_9 F C _ (maximalIdealInProof.comapAtTop _) (hgood _ hl))
  apply maximalIdealInProof.fin C m _ (hDF F C m hMaxEqAdd (by omega)).2 (hDF F C 1 hMaxEqAdd one_pos).1
  intro h hh E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] AlgebraicClosureCarrier := IsAlgClosed.lift
  let _ : Algebra E AlgebraicClosureCarrier := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', hHcomp, hRationalPointUnivCard⟩ := sumElimInProof_5 F K C j zetaInProof_5 n P logHeightLeNum E C' p hcomp hp
  have hRationalPointEqCommutes : ∀ y, P.RationalPointInProof F y → P.RationalPointInProof E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have subfieldInProof_128 : ∀ y, P.RationalPointInProof F y → y ∈ Set.range j' := fun y hy => (hRationalPointUnivCard y).1 (hRationalPointEqCommutes y hy)
  refine (hTr E K C' j' hHcomp Y m _ (subfieldInProof_128 _ edgeInProof_8) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : subalgebraInProof F ≤ subalgebraInProof E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : PluricanonicalDegree.InfDetFinDimData P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (linkInProof_3 E K C' j' hHcomp F n P Y σ m subfieldInProof_128 edgeInProof_8 _
        (maximalIdealInProof.sumMemAeval C' j' hHcomp _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have hvImpl := hvol E Y R N f γ γ' hIn edgeInProof_8 houseCoeff hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have hMulLtN : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine maximalIdealInProof.evalIff hvImpl hEF (Nat.cast_nonneg _) ?_
  refine maximalIdealInProof.instConjActToConjAct hc1 hε hL hD hHcoordEachIdentity hDBound_4 (abs_nonneg _) (abs_nonneg _) he1 he2Impl
    hE1Nonneg.le hE2Nonneg_2.le ?_ ?_ (hcmp h hh) hSupportEqBy_6.le ?_
  · unfold SmoothCurve.bound at hFinrankIdentity
    try simp only [PluricanonicalDegree.valuationLtOne_5]
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self hSingleIdentity_18) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self hSingleIdentity_18) hD
    have h3 := le_abs_self hSingleIdentity_18
    nlinarith
  · exact hHg_3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
