import P.TranscendenceValuations.ReductionModPrimes.FgSpanOneLeProd
set_option autoImplicit false

namespace UniformBoundedness.RelativeReductionModP.inlInr_2
open UniformBoundedness.ReductionModP hiding subringPadicAlgCl Wf KillingFormToSubmoduleCondition CharZeroCardCondition ProCondition ProConditionCharPCondition ProConditionFiniteDimensional FullCondition_2 ValuationCondition Dv SubmoduleCharZeroCondition UniformBoundsGeneralPosition FiniteDimensionalFinrankCondition_2 SubringContainsSpecialLinear FrameValuationCondition FullCondition_3 FullConditionCharZeroCondition ValuationCondition_8
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter ValuationHeightToolkit Submodule
noncomputable section
instance instEqTopIffSubfieldClass : subringPadicAlgCl 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem filterPrime : ∀ᶠ p in filterInProof, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
theorem filterNeBot : filterInProof.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) {W' : ValuationSubring K'}
theorem submoduleEqW : submoduleInProof_2 W 1 = 1 := (dif_pos W.one_mem).trans (map_one (IsLocalRing.residue W))
theorem surjectiveSubmodule : Function.Surjective (submoduleInProof_2 W) := fun a => by
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := W) a
  exact ⟨b, dif_pos b.2⟩
theorem algebraMapEqSubmodule [Algebra K K'] [o : subringMvPolynomial_3 W W'] (a : K) : algebraMap (ValuationSubringOverCondition W) (ValuationSubringOverCondition W') (submoduleInProof_2 W a) = submoduleInProof_2 W' (algebraMap K K' a) := o.boundedDegreeRename_2.2 a
end

variable {W : Wf 𝕜} (evalEqPow : ProConditionCharPCondition 𝕜) (hW : KillingFormToSubmoduleCondition W)
include evalEqPow hW
section
variable {K K' τ : Type} [Field K] [Field K'] [Algebra 𝕜 K] [subringPadicAlgCl 𝕜 K] [Algebra 𝕜 K'] [subringPadicAlgCl 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
theorem grpOverIdentity_7 (s : Finset τ) {U : τ → Submodule K K'} (f : ∀ i, (U i).FG) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)],
    grpOver (W K p) (W K' p) (∏ i ∈ s, U i) = ∏ i ∈ s, grpOver (W K p) (W K' p) (U i) := by
  induction s using Finset.cons_induction with
  | empty =>
    filter_upwards [(evalEqPow W hW K K').2.2.1 {1} (Set.finite_singleton _)] with p h _
    rw [Finset.prod_empty, Finset.prod_empty, one_eq_span, h.1, Set.image_singleton, submoduleEqW, one_eq_span]
  | cons i s hi ih =>
    filter_upwards [ih, ((evalEqPow W hW K K').2.2.2 _ _ (f i) (prodMembership s f)).1] with p a b _
    rw [Finset.prod_cons, Finset.prod_cons, b.1, a]
variable (K) in
theorem grpOverEqSpan_2 {s : Set K'} (f : s.Finite) (j : ℕ) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)],
    grpOver (W K p) (W K' p) (span K s ^ j) = span _ (submoduleInProof_2 (W K' p) '' s) ^ j := by
  filter_upwards [grpOverIdentity_7 evalEqPow hW (Finset.range j) fun _ => fg_span (R := K) f, (evalEqPow W hW K K').2.2.1 s f] with p a b _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range, b.1] at this
end

variable {ν : matrixInProof_2} {Ω Y R L : Type} [Field Ω] [Field Y] [Field R] [Field L] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra Ω L]
  [Algebra 𝕜 Ω] [subringPadicAlgCl 𝕜 Ω] [Algebra 𝕜 Y] [subringPadicAlgCl 𝕜 Y] [Algebra 𝕜 R] [subringPadicAlgCl 𝕜 R] [Algebra 𝕜 L] [subringPadicAlgCl 𝕜 L] {S : mvPowerSeries_3 ν Ω Y R} {m l : ℕ} (ι : Fin m → R →ₐ[Ω] L)
omit [Field Y] [Algebra Ω Y] [Algebra Y R] [Algebra 𝕜 Ω] [subringPadicAlgCl 𝕜 Ω] [Algebra 𝕜 Y] [subringPadicAlgCl 𝕜 Y] [Algebra 𝕜 R] [subringPadicAlgCl 𝕜 R] in
variable (S) in
theorem grpOverEqSpan_3 (X : Fin l → R) (j j' : ℕ) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W 𝕜 p) (W L p)], grpOver (W 𝕜 p) (W L p) (S.G ι 𝕜 X j j') =
    span _ (insert 1 (Set.range (submoduleInProof_2 (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span _ (Set.range (submoduleInProof_2 (W L p) ∘ ι i ∘ X)) ^ j' := by
  have f := (Set.finite_range (algebraMap Ω L ∘ S.t)).insert 1
  have g := fun i => (fg_span (R := 𝕜) (Set.finite_range (ι i ∘ X))).pow j'
  filter_upwards [((evalEqPow W hW 𝕜 L).2.2.2 _ _ ((fg_span f).pow j) (prodMembership Finset.univ g)).1, grpOverEqSpan_2 evalEqPow hW 𝕜 f j,
    grpOverIdentity_7 evalEqPow hW Finset.univ g, eventually_all.2 fun i => grpOverEqSpan_2 evalEqPow hW 𝕜 (Set.finite_range (ι i ∘ X)) j'] with p a b c d _
  rw [mvPowerSeries_3.G, a.1, b, c, Set.image_insert_eq, submoduleEqW, ← Set.range_comp]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [d i, ← Set.range_comp])

theorem polynomialIdentity [IsScalarTower 𝕜 Ω L] (rat : MvPolynomialAnalyticOnNhdCondition) (sec : ValuationConditionSubCondition) (subtypeEqIdeal : FullCondition_2 𝕜) (h : S.SubringLamCondition 𝕜) {a n e s c r : ℕ} (f : S.FullImpl a n e) {X : Fin l → R}
    (hX : span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c)) (hr : c + ν.κ + 1 ≤ a * r) :
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W 𝕜 p) (W L p)] [subringMvPolynomial_3 (W Ω p) (W L p)] C, GenLinMonPerfectFieldData p (submoduleInProof_2 (W L p) ∘ S.Z ι) C → ∀ j, p = s * j + r →
      span (ValuationSubringOverCondition (W Ω p)) (C '' (grpOver (W 𝕜 p) (W L p) (S.G ι 𝕜 X (ν.q * s) a) ^ j *
        grpOver (W 𝕜 p) (W L p) (S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) :)) =
      grpOver (W Ω p) (W L p) (∏ i, (S.E n a).map (ι i).toLinearMap) := by
  have := h.mapDomainEqDegree
  obtain ⟨-, _, _⟩ := h.tow
  have hι : ∀ i, ∀ᶠ p in filterInProof, ∃ β, matrixInProof_20 (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower 𝕜 R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars 𝕜).commutes c).symm
    exact (evalEqPow W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.boundedDegreeRename_2⟩
  have fx := Set.finite_range S.x
  filter_upwards [eventually_all.2 hι, (evalEqPow W hW Ω R).1, (evalEqPow W hW Ω Y).1, (evalEqPow W hW Y R).1, (evalEqPow W hW 𝕜 Ω).1, (evalEqPow W hW 𝕜 Y).1,
    (evalEqPow W hW 𝕜 R).1, subtypeEqIdeal W hW ν a n e Ω Y R S h f, (rat ν a n e).filter_mono (inf_le_left : filterInProof ≤ atTop), filterPrime,
    grpOverEqSpan_3 evalEqPow hW S ι X (ν.q * s) a, grpOverEqSpan_3 evalEqPow hW S ι S.x (ν.q * r) (a * r - (ν.κ + 1)),
    grpOverIdentity_7 evalEqPow hW Finset.univ fun i => (fgSpanFiniteRange (S := S) n a).map (ι i).toLinearMap,
    ((evalEqPow W hW Ω R).2.2.2 _ _ (fg_span (Set.finite_range X)) ((fg_span fx).pow c)).1, (evalEqPow W hW Ω R).2.2.1 _ (Set.finite_range X),
    grpOverEqSpan_2 evalEqPow hW Ω fx c, grpOverEqSpan_2 evalEqPow hW Ω fx (s + c)] with p hβ oneMemPow powBoundInProof oneBound mulBoundInProof_4 powBoundInProof_18 powDivisibility_2 sp rtImpl hp g1 g2 continuousLinearMapInProof b1Impl b2Impl b3Impl b4Impl _ _ C hC j hj
  obtain ⟨⟨_⟩, -⟩ := oneMemPow
  obtain ⟨⟨_⟩, -⟩ := powBoundInProof
  obtain ⟨⟨_⟩, -⟩ := oneBound
  obtain ⟨⟨_⟩, -⟩ := mulBoundInProof_4
  obtain ⟨⟨_⟩, -⟩ := powBoundInProof_18
  obtain ⟨⟨_⟩, _, _⟩ := powDivisibility_2
  obtain ⟨S', ok, primeInProof, etaleLam, eyImpl, ex, cardInProof_2⟩ := sp
  choose β hβ using hβ
  obtain ⟨ι', hι'⟩ : ∃ ι' : Fin m → ValuationSubringOverCondition (W R p) →ₐ[ValuationSubringOverCondition (W Ω p)] ValuationSubringOverCondition (W L p), ∀ i g, ι' i (submoduleInProof_2 _ g) = submoduleInProof_2 _ (ι i g) :=
    ⟨fun i => ⟨β i, fun c => by
      obtain ⟨c, rfl⟩ := surjectiveSubmodule _ c
      rw [algebraMapEqSubmodule, algebraMapEqSubmodule]
      exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2⟩
  haveI : IsScalarTower (ValuationSubringOverCondition (W 𝕜 p)) (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := surjectiveSubmodule _ c
    rw [algebraMapEqSubmodule, algebraMapEqSubmodule, algebraMapEqSubmodule, ← IsScalarTower.algebraMap_apply]
  have e1 : algebraMap _ (ValuationSubringOverCondition (W L p)) ∘ S'.t = submoduleInProof_2 _ ∘ algebraMap Ω L ∘ S.t := by
    rw [etaleLam]
    exact funext fun i => algebraMapEqSubmodule _ _
  have hDLeG : ∀ {l : ℕ} (X : Fin l → R) j j', S'.G ι' (ValuationSubringOverCondition (W 𝕜 p)) (submoduleInProof_2 _ ∘ X) j j' =
      span _ (insert 1 (Set.range (submoduleInProof_2 (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j *
        ∏ i, span _ (Set.range (submoduleInProof_2 (W L p) ∘ ι i ∘ X)) ^ j' := fun X j j' => by
    have e2 : ∀ i, ι' i ∘ submoduleInProof_2 _ ∘ X = submoduleInProof_2 _ ∘ ι i ∘ X := fun i => funext fun k => hι' i _
    simp only [mvPowerSeries_3.G, e1, e2]
  have eZ : submoduleInProof_2 (W L p) ∘ S.Z ι = S'.Z ι' := funext fun i => by
    rcases i with i | ⟨i, k⟩
    · exact (congrFun e1 i).symm
    · change submoduleInProof_2 _ (ι i (algebraMap Y R (S.y k))) = ι' i (algebraMap _ _ (S'.y k))
      rw [eyImpl, Function.comp_apply, algebraMapEqSubmodule, hι']
  have eVImpl : S'.V = span _ (submoduleInProof_2 (W R p) '' Set.range S.x) := by rw [mvPowerSeries_3.V, ex, Set.range_comp]
  have := sec ν p a n hp (ValuationSubringOverCondition (W 𝕜 p)) _ _ _ S' ok (rtImpl hp _ _ _ _ S' ok primeInProof) (ValuationSubringOverCondition (W L p)) m ι' l (submoduleInProof_2 _ ∘ X) s c j r C (eZ ▸ hC)
    (by rw [eVImpl, Set.range_comp, ← b2Impl.1, ← b3Impl, ← b4Impl, ← b1Impl.1]; exact congrArg _ hX) hj hr
  rw [g1, g2, ← hDLeG, ← hDLeG, ← ex, this, continuousLinearMapInProof]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cardInProof_2, grpOver, grpOver, Submodule.map_span, map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun g _ => hι' i g)
end
end UniformBoundedness.RelativeReductionModP.inlInr_2

namespace UniformBoundedness.RelativeReductionModP
open UniformBoundedness.ReductionModP hiding subringPadicAlgCl Wf KillingFormToSubmoduleCondition CharZeroCardCondition ProCondition ProConditionCharPCondition ProConditionFiniteDimensional FullCondition_2 ValuationCondition Dv SubmoduleCharZeroCondition UniformBoundsGeneralPosition FiniteDimensionalFinrankCondition_2 SubringContainsSpecialLinear FrameValuationCondition FullCondition_3 FullConditionCharZeroCondition ValuationCondition_8
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter ValuationHeightToolkit Submodule inlInr_2
theorem ratSec : FullConditionCharZeroCondition 𝕜 := by
  rintro charPOfInjectiveAlgebraMapAlgebra rat sec ⟨W, hW⟩ evalEqPow indFinBasis subtypeEqIdeal con val cut finValuation ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S h f L _ _ _ _ _ m ι l X s c l' b
    ⟨D₀, packInProof⟩ hs hX
    hb mNePolynomial
  have hI : ∀ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), c + ν.κ + 1 ≤ a * r := fun r hr =>
    (Finset.mem_Ico.1 hr).1.trans (Nat.le_mul_of_pos_left r (Nat.succ_pos'.trans_le f.le))
  have fractionRingAlgebraMap := (eventually_all_finset _).2 fun r hr => polynomialIdentity evalEqPow hW ι rat sec subtypeEqIdeal h f hX (hI r hr)
  have fU := prodMembership Finset.univ fun i => (fgSpanFiniteRange (S := S) n a).map (ι i).toLinearMap
  have subgroupInProof_16 := fgSpanFiniteRange_2 (k := 𝕜) (S := S) ι X (ν.q * s) a
  have frameIsForm := fun r => fgSpanFiniteRange_2 (k := 𝕜) (S := S) ι S.x (ν.q * r) (a * r - (ν.κ + 1))
  have halImpl := fun O u i D fr natDegreeBound w e => evalEqCoeff_2 (O := O) (u := u) (D := D) (i := i) ι finValuation h fr natDegreeBound hs hb mNePolynomial (w := w) e
    fun r hr => (Nat.add_le_add_right (Nat.le_add_left _ c) 1).trans (hI r hr)
  have hp : ∀ᶠ p in filterInProof, ∃ j, ∃ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), p = s * j + r :=
    ((eventually_ge_atTop (c + ν.κ + 1)).filter_mono (inf_le_left : filterInProof ≤ atTop)).mono fun p hp =>
      ⟨(p - (c + ν.κ + 1)) / s, c + ν.κ + 1 + (p - (c + ν.κ + 1)) % s,
        Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hs) _⟩, by
          have := Nat.div_add_mod (p - (c + ν.κ + 1)) s
          omega⟩
  generalize Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s) = I at *
  generalize ∏ i, (S.E n a).map (ι i).toLinearMap = U at *
  have hMemOfMemNhdsWithinIdentity : ValuationCondition W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) U := by
    filter_upwards [fractionRingAlgebraMap, (evalEqPow W hW Ω L).1] with p residueEqZero o _ C hC j r hr hj g hg
    obtain ⟨⟨_⟩, -⟩ := o
    obtain ⟨g', a1, -, a2⟩ := ((evalEqPow W hW Ω L).2.1 p U (C g)).1 ((residueEqZero r hr C hC j hj).le (subset_span ⟨g, hg, rfl⟩))
    exact ⟨g', a1, a2⟩
  obtain ⟨M₀, f₀, g₀⟩ := con W hW L _ _ D₀ s _ I _ packInProof hs subgroupInProof_16 frameIsForm
  obtain ⟨M, ⟨⟨ptsImage, valueEqZero_22, intermediateFieldInProof_7⟩, aevalEqZero⟩⟩ := exists_minimalFor_of_wellFoundedLT (fun M : Submodule 𝕜 L => M.FG ∧ (M : Set L) ⊆ U ∧
    ValuationCondition W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) M) (fun M => Module.finrank 𝕜 M)
    ⟨M₀ ⊓ U.restrictScalars 𝕜, f₀.of_le inf_le_left, fun _ h => h.2, cut W hW L _ _ D₀ s _ I _ packInProof hs subgroupInProof_16 frameIsForm M₀ Ω U f₀ fU g₀ hMemOfMemNhdsWithinIdentity⟩
  refine ⟨M, le_antisymm (span_le.2 valueEqZero_22) ?_, fun g hg O u i D fr natDegreeBound => ?_⟩
  · have hSpanEqBy_2 : (span Ω (M : Set L)).FG := by
      obtain ⟨t, rfl⟩ := ptsImage
      rw [span_span_of_tower]
      exact ⟨t, rfl⟩
    have := filterNeBot
    obtain ⟨p, residueEqZero, ⟨⟨_⟩, -⟩, ⟨⟨_⟩, _, _⟩, k1Impl, k2Impl, pp, gp, j, r, hr, hj⟩ := (fractionRingAlgebraMap.and ((evalEqPow W hW Ω L).1.and ((evalEqPow W hW 𝕜 L).1.and
      (((evalEqPow W hW Ω L).2.2.2 _ _ fU hSpanEqBy_2).1.and (((indFinBasis W hW L L).2 _ _ D₀ packInProof).and (filterPrime.and (Eventually.and intermediateFieldInProof_7 hp))))))).exists
    obtain ⟨D', fr', -⟩ := k2Impl
    obtain ⟨C, hC⟩ := charPOfInjectiveAlgebraMapAlgebra p (ValuationSubringOverCondition (W 𝕜 p)) _ _ _ D' pp fr'
    refine k1Impl.2.2 ((residueEqZero r hr C hC j hj).ge.trans (span_mono ?_))
    rintro _ ⟨g, hg, rfl⟩
    exact Set.image_mono subset_span (gp C hC j r hr hj g hg)
  · obtain ⟨w, e⟩ := O.valuation_surjective (max 1 (valueGroupInProof O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, valueGroupInProof O (ι j ∘ X) ^ a)
    obtain ⟨finsuppStrictBound, al⟩ := halImpl O u i D fr natDegreeBound w e
    refine (val W hW L _ _ D₀ s _ I _ packInProof hs subgroupInProof_16 frameIsForm M O u i D w ptsImage intermediateFieldInProof_7 fr natDegreeBound finsuppStrictBound al g hg).elim (·.trans_eq e) fun ⟨M', lt, g'⟩ => ?_
    have := Module.Finite.iff_fg.2 ptsImage
    have a1 := finrank_lt_finrank_of_lt lt
    exact absurd (aevalEqZero ⟨ptsImage.of_le lt.le, Set.Subset.trans lt.le valueEqZero_22, g'⟩ a1.le) a1.not_ge
end UniformBoundedness.RelativeReductionModP
