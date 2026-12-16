import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace CastNcardHscardTheory

open MvPolynomial IsLocalRing

variable {L K : Type} [Field L] [Field K] [Algebra L K]

abbrev residueFieldInProof_6 (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) :
    Algebra L (ResidueField O) :=
  ((residue O).comp ((algebraMap L K).codRestrict O hL)).toAlgebra

open Classical in
def finrankBound (O : ValuationSubring K) (a : K) : ResidueField O :=
  if h : a ∈ O then residue O ⟨a, h⟩ else 0

variable {O : ValuationSubring K}

theorem finrankBoundEqIsLocalRing {a : K} (h : a ∈ O) : finrankBound O a = residue O ⟨a, h⟩ := by
  simp [finrankBound, h]

theorem finrankBoundIdentity_42 {a c : K} (ha : a ∈ O) (hc : c ∈ O) : finrankBound O (a + c) = finrankBound O a + finrankBound O c := by
  rw [finrankBoundEqIsLocalRing ha, finrankBoundEqIsLocalRing hc, finrankBoundEqIsLocalRing (add_mem ha hc), ← map_add]; rfl

theorem finrankBoundIdentity_34 {a c : K} (ha : a ∈ O) (hc : c ∈ O) : finrankBound O (a * c) = finrankBound O a * finrankBound O c := by
  rw [finrankBoundEqIsLocalRing ha, finrankBoundEqIsLocalRing hc, finrankBoundEqIsLocalRing (mul_mem ha hc), ← map_mul]; rfl

theorem finrankBoundEqP : finrankBound O 1 = 1 := by
  rw [finrankBoundEqIsLocalRing O.one_mem, ← map_one (residue O)]; rfl

theorem resultantNeZero_2 {a : K} (ha : a ∈ O) : finrankBound O a ≠ 0 ↔ O.valuation a = 1 := by
  rw [finrankBoundEqIsLocalRing ha, residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]

theorem hahnSeriesEqCoeff_3 {a : K} (ha : a ∈ O) (ha' : a⁻¹ ∈ O) : finrankBound O a⁻¹ = (finrankBound O a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0
    have : finrankBound O 0 = 0 := by rw [finrankBoundEqIsLocalRing O.zero_mem]; exact map_zero (residue O)
    rw [inv_zero, this, inv_zero]
  have h1 : finrankBound O a * finrankBound O a⁻¹ = 1 := by rw [← finrankBoundIdentity_34 ha ha', mul_inv_cancel₀ h0, finrankBoundEqP]
  exact eq_inv_of_mul_eq_one_right h1

theorem aMembership_43 {a : K} (h : O.valuation a = 1) : a ∈ O ∧ a⁻¹ ∈ O := by
  refine ⟨(O.valuation_le_one_iff a).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

variable [Algebra L (ResidueField O)]

theorem aevalIdentity_819 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = finrankBound O (algebraMap L K a))
    {ι : Type} (z : ι → K) (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι L) :
    aeval z P ∈ O ∧ finrankBound O (aeval z P) = aeval (fun i => finrankBound O (z i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact ⟨hL a, (halg a).symm⟩
  | add P Q hP hQ =>
    simp only [map_add]; exact ⟨add_mem hP.1 hQ.1, by rw [finrankBoundIdentity_42 hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hP.1 (hz i), by rw [finrankBoundIdentity_34 hP.1 (hz i), hP.2]⟩

theorem aevalIdentityAlgebraicIndependent (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = finrankBound O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O)
    (h : AlgebraicIndependent L fun i => finrankBound O (z i)) : LinearIndependentCondition L O z := by
  intro P hP
  have hr := aevalIdentity_819 hL halg z hz P
  rw [← resultantNeZero_2 hr.1, hr.2]
  intro h0
  exact hP (algebraicIndependent_iff.1 h P h0)

theorem algebraicIndependentGtFinrankBound (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = finrankBound O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O) (h : LinearIndependentCondition L O z) :
    AlgebraicIndependent L fun i => finrankBound O (z i) := by
  refine algebraicIndependent_iff.2 fun P h0 => ?_
  by_contra hP
  have hr := aevalIdentity_819 hL halg z hz P
  exact (resultantNeZero_2 hr.1).2 (h P hP) (hr.2.trans h0)


theorem finrankBoundMemC (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = finrankBound O (algebraMap L K a))
    (X : Model L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chartImpl b))
    (hO : (O : Set K) = X.localRingImpl b q) (hx : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O)
    (C : Subfield (ResidueField O)) (extInProof_5 : ∀ a : L, algebraMap L (ResidueField O) a ∈ C)
    (hValueNonneg_34 : ∀ i, finrankBound O (X.x i) ∈ C) {w : K} (hw : w ∈ O) : finrankBound O w ∈ C := by
  have hchart : ∀ a ∈ X.chartImpl b, a ∈ O ∧ finrankBound O a ∈ C := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      show X.x i / X.x b ∈ O ∧ finrankBound O (X.x i / X.x b) ∈ C
      rw [div_eq_mul_inv]
      refine ⟨mul_mem (hx i).1 (hx b).2, ?_⟩
      rw [finrankBoundIdentity_34 (hx i).1 (hx b).2, hahnSeriesEqCoeff_3 (hx b).1 (hx b).2]
      exact C.mul_mem (hValueNonneg_34 i) (C.inv_mem (hValueNonneg_34 b))
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact extInProof_5 a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [finrankBoundIdentity_42 ha.1 hc.1]; exact C.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [finrankBoundIdentity_34 ha.1 hc.1]; exact C.mul_mem ha.2 hc.2⟩
  have hw' : w ∈ X.localRingImpl b q := by rw [← hO]; exact hw
  obtain ⟨s, hs, hMulMemAdjoin⟩ := hw'
  have hs0 : (s : K) ≠ 0 := dNeZero hs
  have hsi : (s : K)⁻¹ ∈ O := by rw [← SetLike.mem_coe, hO]; exact localRingMembership hs
  have h1 := hchart _ s.2
  have h2 := hchart _ hMulMemAdjoin
  have hWEqWittVector : w = ((s : K) * w) * (s : K)⁻¹ := by field_simp
  rw [hWEqWittVector, finrankBoundIdentity_34 h2.1 hsi, hahnSeriesEqCoeff_3 h1.1 hsi]
  exact C.mul_mem h2.2 (C.inv_mem h1.2)

omit [Algebra L K] in
theorem isAlgebraicFinrankBound (A' : Subalgebra L (ResidueField O)) {x : K} (hx : x ∈ O)
    (P : Polynomial K) (hPc : ∀ d, P.coeff d ∈ O ∧ finrankBound O (P.coeff d) ∈ A')
    (hPx : P.eval x = 0) (hlead : O.valuation P.leadingCoeff = 1) :
    IsAlgebraic A' (finrankBound O x) := by
  have hl : P ∈ Polynomial.lifts O.subtype :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun d => ⟨⟨_, (hPc d).1⟩, rfl⟩
  obtain ⟨isoInProof_2, hMulIdentity_11⟩ := hl
  replace hMulIdentity_11 : isoInProof_2.map O.subtype = P := hMulIdentity_11
  have hcoeff : ∀ d, residue O (isoInProof_2.coeff d) = finrankBound O (P.coeff d) := by
    intro d
    have h : (isoInProof_2.coeff d : K) = P.coeff d := by rw [← hMulIdentity_11, Polynomial.coeff_map]; rfl
    rw [finrankBoundEqIsLocalRing (hPc d).1]
    exact congrArg _ (Subtype.ext h)
  have hQl : isoInProof_2.map (residue O) ∈ Polynomial.lifts (algebraMap A' (ResidueField O)) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun d =>
      ⟨⟨(isoInProof_2.map (residue O)).coeff d, by rw [Polynomial.coeff_map, hcoeff]; exact (hPc d).2⟩, rfl⟩
  obtain ⟨Q', hQ'⟩ := hQl
  replace hQ' : Q'.map (algebraMap A' (ResidueField O)) = isoInProof_2.map (residue O) := hQ'
  refine ⟨Q', ?_, ?_⟩
  · rintro rfl
    have h0 : (isoInProof_2.map (residue O)).coeff P.natDegree = 0 := by
      rw [← hQ', Polynomial.map_zero, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, hcoeff] at h0
    exact (resultantNeZero_2 (hPc _).1).2 hlead h0
  · have logHeightLeFinrank : isoInProof_2.eval (⟨x, hx⟩ : O) = 0 := by
      have h := Polynomial.eval₂_at_apply (p := isoInProof_2) O.subtype ⟨x, hx⟩
      rw [← Polynomial.eval_map, hMulIdentity_11] at h
      exact Subtype.ext (h.symm.trans hPx)
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_map, finrankBoundEqIsLocalRing hx,
      Polynomial.eval₂_at_apply, logHeightLeFinrank, map_zero]

theorem rangeEqIdeal : ArithmeticCondition_514 := by
  intro hDiv L K _ _ _ _ X E Y n p hn hp hX
  classical
  obtain ⟨u, hu⟩ := hn
  obtain ⟨t, ht⟩ := hp
  have htKImpl : AlgebraicIndependent L (fun j => (t j : K)) :=
    ht.1.map' (f := E.val) Subtype.val_injective
  obtain ⟨B, hResidueField_6, hB⟩ :=
    exists_isTranscendenceBasis_superset (s := Set.range fun j => (t j : K)) htKImpl.to_subtype_range
  have hNatDegreeLeN_3 : Cardinal.mk B = Cardinal.mk (Fin n) := by
    rw [hB.cardinalMk_eq_trdeg, hu.cardinalMk_eq_trdeg]
  obtain ⟨s, hsB, hBs, hscard⟩ : ∃ s : Finset K, (↑s : Set K) ⊆ B ∧
      B ⊆ Set.range (fun j => (t j : K)) ∪ ↑s ∧ s.card + p = n := by
    obtain ⟨eB⟩ := Cardinal.eq.1 hNatDegreeLeN_3
    have : Finite B := Finite.of_equiv _ eB.symm
    have hCardinalIdentity : B.Finite := Set.toFinite B
    have hBcard : hCardinalIdentity.toFinset.card = n := by
      rw [← Set.ncard_eq_toFinset_card B hCardinalIdentity, ← Nat.card_coe_set_eq, Nat.card_congr eB,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsub : Finset.univ.image (fun j => (t j : K)) ⊆ hCardinalIdentity.toFinset := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact hCardinalIdentity.mem_toFinset.2 (hResidueField_6 ⟨j, rfl⟩)
    have himgImpl : (Finset.univ.image (fun j => (t j : K))).card = p := by
      rw [Finset.card_image_of_injective _ htKImpl.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨hCardinalIdentity.toFinset \ Finset.univ.image (fun j => (t j : K)), ?_, ?_, ?_⟩
    · intro c hc
      exact hCardinalIdentity.mem_toFinset.1 (Finset.mem_sdiff.1 hc).1
    · intro c hc
      by_cases hct : c ∈ Set.range (fun j => (t j : K))
      · exact Or.inl hct
      · refine Or.inr (Finset.mem_coe.2 (Finset.mem_sdiff.2
          ⟨hCardinalIdentity.mem_toFinset.2 hc, fun h => hct ?_⟩))
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        exact ⟨j, hj⟩
    · have hle := Finset.card_le_card hsub
      rw [hBcard, himgImpl] at hle
      rw [Finset.card_sdiff_of_subset hsub, hBcard, himgImpl]
      omega
  have hE : ∀ a ∈ E, a ∈ IntermediateField.adjoin L (Set.range fun j => (Y.x j : K)) := by
    intro a ha
    have h := IntermediateField.adjoin_map L (Set.range Y.x) E.val
    rw [Y.adjoin_x, ← Set.range_comp] at h
    have ha' : a ∈ IntermediateField.map E.val ⊤ :=
      (IntermediateField.mem_map _).2 ⟨⟨a, ha⟩, trivial, rfl⟩
    rw [h] at ha'
    exact ha'
  set subgroupZModInl : Set K := Set.range (fun j => (Y.x j : K)) ∪ ↑s with rangeInProof_124
  have uniformPoints_4 : ∀ c ∈ B, c ∈ IntermediateField.adjoin L subgroupZModInl := by
    intro c hc
    rcases hBs hc with ⟨j, rfl⟩ | hc'
    · have h := hE _ (t j).2
      exact IntermediateField.adjoin.mono L _ _ Set.subset_union_left h
    · exact IntermediateField.subset_adjoin L subgroupZModInl (Or.inr hc')
  have hIsAlgebraicEqBy_2 : ∀ a : K, IsAlgebraic (Algebra.adjoin L subgroupZModInl) a := by
    intro a
    have h1 : IsAlgebraic (Algebra.adjoin L (Set.range (Subtype.val : B → K))) a :=
      hB.isAlgebraic.isAlgebraic a
    have hle : Algebra.adjoin L (Set.range (Subtype.val : B → K)) ≤
        (IntermediateField.adjoin L subgroupZModInl).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      exact uniformPoints_4 c c.2
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (h1.tower_top_of_subalgebra_le hle)
  have hrel : ∀ i, ∃ P : Polynomial K, P ≠ 0 ∧ (∀ d, P.coeff d ∈ Algebra.adjoin L subgroupZModInl) ∧
      P.eval (X.x i) = 0 := by
    intro i
    obtain ⟨P, hP0, hP⟩ := hIsAlgebraicEqBy_2 (X.x i)
    refine ⟨P.map (algebraMap (Algebra.adjoin L subgroupZModInl) K),
      (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hP0, fun d => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (P.coeff d).2
    · rw [Polynomial.eval_map_algebraMap]; exact hP
  choose P hP0 hPc hPx using hrel
  refine ⟨Finset.univ.image X.x ∪ Finset.univ.image (fun j => (Y.x j : K)) ∪ s ∪
    Finset.univ.image (fun i => (P i).leadingCoeff), ?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    refine ⟨⟨⟨fun ⟨i, hi⟩ => X.x_ne i hi, fun ⟨j, hj⟩ => Y.x_ne j (by exact_mod_cast hj)⟩,
      fun h0 => hB.1.ne_zero ⟨0, hsB h0⟩ rfl⟩,
      fun ⟨i, hi⟩ => hP0 i (Polynomial.leadingCoeff_eq_zero.1 hi)⟩
  intro O hdInProof hT
  obtain ⟨hL, -, z, hzO, hResidueField_4⟩ := hDiv L K X n O ⟨u, hu⟩ hX hdInProof
  obtain ⟨-, b, q, hO⟩ := hdInProof
  have hxu : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O := fun i => aMembership_43 (hT _ (by simp))
  have hYLePow : ∀ j, O.valuation (Y.x j : K) = 1 := fun j => hT _ (by simp)
  have hsuImpl : ∀ c ∈ s, c ∈ O := fun c hc => (aMembership_43 (hT c (by simp [hc]))).1
  have hcu : ∀ i, O.valuation (P i).leadingCoeff = 1 := fun i => hT _ (by simp)
  refine ⟨hYLePow, ?_⟩
  let _ : Algebra L (IsLocalRing.ResidueField O) := residueFieldInProof_6 O hL
  have halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = finrankBound O (algebraMap L K a) :=
    fun a => (finrankBoundEqIsLocalRing (hL a)).symm
  have hGK : ∀ c ∈ subgroupZModInl, c ∈ O := by
    rintro c (⟨j, rfl⟩ | hc)
    · exact (aMembership_43 (hYLePow j)).1
    · exact hsuImpl c hc
  set G : Set (IsLocalRing.ResidueField O) := finrankBound O '' subgroupZModInl with circleMapInProof_7
  set A' := Algebra.adjoin L G with adjoinInProof_16
  have hR0Impl : ∀ a ∈ Algebra.adjoin L subgroupZModInl, a ∈ O ∧ finrankBound O a ∈ A' := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact ⟨hGK a ha, Algebra.subset_adjoin ⟨a, ha, rfl⟩⟩
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact A'.algebraMap_mem a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [finrankBoundIdentity_42 ha.1 hc.1]; exact A'.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [finrankBoundIdentity_34 ha.1 hc.1]; exact A'.mul_mem ha.2 hc.2⟩
  set C := algebraicClosure (IntermediateField.adjoin L G) (IsLocalRing.ResidueField O) with hvalidInProof
  have hmemC : ∀ y, y ∈ C ↔ IsAlgebraic A' y := fun y =>
    mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff
  have hValueNonneg_34 : ∀ i, finrankBound O (X.x i) ∈ C := fun i => (hmemC _).2
    (isAlgebraicFinrankBound A' (hxu i).1 (P i) (fun d => hR0Impl _ (hPc i d)) (hPx i) (hcu i))
  have extInProof_5 : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a ∈ C := fun a =>
    (hmemC _).2 (isAlgebraic_algebraMap (⟨_, A'.algebraMap_mem a⟩ : A'))
  have hallImpl : ∀ y : IsLocalRing.ResidueField O, IsAlgebraic A' y := by
    intro y
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective y
    have h := finrankBoundMemC hL halg X b q hO hxu C.toSubfield extInProof_5 hValueNonneg_34 w.2
    rw [finrankBoundEqIsLocalRing w.2] at h
    exact (hmemC _).1 h
  have : Algebra.IsAlgebraic A' (IsLocalRing.ResidueField O) := ⟨hallImpl⟩
  obtain ⟨evalFinrankIdentity, hExistsIsTranscendenceBasisSubset_2, topInProof_63⟩ := exists_isTranscendenceBasis_subset (R := L) G
  have hFiniteRangeIdentity : G.Finite := ((Set.finite_range _).union s.finite_toSet).image _
  have hSubsetIdentity_3 : evalFinrankIdentity.Finite := hFiniteRangeIdentity.subset hExistsIsTranscendenceBasisSubset_2
  have hz' := algebraicIndependentGtFinrankBound hL halg z hzO hResidueField_4
  have h1 : Cardinal.mk (Fin (n - 1)) ≤ Cardinal.mk evalFinrankIdentity := by
    rw [topInProof_63.cardinalMk_eq_trdeg]; exact hz'.cardinalMk_le_trdeg
  have h2 : n - 1 ≤ evalFinrankIdentity.ncard := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard hSubsetIdentity_3] at h1; exact_mod_cast h1
  set submonoidInProof := finrankBound O '' Set.range (fun j => (Y.x j : K)) with submonoidFinrankBound
  have h3 : evalFinrankIdentity.ncard ≤ (evalFinrankIdentity ∩ submonoidInProof).ncard + s.card := by
    have hsub : evalFinrankIdentity ⊆ (evalFinrankIdentity ∩ submonoidInProof) ∪ finrankBound O '' ↑s := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := hExistsIsTranscendenceBasisSubset_2 hy
      rcases hc with hc | hc
      · exact Or.inl ⟨hy, c, hc, rfl⟩
      · exact Or.inr ⟨c, hc, rfl⟩
    have h4 := Set.ncard_image_le (f := finrankBound O) (s := (↑s : Set K)) s.finite_toSet
    rw [Set.ncard_coe_finset] at h4
    calc evalFinrankIdentity.ncard ≤ ((evalFinrankIdentity ∩ submonoidInProof) ∪ finrankBound O '' ↑s).ncard :=
          Set.ncard_le_ncard hsub ((hSubsetIdentity_3.inter_of_left _).union (s.finite_toSet.image _))
      _ ≤ (evalFinrankIdentity ∩ submonoidInProof).ncard + (finrankBound O '' ↑s).ncard := Set.ncard_union_le _ _
      _ ≤ (evalFinrankIdentity ∩ submonoidInProof).ncard + s.card := by omega
  have h4 : p - 1 ≤ (evalFinrankIdentity ∩ submonoidInProof).ncard := by omega
  have hSubmonoidEqInterOfLeft : (evalFinrankIdentity ∩ submonoidInProof).Finite := hSubsetIdentity_3.inter_of_left _
  have h5 : Cardinal.mk (Fin (p - 1)) ≤ Cardinal.mk ↥(evalFinrankIdentity ∩ submonoidInProof) := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard hSubmonoidEqInterOfLeft]; exact_mod_cast h4
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h5
  have hσ : ∀ i, ∃ j, finrankBound O (Y.x j : K) = (e i : IsLocalRing.ResidueField O) := by
    intro i
    obtain ⟨c, ⟨j, rfl⟩, hc⟩ := (e i).2.2
    exact ⟨j, hc⟩
  choose σ hσ using hσ
  refine ⟨σ, aevalIdentityAlgebraicIndependent hL halg _ (fun i => (aMembership_43 (hYLePow (σ i))).1) ?_⟩
  have hind := topInProof_63.1.comp (fun i => (⟨e i, (e i).2.1⟩ : evalFinrankIdentity))
    (by
      intro i i' h
      have h' := congrArg Subtype.val h
      exact e.injective (Subtype.ext h'))
  convert hind using 1
  funext i
  exact hσ i

end CastNcardHscardTheory

theorem arithmeticCondition_100 : ArithmeticCondition_514 := by
  exact CastNcardHscardTheory.rangeEqIdeal

end Arithmetic.GeneralTypeModels
