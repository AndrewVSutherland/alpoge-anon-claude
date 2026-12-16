import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

namespace Arithmetic.FunctionFieldValuations
namespace ToFinsetNonemptySmulNonnegTheory
open AlgebraicFunctionFields.V IsLocalRing WithZero
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem polynomialIdentityEqIsLocalRing (V : OrderEmbOfFinCondition L W) {ι : Type} (s : Finset ι) (a : ι → W) {e : ι → L} (he : ∀ i, e i ∈ V.V) :
    V.polynomialIdentity (∑ i ∈ s, (a i : K) • e i) = ∑ i ∈ s, residue W (a i) • V.polynomialIdentity (e i) := by
  have m : ∀ i, (a i : K) • e i ∈ V.V := fun i => by
    rw [Algebra.smul_def]; exact mul_mem ((V.above _).2 (a i).2) (he i)
  induction s using Finset.induction_on with
  | empty => simp [V.polynomialIdentityEqZero]
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, V.polynomialIdentityIdentity_2 (m i) (sum_mem fun j _ => m j), ih, Algebra.smul_def,
      Algebra.smul_def, V.polynomialIdentityIdentity ((V.above _).2 (a i).2) (he i), V.polynomialIdentityEqAlgebraMap]

section Field
variable [IsAlgClosed K] [submoduleInProof_4 K L]

theorem valuationEqOne_2 (pairIdentity : f ≠ 0) (P : valuationSubringInProof K L) : P.1 f ≤ 1 ∧ (natDegreeBound K f)⁻ P = 0 ∨ 1 < P.1 f ∧ exp ((natDegreeBound K f)⁻ P) = P.1 f := by
  have := subtypeIdentity_3 (k := K) pairIdentity P
  refine (le_or_gt (P.1 f) 1).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, by rwa [max_eq_right h.le] at this⟩
  rwa [max_eq_left h, ← exp_zero, exp_inj] at this

theorem qMemIdealDep (pairIdentity : f ≠ 0) : f ∈ pImpl (natDegreeBound K f)⁻ := withZeroIff.2 fun P => subtypeIdentity_3 (k := K) pairIdentity P ▸ le_max_right _ _

theorem equivEqZero (pairIdentity : f ≠ 0) {D : Dv K L} {y : L} (h : y ∈ pImpl (D + (natDegreeBound K f)⁻)) (h' : f * y ∈ pImpl (D + (natDegreeBound K f)⁻)) :
    y ∈ pImpl D := withZeroIff.2 fun P => by
  rcases valuationEqOne_2 pairIdentity P with ⟨-, e⟩ | ⟨l, e⟩
  · simpa only [Finsupp.add_apply, e, add_zero] using withZeroIff.1 h P
  · have := withZeroIff.1 h' P
    rw [Finsupp.add_apply, exp_add, e, map_mul, mul_comm] at this
    exact le_of_mul_le_mul_right this (zero_lt_one.trans l)

theorem bound (pairIdentity : f ≠ 0) {x : L} (h : ∀ P : valuationSubringInProof K L, P.1 f ≤ 1 → P.1 x ≤ 1) : ∃ n : ℕ, x ∈ pImpl (n • (natDegreeBound K f)⁻) := by
  obtain ⟨E, -, hE⟩ := valueNonneg_168 (k := K) x
  obtain ⟨M, hM⟩ := E.finite_range.bddAbove
  refine ⟨M.toNat, withZeroIff.2 fun P => ?_⟩
  rw [Finsupp.smul_apply]
  rcases valuationEqOne_2 pairIdentity P with ⟨l, e⟩ | ⟨l, e⟩
  · rw [e, smul_zero]; exact h P l
  · rw [← e, ← exp_zero, exp_lt_exp] at l
    refine (withZeroIff.1 hE P).trans (exp_le_exp.2 ((hM ⟨P, rfl⟩).trans ?_))
    rw [nsmul_eq_mul]
    nlinarith [Int.self_le_toNat M, Int.natCast_nonneg M.toNat]

theorem split [CharZero K] (h : ExpSymSubmoduleValuationSubringData) (pairIdentity : f ≠ 0) {D : Dv K L} (hD : 2 * (genusImpl K L : ℤ) - 1 ≤ D.degree) {x : L}
    (hx : x ∈ pImpl (D + (natDegreeBound K f)⁻ + (natDegreeBound K f)⁻)) : ∃ b ∈ pImpl (D + (natDegreeBound K f)⁻), x - f * b ∈ pImpl (D + (natDegreeBound K f)⁻) := by
  obtain ⟨b, hb, hα⟩ := (h K L).2 (D + (natDegreeBound K f)⁻) D (le_add_of_nonneg_right (negPart_nonneg _)) hD
    (fun P => if P.1 f ≤ 1 then 0 else x / f) fun P => by
      rcases valuationEqOne_2 pairIdentity P with ⟨l, e⟩ | ⟨l, e⟩
      · simp [l]
      · have := withZeroIff.1 hx P
        rw [Finsupp.add_apply, exp_add, e] at this
        simpa only [l.not_ge, ite_false, map_div₀, div_le_iff₀ (zero_lt_one.trans l)] using this
  refine ⟨b, hb, withZeroIff.2 fun P => ?_⟩
  rcases valuationEqOne_2 pairIdentity P with ⟨l, e⟩ | ⟨l, e⟩
  · refine P.1.map_sub_le (by simpa only [Finsupp.add_apply, e, add_zero] using withZeroIff.1 hx P) ?_
    simpa using mul_le_mul' l (withZeroIff.1 hb P)
  · have := hα P
    simp only [Pi.sub_apply, l.not_ge, ite_false] at this
    rw [show x - f * b = (x / f - b) * f by field_simp, map_mul, Finsupp.add_apply, exp_add, e]
    exact mul_le_mul' this le_rfl

end Field

variable [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] (h : SignIdentityContractData) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem natDegreeEqZeroLocus (hf : Transcendental K f) (E : Submodule K L) [FiniteDimensional K E] (b : L)
    (H : ∀ (l : K), ∀ u ∈ E, W.valuation l < 1 → (∀ V ∈ isReducedCompleteOrthogonal W f, l • (b - u) ∈ V.V) →
      ∃ u' ∈ E, ∀ V ∈ isReducedCompleteOrthogonal W f, u' ∈ V.V ∧ V.polynomialIdentity u' = V.polynomialIdentity (l • (b - u))) :
    ∃ u ∈ E, ∀ V ∈ isReducedCompleteOrthogonal W f, b - u ∈ V.V := by
  by_cases hb : b ∈ E
  · exact ⟨b, hb, fun V _ => by simp⟩
  obtain ⟨l, analyticAtInProof, hl⟩ := E.exists_dual_map_eq_bot_of_notMem hb inferInstance
  have hl : ∀ u ∈ E, l u = 0 := fun u hu => hl.le ⟨u, hu, rfl⟩
  obtain ⟨e, -, sp, ind, he⟩ := h.lattice K L W hW f hf (E ⊔ K ∙ b) inferInstance
  have toSubmoduleInProof_2 := fun i => (he (e i)).1 ⟨Pi.single i 1, fun j => by
    rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have : ∃ j, l (e j) ≠ 0 := by
    by_contra! z
    have : Submodule.span K (Set.range e) ≤ LinearMap.ker l := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact z j)
    exact analyticAtInProof (this (sp.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))))
  obtain ⟨j, hj⟩ := this
  obtain ⟨i, -, top⟩ := Finset.univ.exists_max_image (fun i => W.valuation (l (e i))) ⟨j, Finset.mem_univ j⟩
  have i0 : W.valuation (l (e i)) ≠ 0 := fun z => hj (by simpa [z] using top j (Finset.mem_univ j))
  obtain ⟨u, hu, _, hc, eq⟩ := Submodule.mem_sup.1 (toSubmoduleInProof_2 i).1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
  have c0 : c ≠ 0 := fun z => i0 (by simp [← eq, z, hl u hu])
  have m : -(c⁻¹ • u) ∈ E := E.neg_mem (E.smul_mem _ hu)
  have eq' : c • (b - -(c⁻¹ • u)) = e i := by rw [← eq, sub_neg_eq_add, smul_add, smul_inv_smul₀ c0, add_comm]
  rcases lt_or_ge (W.valuation c) 1 with lt | ge
  · obtain ⟨u', hu', r⟩ := H c _ m lt (eq' ▸ (toSubmoduleInProof_2 i).2)
    rw [eq'] at r
    obtain ⟨a, ha, singleIdentity⟩ := (he (e i - u')).2 ⟨sub_mem (toSubmoduleInProof_2 i).1 (Submodule.mem_sup_left hu'),
      fun V rangeIff_2 => sub_mem ((toSubmoduleInProof_2 i).2 V rangeIff_2) (r V rangeIff_2).1⟩
    have z := Fintype.linearIndependent_iff.1 ind (fun j => residue W ⟨a j, ha j⟩) (funext fun V => by
      have := polynomialIdentityEqIsLocalRing V.1 Finset.univ (fun j => ⟨a j, ha j⟩) fun j => (toSubmoduleInProof_2 j).2 _ V.2
      rw [← singleIdentity, V.1.redIdentity ((toSubmoduleInProof_2 i).2 _ V.2) (r _ V.2).1, (r _ V.2).2, sub_self] at this
      simpa using this.symm)
    have := congrArg l singleIdentity
    rw [map_sub, hl u' hu', sub_zero, map_sum] at this
    refine absurd (congrArg W.valuation this) (ne_of_gt (W.valuation.map_sum_lt i0 fun j _ => ?_))
    have lt := (W.valuation_lt_one_iff _).1 ((residue_eq_zero_iff _).1 (z j))
    rw [map_smul, smul_eq_mul, map_mul]
    exact (mul_le_mul' le_rfl (top j (Finset.mem_univ j))).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 i0) lt)
  · refine ⟨_, m, fun V rangeIff_2 => ?_⟩
    rw [(eq_inv_smul_iff₀ c0).2 eq', Algebra.smul_def]
    refine mul_mem ((V.above _).2 ((W.valuation_le_one_iff _).1 ?_)) ((toSubmoduleInProof_2 i).2 V rangeIff_2)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ ge

theorem twoInProof_5 {c c' : SubringResidueFieldUnitData W f} (ht : ∀ O, c'.t O = c.t O * if f ∈ O then 1 else f)
    (hE : ∀ V ∈ isReducedCompleteOrthogonal W f, c'.E V = c.E V + (natDegreeBound (ResidueField W) (V.polynomialIdentity f))⁻) {y y' : ∀ V : OrderEmbOfFinCondition L W, V.AlgebraicClosureMvPolynomialCarrier}
    (e : ∀ V ∈ isReducedCompleteOrthogonal W f, y' V = V.polynomialIdentity f * y V) (hy : c'.ValuationSubringAlgebraMapCondition_4 y) (hy' : c'.ValuationSubringAlgebraMapCondition_4 y') : c.ValuationSubringAlgebraMapCondition_4 y := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  have pairIdentity : ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity f ≠ 0 := fun V m z => ((hV V).2.2.1 f).1 m (z ▸ isAlgebraic_zero)
  refine ⟨fun V m => ?_, fun b b' m m' q => ?_⟩
  · obtain ⟨_, -⟩ := hV V
    exact equivEqZero (pairIdentity V m) (hE V m ▸ hy.1 V m) (hE V m ▸ e V m ▸ hy'.1 V m)
  by_cases n : f ∈ b.detLog f
  · have := hy.2 b b' m m' q
    rwa [ht, ht, ite_eq_left n, ite_eq_left (q ▸ n), mul_one, mul_one] at this
  · have := hy'.2 b b' m m' q
    rwa [ht, ht, ite_eq_right n, ite_eq_right (q ▸ n), e _ m, e _ m', mul_comm _ f, mul_comm _ f,
      b.1.polynomialIdentityIdentity m.1 ((b.1.V.valuation_le_one_iff _).1 (c.unit b m).le),
      b'.1.polynomialIdentityIdentity m'.1 ((b'.1.V.valuation_le_one_iff _).1 (c.unit b' m').le), mul_div_mul_left _ _ (pairIdentity _ m),
      mul_div_mul_left _ _ (pairIdentity _ m')] at this

variable {m : ℕ} {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q)

theorem transcendentalEqFinrank (c : SubringResidueFieldUnitData W f) (hc : ∀ V ∈ isReducedCompleteOrthogonal W f, 2 * V.g - 1 + ν.rangeBound V ≤ (c.E V).degree) :
    2 * (genusImpl K L : ℤ) - 1 ≤ c.D.degree := by
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  have e := (h.exact K L W hW f m Q ν).2.2.1 c
  have n := ν.count
  rw [finsum_mem_eq_finite_toFinset_sum _ fin] at e n
  have s := Finset.card_eq_sum_card_fiberwise (f := fun b : AnalyticOnNhdSubfieldCondition L W => b.1) (s := ν.N) (t := fin.toFinset)
    fun b hb => fin.mem_toFinset.2 (ν.on b hb)
  have : ∑ V ∈ fin.toFinset, (2 * V.g - 2 + ν.rangeBound V) < ∑ V ∈ fin.toFinset, (c.E V).degree :=
    Finset.sum_lt_sum_of_nonempty (fin.toFinset_nonempty.2 ne) fun V m => by
      have := hc V (fin.mem_toFinset.1 m); omega
  rw [Finset.sum_add_distrib] at this
  have : (ν.N.card : ℤ) = ∑ V ∈ fin.toFinset, ν.rangeBound V := by rw [s]; simp [ValuationSubringTranscendentalPair.rangeBound]
  omega

theorem polynomialIdentity_2 (c : SubringResidueFieldUnitData W f) (hc : ∀ V ∈ isReducedCompleteOrthogonal W f, 2 * V.g - 1 + ν.rangeBound V ≤ (c.E V).degree) {x : L}
    (hx : x ∈ pImpl (c.D + (natDegreeBound K f)⁻ + (natDegreeBound K f)⁻)) (valuationBound : ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) :
    ∃ b ∈ pImpl (c.D + (natDegreeBound K f)⁻), x - f * b ∈ pImpl (c.D + (natDegreeBound K f)⁻) ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, b ∈ V.V := by
  have pairIdentity : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨sec, ⟨p, pt, sumInProof, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨c', ht, hD, hE⟩ := add c p 1
  simp only [one_smul, zpow_one, pt, sumInProof] at ht hD hE
  obtain ⟨b, hb, ha⟩ := split h.matrixNeZero pairIdentity (transcendentalEqFinrank h hW ν c hc) hx
  have m₁ : ∀ u ∈ pImpl c.D, b - u ∈ pImpl (c.D + (natDegreeBound K f)⁻) := fun u hu =>
    sub_mem hb (withZeroExpLeExpLe (le_add_of_nonneg_right (negPart_nonneg _)) hu)
  have m₂ : ∀ u ∈ pImpl c.D, x - f * (b - u) ∈ pImpl (c.D + (natDegreeBound K f)⁻) := fun u hu => by
    convert add_mem ha (mulMemAdd_2 hu (qMemIdealDep pairIdentity)) using 1; ring
  obtain ⟨u, hu, r⟩ := natDegreeEqZeroLocus h hW ν.tr (pImpl c.D) b fun l u hu lt r => by
    have matrixIdentity_5 : ∀ V : OrderEmbOfFinCondition L W, algebraMap K L l ∈ V.V := fun V => (V.above l).2 ((W.valuation_le_one_iff _).1 lt.le)
    refine h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V rangeIff_2 _ => hc V rangeIff_2) _
      (twoInProof_5 h hW ht (fun V rangeIff_2 => pE V rangeIff_2 ▸ hE V) (fun V rangeIff_2 => ?_)
        ((sec c').2 _ (hD ▸ Submodule.smul_mem _ l (m₁ u hu)) r).2
        ((sec c').2 (f * l • (b - u) - algebraMap K L l * x) ?_ fun V rangeIff_2 =>
          sub_mem (mul_mem rangeIff_2.1 (r V rangeIff_2)) (mul_mem (matrixIdentity_5 V) (valuationBound V rangeIff_2))).2)
    · rw [V.redIdentity (mul_mem rangeIff_2.1 (r V rangeIff_2)) (mul_mem (matrixIdentity_5 V) (valuationBound V rangeIff_2)), V.polynomialIdentityIdentity rangeIff_2.1 (r V rangeIff_2),
        V.polynomialIdentityIdentity (matrixIdentity_5 V) (valuationBound V rangeIff_2), V.polynomialIdentityEqAlgebraMap ⟨l, (V.above l).1 (matrixIdentity_5 V)⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 lt), map_zero, zero_mul, sub_zero]
    · rw [hD]
      convert Submodule.smul_mem _ (-l) (m₂ u hu) using 1
      simp only [Algebra.smul_def, map_neg]; ring
  exact ⟨_, m₁ u hu, m₂ u hu, r⟩

end ToFinsetNonemptySmulNonnegTheory
open ToFinsetNonemptySmulNonnegTheory AlgebraicFunctionFields.V

theorem generateInProof_4 (h : SignIdentityContractData) : GenerateImpl := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hd x hx
  have pairIdentity : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, top, cl, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨hx', valuationBound⟩ := (cl x).1 hx
  obtain ⟨n, hn⟩ := bound pairIdentity ((top x).1 hx')
  have pos : 0 ≤ (natDegreeBound K f)⁻ := negPart_nonneg _
  replace hn : x ∈ pImpl ((n + 2) • (natDegreeBound K f)⁻) := withZeroExpLeExpLe (nsmul_le_nsmul_left pos (by omega)) hn
  clear hx hx'
  obtain ⟨-, ⟨p, -, sumInProof, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  induction n generalizing x with
  | zero => exact genMembership ⟨hn, valuationBound⟩
  | succ n ih =>
    obtain ⟨c, -, hD, hE⟩ := add p p n
    have e : c.D + (natDegreeBound K f)⁻ = (n + 2) • (natDegreeBound K f)⁻ := by rw [hD, sumInProof, natCast_zsmul, add_smul, two_smul]; abel
    obtain ⟨b, hb, ha, submoduleInProof_8⟩ := polynomialIdentity_2 h hW ν c (fun V rangeIff_2 => by
      rw [hE, pE V rangeIff_2, map_add]
      exact le_add_of_le_of_nonneg (hd V rangeIff_2) (OfSubmoduleQuotientExpEqOneTheory.degreeNonneg (smul_nonneg (by simp) (negPart_nonneg _))))
      (by rw [e, ← succ_nsmul]; exact hn) valuationBound
    rw [e] at ha hb
    have memSupportIffCoeffSum : f ∈ pImpl (2 • (natDegreeBound K f)⁻) := withZeroExpLeExpLe (by rw [two_smul]; exact le_add_of_nonneg_right pos) (qMemIdealDep pairIdentity)
    simpa using add_mem (ih (fun V rangeIff_2 => sub_mem (valuationBound V rangeIff_2) (mul_mem rangeIff_2.1 (submoduleInProof_8 V rangeIff_2))) ha)
      (mul_mem (genMembership (x := f) (by exact ⟨memSupportIffCoeffSum, fun V rangeIff_2 => rangeIff_2.1⟩)) (ih submoduleInProof_8 hb))

end Arithmetic.FunctionFieldValuations
