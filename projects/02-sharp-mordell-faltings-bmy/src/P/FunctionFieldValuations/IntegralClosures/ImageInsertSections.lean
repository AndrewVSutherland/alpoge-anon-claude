import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.InsertIdemCardEqThreeTheory
open AlgebraicFunctionFields.V
open scoped Classical

theorem finiteDimensionalAdjoin {α : Type} {s : Set α} (hs : s.Finite) (g : α → ℤ) :
    ∑ᶠ V ∈ s, g V = ∑ V ∈ hs.toFinset, g V :=
  finsum_mem_eq_finite_toFinset_sum g hs

theorem filterBound_19 {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {y : β} (hy : y ∈ N.image φ) :
    2 ≤ (N.filter fun a => φ a = y).card := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨b', hb', ne, e⟩ := h2 b hb
  have : ({b, b'} : Finset α) ⊆ N.filter (fun a => φ a = φ b) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hb, rfl⟩
    · exact Finset.mem_filter.2 ⟨hb', e⟩
  have := Finset.card_le_card this
  rwa [Finset.card_pair ne.symm] at this

theorem imageLeCard_2 {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) :
    2 * (N.image φ).card ≤ N.card := by
  rw [Finset.card_eq_sum_card_image φ N, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y hy => filterBound_19 N φ h2 hy

theorem imageLeCard_3 {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {b1Impl b2Impl b3Impl : α} (m1 : b1Impl ∈ N) (prodEqMul : b2Impl ∈ N)
    (maxLeMaxRightMap : b3Impl ∈ N) (hNeInProof_7 : b1Impl ≠ b2Impl) (hNeInProof_22 : b3Impl ≠ b1Impl) (n32 : b3Impl ≠ b2Impl)
    (e2 : φ b1Impl = φ b2Impl) (e3Impl : φ b1Impl = φ b3Impl) : 2 * (N.image φ).card + 1 ≤ N.card := by
  have key : ∑ _y ∈ N.image φ, 2 < ∑ y ∈ N.image φ, (N.filter fun a => φ a = y).card := by
    refine Finset.sum_lt_sum (fun y hy => filterBound_19 N φ h2 hy) ⟨φ b1Impl, Finset.mem_image_of_mem φ m1, ?_⟩
    have : ({b1Impl, b2Impl, b3Impl} : Finset α) ⊆ N.filter (fun a => φ a = φ b1Impl) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨m1, rfl⟩
      · exact Finset.mem_filter.2 ⟨prodEqMul, e2.symm⟩
      · exact Finset.mem_filter.2 ⟨maxLeMaxRightMap, e3Impl.symm⟩
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨b1Impl, b2Impl, b3Impl, hNeInProof_7, hNeInProof_22.symm, n32.symm, rfl⟩] at this
    omega
  rw [Finset.sum_const, smul_eq_mul] at key
  rw [Finset.card_eq_sum_card_image φ N]
  omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K} {f : L} (h : ModelConditionModelConditionData) (hW : ∀ q : ℚ, (q : K) ∈ W) {m : ℕ}
  {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q)

include h hW ν in
theorem triv : ∃ c : SubringResidueFieldUnitData W f, c.D = 0 ∧ ∀ V, c.E V = 0 := by
  obtain ⟨c, -⟩ := (h.sections K L W hW f ν.tr).2.1
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-1)
  exact ⟨c', by rw [hD]; simp, fun V => by rw [hE]; simp⟩

include h hW ν in
theorem existsCharZeroIsAlgClosed (c : SubringResidueFieldUnitData W f) : ∃ c' : SubringResidueFieldUnitData W f, c'.D = -c.D ∧ ∀ V, c'.E V = -c.E V := by
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-2)
  exact ⟨c', by rw [hD]; abel, fun V => by rw [hE]; abel⟩

include h hW ν in
theorem existsCastSubmatrix (N' : Finset (AnalyticOnNhdSubfieldCondition L W)) (hN' : ∀ b ∈ N', b.1 ∈ isReducedCompleteOrthogonal W f) :
    ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (V.g - 1) + N'.card ≤ ((genusImpl K L : ℤ) - 1) + (N'.image fun b => b.detLog f).card := by
  obtain ⟨c, hD, hE⟩ := triv h hW ν
  have := h.modelCondition K L W hW f ν.tr c N' hN'
  simp only [hD, hE, map_zero, zero_add, finsum_zero] at this
  linarith

include h hW ν in
theorem cardEqGenus : 2 * ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (V.g - 1) + ν.N.card = 2 * (genusImpl K L : ℤ) - 2 ∧
    ν.N.card = 2 * (ν.N.image fun b => b.detLog f).card := by
  have hfin := (h.closure K L W hW f ν.tr).1
  have h1 := existsCastSubmatrix h hW ν ν.N ν.on
  have h2 := imageLeCard_2 ν.N (fun b => b.detLog f) ν.pair
  have h3 := ν.count
  have e : ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (V.g - 1) := by
    rw [finiteDimensionalAdjoin hfin, finiteDimensionalAdjoin hfin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h3
  constructor <;> omega

include h hW ν in
theorem bMembership_4 {b b' : AnalyticOnNhdSubfieldCondition L W} (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (hb' : b'.1 ∈ isReducedCompleteOrthogonal W f) (hl : b.detLog f = b'.detLog f)
    (hNeInProof : b ≠ b') : b ∈ ν.N := by
  have hc := cardEqGenus h hW ν
  by_contra isIntegralAdjoin_72
  by_cases hBMembershipIdentity_8 : b' ∈ ν.N
  · have := existsCastSubmatrix h hW ν (insert b ν.N) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact ν.on x hx)
    rw [Finset.card_insert_of_notMem isIntegralAdjoin_72, Finset.image_insert,
      Finset.insert_eq_of_mem (Finset.mem_image.2 ⟨b', hBMembershipIdentity_8, hl.symm⟩)] at this
    push_cast at this
    omega
  · have := existsCastSubmatrix h hW ν (insert b (insert b' ν.N)) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb'
      · exact ν.on x hx)
    have c1 : (insert b (insert b' ν.N)).card = ν.N.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hNeInProof, isIntegralAdjoin_72]), Finset.card_insert_of_notMem hBMembershipIdentity_8]
    have c2 : ((insert b (insert b' ν.N)).image fun b => b.detLog f).card ≤
        (ν.N.image fun b => b.detLog f).card + 1 := by
      rw [Finset.image_insert, Finset.image_insert, hl, Finset.insert_idem]
      exact Finset.card_insert_le _ _
    rw [c1] at this
    push_cast at this
    omega

end InsertIdemCardEqThreeTheory

theorem abelianVarietyIff_4 (h : ModelConditionModelConditionData) : ValuationSubringMvPolynomial := by
  unfold ValuationSubringMvPolynomial ValuationSubringCondition_16 ValuationSubringCondition_8 IsAlgClosedCharZeroCondition_9
  intro K L _ _ _ _ _ _ W hW f m Q ν
  have hc := InsertIdemCardEqThreeTheory.cardEqGenus h hW ν
  have hfin := (h.closure K L W hW f ν.tr).1
  refine ⟨?_, fun b b' hb hb' hl hNeInProof => ?_, fun c => ?_, ?_⟩
  · have e : ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (V.g - 1) := by
      rw [InsertIdemCardEqThreeTheory.finiteDimensionalAdjoin hfin, InsertIdemCardEqThreeTheory.finiteDimensionalAdjoin hfin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    omega
  · have isIntegralAdjoin_72 := InsertIdemCardEqThreeTheory.bMembership_4 h hW ν hb hb' hl hNeInProof
    refine ⟨isIntegralAdjoin_72, fun b'' hbImpl hWEqBy => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    have hBMembershipIdentity_8 := InsertIdemCardEqThreeTheory.bMembership_4 h hW ν hb' hb hl.symm (Ne.symm hNeInProof)
    have hBMembershipIdentity_4 := InsertIdemCardEqThreeTheory.bMembership_4 h hW ν hbImpl hb hWEqBy.symm hcon.1
    have := InsertIdemCardEqThreeTheory.imageLeCard_3 ν.N (fun b => b.detLog f) ν.pair isIntegralAdjoin_72 hBMembershipIdentity_8 hBMembershipIdentity_4 hNeInProof hcon.1 hcon.2 hl hWEqBy
    omega
  · obtain ⟨c', hD', hEImpl⟩ := InsertIdemCardEqThreeTheory.existsCharZeroIsAlgClosed h hW ν c
    have g1 := h.modelCondition K L W hW f ν.tr c ν.N ν.on
    have g2 := h.modelCondition K L W hW f ν.tr c' ν.N ν.on
    simp only [hD', hEImpl, map_neg] at g2
    simp only [InsertIdemCardEqThreeTheory.finiteDimensionalAdjoin hfin] at g1 g2 hc ⊢
    rw [Finset.sum_neg_distrib] at g2
    omega
  · have hloc : ∀ U, HermiteCondition W U → detLog W f⁻¹ U = detLog W f U := fun U hU =>
      (h.contractInProof K L W hW f ν.tr U hU).2.1
    have hcs : isReducedCompleteOrthogonal W f⁻¹ = isReducedCompleteOrthogonal W f := (h.closure K L W hW f ν.tr).2.2.1
    have hbl : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.detLog f⁻¹ = b.detLog f := fun b => hloc _ ((h.basic K L W hW).2.2.2.1 b).1
    refine ⟨⟨ν.N, ν.logLeLogHeight, fun c => ν.tr (IsAlgebraic.inv_iff.1 c), ?_, ?_, ?_, ν.off, ν.inj, ?_, ?_⟩,
      rfl, rfl⟩
    · intro b hb
      rw [hcs]
      exact ν.on b hb
    · intro j
      rw [hcs]
      exact ν.hMem_4 j
    · intro b hb
      obtain ⟨b', h1, h2, h3⟩ := ν.pair b hb
      exact ⟨b', h1, h2, by rw [hbl, hbl, h3]⟩
    · intro j
      rw [hbl, hloc _ ((h.basic K L W hW).2.2.2.2 (Q j)).1]
      exact ν.centre j
    · rw [hcs]
      exact ν.count

end Arithmetic.FunctionFieldValuations
