import P.FunctionFieldValuations.IntegralClosures.ExistsLift2

namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V IsLocalRing SmulNonnegDTheory

theorem factorialBoundTwo (h : ContractData) : ArithmeticAbelianHeightsCondition_15 := by
  classical
  intro K L _ _ _ _ _ _ W hW f m Q ν factorialBound evalEqOne
  obtain ⟨V₀, h₀, wt⟩ : ∃ V₀ ∈ isReducedCompleteOrthogonal W f, 2 * V₀.g - 2 + ν.formallySmoothIsLocalRing V₀ ≤ 0 := by
    by_contra! c
    exact evalEqOne c
  have two := (h.exact K L W hW f m Q ν).2.1
  have fin := (h.closure K L W hW f ν.tr).1
  have logLeFinrank := ν.count
  set A := ν.N.filter fun b => b.1 = V₀ with hA
  set M := Finset.univ.filter fun j => (ν.logLeLogHeight j).1 = V₀ with hM
  have iterateAttributeLe : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have mM : ∀ j, j ∈ M ↔ (ν.logLeLogHeight j).1 = V₀ := fun j => by simp [hM]
  replace wt : 2 * V₀.g - 2 + (A.card + M.card) ≤ 0 := by convert wt; simp [ValuationSubringTranscendentalPair.formallySmoothIsLocalRing, ValuationSubringTranscendentalPair.rangeBound, hA, hM]
  obtain ⟨b, b', hb, mb', l, hEdge⟩ : ∃ b b' : AnalyticOnNhdSubfieldCondition L W, b.1 = V₀ ∧ b'.1 ∈ isReducedCompleteOrthogonal W f ∧ b.detLog f = b'.detLog f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    have eA : A = ν.N := Finset.filter_true_of_mem fun b a => e.ge (ν.on b a)
    have mulBoundInProof_3 : M = Finset.univ := Finset.filter_true_of_mem fun j _ => e.ge (ν.hMem_4 j)
    rw [← e, finsum_mem_singleton] at logLeFinrank
    rw [eA, mulBoundInProof_3, Finset.card_univ, Fintype.card_fin] at wt
    omega
  have ne : b ≠ b' := fun e => hEdge (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  have bN' := (two b' b mb' (hb ▸ h₀) l.symm ne.symm).1
  have bAImpl := (iterateAttributeLe b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, bAImpl⟩
  have g₀ : V₀.g = 0 := by
    have : 0 ≤ V₀.g := Int.natCast_nonneg _
    omega
  have self : ∀ c ∈ ν.N, ∀ c' ∈ ν.N, c.1 = V₀ → c'.1 = V₀ → c.detLog f = c'.detLog f → c = c' := fun c a c' a' p p' q => by
    by_contra n
    have key : ∀ d ∈ ν.N, d.1 = V₀ → b.detLog f = d.detLog f → d = b := fun d x y z =>
      (only d (ν.on d x) z).resolve_right fun e => hEdge (e ▸ y)
    have : 2 < A.card := Finset.two_lt_card.2 ⟨b, bAImpl, c, (iterateAttributeLe _).2 ⟨a, p⟩, c', (iterateAttributeLe _).2 ⟨a', p'⟩,
      fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
      fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
    omega
  obtain ⟨x, tr, ofRealIdentity, keep, cenImpl, one⟩ := toAddMonoidHomDistinct h hW ν h₀ mb' hEdge g₀ self
  have valuationBound : ∀ V, V ∈ isReducedCompleteOrthogonal W x ↔ V ∈ isReducedCompleteOrthogonal W f ∧ V ≠ V₀ := fun V => by rw [ofRealIdentity]; rfl
  have sum : ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (2 * V.g - 2) = -2 + ∑ᶠ V ∈ isReducedCompleteOrthogonal W x, (2 * V.g - 2) := by
    rw [ofRealIdentity]
    conv_lhs => rw [← Set.insert_eq_of_mem h₀, ← Set.insert_sdiff_singleton]
    rw [finsum_mem_insert _ (by simp) (fin.subset Set.sdiff_subset), g₀]; rfl
  refine ⟨x, ?_, ofRealIdentity ▸ Set.ncard_sdiff_singleton_lt_of_mem h₀ fin⟩
  by_cases one' : A.card ≤ 1
  · have powMemMem : ∀ c ∈ ν.N, c.1 = V₀ → c = b := fun c a p => Finset.card_le_one.1 one' _ ((iterateAttributeLe _).2 ⟨a, p⟩) _ bAImpl
    have matrixInProof_133 := Finset.card_le_one.1 (show M.card ≤ 1 by omega)
    have subsetAdjoinInlMem : ∀ c, c ∈ ν.N \ {b, b'} ↔ c ∈ ν.N ∧ ¬ (c = b ∨ c = b') := fun c => by simp
    refine ⟨⟨ν.N \ {b, b'}, fun j => if (ν.logLeLogHeight j).1 = V₀ then b' else ν.logLeLogHeight j, tr, fun c a => ?_, fun j => ?_,
      fun c a => ?_, fun j a => ?_, fun i j e => ?_, fun j => ?_, ?_⟩⟩
    · obtain ⟨a, a'⟩ := (subsetAdjoinInlMem c).1 a
      exact (valuationBound _).2 ⟨ν.on c a, fun p => a' (.inl (powMemMem c a p))⟩
    · split_ifs with p
      · exact (valuationBound _).2 ⟨mb', hEdge⟩
      · exact (valuationBound _).2 ⟨ν.hMem_4 j, p⟩
    · obtain ⟨a, a'⟩ := (subsetAdjoinInlMem c).1 a
      obtain ⟨c', p, q, r⟩ := ν.pair c a
      refine ⟨c', (subsetAdjoinInlMem _).2 ⟨p, fun o => a' (only c (ν.on c a) ?_)⟩, q, keep _ _ r⟩
      rcases o with rfl | rfl
      exacts [r, l.trans r]
    · obtain ⟨a, a'⟩ := (subsetAdjoinInlMem _).1 a
      split_ifs at a a' with p
      exacts [a' (.inr rfl), ν.off j a]
    · dsimp only at e
      split_ifs at e with p q q
      exacts [matrixInProof_133 _ ((mM _).2 p) _ ((mM _).2 q), (ν.off j (e ▸ bN')).elim, (ν.off i (e ▸ bN')).elim, ν.inj e]
    · split_ifs with p
      exacts [(keep _ _ l.symm).trans ((one _ _ hb p).trans (cenImpl j)), cenImpl j]
    · have := Finset.le_card_sdiff {b, b'} ν.N
      have := Finset.card_pair ne
      omega
  · have subsetAdjoinInlMem : ∀ c, c ∈ ν.N \ A ↔ c ∈ ν.N ∧ c.1 ≠ V₀ := fun c => by simp +contextual [iterateAttributeLe]
    have mulBoundInProof_3 : M = ∅ := Finset.card_eq_zero.1 (by omega)
    refine ⟨⟨ν.N \ A, ν.logLeLogHeight, tr, fun c a => (valuationBound _).2 ⟨ν.on c ((subsetAdjoinInlMem c).1 a).1, ((subsetAdjoinInlMem c).1 a).2⟩,
      fun j => (valuationBound _).2 ⟨ν.hMem_4 j, fun p => by simpa [mulBoundInProof_3] using (mM j).2 p⟩, fun c a => ?_,
      fun j a => ν.off j ((subsetAdjoinInlMem _).1 a).1, ν.inj, cenImpl, ?_⟩⟩
    · obtain ⟨c', p, q, r⟩ := ν.pair c ((subsetAdjoinInlMem c).1 a).1
      by_cases o : c'.1 = V₀
      · obtain ⟨d, dA, nd⟩ := Finset.exists_mem_ne (not_le.1 one') c'
        obtain ⟨sumSubDistribSubEqAddNegGt, d₀⟩ := (iterateAttributeLe d).1 dA
        obtain ⟨d', p', q', r'⟩ := ν.pair d sumSubDistribSubEqAddNegGt
        exact ⟨d', (subsetAdjoinInlMem _).2 ⟨p', fun s => q' (self _ p' _ sumSubDistribSubEqAddNegGt s d₀ r')⟩,
          fun e => nd (self _ sumSubDistribSubEqAddNegGt _ p d₀ o (r'.symm.trans (e ▸ r.symm))),
          (keep _ _ r').trans ((one _ _ d₀ o).trans (keep _ _ r))⟩
      · exact ⟨c', (subsetAdjoinInlMem _).2 ⟨p, o⟩, q, keep _ _ r⟩
    · have := Finset.le_card_sdiff A ν.N
      omega

end Arithmetic.FunctionFieldValuations
