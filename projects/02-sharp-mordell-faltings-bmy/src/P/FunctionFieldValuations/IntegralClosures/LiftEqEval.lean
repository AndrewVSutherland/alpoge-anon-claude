import P.FunctionFieldValuations.IntegralClosures.IsAlgClosedInjOn

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V Module IsLocalRing EqOfHeqPropertyTheory
open scoped Classical

theorem liftEqEval (h : ContractData_8) : Lift := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c S hS extInProof_4 hd y hy
  obtain ⟨i1Impl, i2Impl, hV, -, -⟩ := h.basic K L W hW
  have i3Impl : ∀ V : OrderEmbOfFinCondition L W, submoduleInProof_4 (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  have := hfin.fintype
  obtain ⟨hg, huniq, hdegImpl, -⟩ := h.exact K L W hW f m Q ν
  obtain ⟨e, -, hspanImpl, hind, hmem⟩ := h.lattice K L W hW f ν.tr (pImpl c.D) inferInstance
  have he : ∀ i, e i ∈ pImpl c.D ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, e i ∈ V.V := fun i =>
    (hmem _).1 ⟨Pi.single i 1, fun j => by
      rw [Pi.single_apply]; split_ifs
      exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have hgl : ∀ i, c.ValuationSubringAlgebraMapCondition_4 fun V => V.polynomialIdentity (e i) := fun i =>
    (((h.sections K L W hW f ν.tr).1 c).2 _ (he i).1 (he i).2).2
  have ht : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.1.polynomialIdentity (c.t (b.detLog f)) ≠ 0 := fun b hb =>
    b.1.polynomialIdentityIffValuation_2.2 (c.unit b hb)
  have pick : ∀ O : ν.N.image fun b => b.detLog f, ∃ τ ∈ ν.N, ∃ σ ∈ ν.N, τ.detLog f = O ∧ σ.detLog f = O ∧ τ ≠ σ ∧
      τ.1 ∉ S := by
    rintro ⟨O, hO⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨b', hb', ne, eq⟩ := ν.pair b hb
    by_cases s : b.1 ∈ S
    · exact ⟨b', hb', b, hb, eq, rfl, ne, fun s' => ne (extInProof_4 _ hb' _ hb s' s eq)⟩
    · exact ⟨b, hb, b', hb', rfl, eq, ne.symm, s⟩
  choose τ htlInProof σ hMulEqCommute_3 residueFieldInProof_14 residueFieldInProof_10 ne τS using pick
  let val : ∀ b ∈ ν.N, (∀ V : isReducedCompleteOrthogonal W f, pImpl (c.E V.1)) →ₗ[ResidueField W] ResidueField W := fun b hb =>
    valueImpl (c.E b.1) b.2 _ (ht b (ν.on b hb)) (c.closed b (ν.on b hb)) ∘ₗ
      LinearMap.proj (φ := fun V : isReducedCompleteOrthogonal W f => pImpl (c.E V.1)) ⟨b.1, ν.on b hb⟩
  let δ := LinearMap.pi fun O => val _ (htlInProof O) - val _ (hMulEqCommute_3 O)
  have ker : ∀ z (hz : c.ValuationSubringAlgebraMapCondition_4 z), δ (fun V => ⟨z V.1, hz.1 V.1 V.2⟩) = 0 := fun z hz => funext fun O =>
    sub_eq_zero.2 (hz.2 _ _ (ν.on _ (htlInProof O)) (ν.on _ (hMulEqCommute_3 O)) ((residueFieldInProof_14 O).trans (residueFieldInProof_10 O).symm))
  have surj : Function.Surjective δ := fun a => by
    let w : AnalyticOnNhdSubfieldCondition L W → ResidueField W := Function.extend τ a 0
    have inj : Function.Injective τ := fun O O' e => Subtype.ext (by rw [← residueFieldInProof_14, e, residueFieldInProof_14])
    have w1Impl : ∀ O, w (τ O) = a O := inj.extend_apply a 0
    have finsuppStrictBound : ∀ b, (¬ ∃ O, τ O = b) → w b = 0 := fun b hb => Function.extend_apply' _ _ _ hb
    have : ∀ V : isReducedCompleteOrthogonal W f, ∃ z ∈ pImpl (c.E V.1), ∀ P ∈ detLogIff ν.N V.1,
        P.ev (z / V.1.polynomialIdentity (c.t (AnalyticOnNhdSubfieldCondition.detLog ⟨V.1, P⟩ f))) = w ⟨V.1, P⟩ := fun V => by
      by_cases s : V.1 ∈ S
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [finsuppStrictBound _ fun ⟨O, e⟩ => τS O (by rw [e]; exact s)]
        exact P.optionEquivLeftEqAeval (by simp)
      · exact separableEqEval h.matrixNeZero _ _ _ (fun P => ht ⟨V.1, P⟩ V.2) (fun P => c.closed ⟨V.1, P⟩ V.2)
          (le_trans (add_le_add_right (cardEqFilter ν V.1) _) (hd V.1 V.2 s)) fun P => w ⟨V.1, P⟩
    choose z hz hw using this
    refine ⟨fun V => ⟨z V, hz V⟩, funext fun O => ?_⟩
    have e1 := hw ⟨_, ν.on _ (htlInProof O)⟩ (τ O).2 (pairIff.2 (htlInProof O))
    have e2 := hw ⟨_, ν.on _ (hMulEqCommute_3 O)⟩ (σ O).2 (pairIff.2 (hMulEqCommute_3 O))
    have e3Impl := finsuppStrictBound (σ O) fun ⟨O', e⟩ => ne O (by
      rw [← e, show O' = O from Subtype.ext (by rw [← residueFieldInProof_14, e, residueFieldInProof_10])])
    exact (congrArg₂ (· - ·) (e1.trans (w1Impl O)) (e2.trans e3Impl)).trans (sub_zero _)
  have card : ν.N.card ≤ 2 * Fintype.card (ν.N.image fun b => b.detLog f) := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image τ ∪ Finset.univ.image σ) fun b hb => ?_)
      ((Finset.card_union_le _ _).trans (by
        rw [two_mul]; exact add_le_add Finset.card_image_le Finset.card_image_le))
    let O : ν.N.image fun b => b.detLog f := ⟨b.detLog f, Finset.mem_image_of_mem _ hb⟩
    rcases (huniq _ _ (ν.on _ (htlInProof O)) (ν.on _ (hMulEqCommute_3 O)) ((residueFieldInProof_14 O).trans (residueFieldInProof_10 O).symm) (ne O)).2 b (ν.on b hb) (residueFieldInProof_14 O)
      with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
  have dim : finrank (ResidueField W) (∀ V : isReducedCompleteOrthogonal W f, pImpl (c.E V.1)) ≤
      finrank K (pImpl c.D) + Fintype.card (ν.N.image fun b => b.detLog f) := by
    have e1 := degreeLeGenus c.D
    have e2 := hdegImpl c
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype] at e2 hg
    have e3Impl : ∑ V : isReducedCompleteOrthogonal W f, (2 * (canonicalHeights_2 (c.E V.1) : ℤ) + (2 * V.1.g - 2)) =
        ∑ V : isReducedCompleteOrthogonal W f, 2 * (c.E V.1).degree := Finset.sum_congr rfl fun V _ => by
      have := (h.matrixNeZero _ V.1.AlgebraicClosureMvPolynomialCarrier).1 (c.E V.1) (by
        by_cases s : V.1 ∈ S
        · have := (hS _ s).1
          rw [(hS _ s).2, map_zero]
          unfold OrderEmbOfFinCondition.g at this
          omega
        · have := hd _ V.2 s
          unfold OrderEmbOfFinCondition.g ValuationSubringTranscendentalPair.rangeBound at this
          omega)
      unfold OrderEmbOfFinCondition.g
      omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at e3Impl
    rw [finrank_pi_fintype]
    unfold canonicalHeights_2 at e1 e3Impl
    omega
  have := yMemSubmodule_12 δ surj (fun i V => ⟨V.1.polynomialIdentity (e i), (hgl i).1 V.1 V.2⟩)
    (LinearIndependent.of_comp (LinearMap.pi fun V : isReducedCompleteOrthogonal W f => (pImpl (c.E V.1)).subtype ∘ₗ
      LinearMap.proj (φ := fun V : isReducedCompleteOrthogonal W f => pImpl (c.E V.1)) V) hind) (fun i => ker _ (hgl i)) dim (ker y hy)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
  choose a' ha' using fun i => residue_surjective (a i)
  refine ⟨∑ i, (a' i : K) • e i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i).1, fun V hV => ?_⟩
  obtain ⟨e1, e2⟩ := polynomialIdentityEqIsLocalRing V e (fun i => (he i).2 V hV) a'
  refine ⟨e1, e2.trans ?_⟩
  simpa [ha'] using congrArg Subtype.val (congrFun ha ⟨V, hV⟩)

end Arithmetic.FunctionFieldValuations
