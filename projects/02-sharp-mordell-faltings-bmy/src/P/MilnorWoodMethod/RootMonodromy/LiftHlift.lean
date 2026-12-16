import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Polynomial Equiv

namespace Arithmetic.MilnorWood.RootMonodromy
open _root_.Arithmetic.MilnorWood.Order

variable {d : ℕ}

private def toLexInProof_7 (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

private theorem injectiveToLex : Function.Injective toLexInProof_7 := by
  intro z w h
  simp only [toLexInProof_7, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private def rootsToList (b : Fin d → ℂ) (i : Fin d) : ℂ := (orderEqLeadingCoeff b).roots.toList.getD i 0

private theorem rootsEqD (hR : MonicNatDegreeCondition) (b : Fin d → ℂ) : (orderEqLeadingCoeff b).roots.toList.length = d := by
  obtain ⟨-, hdegImpl, -⟩ := hR d b
  rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hdegImpl]

private theorem prodIdentity_171 (hR : MonicNatDegreeCondition) (b : Fin d → ℂ) :
    orderEqLeadingCoeff b = ∏ i, (X - C (rootsToList b i)) := by
  obtain ⟨hmonImpl, hdegImpl, -⟩ := hR d b
  have hl := rootsEqD hR b
  have hcard : (orderEqLeadingCoeff b).roots.card = (orderEqLeadingCoeff b).natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
  calc orderEqLeadingCoeff b = ((orderEqLeadingCoeff b).roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonImpl hcard).symm
    _ = (((orderEqLeadingCoeff b).roots.toList.map fun a => X - C a)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    _ = ∏ i, (X - C (rootsToList b i)) := by
        rw [← Fin.prod_univ_getElem]
        refine Fintype.prod_equiv (finCongr (by simp [hl])) _ _ fun i => ?_
        have hi : (i : ℕ) < (orderEqLeadingCoeff b).roots.toList.length := by simpa using i.2
        simp [rootsToList, List.getElem?_eq_getElem hi]

private theorem injectiveInProof_211 (hR : MonicNatDegreeCondition) (b : SubmoduleColIdentityCondition d) : Function.Injective (rootsToList b.1) := by
  intro i j h
  have hl := rootsEqD hR b.1
  have hn : ((orderEqLeadingCoeff b.1).roots.toList).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact nodup_roots b.2
  have hi : (i : ℕ) < (orderEqLeadingCoeff b.1).roots.toList.length := by rw [hl]; exact i.2
  have hj : (j : ℕ) < (orderEqLeadingCoeff b.1).roots.toList.length := by rw [hl]; exact j.2
  simp only [rootsToList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at h
  exact Fin.ext (hn.getElem_inj_iff.mp h)

private def tupleSort_3 (b : SubmoduleColIdentityCondition d) (i : Fin d) : ℂ :=
  rootsToList b.1 (Tuple.sort (fun j => toLexInProof_7 (rootsToList b.1 j)) i)

private theorem tupleSortIdentity_2 (hR : MonicNatDegreeCondition) (b : SubmoduleColIdentityCondition d) : orderEqLeadingCoeff b.1 = ∏ i, (X - C (tupleSort_3 b i)) := by
  rw [prodIdentity_171 hR b.1]
  exact (Equiv.prod_comp _ fun i => X - C (rootsToList b.1 i)).symm

private theorem strictMonoGtToLex (hR : MonicNatDegreeCondition) (b : SubmoduleColIdentityCondition d) :
    StrictMono fun i => toLex ((tupleSort_3 b i).re, (tupleSort_3 b i).im) := by
  have hm := Tuple.monotone_sort fun j => toLexInProof_7 (rootsToList b.1 j)
  exact hm.strictMono_of_injective
    (injectiveToLex.comp ((injectiveInProof_211 hR b).comp (Tuple.sort _).injective))

private theorem injectiveTupleSort (hR : MonicNatDegreeCondition) (b : SubmoduleColIdentityCondition d) : Function.Injective (tupleSort_3 b) :=
  (injectiveInProof_211 hR b).comp (Tuple.sort _).injective

private theorem tupleSortIdentity (hR : MonicNatDegreeCondition) (b : SubmoduleColIdentityCondition d) (a : Fin d → ℂ)
    (h : orderEqLeadingCoeff b.1 = ∏ i, (X - C (a i))) : ∃ σ : Perm (Fin d), ∀ i, tupleSort_3 b (σ i) = a i := by
  have key : ∀ c : Fin d → ℂ, (∏ i, (X - C (c i))).roots = Finset.univ.val.map c := by
    intro c
    rw [Finset.prod_eq_multiset_prod, show (fun i => X - C (c i)) = (fun a => X - C a) ∘ c from rfl,
      ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hroots : Finset.univ.val.map a = Finset.univ.val.map (tupleSort_3 b) := by
    rw [← key, ← key, ← h, ← tupleSortIdentity_2 hR b]
  have hmem : ∀ i, ∃ j, tupleSort_3 b j = a i := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    rw [hroots, Multiset.mem_map] at this
    obtain ⟨j, -, hj⟩ := this
    exact ⟨j, hj⟩
  choose τ hτ using hmem
  have hsurj : Function.Surjective τ := fun j => by
    have : tupleSort_3 b j ∈ Finset.univ.val.map a := by
      rw [hroots]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp this
    exact ⟨i, injectiveTupleSort hR b (by rw [hτ, hi])⟩
  exact ⟨Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, hτ⟩

open Classical in
private def arithmeticInProof_330 (z : Fin d → ℂ) : ℝ :=
  if h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ then h.choose else 1

private theorem normBoundInProof_178 {z : Fin d → ℂ} (hz : Function.Injective z) :
    0 < arithmeticInProof_330 z ∧ ∀ p r, p ≠ r → arithmeticInProof_330 z ≤ ‖z p - z r‖ := by
  have h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
    have logHeightLeFinrank : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
      have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
      refine hδ.and ?_
      simp only [eventually_all]
      intro p r hpr
      have hpos : 0 < ‖z p - z r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hpr))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with δ hδ using hδ.le
    exact logHeightLeFinrank.exists
  simp only [arithmeticInProof_330, h, ↓reduceDIte]
  exact h.choose_spec

private def ArithmeticCondition_656 (z z' : Fin d → ℂ) (ε : ℝ) (σ : Perm (Fin d)) : Prop := ∀ p, ‖z' (σ p) - z p‖ < ε

private theorem applySymmApplyNormBoundEq {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ τ : Perm (Fin d)}
    (hσ : ArithmeticCondition_656 z z' (arithmeticInProof_330 z / 3) σ) (hτ : ArithmeticCondition_656 z z' (arithmeticInProof_330 z / 3) τ) : σ = τ := by
  ext p
  by_contra hNeInProof
  set r := σ.symm (τ p)
  have hr : σ r = τ p := σ.apply_symm_apply _
  have hrp : p ≠ r := fun h => hNeInProof (by rw [← hr, ← h])
  obtain ⟨hpos, hle⟩ := normBoundInProof_178 hz
  have h₁ := hσ r
  have h₂ := hτ p
  rw [hr] at h₁
  have := hle p r hrp
  have h₃ : ‖z p - z r‖ ≤ ‖z' (τ p) - z r‖ + ‖z' (τ p) - z p‖ := by
    calc ‖z p - z r‖ = ‖(z' (τ p) - z r) - (z' (τ p) - z p)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

open Classical in
private def permInProof_6 (z z' : Fin d → ℂ) : Perm (Fin d) :=
  if h : ∃ σ, ArithmeticCondition_656 z z' (arithmeticInProof_330 z / 3) σ then h.choose else 1

private theorem permIdentity_7 {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ : Perm (Fin d)}
    (hσ : ArithmeticCondition_656 z z' (arithmeticInProof_330 z / 3) σ) : permInProof_6 z z' = σ := by
  have h : ∃ σ, ArithmeticCondition_656 z z' (arithmeticInProof_330 z / 3) σ := ⟨σ, hσ⟩
  simp only [permInProof_6, h, ↓reduceDIte]
  exact applySymmApplyNormBoundEq hz h.choose_spec hσ

private theorem tendstoGtTupleSort (hR : MonicNatDegreeCondition) (b : SubmoduleColIdentityCondition d) (p : Fin d) :
    Tendsto (fun b' => tupleSort_3 b' (permInProof_6 (tupleSort_3 b) (tupleSort_3 b') p)) (𝓝 b) (𝓝 (tupleSort_3 b p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hpos, -⟩ := normBoundInProof_178 (injectiveTupleSort hR b)
  have hδ : 0 < min ε (arithmeticInProof_330 (tupleSort_3 b) / 3) := lt_min hε (by linarith)
  have logHeightLeFinrank := ((hR d b.1).2.2.2.2 (tupleSort_3 b) (tupleSortIdentity_2 hR b) _ hδ)
  filter_upwards [(continuous_subtype_val.tendsto b).eventually logHeightLeFinrank] with b' ⟨a, ha, hna⟩
  obtain ⟨σ, hσ⟩ := tupleSortIdentity hR b' a ha
  have aevalInProof_80 : ∀ q, ‖tupleSort_3 b' (σ q) - tupleSort_3 b q‖ < min ε (arithmeticInProof_330 (tupleSort_3 b) / 3) := fun q => by
    rw [hσ]
    exact lt_of_le_of_lt (norm_le_pi_norm (a - tupleSort_3 b) q) hna
  have hm : permInProof_6 (tupleSort_3 b) (tupleSort_3 b') = σ :=
    permIdentity_7 (injectiveTupleSort hR b) fun q => (aevalInProof_80 q).trans_le (min_le_right _ _)
  rw [hm, dist_eq_norm]
  exact (aevalInProof_80 p).trans_le (min_le_left _ _)

private def DifferentiableOnIccCondition (z w : Fin d → ℂ) : Prop :=
  ∀ p q, ((z p).re < (z q).re → (w p).re < (w q).re) ∧ ((z p).im < (z q).im → (w p).im < (w q).im)

private theorem tupleSortGt (hR : MonicNatDegreeCondition) (b : SubmoduleColIdentityCondition d) :
    ∀ᶠ b' in 𝓝 b, DifferentiableOnIccCondition (tupleSort_3 b) fun p => tupleSort_3 b' (permInProof_6 (tupleSort_3 b) (tupleSort_3 b') p) := by
  have ht := tendstoGtTupleSort hR b
  have hreImpl : ∀ p, Tendsto (fun b' => (tupleSort_3 b' (permInProof_6 (tupleSort_3 b) (tupleSort_3 b') p)).re) (𝓝 b)
      (𝓝 (tupleSort_3 b p).re) := fun p => (Complex.continuous_re.tendsto _).comp (ht p)
  have himImpl : ∀ p, Tendsto (fun b' => (tupleSort_3 b' (permInProof_6 (tupleSort_3 b) (tupleSort_3 b') p)).im) (𝓝 b)
      (𝓝 (tupleSort_3 b p).im) := fun p => (Complex.continuous_im.tendsto _).comp (ht p)
  unfold DifferentiableOnIccCondition
  simp only [eventually_all]
  intro p q
  refine Eventually.and ?_ ?_
  · by_cases h : (tupleSort_3 b p).re < (tupleSort_3 b q).re
    · filter_upwards [(hreImpl p).eventually_lt (hreImpl q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (tupleSort_3 b p).im < (tupleSort_3 b q).im
    · filter_upwards [(himImpl p).eventually_lt (himImpl q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem tupleSortPerm (hR : MonicNatDegreeCondition) (b : SubmoduleColIdentityCondition d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b' in 𝓝 b, ArithmeticCondition_656 (tupleSort_3 b) (tupleSort_3 b') ε (permInProof_6 (tupleSort_3 b) (tupleSort_3 b')) := by
  unfold ArithmeticCondition_656
  simp only [eventually_all]
  intro p
  have := (Metric.tendsto_nhds.mp (tendstoGtTupleSort hR b p)) ε hε
  simpa only [dist_eq_norm] using this

private theorem permTupleSort (hR : MonicNatDegreeCondition) {b b' b'' : SubmoduleColIdentityCondition d}
    (h₁ : DifferentiableOnIccCondition (tupleSort_3 b) fun p => tupleSort_3 b' (permInProof_6 (tupleSort_3 b) (tupleSort_3 b') p))
    (h₂ : DifferentiableOnIccCondition (tupleSort_3 b') fun p => tupleSort_3 b'' (permInProof_6 (tupleSort_3 b') (tupleSort_3 b'') p)) :
    ArithmeticOrderCondition (permInProof_6 (tupleSort_3 b) (tupleSort_3 b')) (permInProof_6 (tupleSort_3 b') (tupleSort_3 b'')) := by
  intro p q hpq hqp
  have key : ∀ (c : SubmoduleColIdentityCondition d) (i j : Fin d), i < j ↔
      (tupleSort_3 c i).re < (tupleSort_3 c j).re ∨ (tupleSort_3 c i).re = (tupleSort_3 c j).re ∧ (tupleSort_3 c i).im < (tupleSort_3 c j).im :=
    fun c i j => ((strictMonoGtToLex hR c).lt_iff_lt).symm.trans Prod.Lex.toLex_lt_toLex
  rw [key b] at hpq
  rw [key b'] at hqp
  rw [key b'']
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ p q).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have := (h₁ p q).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ _ _).1 h')
    · linarith

private theorem liftEqOne_2 {lift : Perm (Fin d) → MulAut (Order.DualNumberInProof d)}
    (hmul : ∀ π π', ArithmeticOrderCondition π π' → lift (π' * π) = lift π' * lift π) : lift 1 = 1 := by
  have h := hmul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

theorem liftHlift : RealConditionArithmeticCondition := by
  intro hL hR d
  obtain ⟨lift, hlift, hmul, hclImpl⟩ := hL d
  refine ⟨⟨tupleSort_3, fun b b' => permInProof_6 (tupleSort_3 b) (tupleSort_3 b'),
    fun b b' => lift (permInProof_6 (tupleSort_3 b) (tupleSort_3 b')), tupleSortIdentity_2 hR, strictMonoGtToLex hR,
    tendstoGtTupleSort hR, ⟨fun b => ?_, fun b => ?_⟩, fun b b' => hlift _, fun b b' P hP => hclImpl _ P hP⟩⟩
  · have h1 : permInProof_6 (tupleSort_3 b) (tupleSort_3 b) = 1 :=
      permIdentity_7 (injectiveTupleSort hR b) fun p => by simpa using (normBoundInProof_178 (injectiveTupleSort hR b)).1
    simp only [h1, liftEqOne_2 hmul]
  · have hε : 0 < arithmeticInProof_330 (tupleSort_3 b) / 6 := by linarith [(normBoundInProof_178 (injectiveTupleSort hR b)).1]
    filter_upwards [tupleSortPerm hR b hε, tupleSortGt     hR b] with b' m₁ k₁
    filter_upwards [tupleSortPerm hR b' hε,            tupleSortGt hR b'] with b'' m₂ k₂
    have hm : permInProof_6 (tupleSort_3 b) (tupleSort_3 b'')  =
        permInProof_6 (tupleSort_3 b') (tupleSort_3 b'') * permInProof_6 (tupleSort_3 b) (tupleSort_3 b') := by
      refine permIdentity_7 (injectiveTupleSort hR b)              fun p => ?_
      have e₁ := m₁ p
      have e₂ := m₂ (permInProof_6 (tupleSort_3 b) (tupleSort_3 b') p)
      have := norm_sub_le_of_le e₂.le e₁.le
      simp only [Perm.mul_apply]
      calc _ = ‖(tupleSort_3 b'' (permInProof_6 (tupleSort_3   b') (tupleSort_3 b'') (permInProof_6 (tupleSort_3 b) (tupleSort_3 b') p)) -
              tupleSort_3 b' (permInProof_6 (tupleSort_3 b)    (tupleSort_3 b') p)) +
            (tupleSort_3 b' (permInProof_6 (tupleSort_3 b) (tupleSort_3 b') p) - tupleSort_3 b p)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < arithmeticInProof_330 (tupleSort_3 b) / 6 + arithmeticInProof_330 (tupleSort_3 b) / 6 := add_lt_add e₂ e₁
        _ = _ := by ring
    simp only [hm, hmul _ _ (permTupleSort hR k₁       k₂)]

end Arithmetic.MilnorWood.RootMonodromy
