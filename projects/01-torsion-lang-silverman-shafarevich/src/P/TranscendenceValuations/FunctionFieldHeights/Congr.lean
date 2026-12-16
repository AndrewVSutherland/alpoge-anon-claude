import P.TranscendenceValuations.BoundedComplexityLifts.EmbCardinal
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace ValuationHeightToolkit.ChowForms
open MvPolynomial IntermediateField FunctionFieldHeights
noncomputable section
variable {k Ω ν : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharZero k] [Fintype ν]

theorem ltOfLtOfLeTwoPos (S : EvenAevalIdentityValuationData k) {y : S.ι → Ω} (hy : IsHomogeneousAevalCondition_2 S y) : IsHomogeneousValuationSubring y S.F S.d :=
  ⟨lt_of_lt_of_le two_pos S.two_le, S.isHomogeneousInProof, fun _ _ _ _ O hO hz => inlIdentity_15 S (subringInProof_321 S hy hz) O hO⟩

theorem rangeIdentity_277 (S T : EvenAevalIdentityValuationData k) (hd : T.d = S.d) {y : S.ι → Ω} {q : T.ι → Ω} (hy : IsHomogeneousAevalCondition_2 S y) (hq : IsHomogeneousAevalCondition_2 T q) {m : ℕ}
    (hs : idealMvPolynomial_26 k (S.eNNRealIdentity y) (T.eNNRealIdentity q) = idealMvPolynomial_26 k y q) (hr : totalDegreeEqAeval q ⊆ adjoin k (totalDegreeEqAeval y ∪ totalDegreeEqAeval (T.eNNRealIdentity q)))
    (hm : algebraicIndependentEqZero (adjoin k (totalDegreeEqAeval q)) (totalDegreeEqAeval y) = m)
    (hf : ∀ (K : Type) [Field K] [Algebra k K] (y' : S.ι → K) (q' : T.ι → K), idealMvPolynomial_26 k y q ≤ colLeSpan k (Sum.elim y' q') → q' ≠ 0 →
      algebraicIndependentEqZero (adjoin k (totalDegreeEqAeval q')) (totalDegreeEqAeval y') ≤ m) :
    ∃ (Q : Quot S) (q' : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = idealMvPolynomial_26 k y q' ∧ IsHomogeneousAevalCondition_2 Q.T q' ∧ totalDegreeEqAeval q' = totalDegreeEqAeval q ∧
      Set.range q' = Set.range q := by
  obtain ⟨K, _, _, _, _, _, t, ht⟩ := intermediateFieldEqAlgebraMap k Ω
  have hg := elimIdentity_74 (k := k) ht y q
  set Y : S.ι → K := t 0 • (algebraMap Ω K ∘ y)
  set Q : T.ι → K := t 1 • (algebraMap Ω K ∘ q)
  have hy0 := qNeZero_2 S hy
  have hq0Impl := qNeZero_2 T hq
  have hY : S.GeneralPositionImpl Y := by
    unfold TwoLeIdealMvPolynomialTrdegData.GeneralPositionImpl
    rw [← comapIdentity_20 S hy q, ← hg]
    ext P
    simp [colLeSpan, aeval_rename]
  have hQ : T.GeneralPositionImpl Q := by
    unfold TwoLeIdealMvPolynomialTrdegData.GeneralPositionImpl
    rw [← comapIdentity_16 T hq y, ← hg]
    ext P
    simp [colLeSpan, aeval_rename]
  have hAevalGtElim : Q ≠ 0 := qNeZero_2 T fun m P _ => by rw [← hQ]; rfl
  obtain ⟨h1, h2⟩ := elimEqAdjoin S T hd hs hr hg
  have htrImpl : algebraicIndependentEqZero k (Set.range (Sum.elim Y Q)) = algebraicIndependentEqZero k (totalDegreeEqAeval y ∪ totalDegreeEqAeval q) + 2 := by
    rw [D.trdegIdentity, hg, trdegEqAdd_2 hy0 hq0Impl]
  have hn := addIdentity_506 S hy
  have hn' := addIdentity_506 T hq
  obtain ⟨h3, h4⟩ := rangeEqDetIdentity S T hd hY hQ.ge hAevalGtElim (h1.trans hg.symm) h2 (by
    rw [htrImpl, unionEqAdjoin, ← hn, add_assoc, add_assoc, one_add_one_eq_two]
    gcongr
    exact le_add_self)
  have hdim : T.n + m = S.n := by
    rw [htrImpl, Set.union_comm, unionEqAdjoin, hm] at h3
    have : ((T.n + m + 1 : ℕ) : Cardinal) = (S.n + 1 : ℕ) := by
      push_cast
      rw [← h3, ← hn']
      ring
    have := Nat.cast_injective this
    omega
  refine ⟨{ T := T, b := 1, m := m, b_pos := one_pos, deg := by rw [pow_one, hd], dim := hdim, D := idealMvPolynomial_26 k y q
            prime := isPrimeInProof_9 y q, left := comapIdentity_20 S hy q, right := comapIdentity_16 T hq y, scale := elimBound_15 y q
            trdeg := by rw [← hg, ← D.trdegIdentity, h3]
            step := fun _ _ _ _ _ h => elimEqAdjoin S T hd hs hr h
            gEqInl := fun _ _ _ _ y' q' hy' h => ?_
            fibre := hf }, q, rfl, rfl, rfl, hq, rfl, rfl⟩
  rw [← hg]
  refine elimEqQ S T hY hQ.ge (fun Y' hY' he => ?_) hy' (h1.trans_le h)
  obtain ⟨φ, a, b⟩ := existsDetIdentitySupLeSupRight S hY.ge _ h4 hY' he
  exact ⟨φ, a, funext fun i => b _ (subset_adjoin _ _ ⟨i, rfl⟩)⟩

theorem iffQuot (φ : Ω ≃ₐ[k] Ω) {s : Set Ω} (h : existsIntermediateFieldCountable k (φ '' s) = existsIntermediateFieldCountable k s) (a : Ω) : φ a ∈ existsIntermediateFieldCountable k s ↔ a ∈ existsIntermediateFieldCountable k s := by
  rw [← iffAdjoinMapIsAlgebraicRingHomIffOf (φ : Ω →ₐ[k] Ω) s a]
  exact (show φ a ∈ existsIntermediateFieldCountable k (φ '' s) ↔ _ by rw [h]).symm

theorem smulSmul (Ψ : IntermediateField k Ω) {ι : Type} [Fintype ι] (y : ι → Ω) {t : Ω} (ht : t ≠ 0) :
    HomogeneousIntermediateField Ψ y (t • y) ∧ HomogeneousIntermediateField Ψ (t • y) y :=
  ⟨aevalAevalIdentity_16 y t, by simpa [smul_smul, ht] using aevalAevalIdentity_16 (Ψ := Ψ) (t • y) t⁻¹⟩

theorem MvPolynomialAlgebraMapCondition.isLocalRingIdentity {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : MvPolynomialAlgebraMapCondition Ψ y m C) {α} (h1 : C.coeff α = 1) (φ : Ω ≃ₐ[k] Ω)
    (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) : (∀ β, φ (C.coeff β) = C.coeff β) ↔ HomogeneousIntermediateField Ψ y (φ ∘ y) ∧ HomogeneousIntermediateField Ψ (φ ∘ y) y := by
  rw [← h.valuationIff_9 (h.map φ hφ) h1 (by simp [coeff_map, h1]), MvPolynomial.ext_iff]
  simp [coeff_map]

omit [IsAlgClosed k] [CharZero k] in
theorem sInclusion_5 {s : Set Ω} : s ⊆ existsIntermediateFieldCountable k s := fun _ h => isAlgebraicIff_3.2 (isAlgebraicInProof_52 (subset_adjoin _ _ h))
omit [IsAlgClosed k] [CharZero k] in
theorem sInclusionImageCongrLe {s s' : Set Ω} (h : s ⊆ s') : existsIntermediateFieldCountable k s ≤ existsIntermediateFieldCountable k s' := adjoinAdjoinLeIffLe (h.trans sInclusion_5)
theorem sIdentity_87 {X : Type} (f : X → X) {s : Set X} (h : ∀ a ∈ s, f a = a) : f '' s = s :=
  (Set.image_congr h).trans (Set.image_id' s)

section
variable {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y y' : ι → Ω} {m : ℕ} {C : MvPolynomial (Fin (m + 1) × ι) Ω}
omit [IsAlgClosed k] [CharZero k] in
theorem MvPolynomialAlgebraMapCondition.congr (h : MvPolynomialAlgebraMapCondition Ψ y m C) (h' : HomogeneousIntermediateField Ψ y y' ∧ HomogeneousIntermediateField Ψ y' y) : MvPolynomialAlgebraMapCondition Ψ y' m C :=
  h.imp fun _ h₀ => ⟨algebraMapAlgebraicClosure_4 h₀.1 h'.1 h'.2, h₀.2⟩
theorem MvPolynomialAlgebraMapCondition.valuationBound_4 (h : MvPolynomialAlgebraMapCondition Ψ y m C) : AevalNormCondition y C := by
  obtain ⟨C₀, h₀, rfl⟩ := h
  haveI : Infinite Ψ := .of_injective _ (algebraMap k Ψ).injective
  exact (algebraMapIff_24 h₀ (yNeZero_2 h₀)).1 fun _ _ _ h => h
omit [IsAlgClosed k] [CharZero k] in
theorem MvPolynomialAlgebraMapCondition.zModIff (h : MvPolynomialAlgebraMapCondition Ψ y m C) (α) : C.coeff α ∈ Ψ := by
  obtain ⟨C₀, _, rfl⟩ := h
  rw [coeff_map]
  exact (C₀.coeff α).2
theorem MvPolynomialAlgebraMapCondition.iffRangeMapZero {e : ν → (Fin (m + 1) × ι →₀ ℕ)} {c : ν → Ω} (h : MvPolynomialAlgebraMapCondition Ψ y m (natDegreeIdentity e c)) (he : e.Injective)
    (h1 : ∃ i, c i = 1) (φ : Ω ≃ₐ[k] Ω) (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) :
    (∀ i, φ (c i) = c i) ↔ HomogeneousIntermediateField Ψ y (φ ∘ y) ∧ HomogeneousIntermediateField Ψ (φ ∘ y) y := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨a, b⟩ := coeffEqZero_26 he c
  rw [← h.isLocalRingIdentity ((a i).trans hi) φ hφ]
  refine ⟨fun H β => ?_, fun H j => by simpa [a] using H (e j)⟩
  by_cases hβ : β ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hβ
    rw [a, H]
  · rw [b β hβ, map_zero]
end

theorem sMemEval [IsAlgClosed Ω] (S : EvenAevalIdentityValuationData k) {y : S.ι → Ω} (hy : IsHomogeneousAevalCondition_2 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.eNNRealIdentity y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hc : ∀ i, τ (c i) ∈ existsIntermediateFieldCountable k (Set.range c)) (hm : algebraicIndependentEqZero (existsIntermediateFieldCountable k (Set.range c)) (totalDegreeEqAeval y) = m)
    (hC : MvPolynomialAlgebraMapCondition (existsIntermediateFieldCountable k (Set.range c)) y m (natDegreeIdentity e c)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = idealMvPolynomial_26 k y q ∧ IsHomogeneousAevalCondition_2 Q.T q ∧
      adjoin k (totalDegreeEqAeval q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have hacl : existsIntermediateFieldCountable k (τ '' Set.range c) = existsIntermediateFieldCountable k (Set.range c) :=
    leAntisymmNIdentityEq (Set.finite_range c) (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hc i) (traceIdentity_8 (τ : Ω →ₐ[k] Ω) _).ge
  have hC' : MvPolynomialAlgebraMapCondition (existsIntermediateFieldCountable k (Set.range c)) (S.eNNRealIdentity y) m (natDegreeIdentity e (τ ∘ c)) := by
    have := hC.map τ (iffQuot τ hacl)
    rw [algebraMapIdentity_11, hτ] at this
    exact this.congr (smulSmul _ _ hl).symm
  have h1Impl : ∃ i, (τ ∘ c) i = 1 := h1.imp fun i hi => by simp [hi]
  have hmem : ∀ i, c i ∈ adjoin k (Set.range c) := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have a1 : ∀ i, τ (c i) ∈ adjoin k (Set.range c) := fun i => by
    refine aMemRange _ (isAlgebraicIff_3.1 (hc i)) fun φ hφ => ?_
    have hs := iffQuot φ (congrArg (existsIntermediateFieldCountable k) (sIdentity_87 φ fun a (ha : a ∈ Set.range c) => hφ a (subset_adjoin _ _ ha)))
    obtain ⟨p, p'⟩ := (hC.iffRangeMapZero he h1 φ hs).1 fun i => hφ _ (hmem i)
    have e1 : S.eNNRealIdentity (φ ∘ y) = φ ∘ S.eNNRealIdentity y := kroneckerMapApplyOneApplyEq S (φ : Ω →ₐ[k] Ω) y
    exact (hC'.iffRangeMapZero he h1Impl φ hs).2 (e1 ▸ ⟨aevalGt_9 _ S.isHomogeneousInProof p, aevalGt_9 _ S.isHomogeneousInProof p'⟩) i
  have a2 : ∀ i, c i ∈ adjoin k (totalDegreeEqAeval y ∪ τ '' Set.range c) := fun i => by
    refine aMemRange _ (isAlgebraicIff_3.1 (sInclusionImageCongrLe Set.subset_union_right (hacl ▸ sInclusion_5 ⟨i, rfl⟩))) fun φ hφ => ?_
    have hs := iffQuot φ (congrArg (existsIntermediateFieldCountable k)
      (sIdentity_87 φ fun a (ha : a ∈ τ '' Set.range c) => hφ a (subset_adjoin _ _ (.inr ha))))
    rw [hacl] at hs
    obtain ⟨t, ht, e1⟩ := tDistinct_3 (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (subset_adjoin _ _ (.inl ha))
    have e2 : φ ∘ y = t • y := e1
    exact (hC.iffRangeMapZero he h1 φ hs).2 (e2 ▸ smulSmul _ _ ht) i
  have hdegImpl : (natDegreeIdentity e (τ ∘ c)).totalDegree = (natDegreeIdentity e c).totalDegree := by
    have := algebraMapIdentity_11 (τ : Ω →+* Ω) e c
    simp only [RingHom.coe_coe] at this
    rw [← this, totalDegree, totalDegree, support_map_of_injective _ τ.injective]
  obtain ⟨α, g, hα, hg, hg0, hp⟩ := powEqValuation _ (ltOfLtOfLeTwoPos S hy) hm hC hC' hdegImpl
  simp only [leAntisymmSupLeEq_6 _ he] at hp
  obtain ⟨n, g', hn, hg', hDivNeZeroDistinct, hvImpl⟩ := valuationIdentity_69 _ (isAlgebraicIff_3.1 hg) hg0
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using h1
  have hp' : ∀ O : ValuationSubring Ω, Over k O →
      valueGroupInProof O ((τ : Ω →ₐ[k] Ω) ∘ c) ^ (α * n) = valueGroupInProof O c ^ (α * n * S.d) * O.valuation g' := fun O hO => by
    rw [hvImpl O fun φ hφ => ?_, pow_mul, mul_right_comm, pow_mul _ _ n, ← mul_pow, ← hp O hO]
    · rfl
    have h2 := (valueGroupIff (φ : Ω →+* Ω) O _ _ _ _ _).1 (hp _ fun a => by
      simpa [ValuationSubring.mem_comap] using hO a)
    have e1 : (φ : Ω →+* Ω) ∘ τ ∘ c = τ ∘ c := funext fun i => hφ _ (a1 i)
    have e2 : (φ : Ω →+* Ω) ∘ c = c := funext fun i => hφ _ (hmem i)
    rw [e1, e2, hp O hO] at h2
    obtain ⟨j, hj, hj'⟩ := valueGroupDistinct O hc0
    exact (mul_left_cancel₀ (pow_ne_zero _ (by rw [hj']; simpa using hj)) h2).symm
  obtain ⟨T, q, r, t, hd, hq, hqm, hqa, ht, hCardEqBy_12, hspImpl, polynomialAeval_26⟩ :=
    powIdentity_417 (τ : Ω →ₐ[k] Ω) c h1 a1 hg' hDivNeZeroDistinct (Nat.mul_pos hα hn) S.two_le hp'
  obtain ⟨Q, q', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := rangeIdentity_277 S T hd hy hq (m := m)
    (by rw [← finCasesMvPolynomialEq _ _ hl ht, ← hτ, ← hCardEqBy_12]; exact ringHomMemKerEq (τ : Ω →ₐ[k] Ω) y q)
    (by
      have e1 : adjoin k (totalDegreeEqAeval (T.eNNRealIdentity q)) = adjoin k (τ '' Set.range c) := by
        rw [← rationalPointSmul _ ht, ← hCardEqBy_12, memOfPredEqMemImageEq, ← adjoin_map, hqa, adjoin_map]
        rfl
      refine (subset_adjoin k _).trans ?_
      rw [hqa, adjoin_union, e1, ← adjoin_union, SetLike.coe_subset_coe, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact a2 i)
    (by rw [hqa, ← adjoinIdentity_22, hm])
    fun K _ _ y' q' h h0 => xMemT_3 he hC.valuationBound_4 hspImpl polynomialAeval_26 h h0
  refine ⟨Q, q', b1Impl, b2Impl, b3Impl, b4Impl, by rw [pointSubmoduleLePow, hqa], fun i => ?_⟩
  obtain ⟨j, hj⟩ : q' i ∈ Set.range q := phiInProof ▸ ⟨i, rfl⟩
  exact hj ▸ hqm j

omit [IsAlgClosed k] [CharZero k] in
theorem aevalCompAevalApplyEq {K σ : Type} [Field K] [Algebra k K] (j : Ω →ₐ[k] K) (y : σ → Ω) : colLeSpan k (j ∘ y) = colLeSpan k y := by
  ext P
  have : aeval (j ∘ y) P = j (aeval y P) := (comp_aeval_apply y j P).symm
  simp [colLeSpan, this]
omit [IsAlgClosed k] [CharZero k] in
theorem adjoinBound_7 {σ : Type} (y : σ → Ω) : adjoin k (totalDegreeEqAeval y) ≤ adjoin k (Set.range y) := by
  rw [adjoin_le_iff]
  rintro _ ⟨i, j, rfl⟩
  exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩)
theorem MvPolynomialAlgebraMapCondition.coeffMemE [IsAlgClosed Ω] {ι : Type} [Fintype ι] {s : Set Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : MvPolynomialAlgebraMapCondition (existsIntermediateFieldCountable k s) y m C) {α} (h1 : C.coeff α = 1) (E : IntermediateField k Ω)
    (hs : s ⊆ E) (hy : totalDegreeEqAeval y ⊆ E) (β) : C.coeff β ∈ E := by
  refine aMemRange E ?_ fun φ hφ => ?_
  · have := isAlgebraicIff_3.1 (sInclusionImageCongrLe hs (h.zModIff β))
    rwa [adjoin_self] at this
  obtain ⟨t, ht, e1⟩ := tDistinct_3 (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (hy ha)
  have e2 : φ ∘ y = t • y := e1
  exact (h.isLocalRingIdentity h1 φ (iffQuot φ (congrArg (existsIntermediateFieldCountable k) (sIdentity_87 φ fun a ha => hφ a (hs ha))))).2 (e2 ▸ smulSmul _ _ ht) β

theorem elimIdentity_45 (S : EvenAevalIdentityValuationData k) {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) (φ : S.detIdentity_2 y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.eNNRealIdentity y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (totalDegreeEqAeval y) : Set Ω))
    (hst : ∀ a : S.detIdentity_2 y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ colLeSpan k (Sum.elim y q) ∧ algebraicIndependentEqZero k (s : Set Ω) + 1 = Q.T.n ∧
      algebraicIndependentEqZero k (totalDegreeEqAeval q) + 1 = Q.T.n ∧ ∀ a ∈ totalDegreeEqAeval q, IsAlgebraic (adjoin k (s : Set Ω)) a := by
  obtain ⟨K, _, _, _, _, _, -⟩ := intermediateFieldEqAlgebraMap k Ω
  have j : Ω →ₐ[k] K := IsScalarTower.toAlgHom k Ω K
  have hY : S.GeneralPositionImpl (j ∘ y) := (aevalCompAevalApplyEq j y).trans hy
  have hIndepIdentity_22 : IsHomogeneousAevalCondition_2 S (j ∘ y) := fun m P _ => by rw [← hY]; rfl
  obtain ⟨τ, hτ⟩ := D.subgroupEquiv_2 (hY.trans ((S.generalPositionIff hY.ge).2 hY).symm)
  have hAevalIdentity_53 : (τ : _ →ₐ[k] _).comp (j.comp (S.detIdentity_2 y).val) = j.comp φ := by
    refine adjoin_algHom_ext k ?_
    rintro _ ⟨i, rfl⟩
    have := congrFun hτ i
    rw [kroneckerMapApplyOneApplyEq] at this
    exact this.trans (congrArg j (hφ i).symm)
  have hfin : (j '' s).Finite := s.finite_toSet.image _
  have hsy : j '' s ⊆ adjoin k (totalDegreeEqAeval (j ∘ y)) := by
    rw [memOfPredEqMemImageEq, ← adjoin_map]
    exact Set.image_mono hs
  have tendstoAtTop_25 : existsIntermediateFieldCountable k (τ '' (j '' s)) = existsIntermediateFieldCountable k (j '' s) := by
    refine leAntisymmNIdentityEq hfin ?_ (traceIdentity_8 (τ : K →ₐ[k] K) (j '' s)).ge
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have e1 : τ (j a) = j (φ ⟨a, adjoinBound_7 y (hs ha)⟩) := AlgHom.congr_fun hAevalIdentity_53 ⟨a, adjoinBound_7 y (hs ha)⟩
    rw [e1]
    exact (iffAdjoinMapIsAlgebraicRingHomIffOf j _ _).2 (isAlgebraicIff_3.2 (hst _ ha))
  obtain ⟨m, hm⟩ := nIdentity_26 (k := existsIntermediateFieldCountable k (j '' s)) (finiteRangeSubset_2 (j ∘ y))
  obtain ⟨C, α, hC, h1, -⟩ := cDvdP (qNeZero_2 S hIndepIdentity_22) hm
  let c : C.support → K := fun β => C.coeff β
  have hcyImpl : ∀ β, C.coeff β ∈ adjoin k (totalDegreeEqAeval (j ∘ y)) :=
    hC.coeffMemE h1 _ hsy (subset_adjoin _ _)
  have hcc : ∀ β, C.coeff β ∈ adjoin k (Set.range c) := fun β => by
    by_cases hβ : β ∈ C.support
    · exact subset_adjoin _ _ ⟨⟨β, hβ⟩, rfl⟩
    · rw [notMem_support_iff.1 hβ]
      exact zero_mem _
  have htrImpl : algebraicIndependentEqZero k (j '' s) ≤ algebraicIndependentEqZero k (Set.range c) := by
    have h2 := mBound_18 (by rintro rfl; simp at h1) hcc hC.valuationBound_4
    have h3 : algebraicIndependentEqZero k (j '' s ∪ totalDegreeEqAeval (j ∘ y)) ≤ algebraicIndependentEqZero k (Set.range c ∪ totalDegreeEqAeval (j ∘ y)) :=
      adjoinAlgebraicClosureLe ((Set.union_subset (fun a ha => isAlgebraicIff_3.2 (isAlgebraicInProof_52 (hsy ha))) sInclusion_5).trans
        (sInclusionImageCongrLe Set.subset_union_right))
    rw [unionEqAdjoin, unionEqAdjoin, ← adjoinIdentity_22, hm] at h3
    exact (Cardinal.add_nat_le_add_nat_iff m).1 (h3.trans (add_le_add le_rfl h2))
  have hsub : Set.range c ⊆ existsIntermediateFieldCountable k (j '' s) := by
    rintro _ ⟨β, rfl⟩
    exact hC.zModIff _
  have hacl := leAntisymmNIdentityEq hfin hsub htrImpl
  obtain ⟨Q, q', b1Impl, -, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := sMemEval S hIndepIdentity_22 τ one_ne_zero (by rw [one_smul, hτ]) (m := m)
    (e := fun β : C.support => (β : _ →₀ ℕ)) Subtype.val_injective c ⟨⟨α, mem_support_iff.2 (by simp [h1])⟩, h1⟩
    (fun β => by rw [hacl]; exact (iffQuot τ tendstoAtTop_25 _).2 (hC.zModIff _)) (by rw [hacl, hm])
    (by rw [hacl, coeffEqP_2 C _ subset_rfl]; exact hC)
  have hq : ∀ i, ∃ a, j a = q' i := fun i => by
    have : adjoin k (Set.range c) ≤ (adjoin k (totalDegreeEqAeval y)).map j := by
      rw [adjoin_map, ← memOfPredEqMemImageEq, adjoin_le_iff]
      rintro _ ⟨β, rfl⟩
      exact hcyImpl _
    obtain ⟨a, -, ha⟩ := this (phiInProof i)
    exact ⟨a, ha⟩
  choose q hq using hq
  obtain rfl : q' = j ∘ q := (funext hq).symm
  have hn := addIdentity_506 Q.T b4Impl
  have h0 := qNeZero_2 Q.T b4Impl
  refine ⟨Q, q, b1Impl, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · rintro rfl
    exact h0 (funext fun i => by simp)
  · rw [b3Impl, ringHomMemKerEq]
    exact elimBound_17 y q
  · rw [← hn, ← traceIdentity_8 j, le_antisymm htrImpl (adjoinAlgebraicClosureLe hsub), algebraicIndependentEqZero, algebraicIndependentEqZero, pointSubmoduleLePow]
  · rw [← hn, memOfPredEqMemImageEq, traceIdentity_8]
  · rw [← isAlgebraicIff_3, ← iffAdjoinMapIsAlgebraicRingHomIffOf j, ← hacl, isAlgebraicIff_3, ← pointSubmoduleLePow]
    exact isAlgebraicInProof_52 (subset_adjoin _ _ (by rw [memOfPredEqMemImageEq]; exact ⟨a, ha, rfl⟩))

theorem totalDegreeEqIrreducible [IsAlgClosed Ω] {ι : Type} [Fintype ι] (β m : ℕ) : ∃ B, ∀ (E : IntermediateField k Ω) (w : ι → Ω), w ≠ 0 →
    algebraicIndependentEqZero E (totalDegreeEqAeval w) = m → (∀ a ∈ E ⊔ adjoin k (totalDegreeEqAeval w), IsAlgebraic E a → a ∈ E) →
    (∀ e, Module.rank E (Submodule.span E {a | ∃ P : MvPolynomial ι k, P.IsHomogeneous e ∧ a = aeval w P}) ≤
      ((β * e + m).choose m : ℕ)) → ∃ (C : MvPolynomial (Fin (m + 1) × ι) Ω) (α : _), C.totalDegree ≤ B ∧ C.coeff α = 1 ∧
        Irreducible C ∧ AevalNormCondition w C ∧ ∀ γ, C.coeff γ ∈ E := by
  obtain ⟨B, hB⟩ := pNeTotalDegree_3 (k := k) (Ω := Ω) (ι := ι) β m
  refine ⟨B, fun E w hw hm hclImpl hb => ?_⟩
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := hB E w hw hb
  obtain ⟨C, α, hC, h1, hd⟩ := cDvdP (Ψ := existsIntermediateFieldCountable k (E : Set Ω)) (m := m) hw (by rw [adjoinIdentity_22, adjoin_self, hm])
  refine ⟨C, α, (totalDegree_le_of_dvd_of_isDomain (hd P (fun γ => sInclusion_5 (p3Impl γ)) primrecGtPair) p1).trans p2, h1, ?_, hC.valuationBound_4,
    fun γ => hclImpl _ (hC.coeffMemE h1 _ (fun a ha => (le_sup_left : E ≤ _) ha)
      (fun a ha => (le_sup_right : _ ≤ E ⊔ _) (subset_adjoin k _ ha)) γ) ?_⟩
  · obtain ⟨C₀, h₀, rfl⟩ := hC
    exact irreducibleAlgebraMap h₀.1
  · have := isAlgebraicIff_3.1 (hC.zModIff γ)
    rwa [adjoin_self] at this

omit [IsAlgClosed k] [CharZero k] in
theorem rangeIdentity_297 {σ : Type} {y : σ → Ω} {i : σ} (h : y i = 1) : algebraicIndependentEqZero k (Set.range y) = algebraicIndependentEqZero k (totalDegreeEqAeval y) := by
  rw [algebraicIndependentEqZero, algebraicIndependentEqZero, le_antisymm (adjoinBound_7 y) (adjoin.mono k _ _ ?_)]
  rintro _ ⟨j, rfl⟩
  exact ⟨j, i, by simp [h]⟩
omit [IsAlgClosed k] [CharZero k] in
theorem aevalBound_5 {K σ σ' : Type} [Field K] [Algebra k K] {x : σ → Ω} {x' : σ → K} (h : colLeSpan k x ≤ colLeSpan k x')
    (f : σ' → MvPolynomial σ k) : colLeSpan k (fun i => aeval x (f i)) ≤ colLeSpan k fun i => aeval x' (f i) := fun P hP => by
  have := @h (bind₁ f P)
  simp only [colLeSpan, RingHom.mem_ker, aeval_bind₁] at this hP ⊢
  exact this hP
omit [IsAlgClosed k] [CharZero k] in
theorem symbolGt {A : Type} {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → Ω} {E : IntermediateField k Ω} (h : ∀ i, c i ∈ E)
    (α) : (natDegreeIdentity e c).coeff α ∈ E := by
  by_cases hα : α ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hα
    rw [(coeffEqZero_26 he c).1]
    exact h i
  · rw [(coeffEqZero_26 he c).2 α hα]
    exact zero_mem _

theorem totalDegreeBound_18 {A K : Type} [Field K] {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → K}
    {c' : ν → Ω} (h : ∀ γ, c' γ ≠ 0) : (natDegreeIdentity e c).totalDegree ≤ (natDegreeIdentity e c').totalDegree := by
  refine Finset.sup_mono fun α hα => ?_
  obtain ⟨γ, rfl⟩ : α ∈ Set.range e := by
    by_contra h0
    exact mem_support_iff.1 hα ((coeffEqZero_26 he c).2 α h0)
  exact mem_support_iff.2 ((coeffEqZero_26 he c').1 γ ▸ h γ)

theorem adjoinIdentity_8 [IsAlgClosed Ω] (S : EvenAevalIdentityValuationData k) {y : S.ι → Ω} (hy : IsHomogeneousAevalCondition_2 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.eNNRealIdentity y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hi : Irreducible (natDegreeIdentity e c)) (hvImpl : AevalNormCondition y (natDegreeIdentity e c))
    (hm : (m : Cardinal) ≤ algebraicIndependentEqZero (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (totalDegreeEqAeval y)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = idealMvPolynomial_26 k y q ∧ IsHomogeneousAevalCondition_2 Q.T q ∧
      adjoin k (totalDegreeEqAeval q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have hy0 := qNeZero_2 S hy
  rw [← adjoinIdentity_22] at hm
  have hle : existsIntermediateFieldCountable k (Set.range c) ≤ existsIntermediateFieldCountable k (Set.range c ∪ Set.range (τ ∘ c)) := sInclusionImageCongrLe Set.subset_union_left
  obtain ⟨hC, hm₁⟩ := mIdentity_18 (Ψ := existsIntermediateFieldCountable k (Set.range c)) hy0 hi (symbolGt he fun i => sInclusion_5 ⟨i, rfl⟩) hvImpl (hm.trans (adjoinSubtypeLe hle _))
  have e1 : ∀ Ψ : IntermediateField k Ω, algebraicIndependentEqZero Ψ (totalDegreeEqAeval (τ ∘ y)) = algebraicIndependentEqZero Ψ (totalDegreeEqAeval y) := fun Ψ => by
    rw [hτ, rationalPointSmul _ hl]
    exact (aevalDistinct_23 Ψ (ltOfLtOfLeTwoPos S hy) hy0).2
  have e2 : map (τ : Ω →+* Ω) (natDegreeIdentity e c) = natDegreeIdentity e (τ ∘ c) := algebraMapIdentity_11 _ _ _
  obtain ⟨hC', hm₂⟩ := mIdentity_18 (Ψ := existsIntermediateFieldCountable k (Set.range c ∪ Set.range (τ ∘ c))) (y := τ ∘ y) (C := natDegreeIdentity e (τ ∘ c))
    (fun h => hy0 (funext fun i => by simpa using congrFun h i))
    (e2 ▸ (MulEquiv.irreducible_iff (mapEquiv _ τ.toRingEquiv)).2 hi) (symbolGt he fun i => sInclusion_5 (.inr ⟨i, rfl⟩))
    (e2 ▸ (iffUnfoldAevalIdentity (τ : Ω →+* Ω) y _).2 hvImpl) (by rwa [e1])
  obtain ⟨i, hi1⟩ := h1
  refine sMemEval S hy τ hl hτ he c ⟨i, hi1⟩ (fun j => ?_) hm₁ hC
  have := isAlgebraicCoeff hle hC' (by rw [e1, hm₁]) hm₂ (α := e i) (by simp [(coeffEqZero_26 he _).1, hi1]) (e j)
  rw [(coeffEqZero_26 he _).1] at this
  exact adjoinAdjoinLeIffLe (s := existsIntermediateFieldCountable k (Set.range c)) subset_rfl (isAlgebraicIff_3.2 (by rwa [adjoin_self]))

theorem mvPolynomialEqAeval_40 [IsAlgClosed Ω] (S : EvenAevalIdentityValuationData k) {b : ℕ} (hb : 0 < b) {y : S.ι → Ω} (hy : IsHomogeneousAevalCondition_2 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω}
    (hl : l ≠ 0) (hτ : τ ∘ y = l • fun i => aeval y (bindInProof_4 S b i)) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)}
    (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1) (hi : Irreducible (natDegreeIdentity e c)) (hvImpl : AevalNormCondition y (natDegreeIdentity e c))
    (hm : (m : Cardinal) ≤ algebraicIndependentEqZero (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (totalDegreeEqAeval y)) :
    ∃ (Q : Quot S) (P : Q.T.ι → MvPolynomial ν k) (i : Q.T.ι), Q.m = m ∧ aeval c (P i) ≠ 0 ∧
      Q.D ≤ colLeSpan k (Sum.elim y fun j => aeval c (P j)) := by
  obtain ⟨Q, q, -, b2Impl, b3Impl, b4Impl, -, phiInProof⟩ := adjoinIdentity_8 (twoLeLeTrans S b hb) hy τ hl hτ he c h1 hi hvImpl hm
  obtain ⟨P, t, ht, hP⟩ := mvPolynomialDistinct_9 phiInProof
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (qNeZero_2 _ b4Impl)
  have h2 := Q.scale _ _ _ 1 t (b3Impl.trans_le (elimBound_17 _ _))
  erw [one_smul, hP] at h2
  exact ⟨quotInProof S b hb Q, P, i, b2Impl, fun h0 => mul_ne_zero ht hi ((congrFun hP i).trans h0), h2⟩

section bijectiveIdentity
variable {K : Type} [Field K] [Algebra k K] {S : EvenAevalIdentityValuationData k} {v v' : ℕ → S.ι → Ω} {c c' : ℕ → ν → Ω} {s : Set ℕ}
  {y y' : S.ι → K} {a a' : ν → K}
  (hallImpl : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
    ∀ u ∈ s, aeval (Sum.elim (Sum.elim (v u) (c u)) (Sum.elim (v' u) (c' u))) g = 0)
include hallImpl
omit [IsAlgClosed k] [CharZero k]

omit [Fintype ν] in
theorem aevalIff_84 (P : S.R) : aeval y P = 0 ↔ ∀ u ∈ s, aeval (v u) P = 0 := by
  simpa [aeval_rename, Function.comp_def] using hallImpl (rename (Sum.inl ∘ Sum.inl) P)

omit [Fintype ν] in
theorem aevalIdentity_479 (G : S.ι → S.R) (i j : S.ι) (h : ∀ u ∈ s, v' u i * aeval (v u) (G j) = aeval (v u) (G i)) :
    y' i * aeval y (G j) = aeval y (G i) := by
  have := hallImpl (X (.inr (.inl i)) * rename (Sum.inl ∘ Sum.inl) (G j) - rename (Sum.inl ∘ Sum.inl) (G i))
  simp only [map_sub, map_mul, aeval_X, aeval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at this
  exact this.2 h

omit [Fintype ν] in
theorem inlInrEq_4 {i : S.ι} {α : ν} (h : ∀ u ∈ s, v u i = 1 ∧ c u α = 1) : y i = 1 ∧ a α = 1 := by
  have h1 := hallImpl (X (.inl (.inl i)) - 1)
  have h2 := hallImpl (X (.inl (.inr α)) - 1)
  simp only [map_sub, map_one, aeval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at h1 h2
  exact ⟨h1.2 fun u hu => (h u hu).1, h2.2 fun u hu => (h u hu).2⟩

theorem inlInr_142 {A : Type} (e : ν → (A × S.ι →₀ ℕ)) (h : ∀ u ∈ s, AevalNormCondition (v u) (natDegreeIdentity e (c u))) : AevalNormCondition y (natDegreeIdentity e a) := by
  have := (aevalIff_48 _ (fun i => X (.inl (.inl i))) (natDegreeIdentity e fun γ => X (.inl (.inr γ)))).2 fun γ =>
    (hallImpl _).2 fun u hu => (aevalIff_48 _ _ _).1 (by simpa [algebraMapIdentity_11, Function.comp_def] using h u hu) γ
  simpa [algebraMapIdentity_11, Function.comp_def] using this

theorem mLeAdjoin {m : Cardinal} (h : ∀ u ∈ s, m ≤ algebraicIndependentEqZero (adjoin k (Set.range (c u) ∪ Set.range (c' u))) (Set.range (v u))) :
    m ≤ algebraicIndependentEqZero (adjoin k (Set.range a ∪ Set.range a')) (Set.range y) := by
  obtain ⟨g, hg, H⟩ := adjoinBound_2 (k := k) (Ω := Ω) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) (Set.range (Sum.inl ∘ Sum.inl))
    (Set.range (Sum.inl ∘ Sum.inr) ∪ Set.range (Sum.inr ∘ Sum.inr))
  have h0 := mt (hallImpl g).2 hg
  push Not at h0
  obtain ⟨u, hu, hgu⟩ := h0
  have H' := H _ (fun P hP => (hallImpl P).1 hP u hu) hgu
  rw [Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp,
    ← Set.range_comp, ← Set.range_comp] at H'
  exact (h u hu).trans H'

omit [Fintype ν] in
theorem elimBound_22 {σ : Type} (P : σ → MvPolynomial ν k) {u} (hu : u ∈ s) :
    colLeSpan k (Sum.elim y fun j => aeval a (P j)) ≤ colLeSpan k (Sum.elim (v u) fun j => aeval (c u) (P j)) ∧ colLeSpan k a ≤ colLeSpan k (c u) := by
  have h0 : colLeSpan k _ ≤ colLeSpan k _ := fun P hP => (hallImpl P).1 hP u hu
  refine ⟨?_, by simpa using aevalBound_5 h0 fun γ => X (.inl (.inr γ))⟩
  convert aevalBound_5 h0 (Sum.elim (fun i => X (.inl (.inl i))) fun j => rename (Sum.inl ∘ Sum.inr) (P j)) using 2 <;>
    ext (a | a) <;> simp [aeval_rename, Function.comp_def]
end bijectiveIdentity

theorem elimDistinct_6 [IsAlgClosed Ω] (S : EvenAevalIdentityValuationData k) (w : ℕ → S.ι → Ω) (hw : ∀ u, S.subringInProof_3 (w u) ∧ w u ≠ 0 ∧ S.eNNRealIdentity (w (u + 1)) = w u)
    (mvPolynomialInProof_1019 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → CompletionCondition {u | aeval (w u) P = 0})
    {s : Set ℕ} (hs : ¬ CompletionCondition s) (E : ℕ → IntermediateField k Ω) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective)
    (c : ℕ → ν → Ω) (i₀ : S.ι) (α : ν) (h : ∀ u ∈ s, algebraicIndependentEqZero (E u) (totalDegreeEqAeval (w u)) = m ∧ w u i₀ ≠ 0 ∧ c u α = 1 ∧
      (∀ γ, c u γ ∈ E u ∧ c u γ ≠ 0) ∧ Irreducible (natDegreeIdentity e (c u)) ∧ AevalNormCondition (w u) (natDegreeIdentity e (c u)))
    (hle : ∀ b, CompletionCondition {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ CompletionCondition s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ colLeSpan k (Sum.elim (w u) q) ∧ totalDegreeEqAeval q ⊆ E u := by
  obtain ⟨v, hvImpl⟩ : ∃ v : ℕ → S.ι → Ω, ∀ u, v u = (w u i₀)⁻¹ • w u := ⟨_, fun _ => rfl⟩
  obtain ⟨b, s', K, _, _, _, z, z', hb, hs', hz, hspImpl, hnl⟩ :=
    filterLeExp (k := k) (fun u => Sum.elim (v u) (c u)) hs _ hle
  obtain ⟨y, a, rfl⟩ : ∃ y a, z = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  obtain ⟨y', a', rfl⟩ : ∃ y a, z' = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z').symm⟩
  have hallImpl : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
      ∀ u ∈ s', aeval (Sum.elim (Sum.elim (v (u + b)) (c (u + b))) (Sum.elim (v u) (c u))) g = 0 := fun g =>
    ⟨fun hg u hu => (hspImpl u hu).2.2.2 hg, fun hg => by_contra fun h0 => hs' ((hnl g h0).mono fun u hu => ⟨hu, hg u hu⟩)⟩
  have hh := fun u hu => h (u + b) (hspImpl u hu).2.1
  have hh' := fun u hu => h u (hspImpl u hu).1
  have hwv : ∀ u ∈ s', w (u + b) i₀ • v (u + b) = w (u + b) := fun u hu => by
    rw [hvImpl, smul_smul, mul_inv_cancel₀ (hh u hu).2.1, one_smul]
  have hv1 : ∀ u ∈ s', v (u + b) i₀ = 1 := fun u hu => by
    rw [hvImpl]
    exact inv_mul_cancel₀ (hh u hu).2.1
  obtain ⟨u₀, minimalPeriodInProof⟩ : s'.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs' (h ▸ CompletionCondition.ncardUnfold Set.finite_empty)
  obtain ⟨τ, hτ⟩ := D.subgroupEquiv_2 hz
  have hYIdentity_3 : τ ∘ y = y' := congrArg (· ∘ Sum.inl) hτ
  have valuationInProof_89 : τ ∘ a = a' := congrArg (· ∘ Sum.inr) hτ
  have hy : IsHomogeneousAevalCondition_2 S y := fun n P hP => by
    rw [aevalIff_84 hallImpl]
    refine ⟨fun hI u _ => hvImpl _ ▸ aevalAevalIdentity_16 _ _ n P hP ((hw _).1 hI), fun h0 => by_contra fun hI => ?_⟩
    refine hs' (((addIff_8 _ b).2 (mvPolynomialInProof_1019 n P hP hI)).mono fun u hu => ?_)
    have h2 := aevalAevalIdentity_16 (Ψ := k) _ (w (u + b) i₀) n P hP (h0 u hu)
    rwa [hwv u hu] at h2
  have hwb : ∀ n u, S.eNNRealIdentity^[n] (w (u + n)) = w u := fun n u => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ← add_assoc, (hw _).2.2, ih]
  have hG : ∀ u i, aeval (v (u + b)) (bindInProof_4 S b i) = (w (u + b) i₀)⁻¹ ^ S.d ^ b * w u i := fun u i => by
    rw [hvImpl, ← hwb b u, ← aevalEqPow_7]
    exact aevalIdentity_114 (bindIsHomogeneous_2 S b i) _ _
  have hl : aeval y (bindInProof_4 S b i₀) ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hh u₀ minimalPeriodInProof).2.1)) (hh' u₀ minimalPeriodInProof).2.1
      ((hG u₀ i₀).symm.trans ((aevalIff_84 hallImpl _).1 h0 u₀ minimalPeriodInProof))
  obtain ⟨y1Impl, a1⟩ := inlInrEq_4 hallImpl fun u hu => ⟨hv1 u hu, (hh u hu).2.2.1⟩
  have h1 : τ ∘ y = (aeval y (bindInProof_4 S b i₀))⁻¹ • fun i => aeval y (bindInProof_4 S b i) := by
    rw [hYIdentity_3]
    funext i
    refine (eq_inv_mul_iff_mul_eq₀ hl).2 ((mul_comm _ _).trans (aevalIdentity_479 hallImpl _ i i₀ fun u hu => ?_))
    have := (hh' u hu).2.1
    rw [hG, hG, hvImpl, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 : (m : Cardinal) ≤ algebraicIndependentEqZero (adjoin k (Set.range a ∪ Set.range (τ ∘ a))) (totalDegreeEqAeval y) := by
    rw [valuationInProof_89, ← rangeIdentity_297 y1Impl]
    refine mLeAdjoin hallImpl fun u hu => ?_
    rw [rangeIdentity_297 (hv1 u hu), hvImpl, rationalPointSmul _ (inv_ne_zero (hh u hu).2.1), ← (hh u hu).1]
    refine adjoinSubtypeLe (adjoin_le_iff.2 ?_) _
    rintro _ (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact ((hh u hu).2.2.2.1 γ).1
    · exact not_not.1 (fun hn => (hspImpl u hu).2.2.1 ⟨(hspImpl u hu).1, (hspImpl u hu).2.1, hn⟩) ((hh' u hu).2.2.2.1 γ).1
  obtain ⟨Q, P, i, b2Impl, hi, hD⟩ := mvPolynomialEqAeval_40 S hb hy τ (inv_ne_zero hl) h1 he a ⟨α, a1⟩
    (irreducibleInProof_7 he (elimBound_22 hallImpl X minimalPeriodInProof).2
      (totalDegreeBound_18 he fun γ => ((hh u₀ minimalPeriodInProof).2.2.2.1 γ).2) (hh u₀ minimalPeriodInProof).2.2.2.2.1)
    (inlInr_142 hallImpl e fun u hu => hvImpl _ ▸ unfoldAeval (hh u hu).2.2.2.2.2 _) h2
  refine ⟨Q, {n | ∃ u ∈ s', n = u + b ∧ aeval (c n) (P i) ≠ 0}, b2Impl, ?_, fun h0 => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl, -⟩
    exact (hspImpl u hu).2.1
  · refine hs' ((((addIff_8 _ b).2 h0).mvPolynomialNeAeval_2 (hnl (rename (Sum.inl ∘ Sum.inr) (P i)) fun h0 =>
      hi ((aeval_rename (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) _).symm.trans h0))).mono fun u hu => ?_)
    by_cases h1 : aeval (c (u + b)) (P i) = 0
    · exact .inr ⟨hu, (aeval_rename _ _ _).trans h1⟩
    · exact .inl ⟨u, hu, rfl, h1⟩
  rintro _ ⟨u, hu, rfl, h1⟩
  refine ⟨fun j => aeval (c (u + b)) (P j), fun h0 => h1 (congrFun h0 i), ?_, ?_⟩
  · have h4 := Q.scale Ω _ _ (w (u + b) i₀) 1 (hD.trans (elimBound_22 hallImpl P hu).1)
    rwa [hwv u hu, one_smul] at h4
  · have h2 : ∀ j, aeval (c (u + b)) (P j) ∈ E (u + b) := fun j => by
      rw [aevalIdentity_422 (E (u + b)) (fun γ => ⟨_, ((hh u hu).2.2.2.1 γ).1⟩)]
      exact Subtype.prop _
    rintro _ ⟨j, j', rfl⟩
    exact div_mem (h2 j) (h2 j')

theorem existsQuotElim [IsAlgClosed Ω] (S : EvenAevalIdentityValuationData k) (w : ℕ → S.ι → Ω)
    (hw : ∀ u, S.subringInProof_3 (w u) ∧ w u ≠ 0 ∧ S.eNNRealIdentity (w (u + 1)) = w u)
    (mvPolynomialInProof_1019 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → CompletionCondition {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ CompletionCondition s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (htrImpl : ∀ u ∈ s, algebraicIndependentEqZero (E u) (totalDegreeEqAeval (w u)) = m)
    (hclImpl : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (totalDegreeEqAeval (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, CompletionCondition {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ CompletionCondition s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ colLeSpan k (Sum.elim (w u) q) ∧ (∀ a ∈ totalDegreeEqAeval q, IsAlgebraic (E u) a) ∧ (S.GeneralPositionImpl (w u) → totalDegreeEqAeval q ⊆ E u) := by
  classical
  obtain ⟨B, hB⟩ := totalDegreeEqIrreducible (k := k) (Ω := Ω) (ι := S.ι) β m
  let M := (Finsupp.finite_of_degree_le (σ := Fin (m + 1) × S.ι) B).toFinset
  obtain ⟨⟨t, α, i₀⟩, hs₁⟩ := existsPushNot (F := M.powerset × M × S.ι) hs (fun u v => w u v.2.2 ≠ 0 ∧
      ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = v.1 ∧ C.coeff v.2.1 = 1 ∧ Irreducible C ∧ AevalNormCondition (w u) C ∧
        ∀ γ, C.coeff γ ∈ E u) fun u hu => by
    obtain ⟨C, α, a1, a2, a3, a4Impl, ackBound_2⟩ := hB (E u) (w u) (hw u).2.1 (htrImpl u hu) (hclImpl u hu) (hb u hu)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hw u).2.1
    have hM : C.support ⊆ M := fun γ hγ => by
      simpa [M] using! (le_totalDegree hγ).trans a1
    exact ⟨(⟨C.support, Finset.mem_powerset.2 hM⟩, ⟨α, hM (mem_support_iff.2 (by simp [a2]))⟩, i), hi, C, rfl, a2, a3, a4Impl, ackBound_2⟩
  set s₁ := {u | u ∈ s ∧ _}
  have hC : ∀ u ∈ s₁, ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = t ∧ C.coeff α = 1 ∧ Irreducible C ∧
      AevalNormCondition (w u) C ∧ ∀ γ, C.coeff γ ∈ E u := fun u hu => hu.2.2
  choose! C c1 c2 c3Impl ofNatCond ofNatCond_2 using hC
  obtain ⟨u₀, minimalPeriodInProof⟩ : s₁.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs₁ (h ▸ CompletionCondition.ncardUnfold Set.finite_empty)
  have hα : (α : _ →₀ ℕ) ∈ t.1 := c1 u₀ minimalPeriodInProof ▸ mem_support_iff.2 (by simp [c2 u₀ minimalPeriodInProof])
  have hf : ∀ u ∈ s₁, natDegreeIdentity (fun γ : t.1 => (γ : _ →₀ ℕ)) (fun γ => (C u).coeff γ) = C u := fun u hu =>
    coeffEqP_2 _ _ (c1 u hu).subset
  obtain ⟨Q, s', b1Impl, b2Impl, b3Impl, b4Impl⟩ := elimDistinct_6 S w hw mvPolynomialInProof_1019 hs₁ E (e := fun γ : t.1 => (γ : _ →₀ ℕ)) Subtype.val_injective
    (fun u γ => (C u).coeff γ) i₀ ⟨α, hα⟩ (fun u hu => ⟨htrImpl u hu.1, hu.2.1, c2 u hu, fun γ => ⟨ofNatCond_2 u hu _,
      mem_support_iff.1 ((c1 u hu).superset γ.2)⟩, (hf u hu).symm ▸ c3Impl u hu, (hf u hu).symm ▸ ofNatCond u hu⟩)
    fun b => (hle b).mono fun u hu => ⟨hu.1.1, hu.2.1.1, hu.2.2⟩
  refine ⟨Q, s', b1Impl, fun u hu => (b2Impl hu).1, b3Impl, fun u hu => ?_⟩
  obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ := b4Impl u hu
  exact ⟨q, q1Impl, q2Impl, fun a ha => isAlgebraicInProof_52 (q3Impl ha), fun _ => q3Impl⟩

end
end ValuationHeightToolkit.ChowForms
