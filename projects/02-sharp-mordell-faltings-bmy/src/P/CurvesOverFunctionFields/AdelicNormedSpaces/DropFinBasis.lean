import P.CurvesOverFunctionFields.PlacesAndReductionData.SInfLocal

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField Module
open scoped NNReal

theorem valueEqZero_57 : logLeNatAbs 0 = 0 := by simp [logLeNatAbs]

theorem valueEqZero_15 : logLeNatAbs 1 = 0 := by simp [logLeNatAbs]

theorem mulBoundInProof_5 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  simp only [logLeNatAbs, NNReal.coe_mul]
  rw [Real.log_mul (by exact_mod_cast hx) (by exact_mod_cast hy)]
  ring

theorem logInvEq (x : ℝ≥0) : logLeNatAbs x⁻¹ = -logLeNatAbs x := by
  simp [logLeNatAbs, Real.log_inv]

theorem negLeNegIffLogLeLogLe {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : logLeNatAbs y ≤ logLeNatAbs x := by
  simp only [logLeNatAbs, neg_le_neg_iff]
  exact Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

theorem prodEqSum {ι : Type} (s : Finset ι) (f : ι → ℝ≥0) (h : ∀ i ∈ s, f i ≠ 0) :
    logLeNatAbs (∏ i ∈ s, f i) = ∑ i ∈ s, logLeNatAbs (f i) := by
  simp only [logLeNatAbs, NNReal.coe_prod]
  rw [Real.log_prod (fun i hi => by exact_mod_cast h i hi), Finset.sum_neg_distrib]

theorem subEqCard_2 (x : ℝ≥0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  simp [logLeNatAbs, Real.log_pow]

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {r : ℕ} {e : Fin r → V}

theorem UnivSupCondition.toFunEqZero (h : UnivSupCondition b ν e) : ν 0 = 0 := by
  have h0 := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Valuation.map_zero] at h0
  rw [h0]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)

theorem UnivSupCondition.apply (h : UnivSupCondition b ν e) (i : Fin r) : ν (e i) = 1 := by
  have h1 := h (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : Ω) : Fin r → Ω) j • e j = e i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hs] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · have := Finset.le_sup (f := fun j => b ((Pi.single i (1 : Ω) : Fin r → Ω) j)) (Finset.mem_univ i)
    simpa using this

theorem UnivSupCondition.linearIndependentGtPow (h : UnivSupCondition b ν e) : LinearIndependent Ω e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := h g
  rw [hg, h.toFunEqZero] at h1
  have hle : b (g i) ≤ Finset.univ.sup fun j => b (g j) :=
    Finset.le_sup (f := fun j => b (g j)) (Finset.mem_univ i)
  rw [← h1] at hle
  exact (Valuation.zero_iff b).mp (le_antisymm hle (by positivity))

theorem UnivSupCondition.yMemSubmodule_2 (v : V) (hvImpl : v ∈ Submodule.span Ω (Set.range e)) :
    ∃ a : Fin r → Ω, v = ∑ i, a i • e i := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hvImpl
  exact ⟨a, ha.symm⟩

theorem UnivSupCondition.smul (h : UnivSupCondition b ν e) (c : Ω) {v : V} (hvImpl : v ∈ Submodule.span Ω (Set.range e)) :
    ν (c • v) = b c * ν v := by
  obtain ⟨a, rfl⟩ := UnivSupCondition.yMemSubmodule_2 v hvImpl
  have hc : c • ∑ i, a i • e i = ∑ i, (c * a i) • e i := by
    rw [Finset.smul_sum]; simp [mul_smul]
  rw [hc, h, h]
  simp only [map_mul]
  rw [NNReal.mul_finset_sup]

theorem UnivSupCondition.add_memInProof (h : UnivSupCondition b ν e) {v w : V} (hvImpl : v ∈ Submodule.span Ω (Set.range e))
    (hw : w ∈ Submodule.span Ω (Set.range e)) : ν (v + w) ≤ max (ν v) (ν w) := by
  obtain ⟨a, rfl⟩ := UnivSupCondition.yMemSubmodule_2 v hvImpl
  obtain ⟨a', rfl⟩ := UnivSupCondition.yMemSubmodule_2 w hw
  have hs : ∑ i, a i • e i + ∑ i, a' i • e i = ∑ i, (a i + a' i) • e i := by
    rw [← Finset.sum_add_distrib]; simp [add_smul]
  rw [hs, h, h, h]
  apply Finset.sup_le
  intro i _
  refine (Valuation.map_add b _ _).trans (max_le_max ?_ ?_)
  · exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
  · exact Finset.le_sup (f := fun j => b (a' j)) (Finset.mem_univ i)

theorem PeriodPairMatrixPrimData.instFiniteDimensionalFractionRing {W : Submodule Ω V} (h : PeriodPairMatrixPrimData b ν W) : FiniteDimensional Ω W := by
  obtain ⟨r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem PeriodPairMatrixPrimData.finrankIdentity_3 {W : Submodule Ω V} (h : UnivSupCondition b ν e) (hs : Submodule.span Ω (Set.range e) = W) :
    finrank Ω W = r := by
  subst hs
  rw [finrank_span_eq_card h.linearIndependentGtPow, Fintype.card_fin]

theorem framePreMembership (W : Submodule Ω V) (i : Fin (finrank Ω W)) : algebraMapIdentity W i ∈ W := by
  unfold algebraMapIdentity
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem linearIndependentEqW (W : Submodule Ω V) [FiniteDimensional Ω W] :
    LinearIndependent Ω (algebraMapIdentity W) ∧ Submodule.span Ω (Set.range (algebraMapIdentity W)) = W := by
  have hb : algebraMapIdentity W = W.subtype ∘ finBasis Ω W := by
    have hf : Module.Finite Ω W := inferInstance
    unfold algebraMapIdentity
    rw [dif_pos hf]
    rfl
  rw [hb]
  refine ⟨(finBasis Ω W).linearIndependent.map' W.subtype (Submodule.ker_subtype W), ?_⟩
  rw [Set.range_comp, Submodule.span_image, (finBasis Ω W).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem UnivSupCondition.congr {ν' : V → ℝ≥0} (h : UnivSupCondition b ν e)
    (hν : ∀ v ∈ Submodule.span Ω (Set.range e), ν v = ν' v) : UnivSupCondition b ν' e := by
  intro a
  rw [← hν _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), h]

theorem PeriodPairMatrixPrimData.congr {ν' : V → ℝ≥0} {W : Submodule Ω V} (h : PeriodPairMatrixPrimData b ν W) (hν : ∀ v ∈ W, ν v = ν' v) :
    PeriodPairMatrixPrimData b ν' W := by
  obtain ⟨r, e, hs, he⟩ := h
  exact ⟨r, e, hs, he.congr fun v hvImpl => hν v (hs ▸ hvImpl)⟩

theorem integralIdentityIdentity_7 {ν' : V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ v ∈ W, ν v = ν' v) (he : ∀ i, e i ∈ W) :
    integralIdentity Ω ν e = integralIdentity Ω ν' e := by
  unfold integralIdentity
  congr 1
  funext g
  refine Finset.prod_congr rfl fun i _ => hν _ ?_
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j)

theorem dropIdentity_2 {ν₁ ν₂ dropIdentitySubmodule_2 dropIdentitySubmodule : V → ℝ≥0} {W : Submodule Ω V} (h₁ : ∀ v ∈ W, ν₁ v = dropIdentitySubmodule_2 v)
    (h₂ : ∀ v ∈ W, ν₂ v = dropIdentitySubmodule v) : drop ν₁ ν₂ W = drop dropIdentitySubmodule_2 dropIdentitySubmodule W := by
  unfold drop
  rw [integralIdentityIdentity_7 h₁ (framePreMembership W), integralIdentityIdentity_7 h₂ (framePreMembership W)]

end Local

section NumberFieldFinrankCondition_13

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem integralIdentityIdentity_11 {ν ν' : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) :
    integralIdentity_2 ν W = integralIdentity_2 ν' W := by
  unfold integralIdentity_2
  congr 1
  funext b
  rw [integralIdentityIdentity_7 (hν b) (framePreMembership W)]

theorem SubmoduleSpanCondition_2.congr {ν ν' : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V} (h : SubmoduleSpanCondition_2 ν W)
    (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : SubmoduleSpanCondition_2 ν' W := by
  obtain ⟨hl, N, r, e, hs, hr, ha⟩ := h
  have hm : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ W := fun a =>
    hs ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨fun b => (hl b).congr (hν b), N, r, e, hs, ?_, ?_⟩
  · intro γ b b' algebraMapInProof_147 a
    rw [← hν b' _ (hm a), ← hν b _ (hm _), hr γ b b' algebraMapInProof_147 a]
  · obtain ⟨c, hc, hp⟩ := ha
    exact ⟨c, hc, fun b hb => (hp b hb).congr fun v hvImpl => hν b v (hs ▸ hvImpl)⟩

def GenElimCondition.numberFieldEqOne : GenElimCondition L t := ⟨⊥, inferInstance⟩

theorem oneNeZeroMap : SubmoduleColIdentityCondition (0 : FieldPointAbsoluteValueStrictData L t → ℝ) :=
  ⟨⟨GenElimCondition.numberFieldEqOne, fun _ _ _ => rfl⟩, ⟨1, one_ne_zero, fun _ _ => rfl⟩⟩

theorem SubmoduleColIdentityCondition.map₂ (hA : ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b)
    (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) {φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ} (hφ : SubmoduleColIdentityCondition φ) (hψ : SubmoduleColIdentityCondition ψ) :
    SubmoduleColIdentityCondition fun b => f (φ b) (ψ b) := by
  obtain ⟨⟨N₁, h₁⟩, a₁⟩ := hφ
  obtain ⟨⟨N₂, h₂⟩, a₂⟩ := hψ
  have := N₁.2
  have := N₂.2
  refine ⟨⟨⟨N₁.1 ⊔ N₂.1, inferInstance⟩, fun b b' hs => ?_⟩, ?_⟩
  · show f (φ b) (ψ b) = f (φ b') (ψ b')
    rw [h₁ b b' fun a ha => hs a ((le_sup_left : N₁.1 ≤ N₁.1 ⊔ N₂.1) ha),
      h₂ b b' fun a ha => hs a ((le_sup_right : N₂.1 ≤ N₁.1 ⊔ N₂.1) ha)]
  · obtain ⟨a, ha, hp⟩ := hA _ _ a₁ a₂
    exact ⟨a, ha, fun b hb => by obtain ⟨h1, h2⟩ := hp b hb; simp [h1, h2, hf]⟩

variable {I : (FieldPointAbsoluteValueStrictData L t → ℝ) → ℝ}

theorem SmulPlaceReadConditionSInfData.aevalIff (hI : SmulPlaceReadConditionSInfData I) : I 0 = 0 := by
  have h := hI.smul 0 0 oneNeZeroMap
  simpa using h

theorem SmulPlaceReadConditionSInfData.intermediateFieldGt (hI : SmulPlaceReadConditionSInfData I) (hA : ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b)
    {φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ} (hφ : SubmoduleColIdentityCondition φ) (hψ : SubmoduleColIdentityCondition ψ) : I (φ - ψ) = I φ - I ψ := by
  have hs : SubmoduleColIdentityCondition (φ - ψ) := SubmoduleColIdentityCondition.map₂ hA (fun x y => x - y) (by simp) hφ hψ
  have h := hI.add ψ (φ - ψ) hψ hs
  rw [add_sub_cancel] at h
  linarith

theorem SmulPlaceReadConditionSInfData.mono (hI : SmulPlaceReadConditionSInfData I) (hA : ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b)
    {φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ} (hφ : SubmoduleColIdentityCondition φ) (hψ : SubmoduleColIdentityCondition ψ) (h : φ ≤ ψ) : I φ ≤ I ψ := by
  have hs : SubmoduleColIdentityCondition (ψ - φ) := SubmoduleColIdentityCondition.map₂ hA (fun x y => x - y) (by simp) hψ hφ
  have h0 := hI.nonneg (ψ - φ) hs fun b => sub_nonneg.mpr (h b)
  rw [hI.intermediateFieldGt hA hψ hφ] at h0
  linarith

theorem SmulPlaceReadConditionSInfData.mprInProof (hI : SmulPlaceReadConditionSInfData I) (hA : ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (φ : ι → FieldPointAbsoluteValueStrictData L t → ℝ) (h : ∀ i ∈ s, SubmoduleColIdentityCondition (φ i)) :
    SubmoduleColIdentityCondition (∑ i ∈ s, φ i) ∧ I (∑ i ∈ s, φ i) = ∑ i ∈ s, I (φ i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) fun a s ha ih h => ?_
  · simp only [Finset.sum_empty]
    exact ⟨oneNeZeroMap, hI.aevalIff⟩
  · have h' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨SubmoduleColIdentityCondition.map₂ hA (fun x y => x + y) (by simp) ha' h'.1, by rw [hI.add _ _ ha' h'.1, h'.2]⟩

end NumberFieldFinrankCondition_13

end Arithmetic.FunctionFieldCurves
