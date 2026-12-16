module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.Spec

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

theorem subringInProof_47 (F : E.LocalLogConditionRLeTopLeData) (j : ℕ) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m' (F.e j) := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hη : 0 < E.g.η := E.g.hValuePos_2
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hToRealEqENNReal : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have hstepImpl : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.hAddEqExp n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le hstepImpl
  have hMulEqSubMem_2 : ∀ n, F.α n ≤ ((E.A : ℝ≥0) : ℝ) := fun n => by
    rw [hA]; exact (F.oneBound_32 n).trans (F.hMulBound n)
  have topInProof_65 : ∀ (t t' : ℕ) (μ : ℝ), μ ∈ E.g.tendstoGtElimDistinct t → μ ∈ E.g.tendstoGtElimDistinct t' → t ≤ t' := by
    intro t t' μ h h'
    by_contra hlt
    push Not at hlt
    have hc : ((t' : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast hlt
    have h1 : E.g.β * Real.exp (((t' : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
      gcongr
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at h h'
    linarith [h.1, h'.2]
  have hkeyImpl : ∀ (t : ℕ) (μ : ℝ), μ ∈ E.g.tendstoGtElimDistinct t → (μ ∈ E.framePre_2 F.i ↔ t ∈ E.framePre F.i) := by
    intro t μ hμ
    simp only [ArtinLSeries.LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t', ht', hμ'⟩
      have : t' = t := le_antisymm (topInProof_65 _ _ _ hμ' hμ) (topInProof_65 _ _ _ hμ hμ')
      exact this ▸ ht'
    · intro ht; exact ⟨t, ht, hμ⟩
  have hK : (F.i + 1) * E.N₁ ≤ E.g.K := by
    rw [E.valuationIdentityIdentity_5, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.fderivIdentityLtPow
  have hByIdentity_583 : ∀ t ∈ E.framePre F.i, t < E.g.K := by
    intro t ht
    simp only [ArtinLSeries.LocalResolutionData.framePre, Finset.mem_Ico] at ht
    exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) hK
  have hmeas : MeasurableSet (E.framePre_2 F.i) := by
    unfold ArtinLSeries.LocalResolutionData.framePre_2
    exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)
  have hind : ∀ μ, (E.framePre_2 F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
    intro μ; unfold Set.indicator; split_ifs <;> simp
  intro τ'
  unfold ArtinLSeries.LocalResolutionData.LocalLogConditionRLeTopLeData.e ArtinLSeries.LocalResolutionData.toNNRealFramePre
  by_cases hτ : τ' = F.τ
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro k
      exact (measurable_one.indicator hmeas).const_mul _
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one hToRealEqENNReal).mpr (hMulEqSubMem_2 _))) (hind μ)
    · intro k μ
      have : F.α (k + 1 + j) ≤ F.α (k + j) := hanti (by omega)
      try dsimp only
      exact mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (by gcongr)) zero_le
    · intro k hk
      funext μ
      have : F.α (k + j) = 0 := F.hValueEqZero_8 _ (by have := F.r_le; omega)
      simp [this]
    · intro k t _ μ hμ μ' hμ'
      try dsimp only
      by_cases h1 : t ∈ E.framePre F.i
      · rw [Set.indicator_of_mem ((hkeyImpl t μ hμ).mpr h1), Set.indicator_of_mem ((hkeyImpl t μ' hμ').mpr h1)]
        rfl
      · rw [Set.indicator_of_notMem (fun h => h1 ((hkeyImpl t μ hμ).mp h)),
          Set.indicator_of_notMem (fun h => h1 ((hkeyImpl t μ' hμ').mp h))]
    · intro k μ hμ
      have : μ ∉ E.framePre_2 F.i := by
        intro h
        simp only [ArtinLSeries.LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop] at h
        obtain ⟨t, ht, hμt⟩ := h
        exact hμ t (hByIdentity_583 t ht) hμt
      try dsimp only
      simp [Set.indicator_of_notMem this]
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one hToRealEqENNReal).mpr (hMulEqSubMem_2 _))) (hind μ)
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

theorem valueEqZero_328 (F : E.LocalLogConditionRLeTopLeData) {j : ℕ} (hj : F.r ≤ j) : F.e j = 0 := by
  funext τ' k μ
  have : F.α (k + j) = 0 := F.hValueEqZero_8 _ (by omega)
  simp [ArtinLSeries.LocalResolutionData.LocalLogConditionRLeTopLeData.e, ArtinLSeries.LocalResolutionData.toNNRealFramePre, this]

theorem toSubringMembership_5 (F : E.LocalLogConditionRLeTopLeData) (k m : ℕ) (μ : ℝ) :
    F.e (k + 1) F.τ m μ ≤ F.e k F.τ m μ ∧ F.e k F.τ (m + 1) μ ≤ F.e (k + 1) F.τ m μ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hToRealEqENNReal : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have hstepImpl : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.hAddEqExp n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le hstepImpl
  simp only [ArtinLSeries.LocalResolutionData.LocalLogConditionRLeTopLeData.e, ArtinLSeries.LocalResolutionData.toNNRealFramePre, ↓reduceIte]
  refine ⟨mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal ?_) zero_le, le_of_eq ?_⟩
  · exact div_le_div_of_nonneg_right (hanti (by omega)) hToRealEqENNReal.le
  · rw [show m + 1 + k = m + (k + 1) by omega]

theorem addIdentity_526 (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) {τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ F.τ) : F.e k τ' = F.e (k + 1) τ' := by
  funext k' μ
  simp [ArtinLSeries.LocalResolutionData.LocalLogConditionRLeTopLeData.e, ArtinLSeries.LocalResolutionData.toNNRealFramePre, h]

theorem powLeAdd_18 (F : E.LocalLogConditionRLeTopLeData) (k m : ℕ) (μ : ℝ) (hT : 1 ≤ E.sc.T)
    (h : (F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ ≠ 0) :
    E.g.β / E.sc.T ^ 2 ≤ (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ∧
      (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ≤ μ ∧
      E.expInProof_12 F.i ≤ μ ∧ μ ≤ expInProof_70 E F.i := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hToRealEqENNReal : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have hstepImpl : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.hAddEqExp n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le hstepImpl
  have hα0 : ∀ n, 0 ≤ F.α n := fun n => by
    have h1 := hanti (Nat.le_add_right n F.r)
    rw [F.hValueEqZero_8 (n + F.r) (by omega)] at h1
    exact h1
  simp only [ArtinLSeries.LocalResolutionData.LocalLogConditionRLeTopLeData.e, ArtinLSeries.LocalResolutionData.toNNRealFramePre, ↓reduceIte,
    ← add_assoc] at h ⊢
  by_cases hμ : μ ∈ E.framePre_2 F.i
  · rw [Set.indicator_of_mem hμ] at h ⊢
    simp only [Pi.one_apply, mul_one] at h ⊢
    rw [Real.coe_toNNReal _ (div_nonneg (hα0 _) hToRealEqENNReal.le),
      Real.coe_toNNReal _ (div_nonneg (hα0 _) hToRealEqENNReal.le)] at h ⊢
    have heq : ((E.A : ℝ≥0) : ℝ) * (F.α (m + k) / ((E.A : ℝ≥0) : ℝ) - F.α (m + k + 1) / ((E.A : ℝ≥0) : ℝ)) =
        F.α (m + k) - F.α (m + k + 1) := by
      field_simp
    rw [heq]
    have hNeInProof : F.α (m + k) - F.α (m + k + 1) ≠ 0 := by
      intro h0; apply h; rw [div_sub_div_same, h0, zero_div]
    obtain ⟨h1, h2⟩ : E.g.β / E.sc.T ≤ F.α (m + k) - F.α (m + k + 1) ∧
        F.α (m + k) - F.α (m + k + 1) ≤ E.expInProof_12 F.i := by
      rcases F.hAddEqExp (m + k) with h0 | h0
      · exact absurd h0 hNeInProof
      · exact h0
    simp only [ArtinLSeries.LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop] at hμ
    obtain ⟨t, ht, hμt⟩ := hμ
    simp only [ArtinLSeries.LocalResolutionData.framePre, Finset.mem_Ico] at ht
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hμt
    have hη : 0 < E.g.η := E.g.hValuePos_2
    have hc1 : (F.i : ℝ) * E.N₁ ≤ t := by exact_mod_cast ht.1
    have hc2Impl : (t : ℝ) + 1 ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht.2
    have hlowImpl : E.expInProof_12 F.i ≤ μ := by
      have : E.expInProof_12 F.i ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        unfold ArtinLSeries.LocalResolutionData.expInProof_12; gcongr
      linarith [hμt.1]
    have hhi : μ ≤ expInProof_70 E F.i := by
      have : E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) ≤ expInProof_70 E F.i := by
        unfold expInProof_70; gcongr
      linarith [hμt.2]
    have hTT : E.g.β / E.sc.T ^ 2 ≤ E.g.β / E.sc.T := by
      gcongr
      · nlinarith
    exact ⟨hTT.trans h1, h2.trans hlowImpl, hlowImpl, hhi⟩
  · rw [Set.indicator_of_notMem hμ] at h
    simp at h

theorem logPos (F : E.LocalLogConditionRLeTopLeData) (hZT : E.Z ≤ E.sc.T) :
    E.g.β ≤ E.expInProof_12 F.i ∧ E.expInProof_12 F.i ≤ expInProof_70 E F.i ∧ expInProof_70 E F.i ≤ E.g.β * E.sc.T ^ 2 ∧
      expInProof_70 E F.i / E.expInProof_12 F.i ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hη : 0 < E.g.η := E.g.hValuePos_2
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hN : 2 ≤ E.N₁ := E.hLe_11
  have hn1 : F.i * E.N₁ ≤ (F.i + 1) * E.N₁ - 1 := by
    apply Nat.le_sub_of_add_le
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (by omega) _
  have hn2 : (F.i + 1) * E.N₁ - 1 ≤ E.g.K := by
    have : (F.i + 1) * E.N₁ ≤ E.g.K := by
      rw [E.valuationIdentityIdentity_5, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.fderivIdentityLtPow
    omega
  have hc1 : (F.i : ℝ) * E.N₁ ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have hc2Impl : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ (E.g.K : ℝ) := by exact_mod_cast hn2
  have hc3 : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ ((F.i : ℝ) + 1) * E.N₁ := by
    have : ((F.i + 1) * E.N₁ - 1 : ℕ) ≤ (F.i + 1) * E.N₁ := Nat.sub_le _ _
    exact_mod_cast this
  have hUnfoldIdentity_33 : 0 < E.expInProof_12 F.i := by unfold ArtinLSeries.LocalResolutionData.expInProof_12; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ArtinLSeries.LocalResolutionData.expInProof_12
    exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))
  · unfold ArtinLSeries.LocalResolutionData.expInProof_12 expInProof_70
    gcongr
  · unfold expInProof_70
    have h1 : Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp ((E.g.K : ℝ) * E.g.η) :=
      Real.exp_le_exp.mpr (by gcongr)
    have h2 := E.expBound_4
    have h3 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    gcongr
    linarith
  · rw [div_le_iff₀ hUnfoldIdentity_33]
    have hexpImpl : Real.exp (1 / 50) ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
      have h1 : Real.exp (1 / 50) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_one_lt_d9
      have h3 : 1 / E.sc.T ≤ 1 / 100 := by gcongr
      have h4 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.mBound
      nlinarith
    have hN1 : (E.N₁ : ℝ) * E.g.η ≤ 1 / 50 := E.hMulBound_4
    have ha : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ (F.i : ℝ) * E.N₁ * E.g.η + 1 / 50 := by
      have : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ ((F.i : ℝ) + 1) * E.N₁ * E.g.η := by gcongr
      nlinarith
    unfold ArtinLSeries.LocalResolutionData.expInProof_12 expInProof_70
    calc E.g.β * Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)
        ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η + 1 / 50) := by gcongr
      _ = E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * Real.exp (1 / 50) := by
        rw [Real.exp_add]; ring
      _ ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * ((E.P : ℝ) * (1 - 1 / E.sc.T)) := by gcongr
      _ = (E.P : ℝ) * (1 - 1 / E.sc.T) * (E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η)) := by ring

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3

end
