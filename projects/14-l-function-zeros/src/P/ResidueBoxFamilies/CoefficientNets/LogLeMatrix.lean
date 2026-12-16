module
public import P.ResidueBoxFamilies.CoefficientNets.IcoRowLeIcoIndicator
public import P.ResidueBoxFamilies.CoefficientNets.NumberFieldFinrankCondition
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
import P.ResidueBoxFamilies.UniformVariables.ActGt
import P.ResidueBoxFamilies.UniformVariables.ActMemRange
import P.GaloisPrimeEstimates.DepthProfiles.IoiLeMvPolynomial

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter


private theorem univFilter_3 {n : ℕ} [NeZero n] (a : ZMod n) (v : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card ≤ v := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · exact fun c hc => by simpa using hc
    · exact fun b hb => by simpa using hb
    · exact fun c _ => by simp
    · exact fun b _ => by simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card
      ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ v := by
        rw [Nat.card_Ico]
        omega

private theorem univLeCard_19 {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (hvImpl : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · exact fun x hx => by simpa using hx
    · exact fun x hx => by simpa using hx
    · exact fun x _ => by simp
    · exact fun x _ => by simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, hvImpl]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (univFilter_3 (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem submoduleGt_16 {κ m N N₁ : ℕ} {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} (D : matrixInProof_2 κ m → ZMod N₁) :
    Function.Bijective fun x : CoeffEvalCondition 𝓔 N => zMod_15 (N₁ := N₁) x D :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight fun α => (((D α).val : ℕ) : ZMod N))).bijective

private theorem zModValAdd {κ m N Q N₁ : ℕ} [NeZero Q] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)}
    (x : CoeffEvalCondition 𝓔 N) (d : matrixInProof_2 κ m → ZMod Q) (d₁ : matrixInProof_2 κ m → ZMod N₁)
    (h : ∀ α, (d α).val + (d₁ α).val < Q) :
    zMod_15 (N₁ := Q) (zMod_15 (N₁ := N₁) x d₁) d =
      zMod_15 (N₁ := Q) x (fun α => ResidueFamilyEstimates.zMod_29 Q N₁ (d α) (d₁ α)) := by
  refine Prod.ext rfl (funext fun α => ?_)
  have hα := h α
  have hvImpl : (d α + (((d₁ α).val : ℕ) : ZMod Q)).val = (d α).val + (d₁ α).val := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hα),
      Nat.mod_eq_of_lt hα]
  simp only [zMod_15, zMod_2, ResidueFamilyEstimates.zMod_29]
  rw [hvImpl]
  push_cast
  ring

open Classical in
private theorem univLeCard_3 {κ m N Q N₁ : ℕ} [NeZero N] [NeZero Q] [NeZero N₁] (𝓔 : Finset (matrixInProof_2 κ m → ℤ))
    {τ : ℝ} (hτ : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q) :
    ((Finset.univ.filter fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁) =>
        zMod_15 (N₁ := Q) (zMod_15 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          zMod_15 (N₁ := Q) p.1 (fun α => ResidueFamilyEstimates.zMod_29 Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      τ * (Fintype.card (CoeffEvalCondition 𝓔 N) * Fintype.card (matrixInProof_2 κ m → ZMod Q) *
        Fintype.card (matrixInProof_2 κ m → ZMod N₁)) := by
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  let S : matrixInProof_2 κ m → Finset (CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => Q ≤ (p.2.1 β).val + (p.2.2 β).val
  have hS : ∀ β, Q * (S β).card ≤
      N₁ * Fintype.card (CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁)) :=
    fun β => univLeCard_19
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.addRight (Pi.single β c : matrixInProof_2 κ m → ZMod Q)) (Equiv.refl _)))
      (fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁) => p.2.1 β)
      (fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁) => (p.2.2 β).val) N₁
      (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have hCardEqAdd : Fintype.card (matrixInProof_2 κ m) = κ * (m + 1) := by
    simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) * Fintype.card (matrixInProof_2 κ m → ZMod Q) *
      Fintype.card (matrixInProof_2 κ m → ZMod N₁) =
      (Fintype.card (CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁)) : ℝ) := by
    push_cast [Fintype.card_prod]
    ring
  rw [hP]
  have hsum : Q * ∑ β, (S β).card ≤
      κ * (m + 1) * N₁ * Fintype.card (CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, Q * (S β).card
        ≤ ∑ _β : matrixInProof_2 κ m, N₁ * Fintype.card (CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, hCardEqAdd, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁) =>
        zMod_15 (N₁ := Q) (zMod_15 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          zMod_15 (N₁ := Q) p.1 (fun α => ResidueFamilyEstimates.zMod_29 Q N₁ (p.2.1 α) (p.2.2 α))).card ≤
      ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra hNeInProof
    simp only [not_exists, not_le] at hNeInProof
    exact hp (zModValAdd p.1 p.2.1 p.2.2 hNeInProof)
  have hmainImpl : (Q : ℝ) * ((Finset.univ.filter
        fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁) =>
          zMod_15 (N₁ := Q) (zMod_15 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
            zMod_15 (N₁ := Q) p.1 (fun α => ResidueFamilyEstimates.zMod_29 Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      ((κ * (m + 1) * N₁ : ℕ) : ℝ) *
        Fintype.card (CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left Q hcard).trans hsum
  have hPBound_7 := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ m → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ hQ
  calc _ ≤ _ := hmainImpl
    _ ≤ _ := hPBound_7
    _ = _ := by ring

private theorem indicatorIdentity_28 (g : TendstoFinsetSumCondition) (s : Finset ℕ) (c : ℕ → ℝ≥0) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) :
    ∑ i' ∈ s, c i' * (g.tendstoGtElimDistinct i').indicator 1 μ = if i ∈ s then c i else 0 := by
  have htermImpl : ∀ i', c i' * (g.tendstoGtElimDistinct i').indicator 1 μ = if i = i' then c i' else 0 := by
    intro i'
    by_cases h : i = i'
    · subst h
      simp [hμ]
    · have hn : μ ∉ g.tendstoGtElimDistinct i' := fun h' => Set.disjoint_left.mp (g.disjointInProof_2 h) hμ h'
      simp [h, hn]
  rw [Finset.sum_congr rfl (fun i' _ => htermImpl i'), Finset.sum_ite_eq]

private theorem indicatorEqZero_2 (g : TendstoFinsetSumCondition) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i ∈ s, μ ∉ g.tendstoGtElimDistinct i) : ∑ i' ∈ s, c i' * (g.tendstoGtElimDistinct i').indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [hμ i hi]

private theorem existsPushNot_8 (g : TendstoFinsetSumCondition) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (h : ∑ i' ∈ s, c i' * (g.tendstoGtElimDistinct i').indicator 1 μ ≠ 0) : ∃ i ∈ s, μ ∈ g.tendstoGtElimDistinct i := by
  by_contra hNeInProof
  push Not at hNeInProof
  exact h (indicatorEqZero_2 g s c hNeInProof)

private theorem icoIndicatorEqIco_3 (g : TendstoFinsetSumCondition) {κ m : ℕ} (i₀ kl hMap : ℕ) (α : matrixInProof_2 κ m) (j : ℕ) (μ : ℝ) :
    icoIndicator_3 g i₀ kl hMap α j μ = ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap),
      (fun i => if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) i *
        (g.tendstoGtElimDistinct i).indicator 1 μ := rfl

private theorem mulLeOne_30 {κ m : ℕ} (i₀ i : ℕ) (α : matrixInProof_2 κ m) (j : ℕ) :
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
  split_ifs
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · have h5 : (0 : ℝ≥0) < 5 * m := by positivity
      rw [div_le_one h5]
      have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
      exact this.trans (le_mul_of_one_le_left zero_le (by norm_num))
  · exact le_rfl
  · exact zero_le

private theorem measurableConditionIcoIndicator {g : TendstoFinsetSumCondition} {i₀ kl hMap κ m : ℕ} (hK : i₀ + hMap ≤ g.K) (α : matrixInProof_2 κ m) :
    ZeroFreeHalfPlane.MeasurableCondition m (icoIndicator_3 g i₀ kl hMap α) ∧ g.LamCondition (icoIndicator_3 g i₀ kl hMap α) ∧ (∀ j μ, icoIndicator_3 g i₀ kl hMap α j μ ≤ 1) ∧
      (∀ j μ, icoIndicator_3 g i₀ kl hMap α j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap), μ ∈ g.tendstoGtElimDistinct i) := by
  have hle : ∀ j μ, icoIndicator_3 g i₀ kl hMap α j μ ≤ 1 := by
    intro j μ
    rw [icoIndicatorEqIco_3]
    by_cases h : ∃ i, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i, hi⟩ := h
      rw [indicatorIdentity_28 g _ _ hi]
      by_cases hs : i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap)
      · simp only [hs, ↓reduceIte]
        exact mulLeOne_30 i₀ i α j
      · simp only [hs, ↓reduceIte]
        exact zero_le
    · push Not at h
      rw [indicatorEqZero_2 g _ _ fun i _ => h i]
      exact zero_le
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    hle, fun j μ h => ?_⟩
  · unfold icoIndicator_3
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  · rw [icoIndicatorEqIco_3, icoIndicatorEqIco_3]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_left ?_ _
    dsimp only
    split_ifs <;> first | (gcongr; omega) | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [icoIndicatorEqIco_3]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : m - (α.2 : ℕ) - j = 0 := by omega
    simp only [h0, Nat.cast_zero, zero_div]
    split_ifs <;> first | omega | simp
  · rw [icoIndicatorEqIco_3, icoIndicatorEqIco_3, indicatorIdentity_28 g _ _ hμ, indicatorIdentity_28 g _ _ hμ']
  · rw [icoIndicatorEqIco_3]
    refine indicatorEqZero_2 g _ _ fun i hi => hμ i ?_
    rw [Finset.mem_Ico] at hi
    omega
  · rw [icoIndicatorEqIco_3] at h
    exact existsPushNot_8 g _ _ h

private theorem measurableConditionIcoRow {g : TendstoFinsetSumCondition} {i₀ kl hMap m : ℕ} (hK : i₀ + hMap ≤ g.K) (row : ℕ) :
    ZeroFreeHalfPlane.MeasurableCondition m (icoRow g i₀ kl hMap m m row) ∧ g.LamCondition (icoRow g i₀ kl hMap m m row) ∧
      (∀ j μ, icoRow g i₀ kl hMap m m row j μ ≤ 1) ∧
      (∀ j μ, icoRow g i₀ kl hMap m m row j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap), μ ∈ g.tendstoGtElimDistinct i) := by
  obtain ⟨h1, h2, h3⟩ := measurableConditionLeIcoRow (kl := kl) (m := m) hK (n := m) le_rfl m row
  obtain ⟨-, -, h01Impl⟩ := measurableConditionEqIcoRow (kl := kl) hK (n := m) (k := m) (row := row) le_rfl
  refine ⟨h1, h2, fun j μ => (h3 j μ).trans ?_, fun j μ h => ?_⟩
  · rcases h01Impl j μ with h | h <;> rw [h]
    exact zero_le
  · have hs : icoRow_2 g i₀ kl hMap m row j μ ≠ 0 := by
      intro h0
      exact h (le_antisymm ((h3 j μ).trans h0.le) zero_le)
    unfold icoRow_2 at hs
    obtain ⟨i, hi, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply hNeInProof
    split_ifs <;> simp [hμ]

private theorem logPos_51 {T : ℝ} (hT : 100 ≤ T)
    (hAddLeFoldl : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {Q : ℕ} (hAevalGtElim : 0 < Q)
    (hQ : Real.log Q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q' Q₂ : ℕ, 0 < Q' ∧ 0 < Q₂ ∧ (Q : ℝ) * T ^ 10 ≤ Q' ∧ (Q' : ℝ) * T ^ 10 ≤ Q₂ ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q' ∧ Real.log Q' ≤ T ^ (1 / 1000 : ℝ) ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
  set E := Real.exp (T ^ (1 / 2000 : ℝ)) with hBallIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE0 : 0 < E := Real.exp_pos _
  have hLogBound_37 : 0 ≤ Real.log T := Real.log_nonneg coefficientNormInProof
  have hMulEqMulComm : (Q : ℝ) ≤ E := by
    rw [← Real.exp_log (Nat.cast_pos.mpr hAevalGtElim)]
    exact Real.exp_le_exp.mpr hQ
  have hExpBound_10 : (100 : ℝ) ≤ T ^ 10 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hPowEqLeTrans_4 : T ^ 20 = T ^ 10 * T ^ 10 := by ring
  have hPowLeL_2 : T ^ 21 = T ^ 20 * T := by ring
  have hA : 0 ≤ E * T ^ 10 := by positivity
  have hB1 : 1 ≤ E * T ^ 21 := one_le_mul_of_one_le_of_one_le hE1 (one_le_pow₀ coefficientNormInProof)
  set Q' := ⌈E * T ^ 10⌉₊ with euclideanDomainInProof
  set Q₂ := ⌊E * T ^ 21⌋₊ with minInProof_23
  have hPowEqLeCeil_9 : E * T ^ 10 ≤ Q' := Nat.le_ceil _
  have hPowEqCeilLtAddOne_3 : (Q' : ℝ) < E * T ^ 10 + 1 := Nat.ceil_lt_add_one hA
  have hExpEqCastPow : E * T ^ 21 - 1 < Q₂ := Nat.sub_one_lt_floor _
  have hLogIdentity_26 : (Q₂ : ℝ) ≤ E * T ^ 21 := Nat.floor_le (by linarith)
  have hLtOfLtOfLeIdentity_12 : (0 : ℝ) < Q' := lt_of_lt_of_le (by positivity) hPowEqLeCeil_9
  have hstepImpl : (Q' : ℝ) * T ^ 10 ≤ Q₂ := by
    have h1 : (Q' : ℝ) * T ^ 10 ≤ (E * T ^ 10 + 1) * T ^ 10 :=
      mul_le_mul_of_nonneg_right hPowEqCeilLtAddOne_3.le (by positivity)
    have h2 : T ^ 10 + 1 ≤ T ^ 20 := by nlinarith
    have h3 : T ^ 20 ≤ E * T ^ 20 * (T - 1) := by
      have : 1 ≤ E * (T - 1) := by nlinarith
      nlinarith [pow_pos hT0Impl 20]
    have h4 : (E * T ^ 10 + 1) * T ^ 10 ≤ E * T ^ 21 - 1 := by
      rw [hPowLeL_2]
      nlinarith
    linarith
  have hPosOfNeZeroIdentity_4 : (0 : ℝ) < Q₂ := by
    have : (0 : ℝ) < (Q' : ℝ) * T ^ 10 := by positivity
    linarith
  have hByIdentity_785 : (Q' : ℝ) ≤ Q₂ := by
    have : (Q' : ℝ) ≤ (Q' : ℝ) * T ^ 10 := le_mul_of_one_le_right hLtOfLtOfLeIdentity_12.le (by linarith)
    linarith
  have hLogIdentity_20 : Real.log E = T ^ (1 / 2000 : ℝ) := Real.log_exp _
  have hlo : T ^ (1 / 2000 : ℝ) ≤ Real.log Q' := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2000 : ℝ) + 10 * Real.log T := by linarith
      _ = Real.log (E * T ^ 10) := by
        rw [Real.log_mul hE0.ne' (by positivity), hLogIdentity_20, Real.log_pow]
        push_cast
        ring
      _ ≤ Real.log Q' := Real.log_le_log (by positivity) hPowEqLeCeil_9
  have hhi : Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
    calc Real.log Q₂ ≤ Real.log (E * T ^ 21) := Real.log_le_log hPosOfNeZeroIdentity_4 hLogIdentity_26
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE0.ne' (by positivity), hLogIdentity_20, Real.log_pow]
        push_cast
        ring
      _ ≤ _ := hAddLeFoldl
  have hmono : Real.log Q' ≤ Real.log Q₂ := Real.log_le_log hLtOfLtOfLeIdentity_12 hByIdentity_785
  exact ⟨Q', Q₂, by exact_mod_cast hLtOfLtOfLeIdentity_12, by exact_mod_cast hPosOfNeZeroIdentity_4,
    (mul_le_mul_of_nonneg_right hMulEqMulComm (by positivity)).trans hPowEqLeCeil_9, hstepImpl, hlo, hmono.trans hhi, hlo.trans hmono, hhi⟩

theorem logLeMatrix_4 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {κ m N Q N₁ i₀ kl hMap : ℕ} [NeZero N]
    [NeZero Q] [NeZero N₁] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {ξ : FamImpl w (CoeffEvalCondition 𝓔 N)} {δ S Λ e τ : ℝ},
    ResidueFamilyEstimates.TendstoNhdsCondition sc → m ≤ sc.n → i₀ + hMap ≤ g.K →
    sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m Q →
    (N₁ : ℝ) * sc.T ^ c ≤ Q → Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (ζ₁ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc Q (icoRow g i₀ kl hMap m m α.2))
      (ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 g i₀ kl hMap α)),
    (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₁ α)) → (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
    Le (zMod_15 (𝓔 := 𝓔) (N₁ := Q)) ξ (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ₁ α).toFamImpl)) δ →
    FamilyOperations.distLeAdd ξ S Λ e → 0 ≤ τ → τ ≤ 1 → ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q →
    Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) ξ (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
      (2 * δ + 2 * (5 * m * (ResidueFamilyEstimates.oneInProof sc 2 * √((κ * (m + 1) : ℕ) : ℝ))) + e + Λ * toFunToLex τ S) := by
  obtain ⟨c₀, hc₀⟩ := ResidueFamilyEstimates.existsNeZeroLog_2
  refine ⟨c₀, ?_⟩
  intro w sc g κ m N Q N₁ i₀ kl hMap _ _ _ 𝓔 ξ δ S Λ e τ hByIdentity _ hK hAddLeFoldl hsup idealAbsNorm_17 hLogLePow_12 ζ₁ ζ hζ₁ hζ h₁ hM
    isSymmInProof_32 hτ₁ hτ
  obtain ⟨Q', Q₂, hPolynomialIdentity_5, hCastPosIdentity_3, hQQ', hByIdentity_785, hScIdentity_5, hLtOfLtOfLeIdentity_2, hLogEqLogLeLog_3, hByIdentity_99⟩ :=
    logPos_51 sc.tEqLeSelfPowLe hAddLeFoldl (NeZero.pos Q) hLogLePow_12
  have : NeZero Q' := ⟨hPolynomialIdentity_5.ne'⟩
  have : NeZero Q₂ := ⟨hCastPosIdentity_3.ne'⟩
  have hper : ∀ α : matrixInProof_2 κ m, Le (ResidueFamilyEstimates.zMod_29 Q N₁) (ζ₁ α).toFamImpl (ζ α).toFamImpl (ResidueFamilyEstimates.oneInProof sc 2) := by
    intro α
    obtain ⟨ha1Impl, ha2Impl, ha3Impl, ha4⟩ := measurableConditionIcoRow (kl := kl) (m := m) hK α.2
    obtain ⟨hb1, hb2, coeffInProof_53, realInProof_35⟩ := measurableConditionIcoIndicator (kl := kl) hK α
    have hIsRatBound := hsup _ ha1Impl ha2Impl ha3Impl ha4
    have hSb := hsup _ hb1 hb2 coeffInProof_53 realInProof_35
    exact hc₀ (icoRowLeIcoIndicator α) (hIsRatBound.1 Q' hScIdentity_5 hLtOfLtOfLeIdentity_2).some (hSb.1 Q' hScIdentity_5 hLtOfLtOfLeIdentity_2).some
      (hIsRatBound.1 Q₂ hLogEqLogLeLog_3 hByIdentity_99).some (hζ₁ α) (hζ α) idealAbsNorm_17 hQQ' hByIdentity_785 hByIdentity_99 hLtOfLtOfLeIdentity_2 hByIdentity
  have hpi : Le (fun (a : matrixInProof_2 κ m → ZMod Q) (d : matrixInProof_2 κ m → ZMod N₁) α => ResidueFamilyEstimates.zMod_29 Q N₁ (a α) (d α))
      (FamImpl.productSubmodules fun α => (ζ₁ α).toFamImpl) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
      (Real.sqrt (∑ _α : matrixInProof_2 κ m, ResidueFamilyEstimates.oneInProof sc 2 ^ 2)) :=
    FamilyOperations.actGt_2 (act := fun _ => ResidueFamilyEstimates.zMod_29 Q N₁) hper
  have hch : Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) ξ
      (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
      (2 * δ + 2 * (((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : matrixInProof_2 κ m, ResidueFamilyEstimates.oneInProof sc 2 ^ 2)) + e +
        Λ * toFunToLex τ S) :=
    FamilyOperations.actMemRange (act := fun x d => zMod_15 (N₁ := Q) x d)
      (boxInProof_11 := fun (a : matrixInProof_2 κ m → ZMod Q) (d : matrixInProof_2 κ m → ZMod N₁) α => ResidueFamilyEstimates.zMod_29 Q N₁ (a α) (d α))
      (hMap_295 := fun x d => zMod_15 (N₁ := N₁) x d) h₁ (FamilyOperations.actSmul hpi (5 * m : ℝ≥0)) (fun D => submoduleGt_16 (N := N) (𝓔 := 𝓔) D)
      isSymmInProof_32 hτ₁ (by convert univLeCard_3 (N := N) 𝓔 hτ) hM
  have hCardEqAdd : Fintype.card (matrixInProof_2 κ m) = κ * (m + 1) := by
    simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
  have hErrBound : ((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : matrixInProof_2 κ m, ResidueFamilyEstimates.oneInProof sc 2 ^ 2) =
      5 * m * (ResidueFamilyEstimates.oneInProof sc 2 * √((κ * (m + 1) : ℕ) : ℝ)) := by
    have h0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 := Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _
    rw [Finset.sum_const, Finset.card_univ, hCardEqAdd, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h0]
    push_cast
    ring
  rw [hErrBound] at hch
  exact hch

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2
