module
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.LogMeasureWeights.ConePointAverages.AddOneNeZeroHj
public import P.PrimeDigitModels.StableGLModPrimePower.MaMc

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.MinDefSumProductTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.Cone.Order

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0}


theorem rangeEqSub_2 {f : ℕ → ℝ} {k N : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.range N, (if k ≤ j then f j - f (j + 1) else 0) = f k - f N := by
  have h : ∀ j, (if k ≤ j then f j - f (j + 1) else 0) = f (max k j) - f (max k (j + 1)) := by
    intro j
    split_ifs with hj
    · rw [max_eq_right hj, max_eq_right (by omega)]
    · rw [max_eq_left (by omega), max_eq_left (by omega)]
      ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_range_sub' (fun j => f (max k j)) N]
  simp [max_eq_right hk]

theorem rangeEqMin_2 {u v : ℕ → ℝ≥0} (hu : Antitone u) (hvImpl : Antitone v) {N : ℕ}
    (isUnitSubmoduleSubfield : u N = 0) (hNMembership : v N = 0) {k k' : ℕ} (hk : k ≤ N) (hk' : k' ≤ N) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.MinDefCoeMaxTheory.minMax_4 (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) =
      min (u k) (v k') := by
  have inner : ∀ j, ((∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.MinDefCoeMaxTheory.minMax_4 (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) : ℝ≥0) : ℝ) =
      if k ≤ j then ((min (u j) (v k') : ℝ≥0) : ℝ) - ((min (u (j + 1)) (v k') : ℝ≥0) : ℝ) else 0 := by
    intro j
    rw [NNReal.coe_sum]
    split_ifs with hj
    · have htermImpl : ∀ j', (((if k ≤ j ∧ k' ≤ j' then Order.MinDefCoeMaxTheory.minMax_4 (u (j + 1)) (u j) (v (j' + 1)) (v j')
            else 0 : ℝ≥0)) : ℝ) =
          if k' ≤ j' then ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ) -
            ((min (u j) (v (j' + 1)) - u (j + 1) : ℝ≥0) : ℝ) else 0 := by
        intro j'
        by_cases hj' : k' ≤ j'
        · simp only [hj, hj', and_self, ↓reduceIte]
          exact Order.MinDefCoeMaxTheory.minMaxEqMin (hvImpl (Nat.le_succ j'))
        · simp [hj']
      rw [Finset.sum_congr rfl fun j' _ => htermImpl j',
        rangeEqSub_2 (f := fun j' => ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ)) hk', hNMembership]
      have h1 : (u (j + 1) : ℝ) ≤ u j := NNReal.coe_le_coe.2 (hu (Nat.le_succ j))
      have h2 := (v k').2
      have h3 := (u (j + 1)).2
      simp only [NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_zero]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · exact Finset.sum_eq_zero fun j' _ => by simp [hj]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j _ => inner j,
    rangeEqSub_2 (f := fun j => ((min (u j) (v k') : ℝ≥0) : ℝ)) hk, isUnitSubmoduleSubfield]
  simp

theorem rangeEqMin_3 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {k k' : ℕ} (hk : k ≤ n + 1)
    (hk' : k' ≤ n + 1) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if k ≤ j ∧ k' ≤ j' then maxInProof_34 p a c j j' μ else 0) =
      min (maxInProof_29 p a c k μ) (maxInProof_29 p c a k' μ) :=
  rangeEqMin_2 (antitoneGtMax ha μ) (antitoneGtMax hc μ) (maxEqZero ha μ) (maxEqZero hc μ) hk hk'

theorem rangeEqMin (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then maxInProof_34 p a c j j' μ else 0) = min (ZeroFreeHalfPlane.aevalEqRange p (a i) μ) (ZeroFreeHalfPlane.aevalEqRange p (c i) μ) := by
  rcases le_or_gt i n with hi | hi
  · have h := rangeEqMin_3 (p := p) ha hc (k := i + 1) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff] at h
    rw [h]
    simp [maxInProof_29]
  · rw [ha.2.2.2 i hi.le, hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [mulIdentity_65])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ (i < j ∧ i < j') from fun h => by omega, ↓reduceIte]

theorem rangeIdentity_69 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then maxInProof_34 p a c j j' μ else 0) = ZeroFreeHalfPlane.aevalEqRange p (a i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := rangeEqMin_3 (p := p) ha hc (k := i + 1) (k' := 0) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, and_true] at h
    rw [h, min_eq_left ((antitoneGtMax ha μ (Nat.zero_le _)).trans (maxIdentity_19 (a := a) (c := c) μ).le)]
    simp [maxInProof_29]
  · rw [ha.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [mulIdentity_65])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ i < j from fun h => by omega, ↓reduceIte]

theorem rangeIdentity_65 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then maxInProof_34 p a c j j' μ else 0) = ZeroFreeHalfPlane.aevalEqRange p (c i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := rangeEqMin_3 (p := p) ha hc (k := 0) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, true_and] at h
    rw [h, min_eq_right ((antitoneGtMax hc μ (Nat.zero_le _)).trans (maxIdentity_19 (a := a) (c := c) μ).ge)]
    simp [maxInProof_29]
  · rw [hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' hj' => ?_).trans (by simp [mulIdentity_65])
    simp only [Finset.mem_range] at hj'
    simp only [show ¬ i < j' from fun h => by omega, ↓reduceIte]




theorem measurePrimeNonneg (γ γ' : ℝ → ℝ≥0) : 0 ≤ weightInner p γ γ' := by
  unfold weightInner
  exact integral_nonneg fun μ => by positivity

theorem measurePrimeEqZero_4 (γ : ℝ → ℝ≥0) : weightInner p 0 γ = 0 := by
  rw [IncludeFinTwoArrowEquivTheory.mulCommFilterEq, IncludeFinTwoArrowEquivTheory.valueEqZero_149]

theorem mulIdentityEq_5 {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ windowRange p, γ μ = 0) : ZeroFreeHalfPlane.aevalEqRange p γ = γ := by
  funext μ
  rw [mulIdentity_65]
  split_ifs with hμ
  · rfl
  · exact (h μ hμ).symm

theorem filterInProof_31 {f : ℝ → ℝ≥0} (hf : Measurable f) (B : ℝ≥0) (hB : ∀ μ, f μ ≤ B) :
    IsWindowRangeWeight p (ZeroFreeHalfPlane.aevalEqRange p f) := by
  refine ⟨⟨measurableGt hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [mulIdentity_65, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (leRflZeroMulLe f μ).trans (hB μ)

theorem filterInProof_34 (ha : MeasurableCondition n a) (i : ℕ) : IsWindowRangeWeight p (ZeroFreeHalfPlane.aevalEqRange p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  exact filterInProof_31 (ha.1 i) B (hB i)

theorem filterInProof_30 (hb : MeasurableCondition n b) (he : MeasurableCondition n e) (i : ℕ) :
    IsWindowRangeWeight p (ZeroFreeHalfPlane.aevalEqRange p (b i - e i)) := by
  obtain ⟨B, hB⟩ := hb.2.1
  exact filterInProof_31 ((hb.1 i).sub (he.1 i)) B fun μ => tsub_le_self.trans (hB i μ)

theorem addIdentity_606 (f g : ℝ → ℝ≥0) : ZeroFreeHalfPlane.aevalEqRange p (f + g) = ZeroFreeHalfPlane.aevalEqRange p f + ZeroFreeHalfPlane.aevalEqRange p g := by
  funext μ
  simp only [Pi.add_apply, mulIdentity_65]
  split_ifs <;> simp

theorem addIdentity_401 {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ windowRange p, g μ ≤ f μ) :
    ZeroFreeHalfPlane.aevalEqRange p f = ZeroFreeHalfPlane.aevalEqRange p g + ZeroFreeHalfPlane.aevalEqRange p (f - g) := by
  funext μ
  simp only [Pi.add_apply, Pi.sub_apply, mulIdentity_65]
  split_ifs with hμ
  · exact (add_tsub_cancel_of_le (h μ hμ)).symm
  · simp

theorem measurePrimeIdentity_27 {δ γ γ' : ℝ → ℝ≥0} (hδ : IsWindowRangeWeight p δ) (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') :
    weightInner p δ (γ + γ') = weightInner p δ γ + weightInner p δ γ' :=
  measurePrimeIdentity hγ.1 hγ'.1 hδ.1

theorem rangeIdentity_121 {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (k : ℕ) (f : ℕ → ℝ → ℝ≥0) :
    cardEqT p n (coneInProof_2 k γ) f = ∑ i ∈ Finset.range n, if i < k then weightInner p γ (ZeroFreeHalfPlane.aevalEqRange p (f i)) else 0 := by
  unfold cardEqT
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coneInProof_2]
  split_ifs
  · rw [mulIdentityEq_5 hγ.2]
  · rw [show ZeroFreeHalfPlane.aevalEqRange p (0 : ℝ → ℝ≥0) = 0 from mulIdentityEq_5 fun _ _ => rfl, measurePrimeEqZero_4]

theorem measurePrimeIdentity_39 {δ γ γ' : ℝ → ℝ≥0} (hδ : IsWindowRangeWeight p δ) (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') :
    weightInner p (γ + γ') δ = weightInner p γ δ + weightInner p γ' δ := by
  rw [IncludeFinTwoArrowEquivTheory.mulCommFilterEq, measurePrimeIdentity_27 hδ hγ hγ', IncludeFinTwoArrowEquivTheory.mulCommFilterEq, IncludeFinTwoArrowEquivTheory.mulCommFilterEq δ]

theorem addBound_199 {x y : ℕ → ℝ → ℝ≥0} (hx : MeasurableCondition n x) (hy : MeasurableCondition n y) (hb : MeasurableCondition n b)
    (he : MeasurableCondition n e) (hyx : ∀ i, ∀ μ ∈ windowRange p, y i μ ≤ x i μ) (getDInProof_2 : ∀ i, ∀ μ ∈ windowRange p, e i μ ≤ b i μ) :
    cardEqT p n x e + cardEqT p n y b ≤ cardEqT p n x b + cardEqT p n y e := by
  unfold cardEqT
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have pYImpl := filterInProof_34 (p := p) hy i
  have pE := filterInProof_34 (p := p) he i
  have sumInProof := filterInProof_30 (p := p) hb he i
  have pXImpl := filterInProof_30 (p := p) hx hy i
  have hFilterIdentity_11 := filterInProof_34 (p := p) hx i
  have hxe : weightInner p (ZeroFreeHalfPlane.aevalEqRange p (x i)) (ZeroFreeHalfPlane.aevalEqRange p (e i)) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (y i)) (ZeroFreeHalfPlane.aevalEqRange p (e i)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (x i - y i)) (ZeroFreeHalfPlane.aevalEqRange p (e i)) := by
    rw [addIdentity_401 (hyx i), measurePrimeIdentity_39 pE pYImpl pXImpl]
  have hxd : weightInner p (ZeroFreeHalfPlane.aevalEqRange p (x i)) (ZeroFreeHalfPlane.aevalEqRange p (b i - e i)) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (y i)) (ZeroFreeHalfPlane.aevalEqRange p (b i - e i)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (x i - y i)) (ZeroFreeHalfPlane.aevalEqRange p (b i - e i)) := by
    rw [addIdentity_401 (hyx i), measurePrimeIdentity_39 sumInProof pYImpl pXImpl]
  have hxb : weightInner p (ZeroFreeHalfPlane.aevalEqRange p (x i)) (ZeroFreeHalfPlane.aevalEqRange p (b i)) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (x i)) (ZeroFreeHalfPlane.aevalEqRange p (e i)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (x i)) (ZeroFreeHalfPlane.aevalEqRange p (b i - e i)) := by
    rw [addIdentity_401 (getDInProof_2 i), measurePrimeIdentity_27 hFilterIdentity_11 pE sumInProof]
  have hyb : weightInner p (ZeroFreeHalfPlane.aevalEqRange p (y i)) (ZeroFreeHalfPlane.aevalEqRange p (b i)) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (y i)) (ZeroFreeHalfPlane.aevalEqRange p (e i)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (y i)) (ZeroFreeHalfPlane.aevalEqRange p (b i - e i)) := by
    rw [addIdentity_401 (getDInProof_2 i), measurePrimeIdentity_27 pYImpl pE sumInProof]
  have := measurePrimeNonneg (p := p) (ZeroFreeHalfPlane.aevalEqRange p (x i - y i)) (ZeroFreeHalfPlane.aevalEqRange p (b i - e i))
  linarith

theorem addEqRange_5 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (hca : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ) (getDInProof_2 : ∀ i, ∀ μ ∈ windowRange p, e i μ ≤ b i μ) :
    cardEqT p n a e + cardEqT p n c b =
      cardEqT p n (a + c) e + ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (ZeroFreeHalfPlane.aevalEqRange p (b m - e m)) := by
  unfold cardEqT
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have pAImpl := filterInProof_34 (p := p) ha i
  have toKInProof := filterInProof_34 (p := p) hc i
  have pE := filterInProof_34 (p := p) he i
  have sumInProof := filterInProof_30 (p := p) hb he i
  have hminImpl : ZeroFreeHalfPlane.aevalEqRange p (a i ⊓ c i) = ZeroFreeHalfPlane.aevalEqRange p (c i) := by
    funext μ
    simp only [mulIdentity_65, Pi.inf_apply]
    split_ifs with hμ
    · exact inf_eq_right.2 (hca i μ hμ)
    · rfl
  have hac : weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((a + c) i)) (ZeroFreeHalfPlane.aevalEqRange p (e i)) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i)) (ZeroFreeHalfPlane.aevalEqRange p (e i)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i)) (ZeroFreeHalfPlane.aevalEqRange p (e i)) := by
    rw [Pi.add_apply, addIdentity_606, measurePrimeIdentity_39 pE pAImpl toKInProof]
  have hcb : weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i)) (ZeroFreeHalfPlane.aevalEqRange p (b i)) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i)) (ZeroFreeHalfPlane.aevalEqRange p (e i)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i)) (ZeroFreeHalfPlane.aevalEqRange p (b i - e i)) := by
    rw [addIdentity_401 (getDInProof_2 i), measurePrimeIdentity_27 toKInProof pE sumInProof]
  rw [hminImpl, hac, hcb]
  ring

theorem filterGt_5 {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (P : Prop) [Decidable P] :
    IsWindowRangeWeight p (fun μ => if P then γ μ else 0) := by
  by_cases h : P
  · simpa [h] using hγ
  · simp only [h, ite_false]
    exact IsWindowRangeWeight.aevalIff (p := p)

theorem measurePrimeIdentity_29 (δ γ : ℝ → ℝ≥0) (P : Prop) [Decidable P] :
    weightInner p δ (fun μ => if P then γ μ else 0) = if P then weightInner p δ γ else 0 := by
  by_cases h : P
  · simp [h]
  · simp only [h, ite_false]
    exact IncludeFinTwoArrowEquivTheory.valueEqZero_149 δ

theorem measurePrimeIdentity_32 {δ : ℝ → ℝ≥0} (hδ : IsWindowRangeWeight p δ) (s t : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0)
    (hg : ∀ j j', IsWindowRangeWeight p (g j j')) :
    ∑ j ∈ s, ∑ j' ∈ t, weightInner p δ (g j j') = weightInner p δ (fun μ => ∑ j ∈ s, ∑ j' ∈ t, g j j' μ) := by
  rw [← Finset.sum_product' (f := fun j j' => weightInner p δ (g j j')),
    ← IncludeFinTwoArrowEquivTheory.sumIdentity_61 hδ (fun x _ => hg x.1 x.2)]
  congr 1
  funext μ
  rw [Finset.sum_apply, ← Finset.sum_product' (f := fun j j' => g j j' μ)]

theorem rangeIdentity_58 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (getDInProof_2 : ∀ i, ∀ μ ∈ windowRange p, e i μ ≤ b i μ)
    (hI1 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then maxInProof_34 p a c j j' μ else 0) = ZeroFreeHalfPlane.aevalEqRange p (a i) μ)
    (hI2 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then maxInProof_34 p a c j j' μ else 0) = ZeroFreeHalfPlane.aevalEqRange p (c i) μ)
    (powIdentity_9 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then maxInProof_34 p a c j j' μ else 0) = min (ZeroFreeHalfPlane.aevalEqRange p (a i) μ) (ZeroFreeHalfPlane.aevalEqRange p (c i) μ)) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (cardEqT p n (coneInProof_2 (max j j') (maxInProof_34 p a c j j')) e + cardEqT p n (coneInProof_2 (min j j') (maxInProof_34 p a c j j')) b) =
      cardEqT p n (a + c) e + ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (ZeroFreeHalfPlane.aevalEqRange p (b m - e m)) := by
  have hγ : ∀ j j', IsWindowRangeWeight p (maxInProof_34 p a c j j') := filterMax ha hc
  have key : ∀ j j', cardEqT p n (coneInProof_2 (max j j') (maxInProof_34 p a c j j')) e +
      cardEqT p n (coneInProof_2 (min j j') (maxInProof_34 p a c j j')) b =
      ∑ i ∈ Finset.range n, (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (e i)) (fun μ => if i < j then maxInProof_34 p a c j j' μ else 0) +
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (e i)) (fun μ => if i < j' then maxInProof_34 p a c j j' μ else 0) +
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (b i - e i)) (fun μ => if i < j ∧ i < j' then maxInProof_34 p a c j j' μ else 0)) := by
    intro j j'
    rw [rangeIdentity_121 (hγ j j'), rangeIdentity_121 (hγ j j'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [measurePrimeIdentity_29, measurePrimeIdentity_29, measurePrimeIdentity_29]
    have hB : weightInner p (maxInProof_34 p a c j j') (ZeroFreeHalfPlane.aevalEqRange p (b i)) = weightInner p (maxInProof_34 p a c j j') (ZeroFreeHalfPlane.aevalEqRange p (e i)) +
        weightInner p (maxInProof_34 p a c j j') (ZeroFreeHalfPlane.aevalEqRange p (b i - e i)) := by
      rw [addIdentity_401 (getDInProof_2 i), measurePrimeIdentity_27 (hγ j j') (filterInProof_34 he i) (filterInProof_30 hb he i)]
    rw [hB, IncludeFinTwoArrowEquivTheory.mulCommFilterEq (ZeroFreeHalfPlane.aevalEqRange p (e i)), IncludeFinTwoArrowEquivTheory.mulCommFilterEq (ZeroFreeHalfPlane.aevalEqRange p (b i - e i))]
    simp only [lt_max_iff, lt_min_iff]
    by_cases h1 : i < j <;> by_cases h2 : i < j' <;> (simp [h1, h2]; try ring)
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => key j j']
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  unfold cardEqT
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_add_distrib]
  have pE := filterInProof_34 (p := p) he i
  have sumInProof := filterInProof_30 (p := p) hb he i
  have s1 := measurePrimeIdentity_32 pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j then maxInProof_34 p a c j j' μ else 0) (fun j j' => filterGt_5 (hγ j j') _)
  have s2 := measurePrimeIdentity_32 pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j' then maxInProof_34 p a c j j' μ else 0) (fun j j' => filterGt_5 (hγ j j') _)
  have s3Impl := measurePrimeIdentity_32 sumInProof (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j ∧ i < j' then maxInProof_34 p a c j j' μ else 0) (fun j j' => filterGt_5 (hγ j j') _)
  beta_reduce at s1 s2 s3Impl
  rw [s1, s2, s3Impl, show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then maxInProof_34 p a c j j' μ else 0)) = ZeroFreeHalfPlane.aevalEqRange p (a i) from funext (hI1 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then maxInProof_34 p a c j j' μ else 0)) = ZeroFreeHalfPlane.aevalEqRange p (c i) from funext (hI2 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then maxInProof_34 p a c j j' μ else 0)) = ZeroFreeHalfPlane.aevalEqRange p (a i ⊓ c i) from ?_]
  · rw [Pi.add_apply, addIdentity_606, measurePrimeIdentity_39 pE (filterInProof_34 ha i) (filterInProof_34 hc i), IncludeFinTwoArrowEquivTheory.mulCommFilterEq (ZeroFreeHalfPlane.aevalEqRange p (e i)),
      IncludeFinTwoArrowEquivTheory.mulCommFilterEq (ZeroFreeHalfPlane.aevalEqRange p (e i)), IncludeFinTwoArrowEquivTheory.mulCommFilterEq (ZeroFreeHalfPlane.aevalEqRange p (b i - e i))]
  · funext μ
    rw [powIdentity_9 i μ]
    simp only [mulIdentity_65, Pi.inf_apply]
    split_ifs <;> simp


end ZeroFreeHalfPlane.MinDefSumProductTheory
