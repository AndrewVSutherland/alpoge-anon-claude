module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ProtectedIntegral

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ProjectiveVarietiesCondition_2

open AccSumPowTheory

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def ProtectedCondition_2 (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, MaxConditionCondition H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace ProtectedCondition_2

theorem equivFinSumComp {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (hJImpl : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, MaxConditionCondition H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : ProtectedCondition_2 J H S T := by
  exact ⟨_, R ∘ (Fintype.equivFin τ).symm, hJImpl, hS.trans (Equiv.sum_comp _ R).symm, fun i => hR _⟩

theorem mono (h : ProtectedCondition_2 J H S T) (hJImpl : J ≤ J') (hH : H ≤ H') : ProtectedCondition_2 J' H' S T := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn.trans hJImpl, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem leMulOfOneLeRightZeroLeOne (h : ProtectedCondition_2 J H S T) (h' : MaxConditionCondition H' T U) : ProtectedCondition_2 J (H * H') S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  refine ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ?_⟩⟩
  exact ((hR t).2 x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans ((hR t).2 x)) h'.logBound_2)

theorem leRfl_5 (h : ProtectedCondition_2 J H S T) (h' : MaxCondition T U) : ProtectedCondition_2 J H S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn, hS, fun t => ⟨(hR t).1.leRfl_5 h', (hR t).2⟩⟩

theorem intermediateFieldGt (h : ProtectedCondition_2 J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    ProtectedCondition_2 J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => by simp [hS, Finset.sum_apply],
    fun t => ⟨(MaxCondition.sub' g fun _ => rfl).leMulOfOneLeRightZeroLeOne (hR t).1, fun x => (hR t).2 _⟩⟩

protected theorem integralInProof {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (X i v)] [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ}
    {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, ProtectedCondition_2 (J i) (H i) (S i) (T i)) : ProtectedCondition_2 (∏ i, J i) (∏ i, H i) (integralInProof S) (integralInProof T) := by
  choose n R hn hS hR using h
  refine equivFinSumComp (τ := ∀ i, Fin (n i)) (fun f => ArithmeticProofFramework.integralInProof fun i => R i (f i)) ?_ ?_
    fun f => ⟨MaxConditionCondition.integralInProof fun i => (hR i (f i)).1, fun z => ?_⟩
  · simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    gcongr
    exact hn _
  · funext z
    simp only [ArithmeticProofFramework.integralInProof, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [ArithmeticProofFramework.integralInProof, Rat.cast_prod, abs_prod]
    gcongr
    exact (hR _ _).2 _

protected theorem finrankEqSubmodule (h : ProtectedCondition_2 J H S T) (n : ℕ) : ProtectedCondition_2 (J ^ n) (H ^ n) (tensorPower n S) (tensorPower n T) := by
  exact (ProtectedCondition_2.integralInProof (ι := Fin n) fun _ => h).mono (by simp) (by simp)

protected theorem kroneckerMapEqTrace {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : ProtectedCondition_2 J H S T) (h' : ProtectedCondition_2 J' H' S' T') :
    ProtectedCondition_2 (J * J') (H * H') (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine equivFinSumComp (τ := Fin n × Fin n') (fun p => ArithmeticProofFramework.tensorKroneckerProduct (R p.1) (R' p.2)) ?_ ?_
    fun p => ⟨(hR p.1).1.kroneckerMapEqTrace (hR' p.2).1, fun z => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul hn hn' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hn)
  · funext z
    simp only [ArithmeticProofFramework.tensorKroneckerProduct, Finset.sum_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  · simp only [ArithmeticProofFramework.tensorKroneckerProduct, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR p.1).2 _) ((hR' p.2).2 _) (abs_nonneg _)
      (zero_le_one.trans (hR p.1).1.logBound_2)

variable [Nonempty V]

theorem zXCondition_2 {A : Type} [Fintype A] [DecidableEq A] (h : IsRationalTensorRestriction S (tensorKroneckerProduct (equalityTensor (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ ProtectedCondition_2 (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hMvPolynomialDivisibility, hz⟩ := h.existsCardPosCard
  obtain ⟨R, hR, hRT⟩ := hz.existsSpanUniv
  have hq0Impl : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, expLeY (R a) := sum_nonneg fun a _ => valueNonneg_35 _
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨H + ∑ a, expLeY (R a), by linarith, equivFinSumComp (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_
    fun a => ⟨⟨q, hq, by linarith, by rw [smul_inv_smul₀ hq0Impl]; exact hRT a⟩, fun x => ?_⟩⟩
  · rw [← Finset.smul_sum, ← hR, inv_smul_smul₀ hq0Impl]
  calc _ ≤ |(R a x : ℝ)| := by
        simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hq1Impl)
    _ ≤ expLeY (R a) := single_le_sum (fun y _ => abs_nonneg ((R a y : ℚ) : ℝ)) (mem_univ x)
    _ ≤ ∑ b, expLeY (R b) := single_le_sum (fun b _ => valueNonneg_35 (R b)) (mem_univ a)
    _ ≤ _ := by linarith

theorem matrixIdentity_127 (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) :
    ∃ H, 1 ≤ H ∧ ProtectedCondition_2 (Fintype.card (∀ v, X v)) H S T := by
  classical
  have h1 := IsRationalTensorRestriction.prodGt_7 (X := fun _ => Unit) (fun _ _ => (1 : ℚ)) hT
  have h2 : IsRationalTensorRestriction S (equalityTensor (A := ∀ v, X v) univ) := IsRationalTensorRestriction.mvPolynomialIdentity S id fun x _ => ⟨x, rfl⟩
  exact zXCondition_2 ((IsRationalTensorRestriction.sub' (fun v x => (x, ())) fun x => by simp [tensorKroneckerProduct]).trans (h2.kroneckerMapEqTrace h1))

theorem valuationEqPow (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m)
    (hJImpl : (J : ℝ) ≤ Real.exp (η * m))
    (h : IsRationalTensorRestriction (tensorPower m S) (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (tensorPower m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧
      ∀ n : ℕ, ProtectedCondition_2 (K * Real.exp (η * n)) (H ^ n) (tensorPower n S) (tensorPower n T) := by
  obtain ⟨H₀, memSpanPair, h₀⟩ := matrixIdentity_127 S hT
  obtain ⟨H₁, hH₁, h₁⟩ := zXCondition_2 h
  refine ⟨((Fintype.card (∀ v, X v) : ℝ) + 1) ^ m, H₀ * H₁, by positivity,
    one_le_mul_of_one_le_of_one_le memSpanPair hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := addEqMul_11 l m r S
  refine ((((h₀.finrankEqSubmodule r).kroneckerMapEqTrace (h₁.finrankEqSubmodule l)).intermediateFieldGt (fun v y => (g₀ v y, g₁ v y)) hg).leRfl_5
    (by rw [add_comm]; exact ((MaxCondition.reflImpl _).kroneckerMapEqTrace (ofIsomorphicEquiv T l m).2).trans (singleEqMul T r _).2)).mono ?_ ?_
  · rw [Fintype.card_fin]
    gcongr ?_ * ?_
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) r).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
    · exact (pow_le_pow_left₀ (by positivity) hJImpl l).trans
        (by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast
            nlinarith [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) r)])
  · rw [mul_pow]
    gcongr ?_ * ?_ <;> apply pow_le_pow_right₀ <;> nlinarith

end ProtectedCondition_2

end ArithmeticProofFramework.ProjectiveVarietiesCondition_2
