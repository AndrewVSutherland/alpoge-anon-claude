import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase
import P.EllipticTranscendence.HolomorphicPointCounting.MvPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.F.CoeToContinuousLinearMapTendstoTheory

open Filter Topology

noncomputable section

def comapIffValuation_3 {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : Fin (N - s) → ℂ :=
  fun i => u ⟨s + i, by have := i.isLt; omega⟩

def mvPolynomialIdentity_6 {N : ℕ} (s : ℕ) (v : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then v ⟨i - s, by have := i.isLt; omega⟩ else 0

theorem difPosIfNegEq_2 {N : ℕ} (s : ℕ) (u : Fin N → ℂ) : mvPolynomialIdentity_6 s (comapIffValuation_3 s u) = matrixEqEval s u := by
  funext i
  simp only [mvPolynomialIdentity_6, comapIffValuation_3, matrixEqEval]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]
    congr 1
    apply Fin.ext
    show s + ((i : ℕ) - s) = (i : ℕ)
    omega
  · rw [dif_neg h, if_pos (by omega)]

def toFunMapAdd_17 {N : ℕ} (s : ℕ) : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := mvPolynomialIdentity_6 s
  map_add' a b := by
    funext i
    simp only [mvPolynomialIdentity_6, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    funext i
    simp only [mvPolynomialIdentity_6, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def argInProof_4 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) → ℂ :=
  fun w => φ (w.1, w.2.1, A.symm (mvPolynomialIdentity_6 s w.2.2))

theorem analyticAtInProof_64 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    {φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    AnalyticAt ℂ (argInProof_4 s A φ) 0 := by
  let L : ((Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ)) →ₗ[ℂ]
      ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
    LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (A.symm.toLinearMap ∘ₗ toFunMapAdd_17 s))
  have h1 : AnalyticAt ℂ (⇑(LinearMap.toContinuousLinearMap L)) 0 :=
    ContinuousLinearMap.analyticAt _ _
  rw [LinearMap.coe_toContinuousLinearMap'] at h1
  have h2 : AnalyticAt ℂ φ (L 0) := by rw [map_zero]; exact hφ
  have h3 : argInProof_4 s A φ = φ ∘ ⇑L := by
    funext w
    simp [argInProof_4, L, toFunMapAdd_17]
  rw [h3]
  exact h2.comp h1

def kerRange_2 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin (N - s) → ℂ) :=
  (w.1, w.2.1, comapIffValuation_3 s (A w.2.2))

theorem continuousKerRange {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    Continuous (kerRange_2 (r := r) (p := p) s A) := by
  have hA : Continuous (fun t : Fin N → ℂ => A t) := A.toLinearMap.continuous_of_finiteDimensional
  have hvImpl : Continuous (fun u : Fin N → ℂ => comapIffValuation_3 s u) := continuous_pi fun i => continuous_apply _
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk (hvImpl.comp (hA.comp continuous_snd.snd)))

theorem kerRange_4 {r p N : ℕ} (s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) :
    kerRange_2 (r := r) (p := p) s A 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  simp [kerRange_2, comapIffValuation_3]

def polynomialInProof_2 {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : ℂ :=
  ∏ i, w.2.2 (J i) ^ β i

theorem analyticAtPolynomial {r p N k : ℕ} (J : Fin k → Fin N) (β : Fin k → ℕ) :
    AnalyticAt ℂ (polynomialInProof_2 (r := r) (p := p) J β) 0 := by
  unfold polynomialInProof_2
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  have h : AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.2 (J i)) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (J i)).comp
      ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt 0
  exact h.pow _

theorem normLtR_3 {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] (a : E) (b : F) (c : G) (r : ℝ) (ha : ‖a‖ < r) (hb : ‖b‖ < r)
    (hc : ‖c‖ < r) : ‖(a, b, c)‖ < r := by
  have h1 : ‖(b, c)‖ < r := by rw [Prod.norm_def]; exact max_lt hb hc
  rw [Prod.norm_def]; exact max_lt ha h1

def submoduleInProof_39 (k D : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range (D + 1)

theorem submoduleEqPow_4 (k D : ℕ) : (submoduleInProof_39 k D).card = (D + 1) ^ k := by
  simp [submoduleInProof_39, Fintype.card_piFinset]

theorem submoduleIff_66 {k D : ℕ} {β : Fin k → ℕ} : β ∈ submoduleInProof_39 k D ↔ ∀ i, β i ≤ D := by
  simp [submoduleInProof_39, Fintype.mem_piFinset]

def mvPolynomialInProof_156 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) : MvPolynomial (Fin k) ℂ :=
  ∑ β ∈ submoduleInProof_39 k D, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
    ((ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i))

theorem aevalEqAevalLam (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) :
    MvPolynomial.eval y (mvPolynomialInProof_156 k D T ω) =
      ∑ β ∈ submoduleInProof_39 k D, (ω β : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, β i) * ∏ i, y i ^ β i := by
  simp only [mvPolynomialInProof_156, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

theorem mvPolynomialNeZero_47 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (hT : T ≠ 0)
    (h : ∃ β ∈ submoduleInProof_39 k D, ω β ≠ 0) : mvPolynomialInProof_156 k D T ω ≠ 0 := by
  classical
  obtain ⟨hValuePos_27, filterInProof_54, hNeInProof⟩ := h
  intro h0
  have hc := congrArg (fun q => q.coeff (Finsupp.equivFunOnFinite.symm hValuePos_27)) h0
  rw [MvPolynomial.coeff_zero, mvPolynomialInProof_156, MvPolynomial.coeff_sum, Finset.sum_eq_single hValuePos_27] at hc
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
    have : (ω hValuePos_27 : ℂ) * ((T : ℝ) : ℂ) ^ (∑ i, hValuePos_27 i) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hNeInProof) (pow_ne_zero _ (by exact_mod_cast hT))
    exact this hc
  · intro β _ hβ
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro he
    exact hβ (Finsupp.equivFunOnFinite.symm.injective he)
  · intro h; exact absurd filterInProof_54 h

theorem mvPolynomialLeMul_12 (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) :
    (mvPolynomialInProof_156 k D T ω).totalDegree ≤ k * D := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hb := submoduleIff_66.1 hβ
  calc ∑ i, id ((Finsupp.equivFunOnFinite.symm β) i) = ∑ i, β i := by simp
    _ ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => hb i
    _ = k * D := by simp

theorem mvPolynomialEqSubmodule (k D : ℕ) (T : ℝ) (ω : (Fin k → ℕ) → ℤ) (y : Fin k → ℂ) (z : Fin k → ℤ)
    (hz : ∀ i, ((T : ℝ) : ℂ) * y i = z i) :
    MvPolynomial.eval y (mvPolynomialInProof_156 k D T ω) = ((∑ β ∈ submoduleInProof_39 k D, ω β * ∏ i, z i ^ β i : ℤ) : ℂ) := by
  rw [aevalEqAevalLam]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hz i]

theorem zEqZero_10 (z : ℤ) (h : ‖(z : ℂ)‖ < 1) : z = 0 := by
  rw [Complex.norm_intCast] at h
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this

theorem powBoundInProof_1243 (k n b : ℕ) (η : ℝ) (hη : 0 < η) (hk : 1 ≤ k) (hb : b ≤ k - 1) :
    ∃ D : ℕ, 8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b ≤ (D + 1) ^ k := by
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (2 * k + 3) / η + 1 := ⟨_, rfl⟩
  have hq : 0 ≤ (2 * (k : ℝ) + 3) / η := by positivity
  have hCeilPosIdentity : 1 ≤ c0 := by rw [hc0]; linarith
  refine ⟨⌈8 * n * c0 ^ (k - 1)⌉₊, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈8 * n * c0 ^ (k - 1)⌉₊ := ⟨_, rfl⟩
  rw [← hD]
  have hD1 : (8 * n * c0 ^ (k - 1) : ℝ) ≤ D := by rw [hD]; exact Nat.le_ceil _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn' : (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ≤ c0 * (D + 1) := by
    have h1 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (2 * k * D + 3) / η by positivity)
    have h2 : (2 * k * D + 3 : ℝ) / η ≤ (2 * k + 3) / η * (D + 1) := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith
    have h3 : c0 * (D + 1) = (2 * k + 3) / η * (D + 1) + (D + 1) := by rw [hc0]; ring
    linarith
  have hbase : (1:ℝ) ≤ c0 * (D + 1) := by nlinarith
  have key : ((8 * n * ⌈(2 * k * D + 3 : ℝ) / η⌉₊ ^ b : ℕ) : ℝ) ≤ (((D + 1) ^ k : ℕ) : ℝ) := by
    push_cast
    have hn0Impl : (0 : ℝ) ≤ 8 * n := by positivity
    calc 8 * (n:ℝ) * (⌈(2 * k * D + 3 : ℝ) / η⌉₊ : ℝ) ^ b ≤ 8 * n * (c0 * (D + 1)) ^ b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' b) hn0Impl
      _ ≤ 8 * n * (c0 * (D + 1)) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hb) hn0Impl
      _ = 8 * n * c0 ^ (k - 1) * ((D:ℝ) + 1) ^ (k - 1) := by rw [mul_pow]; ring
      _ ≤ ((D:ℝ) + 1) * ((D:ℝ) + 1) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((D:ℝ) + 1) ^ k := by
          rw [← pow_succ']
          congr 1
          omega
  exact_mod_cast key

theorem sumLeCard_18 {ι Γ K : Type} [Fintype Γ] [Fintype K] (B : Finset ι) (ω : ι → ℤ) (τ : ι → ℝ)
    (DifferentiableOnBallCondition_3 X FiniteDimensionalStarCondition e ε0 : ℝ) (SubgroupEquivSubmoduleCondition : Γ → ℂ) (idealSpan : K → ℂ) (ch : ι → Γ → K → ℂ) (φv : ι → Γ → ℂ)
    (conjInProof_3 : 0 < DifferentiableOnBallCondition_3) (hX : 0 ≤ X) (hValueNonneg_31 : 0 ≤ FiniteDimensionalStarCondition) (he : 0 ≤ e)
    (inlInProof_57 : ∀ β ∈ B, 0 ≤ τ β) (hτ : ∀ β ∈ B, τ β ≤ DifferentiableOnBallCondition_3) (hω : ∀ β ∈ B, |(ω β : ℝ)| ≤ X)
    (hM : ∀ γ, ‖SubgroupEquivSubmoduleCondition γ‖ ≤ FiniteDimensionalStarCondition) (hpvImpl : ∀ α, ‖idealSpan α‖ ≤ 1)
    (hφ : ∀ β ∈ B, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * idealSpan α‖ ≤ e)
    (hL : ∀ γ α, ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / DifferentiableOnBallCondition_3 : ℝ) : ℂ) * ch β γ α)‖ ≤ ε0) :
    ‖∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * SubgroupEquivSubmoduleCondition γ‖ ≤
      DifferentiableOnBallCondition_3 * (Fintype.card Γ * Fintype.card K * (FiniteDimensionalStarCondition * ε0)) +
        B.card * (X * DifferentiableOnBallCondition_3 * (Fintype.card Γ * (e * FiniteDimensionalStarCondition))) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = ∑ γ, ∑ α, SubgroupEquivSubmoduleCondition γ * idealSpan α *
      ((DifferentiableOnBallCondition_3 : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / DifferentiableOnBallCondition_3 : ℝ) : ℂ) * ch β γ α)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) *
      ∑ γ, (φv β γ - ∑ α, ch β γ α * idealSpan α) * SubgroupEquivSubmoduleCondition γ := ⟨_, rfl⟩
  have hTotalDegreeEqConst : (DifferentiableOnBallCondition_3 : ℂ) ≠ 0 := by exact_mod_cast conjInProof_3.ne'
  have hQ' : Q = ∑ β ∈ B, ∑ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * idealSpan α * SubgroupEquivSubmoduleCondition γ) := by
    rw [hQ]
    calc _ = ∑ γ, ∑ α, ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * idealSpan α * SubgroupEquivSubmoduleCondition γ) := by
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          push_cast
          field_simp
      _ = ∑ γ, ∑ β ∈ B, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * idealSpan α * SubgroupEquivSubmoduleCondition γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hsplit : ∑ β ∈ B, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * SubgroupEquivSubmoduleCondition γ = Q + R := by
    rw [hQ', hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h1 : ∀ γ, ∑ α, (ω β : ℂ) * (τ β : ℂ) * (ch β γ α * idealSpan α * SubgroupEquivSubmoduleCondition γ) =
        (ω β : ℂ) * (τ β : ℂ) * ((∑ α, ch β γ α * idealSpan α) * SubgroupEquivSubmoduleCondition γ) := by
      intro γ
      rw [Finset.sum_mul, Finset.mul_sum]
    simp only [h1]
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun γ _ => by ring
  have hQb : ‖Q‖ ≤ DifferentiableOnBallCondition_3 * (Fintype.card Γ * Fintype.card K * (FiniteDimensionalStarCondition * ε0)) := by
    rw [hQ]
    calc ‖∑ γ, ∑ α, SubgroupEquivSubmoduleCondition γ * idealSpan α *
          ((DifferentiableOnBallCondition_3 : ℂ) * ∑ β ∈ B, (ω β : ℂ) * (((τ β / DifferentiableOnBallCondition_3 : ℝ) : ℂ) * ch β γ α))‖
        ≤ ∑ antidiagonalTupleInProof_6 : Γ, ∑ _α : K, FiniteDimensionalStarCondition * (DifferentiableOnBallCondition_3 * ε0) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos conjInProof_3]
          have h1 : ‖SubgroupEquivSubmoduleCondition γ‖ * ‖idealSpan α‖ ≤ FiniteDimensionalStarCondition := by
            calc ‖SubgroupEquivSubmoduleCondition γ‖ * ‖idealSpan α‖ ≤ FiniteDimensionalStarCondition * 1 := mul_le_mul (hM γ) (hpvImpl α) (norm_nonneg _) hValueNonneg_31
              _ = FiniteDimensionalStarCondition := mul_one _
          have h2 : DifferentiableOnBallCondition_3 * ‖∑ β ∈ B, (ω β : ℂ) * (((τ β / DifferentiableOnBallCondition_3 : ℝ) : ℂ) * ch β γ α)‖ ≤ DifferentiableOnBallCondition_3 * ε0 :=
            mul_le_mul_of_nonneg_left (hL γ α) conjInProof_3.le
          exact mul_le_mul h1 h2 (by positivity) hValueNonneg_31
      _ = DifferentiableOnBallCondition_3 * (Fintype.card Γ * Fintype.card K * (FiniteDimensionalStarCondition * ε0)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hRb : ‖R‖ ≤ B.card * (X * DifferentiableOnBallCondition_3 * (Fintype.card Γ * (e * FiniteDimensionalStarCondition))) := by
    rw [hR]
    have htermImpl : ∀ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
        ∑ γ, (φv β γ - ∑ α, ch β γ α * idealSpan α) * SubgroupEquivSubmoduleCondition γ‖ ≤ X * DifferentiableOnBallCondition_3 * (Fintype.card Γ * (e * FiniteDimensionalStarCondition)) := by
      intro β hβ
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inlInProof_57 β hβ)]
      have hs : ‖∑ γ, (φv β γ - ∑ α, ch β γ α * idealSpan α) * SubgroupEquivSubmoduleCondition γ‖ ≤ Fintype.card Γ * (e * FiniteDimensionalStarCondition) := by
        calc _ ≤ ∑ antidiagonalTupleInProof_6 : Γ, e * FiniteDimensionalStarCondition := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
              rw [norm_mul]
              exact mul_le_mul (hφ β hβ γ) (hM γ) (norm_nonneg _) he
          _ = Fintype.card Γ * (e * FiniteDimensionalStarCondition) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : |(ω β : ℝ)| * τ β ≤ X * DifferentiableOnBallCondition_3 := mul_le_mul (hω β hβ) (hτ β hβ) (inlInProof_57 β hβ) hX
      exact mul_le_mul h1 hs (norm_nonneg _) (mul_nonneg hX conjInProof_3.le)
    calc _ ≤ ∑ β ∈ B, ‖(ω β : ℂ) * (τ β : ℂ) *
          ∑ γ, (φv β γ - ∑ α, ch β γ α * idealSpan α) * SubgroupEquivSubmoduleCondition γ‖ := norm_sum_le _ _
      _ ≤ ∑ _β ∈ B, X * DifferentiableOnBallCondition_3 * (Fintype.card Γ * (e * FiniteDimensionalStarCondition)) := Finset.sum_le_sum htermImpl
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hQb hRb)

theorem hspanInProof_2 (hF : AnalyticAtCondition_11) : TendstoFilterCondition := by
  intro hSe N ℓ s k T hT S π A P baseInProof_25 argInProof_13 hk hsk J argInProof_28 hInt
  obtain ⟨-, -, hArg_16, -⟩ := hSe
  obtain ⟨η, hη, hToContinuousLinearMap⟩ := baseInProof_25
  obtain ⟨hsN, hAdm, hTj⟩ := argInProof_13
  have hGermIdentity_2 : AnalyticAtCondition_7 A P := ⟨hsN, fun j => ⟨(hTj j).1, (hTj j).2.1, (hTj j).2.2.1⟩⟩
  obtain ⟨n, M, hM, hspanImpl⟩ := hF π.r π.p N s A P hGermIdentity_2
  have hb : N - s ≤ k - 1 := by omega
  obtain ⟨D, hD⟩ := powBoundInProof_1243 k n (N - s) η hη hk hb
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = ⌈(2 * k * D + 3 : ℝ) / η⌉₊ := ⟨_, rfl⟩
  rw [← hn'] at hD
  have hHnIdentity : 0 < n' := by rw [hn']; exact Nat.ceil_pos.2 (by positivity)
  have hAddEqBy_168 : (2 * k * D + 3 : ℝ) ≤ η * n' := by
    have := Nat.le_ceil ((2 * k * D + 3 : ℝ) / η)
    rw [← hn', div_le_iff₀ hη] at this
    linarith
  refine ⟨k * D, ?_⟩
  choose φ H hφ hH hEqImpl using fun β : Fin k → ℕ =>
    hspanImpl (polynomialInProof_2 (r := π.r) (p := π.p) J β) (analyticAtPolynomial J β)
  choose C c hCNotMemAdjoin hCe using fun (β : Fin k → ℕ) (γ : Fin n) =>
    hArg_16 (Fin π.r) (Fin π.p) (Fin (N - s)) (argInProof_4 s A (φ β γ)) (analyticAtInProof_64 s A (hφ β γ).1) n'
  have e1 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ γ, ‖M γ w‖ ≤ ‖M γ 0‖ + 1 := by
    rw [Filter.eventually_all]
    intro γ
    exact ((hM γ).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun w hw => hw.le
  have e2 : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ submoduleInProof_39 k D,
      polynomialInProof_2 J β w = ∑ γ, φ β γ w * M γ w + ∑ j, H β j w * P j w :=
    (Filter.eventually_all_finset _).2 fun β _ => hEqImpl β
  have e3Impl : ∀ᶠ w in 𝓝 (0 : π.W N), ∀ β ∈ submoduleInProof_39 k D, ∀ γ,
      φ β γ w = argInProof_4 s A (φ β γ) (kerRange_2 s A w) := by
    refine (Filter.eventually_all_finset _).2 fun β _ => Filter.eventually_all.2 fun γ => ?_
    refine (hφ β γ).2.mono fun w hw => ?_
    rw [hw]
    simp only [argInProof_4, kerRange_2, difPosIfNegEq_2]
  have e4 := (Filter.eventually_all_finset (submoduleInProof_39 k D)).2 fun β _ =>
    Filter.eventually_all.2 fun γ =>
      ((continuousKerRange (r := π.r) (p := π.p) s A).tendsto' 0 0 (kerRange_4 s A)).eventually (hCe β γ)
  obtain ⟨ε, hε, hSingleEqBy⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3Impl.and e4)))
  obtain ⟨realInProof_160, hSubmodule_10⟩ : ∃ realInProof_160 : ℝ, realInProof_160 = ∑ β ∈ submoduleInProof_39 k D, ∑ γ, |C β γ| := ⟨_, rfl⟩
  have hValueNonneg_23 : 0 ≤ realInProof_160 := by rw [hSubmodule_10]; positivity
  have hCLeSetoidSmul : ∀ β ∈ submoduleInProof_39 k D, ∀ γ, |C β γ| ≤ realInProof_160 := by
    intro β hβ γ
    rw [hSubmodule_10]
    calc |C β γ| ≤ ∑ γ', |C β γ'| :=
          Finset.single_le_sum (f := fun γ' => |C β γ'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ γ)
      _ ≤ ∑ β' ∈ submoduleInProof_39 k D, ∑ γ', |C β' γ'| :=
          Finset.single_le_sum (f := fun β' => ∑ γ', |C β' γ'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hβ
  obtain ⟨hArg_19, hArg_18⟩ : ∃ hArg_19 : ℝ, hArg_19 = ∑ γ, (‖M γ 0‖ + 1) := ⟨_, rfl⟩
  have hArg_8 : 0 ≤ hArg_19 := by rw [hArg_18]; positivity
  have hNormIdentity_57 : ∀ γ, ‖M γ 0‖ + 1 ≤ hArg_19 := fun γ => by
    rw [hArg_18]
    exact Finset.single_le_sum (f := fun γ' => ‖M γ' 0‖ + 1) (fun _ _ => by positivity)
      (Finset.mem_univ γ)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖LinearMap.toContinuousLinearMap A.toLinearMap‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have isIntegralInProof_181 : ∀ t : Fin N → ℂ, ‖A t‖ ≤ a * ‖t‖ := fun t => by
    rw [ha]
    have := (LinearMap.toContinuousLinearMap A.toLinearMap).le_opNorm t
    simpa using this
  obtain ⟨addBound_13, hStepEqLeISup⟩ : ∃ addBound_13 : ℕ, addBound_13 = (D + 1) ^ k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = n * n' ^ (N - s) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 4 * Q * hArg_19 + 2 * addBound_13 * realInProof_160 + 7 := ⟨_, rfl⟩
  have hC1Nonneg : 0 ≤ c1 := by rw [hc1]; positivity
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = addBound_13 * (c1 * (n * (hArg_19 * (realInProof_160 * (a ^ n' + 1))))) := ⟨_, rfl⟩
  have hCastNonnegIdentity_18 : 0 ≤ K0 := by rw [hK0]; positivity
  have hMaxIdentity : ∀ c' : ℝ, 0 < c' → Tendsto (fun m => T m ^ (-c')) filterInProof_5 (𝓝 0) :=
    fun c' hc' => (tendsto_rpow_neg_atTop hc').comp hT
  have isNilpotentCoeff_2 : 0 < η * n' := mul_pos hη (by exact_mod_cast hHnIdentity)
  have aevalEqOptionEquivLeft : ∀ᶠ m in filterInProof_5, max 1 (2 * K0 + 1) ≤ T m := hT.eventually_ge_atTop _
  have optionEquivLeftEqAeval_2 : ∀ᶠ m in filterInProof_5, ‖π.lam m‖ < ε := by
    have := π.tendstoGtLam_3.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
    exact this.mono fun m hm => by simpa [Metric.mem_ball, dist_zero_right] using hm
  have subringGt_3 : ∀ᶠ m in filterInProof_5, T m ^ (-η) < min ε (1 / (a + 1)) :=
    (tendsto_order.1 (hMaxIdentity η hη)).2 _ (lt_min hε (by positivity))
  have hPowEqTendstoOrder : ∀ᶠ m in filterInProof_5, T m ^ (-(η * n')) < ε := (tendsto_order.1 (hMaxIdentity _ isNilpotentCoeff_2)).2 ε hε
  have hNormIdentity_32 : ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ‖x.1‖ ≤ T m ^ (-η) := hToContinuousLinearMap
  have hNormEqMul_2 : ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ‖π.isUnitIffEval m x.2‖ ≤ T m ^ (-(η * n')) := hAdm (η * n')
  have hHIntIdentity : ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, AnalyticAtCondition_4 T J m x := hInt
  have hArgIdentity_10 : ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ∀ j, P j (π.arg m x) = 0 := by
    have := Filter.eventually_all.2 fun j => (hTj j).2.2.2
    exact this.mono fun m hm x hx j => (hm j x hx).1
  filter_upwards [aevalEqOptionEquivLeft, optionEquivLeftEqAeval_2, subringGt_3, hPowEqTendstoOrder, hNormIdentity_32, hNormEqMul_2, hHIntIdentity, hArgIdentity_10] with m h1 h2 h3 h4 h5 h6Impl h7 h8Impl
  have coefficientNormInProof : 1 ≤ T m := le_trans (le_max_left _ _) h1
  have hTK : 2 * K0 + 1 ≤ T m := le_trans (le_max_right _ _) h1
  have hT0Impl : 0 < T m := by linarith
  obtain ⟨DifferentiableOnBallCondition_3, conjInProof_3⟩ : ∃ DifferentiableOnBallCondition_3 : ℝ, DifferentiableOnBallCondition_3 = T m ^ (k * D) := ⟨_, rfl⟩
  have hOneLePowIdentity_10 : 1 ≤ DifferentiableOnBallCondition_3 := by rw [conjInProof_3]; exact one_le_pow₀ coefficientNormInProof
  have hτ : ∀ β ∈ submoduleInProof_39 k D, T m ^ (∑ i, β i) ≤ DifferentiableOnBallCondition_3 := by
    intro β hβ
    rw [conjInProof_3]
    apply pow_le_pow_right₀ coefficientNormInProof
    calc ∑ i, β i ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => submoduleIff_66.1 hβ i
      _ = k * D := by simp
  have hw0 : dist ((π.lam m, 0, 0) : π.W N) 0 < ε := by
    rw [dist_zero_right]
    exact normLtR_3 _ _ _ _ h2 (by simpa using hε) (by simpa using hε)
  have hcb : ∀ β ∈ submoduleInProof_39 k D, ∀ γ α, ‖c β γ α (π.lam m)‖ ≤ realInProof_160 := fun β hβ γ α =>
    (((hSingleEqBy hw0).2.2.2 β hβ γ).1 α).trans ((le_abs_self _).trans (hCLeSetoidSmul β hβ γ))
  obtain ⟨ch, hch⟩ : ∃ ch : (Fin k → ℕ) → Fin n → (Fin (N - s) → Fin n') → ℂ,
      ch = fun β γ α => if ∑ i, (α i : ℕ) < n' then c β γ α (π.lam m) else 0 := ⟨_, rfl⟩
  obtain ⟨τ, valuationInProof_91⟩ : ∃ τ : (Fin k → ℕ) → ℝ, τ = fun β => T m ^ (∑ i, β i) := ⟨_, rfl⟩
  obtain ⟨cf, hArg_13⟩ : ∃ cf : Fin n × (Fin (N - s) → Fin n') → (Fin k → ℕ) → ℂ,
      cf = fun q β => (((τ β / DifferentiableOnBallCondition_3 : ℝ)) : ℂ) * ch β q.1 q.2 := ⟨_, rfl⟩
  have boundedDegree_144 : ∀ β ∈ submoduleInProof_39 k D, ∀ γ α, ‖ch β γ α‖ ≤ realInProof_160 := by
    intro β hβ γ α
    rw [hch]
    beta_reduce
    split_ifs
    · exact hcb β hβ γ α
    · simpa using hValueNonneg_23
  have hAddBound_31 : ∀ β ∈ submoduleInProof_39 k D, 0 ≤ τ β := fun β _ => by rw [valuationInProof_91]; exact pow_nonneg hT0Impl.le _
  have hτ' : ∀ β ∈ submoduleInProof_39 k D, τ β ≤ DifferentiableOnBallCondition_3 := fun β hβ => by rw [valuationInProof_91]; exact hτ β hβ
  have hcf : ∀ q, ∀ β ∈ submoduleInProof_39 k D, ‖cf q β‖ ≤ realInProof_160 := by
    intro q β hβ
    rw [hArg_13]
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h01Impl : |τ β / DifferentiableOnBallCondition_3| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (hAddBound_31 β hβ) (by linarith))]
      exact (div_le_one (by linarith)).2 (hτ' β hβ)
    exact (mul_le_mul h01Impl (boundedDegree_144 β hβ q.1 q.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hMulIdentity_398 : 0 ≤ 4 * DifferentiableOnBallCondition_3 * Q * hArg_19 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg Q)) hArg_8
  have hAddBoundEqMulNonneg : 0 ≤ 2 * (addBound_13 : ℝ) * realInProof_160 := mul_nonneg (by positivity) hValueNonneg_23
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈4 * DifferentiableOnBallCondition_3 * Q * hArg_19 + 2 * addBound_13 * realInProof_160 + 6⌉₊ := ⟨_, rfl⟩
  have hExpEqLeCeil : 4 * DifferentiableOnBallCondition_3 * Q * hArg_19 + 2 * addBound_13 * realInProof_160 + 6 ≤ X := by rw [hX]; exact Nat.le_ceil _
  have hAddEqLtDivMulAdd : (X : ℝ) < 4 * DifferentiableOnBallCondition_3 * Q * hArg_19 + 2 * addBound_13 * realInProof_160 + 6 + 1 := by
    rw [hX]; exact Nat.ceil_lt_add_one (by linarith)
  have hAlgebraMapIdentity_10 : (6 : ℝ) ≤ X := by linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hIdealIdentity_19 : Fintype.card (Fin n × (Fin (N - s) → Fin n')) = Q := by
    rw [hQ]; simp [Fintype.card_prod]
  have hBc : (submoduleInProof_39 k D).card = addBound_13 := by rw [hStepEqLeISup]; exact submoduleEqPow_4 k D
  have hcard := JInvariantUnlikelyIntersections.H.AntidiagonalTupleMemAntidiagonalTheory.powStrictBound_17 X (submoduleInProof_39 k D).card
    (2 * Fintype.card (Fin n × (Fin (N - s) → Fin n'))) realInProof_160 hValueNonneg_23 hX1
    (by rw [hBc]; linarith)
    (by
      rw [hBc, hIdealIdentity_19, hStepEqLeISup, hQ]
      calc 4 * (2 * (n * n' ^ (N - s))) = 8 * n * n' ^ (N - s) := by ring
        _ ≤ _ := hD)
    (by rw [hBc, hStepEqLeISup]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
  obtain ⟨ω, hPowNePowNeOneOfPosOfLt, hMatrixIdentity_59, hMultipliersMembership⟩ := JInvariantUnlikelyIntersections.H.AntidiagonalTupleMemAntidiagonalTheory.existsCountable (submoduleInProof_39 k D) cf realInProof_160 hcf X hX1 hcard
  refine ⟨mvPolynomialInProof_156 k D (T m) ω, mvPolynomialNeZero_47 k D (T m) ω hT0Impl.ne' hPowNePowNeOneOfPosOfLt, mvPolynomialLeMul_12 k D (T m) ω, ?_⟩
  intro x hx
  choose z hz using h7 x hx
  have hint := mvPolynomialEqSubmodule k D (T m) ω (fun i => x.1 (J i)) z hz
  have hLeTransIdentity_51 : dist (π.arg m x) 0 < ε := by
    rw [dist_zero_right]
    exact normLtR_3 _ _ _ _ h2 ((h6Impl x hx).trans_lt h4)
      ((h5 x hx).trans_lt (h3.trans_le (min_le_left _ _)))
  obtain ⟨hMb, hspImpl, hdpImpl, intermediateFieldAdjoin_54⟩ := hSingleEqBy hLeTransIdentity_51
  have hvImpl : ‖comapIffValuation_3 s (A x.1)‖ ≤ a * T m ^ (-η) := by
    have h1Impl : ‖comapIffValuation_3 s (A x.1)‖ ≤ ‖A x.1‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (A x.1) _
    exact h1Impl.trans ((isIntegralInProof_181 x.1).trans (mul_le_mul_of_nonneg_left (h5 x hx) ha0))
  have hv1 : ‖comapIffValuation_3 s (A x.1)‖ ≤ 1 := by
    have h3Impl : T m ^ (-η) < 1 / (a + 1) := h3.trans_le (min_le_right _ _)
    have hpos : 0 ≤ T m ^ (-η) := Real.rpow_nonneg hT0Impl.le _
    rw [lt_div_iff₀ (by linarith)] at h3Impl
    have h9Impl : T m ^ (-η) * (a + 1) = a * T m ^ (-η) + T m ^ (-η) := by ring
    have : a * T m ^ (-η) ≤ 1 := by linarith
    exact hvImpl.trans this
  have hvalImpl : MvPolynomial.eval (fun i => x.1 (J i)) (mvPolynomialInProof_156 k D (T m) ω) =
      ∑ β ∈ submoduleInProof_39 k D, (ω β : ℂ) * ((T m ^ (∑ i, β i) : ℝ) : ℂ) *
        ∑ γ, φ β γ (π.arg m x) * M γ (π.arg m x) := by
    rw [aevalEqAevalLam]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hs := hspImpl β hβ
    have hz0Impl : ∑ j, H β j (π.arg m x) * P j (π.arg m x) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h8Impl x hx j, mul_zero]
    rw [hz0Impl, add_zero] at hs
    rw [← hs]
    simp only [polynomialInProof_2, IdealIndRenameBindData.arg]
    push_cast
    ring
  obtain ⟨idealSpan, hIdealSpan_3⟩ : ∃ idealSpan : (Fin (N - s) → Fin n') → ℂ,
      idealSpan = fun α => ∏ i, comapIffValuation_3 s (A x.1) i ^ (α i : ℕ) := ⟨_, rfl⟩
  obtain ⟨SubgroupEquivSubmoduleCondition, hArg_14⟩ : ∃ SubgroupEquivSubmoduleCondition : Fin n → ℂ, SubgroupEquivSubmoduleCondition = fun γ => M γ (π.arg m x) := ⟨_, rfl⟩
  obtain ⟨φv, hArg_15⟩ : ∃ φv : (Fin k → ℕ) → Fin n → ℂ, φv = fun β γ => φ β γ (π.arg m x) :=
    ⟨_, rfl⟩
  have hpvImpl : ∀ α, ‖idealSpan α‖ ≤ 1 := by
    intro α
    rw [hIdealSpan_3]
    beta_reduce
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans hv1)
  have hZInProof : ∀ γ, ‖SubgroupEquivSubmoduleCondition γ‖ ≤ hArg_19 := fun γ => by
    rw [hArg_14]; exact (hMb γ).trans (hNormIdentity_57 γ)
  have he0 : 0 ≤ realInProof_160 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
    mul_nonneg hValueNonneg_23 (add_nonneg (pow_nonneg (mul_nonneg ha0 (Real.rpow_nonneg hT0Impl.le _)) _)
      (Real.rpow_nonneg hT0Impl.le _))
  have startInProof : ∀ β ∈ submoduleInProof_39 k D, ∀ γ, ‖φv β γ - ∑ α, ch β γ α * idealSpan α‖ ≤
      realInProof_160 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) := by
    intro β hβ γ
    have hT' := (intermediateFieldAdjoin_54 β hβ γ).2
    beta_reduce at hT'
    rw [← hdpImpl β hβ γ] at hT'
    have hsum : ∑ α, ch β γ α * idealSpan α = ∑ α : Fin (N - s) → Fin n',
        (if ∑ i, (α i : ℕ) < n' then c β γ α (kerRange_2 s A (π.arg m x)).1 *
          ∏ i, (kerRange_2 s A (π.arg m x)).2.2 i ^ (α i : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hch, hIdealSpan_3]
      beta_reduce
      split_ifs <;> simp [kerRange_2, IdealIndRenameBindData.arg]
    rw [hsum, hArg_15]
    beta_reduce
    refine hT'.trans ?_
    have hnuImpl : ‖(kerRange_2 s A (π.arg m x)).2.1‖ ≤ T m ^ (-(η * n')) := h6Impl x hx
    have hvv : ‖(kerRange_2 s A (π.arg m x)).2.2‖ ^ n' ≤ (a * T m ^ (-η)) ^ n' :=
      pow_le_pow_left₀ (norm_nonneg _) hvImpl n'
    have hpos : 0 ≤ ‖(kerRange_2 s A (π.arg m x)).2.2‖ ^ n' + ‖(kerRange_2 s A (π.arg m x)).2.1‖ := by
      positivity
    calc C β γ * (‖(kerRange_2 s A (π.arg m x)).2.2‖ ^ n' + ‖(kerRange_2 s A (π.arg m x)).2.1‖)
        ≤ realInProof_160 * (‖(kerRange_2 s A (π.arg m x)).2.2‖ ^ n' + ‖(kerRange_2 s A (π.arg m x)).2.1‖) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hCLeSetoidSmul β hβ γ)) hpos
      _ ≤ realInProof_160 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) :=
          mul_le_mul_of_nonneg_left (add_le_add hvv hnuImpl) hValueNonneg_23
  have hMem_38 : ∀ β ∈ submoduleInProof_39 k D, |(ω β : ℝ)| ≤ (X : ℝ) := fun β _ => by exact_mod_cast hMatrixIdentity_59 β
  have hL : ∀ γ α, ‖∑ β ∈ submoduleInProof_39 k D, (ω β : ℂ) * (((τ β / DifferentiableOnBallCondition_3 : ℝ) : ℂ) * ch β γ α)‖ ≤ 2 / X := by
    intro γ α
    have h := hMultipliersMembership (γ, α)
    rw [hArg_13] at h
    exact h
  have polynomialPadicAlgCl_2 := sumLeCard_18 (submoduleInProof_39 k D) ω τ DifferentiableOnBallCondition_3 X hArg_19
    (realInProof_160 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n')))) (2 / X) SubgroupEquivSubmoduleCondition idealSpan ch φv
    (by linarith) (Nat.cast_nonneg _) hArg_8 he0 hAddBound_31 hτ' hMem_38 hZInProof hpvImpl startInProof hL
  have hval' : MvPolynomial.eval (fun i => x.1 (J i)) (mvPolynomialInProof_156 k D (T m) ω) =
      ∑ β ∈ submoduleInProof_39 k D, (ω β : ℂ) * (τ β : ℂ) * ∑ γ, φv β γ * SubgroupEquivSubmoduleCondition γ := by
    rw [hvalImpl, valuationInProof_91, hArg_15, hArg_14]
  rw [← hval'] at polynomialPadicAlgCl_2
  have hcKImpl : Fintype.card (Fin (N - s) → Fin n') = n' ^ (N - s) := by simp
  rw [Fintype.card_fin, hcKImpl, hBc] at polynomialPadicAlgCl_2
  have hXPos : (0 : ℝ) < X := by linarith
  have negYInProof : (Q : ℝ) = n * n' ^ (N - s) := by rw [hQ]; push_cast; ring
  have subringLeCard : DifferentiableOnBallCondition_3 * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (hArg_19 * (2 / X))) ≤ 1 / 2 := by
    rw [show DifferentiableOnBallCondition_3 * ((n : ℝ) * (n' : ℝ) ^ (N - s) * (hArg_19 * (2 / X))) = 2 * (DifferentiableOnBallCondition_3 * Q * hArg_19) / X by
      rw [negYInProof]; field_simp]
    rw [div_le_iff₀ hXPos]
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T m ^ (-(η * n')) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg hT0Impl.le _
  have hPowIdentity_300 : (a * T m ^ (-η)) ^ n' = a ^ n' * u := by
    rw [mul_pow, hu, ← Real.rpow_natCast (T m ^ (-η)), ← Real.rpow_mul hT0Impl.le]
    congr 2
    ring
  have logNumberField_3 : u * T m ^ (2 * (k * D) + 3) ≤ 1 := by
    have hle : u ≤ T m ^ (-((2 * (k * D) + 3 : ℕ) : ℝ)) := by
      rw [hu]
      apply Real.rpow_le_rpow_of_exponent_le coefficientNormInProof
      push_cast
      linarith
    rw [Real.rpow_neg hT0Impl.le, Real.rpow_natCast] at hle
    have hp : 0 < T m ^ (2 * (k * D) + 3) := pow_pos hT0Impl _
    calc u * T m ^ (2 * (k * D) + 3) ≤ (T m ^ (2 * (k * D) + 3))⁻¹ * T m ^ (2 * (k * D) + 3) :=
          mul_le_mul_of_nonneg_right hle hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have hXc : (X : ℝ) ≤ c1 * DifferentiableOnBallCondition_3 := by
    have h7 : 2 * (addBound_13 : ℝ) * realInProof_160 + 7 ≤ (2 * addBound_13 * realInProof_160 + 7) * DifferentiableOnBallCondition_3 :=
      le_mul_of_one_le_right (by linarith) hOneLePowIdentity_10
    have h8Impl : c1 * DifferentiableOnBallCondition_3 = 4 * DifferentiableOnBallCondition_3 * Q * hArg_19 + (2 * addBound_13 * realInProof_160 + 7) * DifferentiableOnBallCondition_3 := by rw [hc1]; ring
    linarith
  have lieSubalgebraLeCard : (addBound_13 : ℝ) * (X * DifferentiableOnBallCondition_3 * (n * (realInProof_160 * ((a * T m ^ (-η)) ^ n' + T m ^ (-(η * n'))) * hArg_19)))
      < 1 / 2 := by
    rw [hPowIdentity_300, ← hu]
    have hy0 : 0 ≤ DifferentiableOnBallCondition_3 ^ 2 * u := by positivity
    have hyT : DifferentiableOnBallCondition_3 ^ 2 * u * T m ≤ 1 := by
      have realInProof_81 : T m ≤ T m ^ 3 := le_self_pow₀ coefficientNormInProof (by norm_num)
      calc DifferentiableOnBallCondition_3 ^ 2 * u * T m ≤ DifferentiableOnBallCondition_3 ^ 2 * u * T m ^ 3 := mul_le_mul_of_nonneg_left realInProof_81 hy0
        _ = u * T m ^ (2 * (k * D) + 3) := by rw [conjInProof_3]; ring
        _ ≤ 1 := logNumberField_3
    have hbnd : (addBound_13 : ℝ) * (X * DifferentiableOnBallCondition_3 * (n * (realInProof_160 * (a ^ n' * u + u) * hArg_19))) ≤ K0 * (DifferentiableOnBallCondition_3 ^ 2 * u) := by
      rw [hK0]
      have hrestImpl : 0 ≤ (addBound_13 : ℝ) * (DifferentiableOnBallCondition_3 * (n * (realInProof_160 * (a ^ n' * u + u) * hArg_19))) := by positivity
      calc (addBound_13 : ℝ) * (X * DifferentiableOnBallCondition_3 * (n * (realInProof_160 * (a ^ n' * u + u) * hArg_19)))
          = (X : ℝ) * ((addBound_13 : ℝ) * (DifferentiableOnBallCondition_3 * (n * (realInProof_160 * (a ^ n' * u + u) * hArg_19)))) := by ring
        _ ≤ (c1 * DifferentiableOnBallCondition_3) * ((addBound_13 : ℝ) * (DifferentiableOnBallCondition_3 * (n * (realInProof_160 * (a ^ n' * u + u) * hArg_19)))) :=
          mul_le_mul_of_nonneg_right hXc hrestImpl
        _ = _ := by ring
    refine hbnd.trans_lt ?_
    by_contra hcon
    push Not at hcon
    have hA1 := mul_le_mul_of_nonneg_right hcon (show (0 : ℝ) ≤ T m by linarith)
    have hA2 : K0 * (DifferentiableOnBallCondition_3 ^ 2 * u) * T m ≤ K0 := by
      rw [mul_assoc]; exact mul_le_of_le_one_right hCastNonnegIdentity_18 hyT
    linarith
  have hlt : ‖MvPolynomial.eval (fun i => x.1 (J i)) (mvPolynomialInProof_156 k D (T m) ω)‖ < 1 := by
    push_cast at polynomialPadicAlgCl_2
    refine polynomialPadicAlgCl_2.trans_lt ?_
    linarith
  rw [hint] at hlt ⊢
  rw [zEqZero_10 _ hlt, Int.cast_zero]

end

end UnlikelyIntersections.F.CoeToContinuousLinearMapTendstoTheory
