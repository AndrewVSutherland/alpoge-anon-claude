import Mathlib
import P.SiegelModularVarieties.LieNormalizers.BinaryPolynomial
import P.SiegelModularVarieties.LieNormalizers.FinitePlaceNormEmbeddingEqLe
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.PolynomialEvalCondition
open NumberField OptimalSubvarieties.PolynomialEvalCondition.TracePowCardProdXAddCEqSumEsymmTheory

theorem oneLeProd_10 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prodBound_29 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i)
    {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f ha]
  exact le_mul_of_one_le_right (by linarith [h a ha])
    (oneLeProd_10 _ _ fun i hi => h i (Finset.mem_of_mem_erase hi))

theorem maxLeFinitePlace {K : Type*} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) (w : FinitePlace K) :
    max (w x) 1 ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 := by
  classical
  have hfin : (Function.mulSupport fun v : FinitePlace K => max (v x) 1).Finite :=
    Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hvImpl => by
      simp only [Function.mem_mulSupport] at hvImpl ⊢
      intro h1
      rw [h1] at hvImpl
      simp at hvImpl
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset ∪ {w}) (by
    intro v hvImpl
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Finset.coe_singleton]
    exact Or.inl hvImpl)]
  exact prodBound_29 (hfin.toFinset ∪ {w}) (fun v : FinitePlace K => max (v x) 1)
    (fun v _ => le_max_right _ _) (Finset.mem_union_right _ (Finset.mem_singleton_self w))

theorem oneLeFinitePlace {K : Type*} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    1 ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 := by
  apply finprod_induction (fun t : ℝ => 1 ≤ t) le_rfl
  · intro a b ha hb
    exact one_le_mul_of_one_le_of_one_le ha hb
  · intro v
    exact le_max_right _ _

theorem infinitePlaceBound_9 {K : Type*} [Field K] [NumberField K] (x : K) (w : InfinitePlace K) :
    w x ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
  classical
  calc w x ≤ max (w x) 1 := le_max_left _ _
    _ ≤ max (w x) 1 ^ w.mult := le_self_pow₀ (le_max_right _ _) (InfinitePlace.mult_pos).ne'
    _ ≤ _ := prodBound_29 _ (fun v => max (v x) 1 ^ v.mult)
        (fun v _ => one_le_pow₀ (le_max_right _ _)) (Finset.mem_univ w)

theorem oneLeInfinitePlace {K : Type*} [Field K] [NumberField K] (x : K) :
    1 ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
  oneLeProd_10 _ _ fun v _ => one_le_pow₀ (le_max_right _ _)

theorem normLeHeight {K : Type*} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) (φ : K →+* ℂ) :
    ‖φ x‖ ≤ Height.mulHeight₁ x := by
  rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply]
  exact (infinitePlaceBound_9 x _).trans (le_mul_of_one_le_right (by linarith [oneLeInfinitePlace x]) (oneLeFinitePlace x hx))

theorem oneBound_156 {K : Type*} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) (hM : Height.mulHeight₁ x < 2)
    (w : FinitePlace K) : w x ≤ 1 := by
  refine not_lt.1 fun h => ?_
  have h2 := finitePlaceNormEmbeddingEqLe w x h
  have h3 := maxLeFinitePlace x hx w
  have h4 : ∏ᶠ v : FinitePlace K, max (v x) 1 ≤ Height.mulHeight₁ x := by
    rw [NumberField.mulHeight₁_eq]
    exact le_mul_of_one_le_left (by linarith [oneLeFinitePlace x hx]) (oneLeInfinitePlace x)
  linarith [le_max_left (w x) 1]

theorem xMemAlgebraMap_2 {K : Type*} [Field K] [NumberField K] (x : K) (h : ∀ w : FinitePlace K, w x ≤ 1) :
    x ∈ (algebraMap (𝓞 K) K).range := by
  apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro v
  have hw := h (FinitePlace.mk v)
  rw [FinitePlace.mk_apply, FinitePlace.norm_def] at hw
  have hvImpl : Valued.v (FinitePlace.embedding v x) = v.valuation K x :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ _
  rw [hvImpl] at hw
  refine zLeOne _ ?_ _ (by exact_mod_cast hw)
  have := HeightOneSpectrum.one_lt_absNorm v
  exact_mod_cast this

theorem finrankFinrankPos_25 : OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldHeightCondition_5 := by
  refine ⟨5, ?_⟩
  intro k _ x hx0 hL
  set d := Module.finrank ℚ k with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  have hdd : 24 * d ^ 2 ≤ (d + 2) ^ 5 := by
    have a1 : 27 ≤ (d + 2) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (d + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have a2 : d ^ 2 ≤ (d + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 24 * d ^ 2 ≤ (d + 2) ^ 3 * (d + 2) ^ 2 := Nat.mul_le_mul (by omega) a2
      _ = (d + 2) ^ 5 := by ring
  have hPowIdentity_254 : (24 : ℝ) * (d : ℝ) ^ 2 ≤ ((d : ℝ) + 2) ^ 5 := by exact_mod_cast hdd
  have hLNonneg : 0 ≤ Height.logHeight₁ x := Height.zero_le_logHeight₁ x
  have M1Impl : 1 ≤ Height.mulHeight₁ x := by
    rw [NumberField.mulHeight₁_eq]
    exact one_le_mul_of_one_le_of_one_le (oneLeInfinitePlace x) (oneLeFinitePlace x hx0)
  have hM : Height.mulHeight₁ x = Real.exp (Height.logHeight₁ x) := by
    rw [Height.logHeight₁_eq_log_mulHeight₁, Real.exp_log (by linarith)]
  have finsuppSingle_53 : ∀ n : ℕ, n ≤ 12 * d ^ 2 → Height.mulHeight₁ x ^ n ≤ Real.exp (1 / 2) := by
    intro n hn
    rw [hM, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hnR : (n : ℝ) ≤ 12 * (d : ℝ) ^ 2 := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hnR hLNonneg, mul_le_mul_of_nonneg_right hPowIdentity_254 hLNonneg]
  have hExpEqBy_61 : Real.exp (1 / 2) < 2 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  have hM2 : Height.mulHeight₁ x < 2 := by
    have := finsuppSingle_53 1 (by nlinarith)
    rw [pow_one] at this
    linarith
  obtain ⟨X, hX⟩ := xMemAlgebraMap_2 x (oneBound_156 x hx0 hM2)
  have house : ∀ σ : k →ₐ[ℚ] ℂ, ‖σ x‖ ≤ Height.mulHeight₁ x := fun σ => normLeHeight x hx0 σ.toRingHom
  have hT : ∀ n : ℕ, ((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℂ) = ∑ σ : k →ₐ[ℚ] ℂ, σ x ^ n := by
    intro n
    have h1 := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x ^ n)
    have h2 := Algebra.coe_trace_int (X ^ n)
    have h3 : ((X ^ n : 𝓞 k) : k) = x ^ n := by
      rw [← hX, ← map_pow]
    rw [h3] at h2
    rw [← h2, map_intCast] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun σ _ => map_pow σ x n
  have hcard : Fintype.card (k →ₐ[ℚ] ℂ) = d := AlgHom.card ℚ k ℂ
  have hEqInProof_35 : ∀ n : ℕ, n ≤ 12 * d ^ 2 → |((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℝ)| < 2 * d := by
    intro n hn
    have e1 : |((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℝ)| = ‖((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℂ)‖ :=
      (Complex.norm_intCast _).symm
    have inrGt : (1 : ℝ) ≤ d := by exact_mod_cast d1
    rw [e1, hT]
    calc ‖∑ σ : k →ₐ[ℚ] ℂ, σ x ^ n‖ ≤ ∑ σ : k →ₐ[ℚ] ℂ, ‖σ x ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ σ : k →ₐ[ℚ] ℂ, Height.mulHeight₁ x ^ n := Finset.sum_le_sum fun σ _ => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (house σ) n
      _ = d * Height.mulHeight₁ x ^ n := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      _ ≤ d * Real.exp (1 / 2) := mul_le_mul_of_nonneg_left (finsuppSingle_53 n hn) (by linarith)
      _ < 2 * d := by nlinarith
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (6 * d) (by omega)
  haveI := Fact.mk hp
  have heq : ∀ m : ℕ, 1 ≤ m → m ≤ d →
      Algebra.trace ℤ (𝓞 k) (X ^ (m * p)) = Algebra.trace ℤ (𝓞 k) (X ^ m) := by
    intro m hm1 hmdImpl
    have hf := traceIdentity_31 (K := k) p (X ^ m)
    rw [← pow_mul] at hf
    have hRangeNotMem := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 hf
    have hb1 := hEqInProof_35 (m * p) (by nlinarith)
    have hb2 := hEqInProof_35 m (by nlinarith)
    have hValueEqZero_17 : (6 : ℝ) * d < p := by exact_mod_cast hp1
    have hlt : |Algebra.trace ℤ (𝓞 k) (X ^ m) - Algebra.trace ℤ (𝓞 k) (X ^ (m * p))| < (p : ℤ) := by
      have : |((Algebra.trace ℤ (𝓞 k) (X ^ m) - Algebra.trace ℤ (𝓞 k) (X ^ (m * p)) : ℤ) : ℝ)| < (p : ℝ) := by
        push_cast
        calc _ ≤ |((Algebra.trace ℤ (𝓞 k) (X ^ m) : ℤ) : ℝ)| +
              |((Algebra.trace ℤ (𝓞 k) (X ^ (m * p)) : ℤ) : ℝ)| := abs_sub _ _
          _ < 2 * d + 2 * d := add_lt_add hb2 hb1
          _ ≤ p := by linarith
      exact_mod_cast this
    have := Int.eq_zero_of_abs_lt_dvd hRangeNotMem hlt
    linarith
  have hclImpl : ∀ τ : k →ₐ[ℚ] ℂ, ∃ σ : k →ₐ[ℚ] ℂ, τ x ^ p = σ x := by
    intro τ
    refine factorialMemV (fun σ : k →ₐ[ℚ] ℂ => σ x) (fun σ => σ x ^ p) (fun m hm1 hm2Impl => ?_) τ
    rw [hcard] at hm2Impl
    show ∑ σ : k →ₐ[ℚ] ℂ, σ x ^ m = ∑ σ : k →ₐ[ℚ] ℂ, (σ x ^ p) ^ m
    rw [← hT m]
    simp_rw [← pow_mul]
    rw [mul_comm p m, ← hT (m * p), heq m hm1 hm2Impl]
  have hColMembership : ∀ j : ℕ, ∃ σ : k →ₐ[ℚ] ℂ, (x : ℂ) ^ (p ^ j) = σ x := by
    intro j
    induction j with
    | zero => exact ⟨k.val, by simp⟩
    | succ j ih =>
      obtain ⟨σ, hσ⟩ := ih
      obtain ⟨τ, hτ⟩ := hclImpl σ
      exact ⟨τ, by rw [pow_succ, pow_mul, hσ, hτ]⟩
  choose F hF using hColMembership
  obtain ⟨i, j, hij, hDualNumberIdentity⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hxx : (x : ℂ) ^ (p ^ i) = (x : ℂ) ^ (p ^ j) := by rw [hF i, hF j, hDualNumberIdentity]
  have hPointSubmoduleEqSmulEqZero : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have key : ∀ a b : ℕ, a < b → (x : ℂ) ^ (p ^ a) = (x : ℂ) ^ (p ^ b) → ∃ N : ℕ, 0 < N ∧ x ^ N = 1 := by
    intro a b hab he
    have hlt : p ^ a < p ^ b := Nat.pow_lt_pow_right hp.one_lt hab
    refine ⟨p ^ b - p ^ a, by omega, ?_⟩
    have h1 : (x : ℂ) ^ (p ^ a) * (x : ℂ) ^ (p ^ b - p ^ a) = (x : ℂ) ^ (p ^ a) * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, he]
    have h2 := mul_left_cancel₀ (pow_ne_zero _ hPointSubmoduleEqSmulEqZero) h1
    exact_mod_cast h2
  obtain ⟨N, inlInr, hxNImpl⟩ : ∃ N : ℕ, 0 < N ∧ x ^ N = 1 := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h hxx
    · exact key j i h hxx.symm
  have hfo : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.2 ⟨N, inlInr, hxNImpl⟩
  have he0 : 0 < orderOf x := hfo.orderOf_pos
  have coeffInProof_52 : (orderOf x).totient ≤ d := by
    have := Polynomial.cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf x) he0
    rw [← Polynomial.natDegree_cyclotomic (orderOf x) ℚ, this]
    exact minpoly.natDegree_le x
  refine ⟨orderOf x, he0, ?_, pow_orderOf_eq_one x⟩
  have h1 := (nLeTotient _ he0).1
  have h2 : (orderOf x).totient ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left coeffInProof_52 2
  omega

end OptimalSubvarieties.PolynomialEvalCondition
