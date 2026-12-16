module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.CexpIdentityTsumMulLeft
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.SummableMFourier
public import P.ThetaIntegralModels.ThetaConstants.ProdGt

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial Complex

variable {g : ℕ}

private def expInProof_125 (N : ℕ) (m : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (∑ j, (m j : ℂ) * z j) / N)

private def SummableExpCondition (N : ℕ) (f : (Fin g → ℂ) → ℂ) (a : (Fin g → ℤ) → ℂ) : Prop :=
  ∀ z, Summable (fun m => ‖a m * expInProof_125 N m z‖) ∧
    HasSum (fun m => a m * expInProof_125 N m z) (f z)

private lemma expIdentity_284 (N : ℕ) (m m' : Fin g → ℤ) (z : Fin g → ℂ) :
    expInProof_125 N (m + m') z = expInProof_125 N m z * expInProof_125 N m' z := by
  rw [expInProof_125, expInProof_125, expInProof_125, ← exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private lemma expIdentity_310 (N : ℕ) (m : Fin g → ℤ) (z w : Fin g → ℂ) :
    expInProof_125 N m (z + w) = expInProof_125 N m z * expInProof_125 N m w := by
  rw [expInProof_125, expInProof_125, expInProof_125, ← exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma expEqOne_36 (N : ℕ) (z : Fin g → ℂ) : expInProof_125 N 0 z = 1 := by
  simp [expInProof_125]

private lemma expEqOne_26 (N : ℕ) (m : Fin g → ℤ) : expInProof_125 N m 0 = 1 := by
  simp [expInProof_125]

private lemma expEqOne_16 (N : ℕ) (s : Fin g → ℤ) (z : Fin g → ℂ) :
    expInProof_125 N (-s) z * expInProof_125 N s z = 1 := by
  rw [← expIdentity_284, neg_add_cancel, expEqOne_36]

private lemma SummableExpCondition.isomorphicImpl {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a b : (Fin g → ℤ) → ℂ} (ha : SummableExpCondition N f a) (hb : SummableExpCondition N f b) : a = b := by
  have hsum : Summable fun m => ‖(a - b) m‖ := by
    refine ((ha 0).1.add (hb 0).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    simp only [expEqOne_26, mul_one, Pi.sub_apply]
    exact norm_sub_le _ _
  have hvan : ∀ t : Fin g → ℝ, HasSum (fun m => (a - b) m *
      exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * t i : ℝ) : ℂ))) 0 := by
    intro t
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hz : ∀ m, expInProof_125 N m (fun j => (N : ℂ) * t j) =
        exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * t i : ℝ) : ℂ)) := by
      intro m
      rw [expInProof_125]
      congr 1
      push_cast
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have h := (ha fun j => (N : ℂ) * t j).2.sub (hb fun j => (N : ℂ) * t j).2
    rw [sub_self] at h
    convert h using 1
    funext m
    rw [Pi.sub_apply, hz, sub_mul]
  exact sub_eq_zero.mp (summableMFourier (Fin g) (a - b) hsum hvan)

private lemma zeroApplyZeroMul (N : ℕ) : SummableExpCondition N (g := g) (fun _ => 0) 0 := by
  intro z
  simp only [Pi.zero_apply, zero_mul, norm_zero]
  exact ⟨summable_zero, hasSum_zero⟩

private lemma singleExp (N : ℕ) :
    SummableExpCondition N (g := g) (fun _ => 1) (Pi.single 0 1) := by
  intro z
  have h0 : ∀ m, m ≠ 0 → (Pi.single 0 1 : (Fin g → ℤ) → ℂ) m * expInProof_125 N m z = 0 :=
    fun m hm => by simp [hm]
  refine ⟨(hasSum_single (0 : Fin g → ℤ) fun m hm => by rw [h0 m hm, norm_zero]).summable, ?_⟩
  convert hasSum_single (0 : Fin g → ℤ) h0 using 1
  simp [expEqOne_36]

private lemma SummableExpCondition.add {N : ℕ} {f h : (Fin g → ℂ) → ℂ} {a b : (Fin g → ℤ) → ℂ}
    (ha : SummableExpCondition N f a) (hb : SummableExpCondition N h b) :
    SummableExpCondition N (fun z => f z + h z) (a + b) := by
  intro z
  refine ⟨((ha z).1.add (hb z).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_, ?_⟩
  · rw [Pi.add_apply, add_mul]
    exact norm_add_le _ _
  · convert (ha z).2.add (hb z).2 using 1
    funext m
    rw [Pi.add_apply, add_mul]

private lemma SummableExpCondition.algebraMapInProof_6 {N : ℕ} {f : (Fin g → ℂ) → ℂ} {a : (Fin g → ℤ) → ℂ}
    (ha : SummableExpCondition N f a) (c : ℂ) : SummableExpCondition N (fun z => c * f z) (c • a) := by
  intro z
  refine ⟨((ha z).1.mul_left ‖c‖).congr fun m => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  · convert (ha z).2.mul_left c using 1
    funext m
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma SummableExpCondition.mul {N : ℕ} {f h : (Fin g → ℂ) → ℂ} {a b : (Fin g → ℤ) → ℂ}
    (ha : SummableExpCondition N f a) (hb : SummableExpCondition N h b) :
    SummableExpCondition N (fun z => f z * h z) (fun m => ∑' p, a p * b (m - p)) := by
  intro z
  set u : (Fin g → ℤ) → ℂ := fun p => a p * expInProof_125 N p z
  set v : (Fin g → ℤ) → ℂ := fun q => b q * expInProof_125 N q z
  have hu : Summable fun p => ‖u p‖ := (ha z).1
  have hvImpl : Summable fun q => ‖v q‖ := (hb z).1
  let e : (Fin g → ℤ) × (Fin g → ℤ) ≃ (Fin g → ℤ) × (Fin g → ℤ) :=
    { toFun := fun x => (x.2, x.1 - x.2)
      invFun := fun y => (y.1 + y.2, y.1)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  set F : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun x => u x.2 * v (x.1 - x.2)
  have hSubIdentity_3 : F = (fun y : (Fin g → ℤ) × (Fin g → ℤ) => u y.1 * v y.2) ∘ e := rfl
  have hFn : Summable fun x => ‖F x‖ := by
    have := (e.summable_iff (f := fun y : (Fin g → ℤ) × (Fin g → ℤ) => ‖u y.1 * v y.2‖)).mpr
      (Summable.mul_norm hu hvImpl)
    exact this
  have hG : HasSum (fun y : (Fin g → ℤ) × (Fin g → ℤ) => u y.1 * v y.2) (f z * h z) := by
    rw [← (ha z).2.tsum_eq, ← (hb z).2.tsum_eq, tsum_mul_tsum_of_summable_norm hu hvImpl]
    exact (summable_mul_of_summable_norm hu hvImpl).hasSum
  have hF : HasSum F (f z * h z) := by
    rw [hSubIdentity_3]
    exact (e.hasSum_iff).mpr hG
  have htermImpl : ∀ m, (∑' p, a p * b (m - p)) * expInProof_125 N m z = ∑' p, F (m, p) := by
    intro m
    rw [← tsum_mul_right]
    congr 1
    funext p
    have hm : expInProof_125 N m z = expInProof_125 N p z * expInProof_125 N (m - p) z := by
      rw [← expIdentity_284, add_sub_cancel]
    simp only [F, u, v, hm]
    ring
  refine ⟨?_, hF.prod_fiberwise fun m => ?_⟩
  · refine hFn.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    rw [htermImpl]
    exact norm_tsum_le_tsum_norm (hFn.prod_factor m)
  · rw [htermImpl]
    exact (hFn.of_norm.prod_factor m).hasSum

private lemma sumGt_65 {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin g → ℂ) → ℂ) (hF : ∀ i ∈ s, ∃ a, SummableExpCondition N (F i) a) :
    ∃ a, SummableExpCondition N (fun z => ∑ i ∈ s, F i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using zeroApplyZeroMul N⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, ?_⟩
    simpa only [Finset.sum_insert hi] using ha.add hb

private lemma prodGt_70 {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin g → ℂ) → ℂ) (hF : ∀ i ∈ s, ∃ a, SummableExpCondition N (F i) a) :
    ∃ a, SummableExpCondition N (fun z => ∏ i ∈ s, F i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, by simpa using singleExp N⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    exact ⟨_, by simpa only [Finset.prod_insert hi] using ha.mul hb⟩

private lemma powGt_74 {N : ℕ} {f : (Fin g → ℂ) → ℂ}
    (hf : ∃ a, SummableExpCondition N f a) (n : ℕ) : ∃ a, SummableExpCondition N (fun z => f z ^ n) a := by
  induction n with
  | zero => exact ⟨_, by simpa using singleExp N⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hf
    exact ⟨_, by simpa only [pow_succ] using ha.mul hb⟩

private lemma existsHNCastNeZero {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (c : CharZeroDerivationRankGermData g N) :
    ∃ a, SummableExpCondition N (fun z => expInProof_2 N τ z c) a := by
  classical
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set ι : (Fin g → ℤ) → (Fin g → ℤ) := fun n j => (N : ℤ) * n j + ((c.1 j : ℕ) : ℤ) with hι
  have hinj : Function.Injective ι := by
    intro n n' h
    funext j
    have h1 := congrFun h j
    simp only [ι, add_left_inj] at h1
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN) h1
  set u : (Fin g → ℤ) → Fin g → ℂ := fun n j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N with hu
  set t : (Fin g → ℤ) → ℂ := fun n => exp (Real.pi * I * (u n ⬝ᵥ τ *ᵥ u n) +
    2 * Real.pi * I * (u n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / N)) with ht
  have htermImpl : ∀ z n, t n * expInProof_125 N (ι n) z =
      exp (Real.pi * I * (u n ⬝ᵥ τ *ᵥ u n) +
        2 * Real.pi * I * (u n ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N)) := by
    intro z n
    have key : (∑ j, ((ι n j : ℤ) : ℂ) * z j) / N = ∑ j, u n j * z j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ι, u]
      push_cast
      field_simp
    rw [ht, expInProof_125, ← exp_add, mul_div_assoc, key]
    congr 1
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  have hsum : ∀ z, Summable fun n => ‖t n * expInProof_125 N (ι n) z‖ := by
    intro z
    refine (prodGt_4 0 hτ (fun j => ((c.1 j : ℕ) : ℝ) / N)
      (fun j => z j + ((c.2 j : ℕ) : ℂ) / N)).congr fun n => ?_
    rw [htermImpl]
    simp only [prodInProof, Multiset.map_zero, Multiset.prod_zero, one_mul, cexpInProof,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast, u]
  have hθ : ∀ z, HasSum (fun n => t n * expInProof_125 N (ι n) z) (expInProof_2 N τ z c) := by
    intro z
    convert (hsum z).of_norm.hasSum using 1
    simp only [expInProof_2, htermImpl, u]
  refine ⟨Function.extend ι t 0, fun z => ?_⟩
  have fIdentity : (fun m => Function.extend ι t 0 m * expInProof_125 N m z) =
      Function.extend ι (fun n => t n * expInProof_125 N (ι n) z) 0 := by
    funext m
    by_cases hm : ∃ n, ι n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hinj.extend_apply, hinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  have hExtendIdentity : (fun m => ‖Function.extend ι t 0 m * expInProof_125 N m z‖) =
      Function.extend ι (fun n => ‖t n * expInProof_125 N (ι n) z‖) 0 := by
    funext m
    by_cases hm : ∃ n, ι n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hinj.extend_apply, hinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  exact ⟨hExtendIdentity ▸ (summable_extend_zero hinj).mpr (hsum z),
    fIdentity ▸ (hasSum_extend_zero hinj).mpr (hθ z)⟩

private lemma evalGt_50 {N : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ) :
    ∃ a, SummableExpCondition N (fun z => eval (expInProof_9 N τ z) G) a := by
  have hfunImpl : (fun z => eval (expInProof_9 N τ z) G) =
      fun z => ∑ d ∈ G.support, G.coeff d * ∏ c, expInProof_2 N τ z c ^ d c := by
    funext z
    rw [eval_eq']
    rfl
  rw [hfunImpl]
  refine sumGt_65 _ _ fun d _ => ?_
  obtain ⟨a, ha⟩ := prodGt_70 Finset.univ
    (fun c z => expInProof_2 N τ z c ^ d c)
    fun c _ => powGt_74 (existsHNCastNeZero hN hτ c) (d c)
  exact ⟨_, ha.algebraMapInProof_6 (G.coeff d)⟩

private lemma mvPolynomialIdentity_5 {σ : Type*} [Finite σ] {G : MvPolynomial σ ℂ}
    {k : ℕ} (hG : G.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) G = c ^ k * eval x G := by
  have := Fintype.ofFinite σ
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private lemma addEqExp_18 {N : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (p : Fin g → ℤ) (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g N) :
    expInProof_2 N τ (z + toAffinePoint_3 τ (fun j => (N : ℤ) * p j) 0) c =
      exp (-(Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) *
        expInProof_2 N τ z c := by
  rw [cexpIdentityTsumMulLeft g N τ z _ 0 c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ∑ j, ((N : ℂ) * (p j : ℂ)) * (((c.2 j : ℕ) : ℂ) / N) =
      ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) :=
    Finset.sum_congr rfl fun j _ => by field_simp
  simp only [dotProduct, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
    mul_add, Finset.sum_add_distrib]
  push_cast
  rw [h1]
  ring

private def expInProof_45 (N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ) : ℂ :=
  exp (-(k : ℂ) * (Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
    τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))))

private lemma evalEqExp {N k : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) {G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ} (hG : G.IsHomogeneous k)
    (p : Fin g → ℤ) (z : Fin g → ℂ) :
    eval (expInProof_9 N τ (z + toAffinePoint_3 τ (fun j => (N : ℤ) * p j) 0)) G =
      expInProof_45 N k τ p * expInProof_125 N (-fun j => ((k * N ^ 2 : ℕ) : ℤ) * p j) z *
        eval (expInProof_9 N τ z) G := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have periodPair : expInProof_9 N τ (z + toAffinePoint_3 τ (fun j => (N : ℤ) * p j) 0) =
      exp (-(Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) •
        expInProof_9 N τ z := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul]
    exact addEqExp_18 hN hτ p z c
  rw [periodPair, mvPolynomialIdentity_5 hG, ← exp_nat_mul, expInProof_45, expInProof_125, ← exp_add]
  congr 2
  have h1 : ∑ j, ((-(((k * N ^ 2 : ℕ) : ℤ) * p j) : ℤ) : ℂ) * z j =
      -((k : ℂ) * N ^ 2) * ∑ j, (p j : ℂ) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h2 : ∑ j, (((N : ℤ) * p j : ℤ) : ℂ) * z j = (N : ℂ) * ∑ j, (p j : ℂ) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [Pi.neg_apply, dotProduct] at *
  rw [h1, h2]
  field_simp
  ring

private lemma SummableExpCondition.mvPolynomialEqCoeff_2 {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a : (Fin g → ℤ) → ℂ} (ha : SummableExpCondition N f a) (w : Fin g → ℂ) (c : ℂ)
    (s : Fin g → ℤ) (hf : ∀ z, f (z + w) = c * expInProof_125 N (-s) z * f z) (m : Fin g → ℤ) :
    a m * expInProof_125 N m w = c * a (m + s) := by
  have h1 : SummableExpCondition N (fun z => f (z + w)) (fun m => a m * expInProof_125 N m w) := by
    intro z
    have e : ∀ m, a m * expInProof_125 N m w * expInProof_125 N m z =
        a m * expInProof_125 N m (z + w) := fun m => by
      rw [expIdentity_310]
      ring
    simp only [e]
    exact ha (z + w)
  have h2 : SummableExpCondition N (fun z => f (z + w)) (fun m => c * a (m + s)) := by
    intro z
    have e : ∀ m, c * a (m + s) * expInProof_125 N m z =
        c * expInProof_125 N (-s) z * (a (m + s) * expInProof_125 N (m + s) z) := fun m => by
      rw [expIdentity_284]
      linear_combination (-(c * a (m + s) * expInProof_125 N m z)) * expEqOne_16 N s z
    simp only [e]
    constructor
    · have := ((Equiv.addRight s).summable_iff
        (f := fun m => ‖a m * expInProof_125 N m z‖)).mpr (ha z).1
      exact (this.mul_left ‖c * expInProof_125 N (-s) z‖).congr fun m => by simp
    · rw [hf z]
      exact (((Equiv.addRight s).hasSum_iff
        (f := fun m => a m * expInProof_125 N m z)).mpr (ha z).2).mul_left _
  exact congrFun (h1.isomorphicImpl hN h2) m

private lemma isHomogeneousEqEval_6 {N k : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (expInProof_9 N τ z) G}) :
    ∃ G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ, G.IsHomogeneous k ∧
      f = fun z => eval (expInProof_9 N τ z) G := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, by funext z; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, rfl⟩ := hx
    obtain ⟨H, hH, rfl⟩ := hy
    exact ⟨G + H, hG.add hH, by funext z; simp⟩
  | smul r x _ hx =>
    obtain ⟨G, hG, rfl⟩ := hx
    exact ⟨C r * G, hG.C_mul r, by funext z; simp⟩

private lemma addIdentity_1217 {K : ℕ} (hK : 0 < K) (m : Fin g → ℤ) :
    ∃ (r : Fin g → Fin K) (p : Fin g → ℤ),
      m = (fun j => ((r j : ℕ) : ℤ)) + fun j => (K : ℤ) * p j := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  refine ⟨fun j => ⟨(m j % K).toNat, ?_⟩, fun j => m j / K, ?_⟩
  · have h1 := Int.emod_nonneg (m j) hK'.ne'
    have h2 := Int.emod_lt_of_pos (m j) hK'
    omega
  · funext j
    simp only [Pi.add_apply]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hK'.ne')]
    exact (Int.emod_add_mul_ediv (m j) K).symm

private def arithmeticAbelianHeights_107 (N : ℕ) (f : (Fin g → ℂ) → ℂ) : (Fin g → ℤ) → ℂ := by
  classical
  exact if h : ∃ a, SummableExpCondition N f a then h.choose else 0

private lemma aIdentity_166 {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a : (Fin g → ℤ) → ℂ} (ha : SummableExpCondition N f a) : arithmeticAbelianHeights_107 N f = a := by
  have h : ∃ a, SummableExpCondition N f a := ⟨a, ha⟩
  simp only [arithmeticAbelianHeights_107, h, ↓reduceDIte]
  exact h.choose_spec.isomorphicImpl hN ha

theorem inlInrNe : MatrixSiegelCondition_25 := by
  classical
  intro g N k τ hN hk hτ
  have inlInr : N ≠ 0 := hN.ne'
  have hK : 0 < k * N ^ 2 := by positivity
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (expInProof_9 N τ z) G} with hV
  have hexpImpl : ∀ f ∈ V, SummableExpCondition N f (arithmeticAbelianHeights_107 N f) := by
    intro f hf
    obtain ⟨G, -, rfl⟩ := isHomogeneousEqEval_6 hf
    obtain ⟨a, ha⟩ := evalGt_50 inlInr hτ G
    rwa [aIdentity_166 inlInr ha]
  let Φ : V →ₗ[ℂ] (Fin g → Fin (k * N ^ 2)) → ℂ :=
    { toFun := fun f r => arithmeticAbelianHeights_107 N f (fun j => ((r j : ℕ) : ℤ))
      map_add' := fun f h => by
        funext r
        have := aIdentity_166 inlInr ((hexpImpl f f.2).add (hexpImpl h h.2))
        change arithmeticAbelianHeights_107 N
          (fun z => (f : (Fin g → ℂ) → ℂ) z + (h : (Fin g → ℂ) → ℂ) z) _ = _
        rw [this]
        rfl
      map_smul' := fun c f => by
        funext r
        have := aIdentity_166 inlInr ((hexpImpl f f.2).algebraMapInProof_6 c)
        change arithmeticAbelianHeights_107 N (fun z => c * (f : (Fin g → ℂ) → ℂ) z) _ = _
        rw [this]
        rfl }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f rEqZero
    obtain ⟨G, hG, hfG⟩ := isHomogeneousEqEval_6 f.2
    have ha := hexpImpl f f.2
    have hres : ∀ r : Fin g → Fin (k * N ^ 2),
        arithmeticAbelianHeights_107 N (f : (Fin g → ℂ) → ℂ) (fun j => ((r j : ℕ) : ℤ)) = 0 :=
      fun r => congrFun rEqZero r
    have hqp : ∀ (p : Fin g → ℤ) (z : Fin g → ℂ),
        (f : (Fin g → ℂ) → ℂ) (z + toAffinePoint_3 τ (fun j => (N : ℤ) * p j) 0) =
          expInProof_45 N k τ p * expInProof_125 N (-fun j => ((k * N ^ 2 : ℕ) : ℤ) * p j) z *
            (f : (Fin g → ℂ) → ℂ) z := by
      intro p z
      rw [hfG]
      exact evalEqExp inlInr hτ.1 hG p z
    have hzeroImpl : ∀ m, arithmeticAbelianHeights_107 N (f : (Fin g → ℂ) → ℂ) m = 0 := by
      intro m
      obtain ⟨r, p, rfl⟩ := addIdentity_1217 hK m
      have h1 := ha.mvPolynomialEqCoeff_2 inlInr _ _ _ (hqp p) (fun j => ((r j : ℕ) : ℤ))
      rw [hres r, zero_mul] at h1
      have hF : expInProof_45 N k τ p ≠ 0 := exp_ne_zero _
      exact (mul_eq_zero.mp h1.symm).resolve_left hF
    apply Subtype.ext
    funext z
    have h := (ha z).2
    simp only [hzeroImpl, zero_mul] at h
    rw [Submodule.coe_zero, Pi.zero_apply]
    exact h.unique hasSum_zero
  calc Module.finrank ℂ V ≤ Module.finrank ℂ ((Fin g → Fin (k * N ^ 2)) → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = (k * N ^ 2) ^ g := by simp [Module.finrank_fintype_fun_eq_card]

end Arithmetic.AbelianHeights
