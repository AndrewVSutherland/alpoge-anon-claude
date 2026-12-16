module
public import P.DiophantineApplications.SphereLatticePoints.LiftCondition
import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
open MvPolynomial Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Arithmetic.IntegerPointCounting.FramesImpl Arithmetic.IntegerPointCounting.TopIntSmulSubData

namespace ValuationConditionExpMinCondition
open Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition

theorem boundedDegreeMvPolynomial_80 {σ : Type} {k : ℕ} (hk : 1 ≤ k) (a : σ) : Bounded k (X a : MvPolynomial σ ℤ) :=
  boundedDegree hk (boundedDegreeMvPolynomial a)

theorem boundedDegreeMvPolynomial_2 {σ : Type} (k : ℕ) : Bounded k (1 : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeMvPolynomial_4 (σ := σ) (g := k) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem boundedDegree_21 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact boundedDegree_6 hP (boundedDegree_5 hQ)

theorem boundedDegreeMvPolynomial_85 {σ : Type} (a b d e : σ) :
    Bounded 5 (X a ^ 2 + X b ^ 2 + X d ^ 2 - X e : MvPolynomial σ ℤ) :=
  boundedDegree_21 (boundedDegree_6 (boundedDegree (by norm_num) (boundedDegree_6 (boundedDegree_4 (boundedDegreeMvPolynomial a) 2)
    (boundedDegree_4 (boundedDegreeMvPolynomial b) 2))) (boundedDegree (by norm_num) (boundedDegree_4 (boundedDegreeMvPolynomial d) 2)))
    (boundedDegreeMvPolynomial_80 (by norm_num) e)

theorem boundedDegreeMvPolynomial_44 {σ : Type} (a b d : σ) : Bounded 5 (X a - X b + X d : MvPolynomial σ ℤ) :=
  boundedDegree (by norm_num) (boundedDegree_6 (boundedDegree_21 (boundedDegreeMvPolynomial_80 le_rfl a) (boundedDegreeMvPolynomial_80 le_rfl b))
    (boundedDegreeMvPolynomial_80 (by norm_num) d))

theorem boundedDegreeMvPolynomial_101 {σ : Type} (a b : σ) : Bounded 5 (X a - X b - 1 : MvPolynomial σ ℤ) :=
  boundedDegree (by norm_num) (boundedDegree_21 (boundedDegree_21 (boundedDegreeMvPolynomial_80 le_rfl a) (boundedDegreeMvPolynomial_80 le_rfl b))
    (boundedDegreeMvPolynomial_2 2))

theorem boundedDegreeMvPolynomial_115 {σ : Type} (a b d : σ) : Bounded 5 (X a - X b + X d - 1 : MvPolynomial σ ℤ) :=
  boundedDegree (by norm_num) (boundedDegree_21 (boundedDegree_6 (boundedDegree_21 (boundedDegreeMvPolynomial_80 le_rfl a)
    (boundedDegreeMvPolynomial_80 le_rfl b)) (boundedDegreeMvPolynomial_80 (by norm_num) d)) (boundedDegreeMvPolynomial_2 3))

theorem boundedDegreeMvPolynomial_90 (c : Fin 3) (i : Fin 10) : Bounded 5 (mvPolynomialInProof_239 c i) := by
  fin_cases i
  · simp only [mvPolynomialInProof_239, Fin.zero_eta, Matrix.cons_val]; exact boundedDegreeMvPolynomial_85 _ _ _ _
  · simp only [mvPolynomialInProof_239, Fin.mk_one, Matrix.cons_val]; exact boundedDegreeMvPolynomial_44 _ _ _
  · simp only [mvPolynomialInProof_239, Fin.reduceFinMk, Matrix.cons_val]; exact boundedDegreeMvPolynomial_44 _ _ _
  · simp only [mvPolynomialInProof_239, Fin.reduceFinMk, Matrix.cons_val]; exact boundedDegreeMvPolynomial_44 _ _ _
  · simp only [mvPolynomialInProof_239, Fin.reduceFinMk, Matrix.cons_val]; exact boundedDegreeMvPolynomial_101 _ _
  · simp only [mvPolynomialInProof_239, Fin.reduceFinMk, Matrix.cons_val]; exact boundedDegreeMvPolynomial_101 _ _
  · simp only [mvPolynomialInProof_239, Fin.reduceFinMk, Matrix.cons_val]; exact boundedDegreeMvPolynomial_101 _ _
  · simp only [mvPolynomialInProof_239, Fin.reduceFinMk, Matrix.cons_val]; exact boundedDegreeMvPolynomial_115 _ _ _
  · simp only [mvPolynomialInProof_239, Fin.reduceFinMk, Matrix.cons_val]; exact boundedDegreeMvPolynomial_115 _ _ _
  · simp only [mvPolynomialInProof_239, Fin.reduceFinMk, Matrix.cons_val]; exact boundedDegreeMvPolynomial_115 _ _ _


theorem sqrtSqEqAbsSqrtLeSqrtLe {m : ℕ} {x : Fin 3 → ℤ} (hx : arithmeticInProof_14 x = m) (i : Fin 3) : |(x i : ℝ)| ≤ √(m : ℝ) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h : ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) = m := by
    have := congrArg (fun n : ℤ => (n : ℝ)) hx
    simp only [arithmeticInProof_14, dotProduct, Fin.sum_univ_three, Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
    rw [← this]; ring
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0 : ℝ), sq_nonneg (x 1 : ℝ), sq_nonneg (x 2 : ℝ)]

theorem logHeightLeFinrank_6 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (hn : |(n : ℝ)| ≤ B) :
    Height.logHeight₁ (n : ℚ) ≤ Real.log B := by
  rw [Rat.logHeight₁_eq_log_max]
  simp only [Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
  exact Real.log_le_log (by positivity) (max_le hn hB)

theorem logHeightBound_6 {m : ℕ} (hm : 1 ≤ m) {x₀ : Fin 3 → ℤ} (h : ∀ i, |(x₀ i : ℝ)| ≤ √(m : ℝ)) :
    ∑ j, Height.logHeight₁ (arithmeticInProof_106 m x₀ j) ≤ 5 / 2 * Real.log m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 hm'
  have differentiableOnEqExp : Real.log √(m : ℝ) = Real.log m / 2 := Real.log_sqrt (by positivity)
  have h0 : Height.logHeight₁ ((m : ℤ) : ℚ) ≤ Real.log m :=
    logHeightLeFinrank_6 hm' (by simp)
  simp only [Fin.sum_univ_four, arithmeticInProof_106, Matrix.cons_val]
  have e : ((m : ℚ)) = ((m : ℤ) : ℚ) := by simp
  rw [e]
  have h1 := logHeightLeFinrank_6 hs (h 0)
  have h2 := logHeightLeFinrank_6 hs (h 1)
  have h3 := logHeightLeFinrank_6 hs (h 2)
  linarith

theorem addLtMul_8 {δ L H naturalInProof_3 g A : ℝ} (hδ : 0 < δ) (hLe_104 : δ ≤ 1 / 4) (hA : 0 ≤ A) (hL : 4 + 4 * A ≤ δ * L)
    (hg : 40 ≤ (g + 1) * δ) (hH0 : 0 ≤ H) (hH : H ≤ 5 / 2 * L) (hClosedBallMembership : 0 ≤ naturalInProof_3) (hX : naturalInProof_3 ≤ L / 2 + 3 / 4) :
    1 / (g + 1) * (H + 12 * naturalInProof_3) + A < L / 2 - 2 * ((1 / 4 - δ) * L) - 1 := by
  have hg1 : 0 < g + 1 := by
    by_contra h; push Not at h; nlinarith
  have hdivImpl : 1 / (g + 1) ≤ δ / 40 := by
    rw [div_le_div_iff₀ hg1 (by norm_num)]; linarith
  have hB : 0 ≤ H + 12 * naturalInProof_3 := by positivity
  have hL0Impl : 0 ≤ L := by
    by_contra h; push Not at h; nlinarith
  calc 1 / (g + 1) * (H + 12 * naturalInProof_3) + A ≤ δ / 40 * (H + 12 * naturalInProof_3) + A := by
        gcongr
    _ ≤ δ / 40 * (17 / 2 * L + 9) + A := by
        have : H + 12 * naturalInProof_3 ≤ 17 / 2 * L + 9 := by linarith
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ δ / 40)
        linarith
    _ < L / 2 - 2 * ((1 / 4 - δ) * L) - 1 := by nlinarith

theorem rpowPosOfPosRpowMulNatCast {m δ d : ℝ} (hm : 0 < m) (h : d ^ 4 * m ^ (4 * δ) ≤ m) :
    |d| ≤ m ^ (1 / 4 - δ) := by
  have hδ : 0 < m ^ δ := Real.rpow_pos_of_pos hm δ
  have h4 : m ^ (4 * δ) = (m ^ δ) ^ 4 := by
    rw [show (4 : ℝ) * δ = δ * ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul_natCast hm.le]
  have hq : m = (m ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_mul_natCast hm.le]; norm_num
  have hsplit : m ^ (1 / 4 : ℝ) = m ^ (1 / 4 - δ) * m ^ δ := by
    rw [← Real.rpow_add hm]; norm_num
  have hp : (|d| * m ^ δ) ^ 4 ≤ (m ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [mul_pow, ← hq, ← h4, pow_abs, abs_of_nonneg (by positivity)]; exact h
  have hle : |d| * m ^ δ ≤ m ^ (1 / 4 : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hp
  rw [hsplit] at hle
  exact le_of_mul_le_mul_right hle hδ

theorem dEqZero_20 {m δ : ℝ} {d : ℤ} (hm : 1 < m) (hδ : 1 / 4 < δ)
    (h : (d : ℝ) ^ 4 * m ^ (4 * δ) ≤ m) : d = 0 := by
  by_contra hd
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := by
    calc (1 : ℝ) ≤ |(d : ℝ)| ^ 4 := one_le_pow₀ h1
      _ = (d : ℝ) ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  have h3 : m < m ^ (4 * δ) := by
    conv_lhs => rw [← Real.rpow_one m]
    exact Real.rpow_lt_rpow_of_exponent_lt hm (by linarith)
  have h4 : 0 < m ^ (4 * δ) := by positivity
  nlinarith

theorem powBoundInProof_1173 {m : ℕ} (hm : 1 ≤ m) {δ N : ℝ} (hN1 : 1 ≤ N) (hN : 1 / N ≤ δ) :
    (√(m : ℝ) + 1) ^ (1 / N) ≤ 2 * (m : ℝ) ^ (δ / 2) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 hm'
  have inlInr : 0 ≤ 1 / N := by positivity
  calc (√(m : ℝ) + 1) ^ (1 / N) ≤ (2 * √(m : ℝ)) ^ (1 / N) :=
        Real.rpow_le_rpow (by positivity) (by linarith) inlInr
    _ = 2 ^ (1 / N) * √(m : ℝ) ^ (1 / N) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ (1 : ℝ) * √(m : ℝ) ^ δ :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one (by linarith)).2 hN1))
          (Real.rpow_le_rpow_of_exponent_le hs hN) (by positivity) (by positivity)
    _ = 2 * (m : ℝ) ^ (δ / 2) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf

theorem powBoundInProof_1459 {m K δ : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hm : (6 * K + 6) ^ (2 / δ) ≤ m) :
    6 * K * m ^ (δ / 2) ≤ m ^ δ := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hbase : 6 * K + 6 ≤ m ^ (δ / 2) := by
    calc 6 * K + 6 = ((6 * K + 6) ^ (2 / δ)) ^ (δ / 2) := by
          rw [← Real.rpow_mul (by positivity)]; field_simp; simp
      _ ≤ m ^ (δ / 2) := Real.rpow_le_rpow (by positivity) hm (by positivity)
  have hsq : m ^ δ = m ^ (δ / 2) * m ^ (δ / 2) := by
    rw [← Real.rpow_add hm0]; ring_nf
  have hp : 0 < m ^ (δ / 2) := by positivity
  rw [hsq]; nlinarith

theorem injectiveGt_26 (c : Fin 3) (x₀ : Fin 3 → ℤ) : Function.Injective fun x => elimMemMap c x x₀ := by
  intro x y h
  funext i
  have h4 := congrFun h (.inr 4)
  have h5 := congrFun h (.inr 5)
  have h6Impl := congrFun h (.inr 6)
  simp only [elimMemMap, Sum.elim_inr, Matrix.cons_val] at h4 h5 h6Impl
  fin_cases i <;> simp <;> omega

theorem addBound_658 {c : Fin 3} {x x₀ : Fin 3 → ℤ} {B : ℝ} (hx : ∀ i, |(x i : ℝ)| ≤ B)
    (hd : ∀ i, |(x i : ℝ) - x₀ i| ≤ B) (l : Fin 2 ⊕ Fin 10) : |(elimMemMap c x x₀ l : ℝ)| ≤ B + 1 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hx 0)
  rcases l with a | k
  · simp only [elimMemMap, Sum.elim_inl]; linarith [hx (memMap c a)]
  · have e1 := fun i => (abs_add_le (x i : ℝ) 1).trans_eq (by rw [abs_one])
    have e2 := fun i => (abs_add_le ((x i : ℝ) - x₀ i) 1).trans_eq (by rw [abs_one])
    fin_cases k <;> simp [elimMemMap] <;> first
      | linarith [hx c] | linarith [hd 0] | linarith [hd 1] | linarith [hd 2]
      | linarith [hx 0, e1 0] | linarith [hx 1, e1 1] | linarith [hx 2, e1 2]
      | linarith [hd 0, e2 0] | linarith [hd 1, e2 1] | linarith [hd 2, e2 2]

theorem minBound_9 {δ : ℝ} (hLe_104 : δ ≤ 1 / 4) : 40 / δ ≤ (minInProof_8 δ : ℝ) := by
  unfold minInProof_8
  rw [min_eq_left hLe_104]
  push_cast
  linarith [Nat.le_ceil (40 / δ)]

theorem filterLeMul {G : ℕ → ℕ} (fibre : CorollariesCondition_4 G) (aevalEqAlgebraMap : MvPolynomialTotalDegreeCondition_16 G) (count : MvPolynomialCardCondition_19)
    (vertical : EndConditionMvPolynomialCondition_2) (score : EndConditionMvPolynomialCondition) (fieldEqCorollaries : MvPolynomialMvPolynomialCondition_9) (isIntegralEqMul : MvPolynomialRingKrullDimCondition)
    {δ : ℝ} (hδ : 0 < δ) (hLe_104 : δ ≤ 1 / 4) {m : ℕ} (hm : 1 ≤ m)
    (differentiableOnEqExp : (4 + 4 * (G (minInProof_8 δ + 1) : ℝ)) / δ ≤ Real.log m) {S : Finset (Fin 3 → ℤ)}
    (hS : ∀ x ∈ S, arithmeticInProof_14 x = m ∧ univGcd x = 1) {x₀ : Fin 3 → ℤ} (hx₀ : x₀ ∈ S)
    (hdiff : ∀ x ∈ S, ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ (m : ℝ) ^ (1 / 4 - δ)) (c : Fin 3) :
    ((S.filter fun x => ∀ i, |x i| ≤ |x c|).card : ℝ) ≤
      2 * G (G (minInProof_8 δ) + minInProof_8 δ) * (m : ℝ) ^ (δ / 2) := by
  set g := minInProof_8 δ with finitePlaceLog_9
  have hCardEqLeRfl : 40 ≤ g := by rw [finitePlaceLog_9]; unfold minInProof_8; omega
  have hg : 40 / δ ≤ (g : ℝ) := minBound_9 hLe_104
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hs : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 hm'
  have algebraMapInProof_148 : 1 ≤ (m : ℝ) ^ (1 / 4 - δ) := Real.one_le_rpow hm' (by linarith)
  have hLogEqS : (m : ℝ) ^ (1 / 4 - δ) ≤ √(m : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hm' (by linarith)
  have hT := count G G fibre aevalEqAlgebraMap g 2 10 (Fin 4) (mvPolynomialInProof_239 c) (arithmeticInProof_106 m x₀) (√(m : ℝ) + 1)
    ((S.filter fun x => ∀ i, |x i| ≤ |x c|).image fun x => elimMemMap c x x₀) (by simp; omega)
    (fun i => boundedDegree (by omega) (boundedDegreeMvPolynomial_90 c i)) (by linarith) ?coords ?vert ?frames
    (fun H hH _ => ⟨isIntegralEqMul c m x₀ H hH, fun _ _ _ => fieldEqCorollaries c m x₀ H _⟩)
  case coords =>
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    intro x hx l
    refine addBound_658 (fun i => sqrtSqEqAbsSqrtLeSqrtLe (hS x hx.1).1 i) (fun i => ?_) l
    have := hdiff x hx.1 i
    push_cast at this
    linarith
  case vert =>
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    intro x hx
    refine vertical c m x x₀ (hS x hx.1).1 fun h0 => ?_
    have hx0 : x = 0 := funext fun i => by
      have := hx.2 i
      rw [h0, abs_zero] at this
      exact abs_nonpos_iff.1 this
    have := (hS x hx.1).1
    rw [hx0] at this
    simp [arithmeticInProof_14] at this
    omega
  case frames =>
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    intro x hx v hvImpl
    obtain ⟨I, b, h1, h2, h3⟩ := score c m x x₀ _ (by omega) algebraMapInProof_148 (hS x hx.1).1 (hS x hx.1).2 hx.2
      (hdiff x hx.1) v hvImpl
    refine ⟨I, b, h1, h2, lt_of_lt_of_le ?_ h3⟩
    rw [Real.log_rpow hm0]
    unfold towerFactorial
    have hH := logHeightBound_6 hm fun i => sqrtSqEqAbsSqrtLeSqrtLe (hS x₀ hx₀).1 i
    have hH0 : 0 ≤ ∑ j, Height.logHeight₁ (arithmeticInProof_106 m x₀ j) :=
      Finset.sum_nonneg fun j _ => Height.zero_le_logHeight₁ _
    have hClosedBallMembership : 0 ≤ Real.log (√(m : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hX : Real.log (√(m : ℝ) + 1) ≤ Real.log m / 2 + 3 / 4 := by
      calc Real.log (√(m : ℝ) + 1) ≤ Real.log (2 * √(m : ℝ)) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log m / 2 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt hm0.le]
        _ ≤ Real.log m / 2 + 3 / 4 := by linarith [Real.log_two_lt_d9]
    have hOneBound_51 : 40 ≤ ((g : ℝ) + 1) * δ := by
      have := (div_le_iff₀ hδ).1 hg
      nlinarith
    have hL : 4 + 4 * (G (g + 1) : ℝ) ≤ δ * Real.log m := by
      have := (div_le_iff₀ hδ).1 differentiableOnEqExp
      linarith
    have := addLtMul_8 hδ hLe_104 (Nat.cast_nonneg _) hL hOneBound_51 hH0 hH hClosedBallMembership hX
    push_cast
    norm_num at this ⊢
    linarith
  rw [Finset.card_image_of_injective _ (injectiveGt_26 c x₀)] at hT
  have hN1 : 1 ≤ (G g : ℝ) + g + 1 := by
    have := (Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)
    have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  have hN : 1 / ((G g : ℝ) + g + 1) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hδ).1 hg
    nlinarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
  calc _ ≤ _ := hT
    _ ≤ (G (G g + g) : ℝ) * (2 * (m : ℝ) ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left (powBoundInProof_1173 hm hN1 hN) (Nat.cast_nonneg _)
    _ = 2 * G (G g + g) * (m : ℝ) ^ (δ / 2) := by ring

end ValuationConditionExpMinCondition

open ValuationConditionExpMinCondition in
theorem fibreCount : ValuationConditionExpMinCondition := by
  intro G _ fibre aevalEqAlgebraMap count vertical score fieldEqCorollaries isIntegralEqMul δ hδ m hm S hS hdiff
  set a := (4 + 4 * (G (minInProof_8 δ + 1) : ℝ)) / min δ (1 / 4) with ha
  have hminImpl : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  have ha0 : 0 < a := by positivity
  have hcast : Real.exp a + ((6 * G (G (minInProof_8 δ) + minInProof_8 δ) + 6 : ℕ) : ℝ) ^ (2 / δ) ≤ m := by
    have h := (Nat.cast_le (α := ℝ)).2 hm
    unfold expMin at h
    push_cast at h
    have h1 := Nat.le_ceil (Real.exp a)
    have h2 := Nat.le_ceil (((6 * G (G (minInProof_8 δ) + minInProof_8 δ) + 6 : ℕ) : ℝ) ^ (2 / δ))
    push_cast at h1 h2 ⊢
    linarith
  have hMaxEqPowNonneg : 0 ≤ ((6 * G (G (minInProof_8 δ) + minInProof_8 δ) + 6 : ℕ) : ℝ) ^ (2 / δ) := by positivity
  have hexpImpl : Real.exp a ≤ m := by linarith
  have hm1 : (1 : ℝ) < m := lt_of_lt_of_le (Real.one_lt_exp_iff.2 ha0) hexpImpl
  have hm0 : 0 < (m : ℝ) := by linarith
  by_cases hLe_104 : δ ≤ 1 / 4
  · rw [min_eq_left hLe_104] at ha
    have differentiableOnEqExp : a ≤ Real.log m := by
      rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) hexpImpl
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp; positivity
    have hd : ∀ x ∈ S, ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ (m : ℝ) ^ (1 / 4 - δ) := fun x hx i =>
      rpowPosOfPosRpowMulNatCast hm0 (hdiff x hx x₀ hx₀ i)
    have hcover : S ⊆ Finset.univ.biUnion fun c => S.filter fun x => ∀ i, |x i| ≤ |x c| := by
      intro x hx
      obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨c, hx, fun i => hc i (Finset.mem_univ i)⟩
    have hcard : (S.card : ℝ) ≤ ∑ c : Fin 3, ((S.filter fun x => ∀ i, |x i| ≤ |x c|).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hK := powBoundInProof_1459 (m := (m : ℝ)) hδ (Nat.cast_nonneg (G (G (minInProof_8 δ) + minInProof_8 δ)))
      (by push_cast at hcast ⊢; linarith [Real.exp_pos a])
    calc (S.card : ℝ) ≤ ∑ c : Fin 3, ((S.filter fun x => ∀ i, |x i| ≤ |x c|).card : ℝ) := hcard
      _ ≤ ∑ _c : Fin 3, 2 * (G (G (minInProof_8 δ) + minInProof_8 δ) : ℝ) * (m : ℝ) ^ (δ / 2) :=
          Finset.sum_le_sum fun c _ => filterLeMul fibre aevalEqAlgebraMap count vertical score fieldEqCorollaries isIntegralEqMul hδ hLe_104
            (by exact_mod_cast hm1.le) (by rw [← ha]; exact differentiableOnEqExp) hS hx₀ hd c
      _ = 6 * (G (G (minInProof_8 δ) + minInProof_8 δ) : ℝ) * (m : ℝ) ^ (δ / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (m : ℝ) ^ δ := hK
  · push Not at hLe_104
    have honeImpl : S.card ≤ 1 := by
      refine Finset.card_le_one.2 fun x hx y hy => funext fun i => ?_
      have h0 : x i - y i = 0 := dEqZero_20 hm1 hLe_104 (hdiff x hx y hy i)
      omega
    calc (S.card : ℝ) ≤ 1 := by exact_mod_cast honeImpl
      _ ≤ (m : ℝ) ^ δ := Real.one_le_rpow hm1.le hδ.le

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
