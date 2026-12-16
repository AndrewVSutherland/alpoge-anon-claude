import P.ArithmeticHyperbolicity.FrameWeightBounds.Finrank
import P.ArithmeticHyperbolicity.FrameWeightBounds.ExpBound

noncomputable section

open Metric

namespace Arithmetic.Hyperbolic.Log.ConjTransposeSuccInjTheory

open Arithmetic.Hyperbolic.StarEvalTheory Arithmetic.Hyperbolic.Log.ConjTransposeValueTheory

variable {N n R P : ℕ}

private theorem detIdentityEqStar (v : Space n) : detIdentity v = (star v ⬝ᵥ v).re := by
  simp only [detIdentity, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem starEqDetIdentity_2 (v : Space N) : star v ⬝ᵥ v = (detIdentity v : ℂ) := by
  simp only [detIdentity, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

theorem detIdentityEqDistBound (M : Matrix (Fin n) (Fin n) ℂ) (w : Space n) :
    detIdentity (M.mulVec w) = distBound_4 (M.conjTranspose * M) w := by
  rw [detIdentityEqStar, distBound_4, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

theorem distBoundIdentity_3 (s : Matrix (Fin R) (Fin n) ℂ) (h : Matrix (Fin R) (Fin R) ℂ)
    (w : Space n) : distBound_4 (s.conjTranspose * h * s) w = distBound_4 h (s.mulVec w) := by
  simp only [distBound_4]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) s.conjTranspose,
    ← Matrix.star_mulVec]

private theorem starIdentity_28 (y V : Space N) (l : Fin N) :
    spaceInProof_3 y l ⬝ᵥ V = V l - y l * ((star y ⬝ᵥ V) / (detIdentity y : ℂ)) := by
  simp only [spaceInProof_3, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem valueEqZero_721 {y : Space N} (hy : y ≠ 0) (l : Fin N) : spaceInProof_3 y l ⬝ᵥ y = 0 := by
  have hm : (detIdentity y : ℂ) ≠ 0 := by exact_mod_cast (arithmeticPos_2 hy).ne'
  rw [starIdentity_28, starEqDetIdentity_2, div_self hm, mul_one, sub_self]

private theorem detIdentityIdentity_16 {y : Space N} (hy : y ≠ 0) (V : Space N) :
    measurableEqCons y V = (∑ l, ‖spaceInProof_3 y l ⬝ᵥ V‖ ^ 2) / detIdentity y := by
  have hm := arithmeticPos_2 hy
  have hmcImpl : (detIdentity y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ((∑ l, ‖spaceInProof_3 y l ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) =
      (detIdentity V : ℂ) - (‖star y ⬝ᵥ V‖ ^ 2 : ℝ) / (detIdentity y : ℂ) := by
    rw [← starEqDetIdentity_2 V]
    push_cast
    simp_rw [starIdentity_28, ← Complex.conj_mul', map_sub, map_mul, map_div₀, Complex.conj_ofReal]
    set p := star y ⬝ᵥ V
    have hp : ∑ l, starRingEnd ℂ (y l) * V l = p := rfl
    have hp' : ∑ l, starRingEnd ℂ (V l) * y l = starRingEnd ℂ p := by
      simp [p, dotProduct, map_sum, mul_comm]
    have hy2 : ∑ l, starRingEnd ℂ (y l) * y l = (detIdentity y : ℂ) := starEqDetIdentity_2 y
    have e1 : ∀ l, (starRingEnd ℂ (V l) - starRingEnd ℂ (y l) * (starRingEnd ℂ p / (detIdentity y : ℂ))) *
        (V l - y l * (p / (detIdentity y : ℂ))) = starRingEnd ℂ (V l) * V l
          - (starRingEnd ℂ p / (detIdentity y : ℂ)) * (starRingEnd ℂ (y l) * V l)
          - (p / (detIdentity y : ℂ)) * (starRingEnd ℂ (V l) * y l)
          + (starRingEnd ℂ p / (detIdentity y : ℂ)) * (p / (detIdentity y : ℂ)) * (starRingEnd ℂ (y l) * y l) := fun l => by ring
    simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hp', hy2]
    have hsvImpl : ∑ l, starRingEnd ℂ (V l) * V l = star V ⬝ᵥ V := rfl
    rw [hsvImpl]
    field_simp
    ring
  have keyImpl : (∑ l, ‖spaceInProof_3 y l ⬝ᵥ V‖ ^ 2 : ℝ) = detIdentity V - ‖star y ⬝ᵥ V‖ ^ 2 / detIdentity y := by
    exact_mod_cast key
  rw [keyImpl, measurableEqCons]
  field_simp

theorem sumIdentity_156 {K : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N) (u : Fin K → ℂ)
    (b : Fin K → Space R) : sumEqRange σ y (∑ a, u a • b a) = ∑ a, u a • sumEqRange σ y (b a) := by
  funext l
  simp only [sumEqRange, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

theorem singleEqMvPolynomial_2 (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N) (i : Fin R) :
    sumEqRange σ y (Pi.single i 1) = fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [sumEqRange, Pi.single_apply]

theorem linearIndependentInProof_2 {k m : ℕ} {v : Fin k → Space m} {L : Fin k → Space m}
    (h : ∀ a b, L a ⬝ᵥ v b = if a = b then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun w => L a ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem linearIndependentInProof_37 {C : Pair N n} {T : ℝ} {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R}
    {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.BijectiveOfRealCondition (X z) (c z) :=
  ⟨(hX.1 z hz).1, linearIndependentInProof_2 (hX.1 z hz).2⟩

theorem mvPolynomialEqValue (hPL : PairPtsCondition) {C : Pair N n} {T : ℝ} {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R}
    {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (i : Fin C.R) : ∃ a₀ : ℂ, (fun a => MvPolynomial.eval (X z) (C.value i a)) =
      a₀ • C.finrankEqLogHeight (X z) (c z) 0 + ∑ k, imLmEqReLm C.value L X z i k • sumEqRange C.value (X z) (c z k) ∧
      (fun l => MvPolynomial.eval (X z) (C.field i l)) =
      a₀ • X z + ∑ k, imLmEqReLm C.value L X z i k • sumEqRange C.field (X z) (c z k) := by
  have hSpanGtWithLp := (hX.1 z hz).2
  obtain ⟨a₀, a, hvImpl, hf⟩ := ((hPL N n C (X z) (hX.1 z hz).1).2.1 (c z) (linearIndependentInProof_37 hX hz)).1
    (Pi.single i 1)
  have ha : ∀ k, a k = imLmEqReLm C.value L X z i k := by
    intro k
    have h1 := congrArg (fun v => L z k.succ ⬝ᵥ v) hvImpl
    have h2 : ∀ j, L z k.succ ⬝ᵥ sumEqRange C.value (X z) (c z j) = if k = j then 1 else 0 := fun j => by
      simpa [Pair.finrankEqLogHeight, Fin.succ_inj] using hSpanGtWithLp k.succ j.succ
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, h2, hSpanGtWithLp k.succ 0, singleEqMvPolynomial_2] at h1
    simpa [imLmEqReLm, Fin.succ_ne_zero] using h1.symm
  refine ⟨a₀, ?_, ?_⟩
  · rw [← singleEqMvPolynomial_2, hvImpl]
    simp only [ha]
  · rw [← singleEqMvPolynomial_2, hf]
    simp only [ha]

theorem mvPolynomialEqValue_3 (hPL : PairPtsCondition) {C : Pair N n} {T : ℝ} {X : ℂ → Space N}
    {c : ℂ → Fin n → Space C.R} {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ζ : Space N} (hζ : ζ ⬝ᵥ X z = 0) :
    (fun i => ζ ⬝ᵥ fun l => MvPolynomial.eval (X z) (C.field i l)) =
      (imLmEqReLm C.value L X z).mulVec fun k => ζ ⬝ᵥ sumEqRange C.field (X z) (c z k) := by
  funext i
  obtain ⟨a₀, -, hf⟩ := mvPolynomialEqValue hPL hX hz i
  show _ = ∑ k, imLmEqReLm C.value L X z i k * (ζ ⬝ᵥ sumEqRange C.field (X z) (c z k))
  rw [hf, dotProduct_add, dotProduct_smul, hζ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem mvPolynomialEqValue_2 (hPL : PairPtsCondition) {C : Pair N n} {T : ℝ} {X : ℂ → Space N}
    {c : ℂ → Fin n → Space C.R} {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : Space C.P}
    (hξ : (ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.euler a)) = 0) :
    (fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.value i a)) =
      (imLmEqReLm C.value L X z).mulVec fun k => ξ ⬝ᵥ sumEqRange C.value (X z) (c z k) := by
  funext i
  obtain ⟨a₀, hvImpl, -⟩ := mvPolynomialEqValue hPL hX hz i
  show _ = ∑ k, imLmEqReLm C.value L X z i k * (ξ ⬝ᵥ sumEqRange C.value (X z) (c z k))
  have h0 : C.finrankEqLogHeight (X z) (c z) 0 = fun a => MvPolynomial.eval (X z) (C.euler a) := rfl
  rw [hvImpl, dotProduct_add, dotProduct_smul, h0, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem fieldEqMatrix {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space C.R) (z : ℂ)
    (y ζ : Space N) : (fun j => ζ ⬝ᵥ sumEqRange C.field y (finrankInProof_2 U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ζ ⬝ᵥ sumEqRange C.field y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ζ ⬝ᵥ sumEqRange C.field y (c z a))
  simp only [finrankInProof_2, sumIdentity_156, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem fieldEqDetIdentity {C : Pair N n} {X : ℂ → Space N} {z : ℂ} (hClosedBallMembership : X z ≠ 0)
    (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space C.R) :
    ∑ j, measurableEqCons (X z) (sumEqRange C.field (X z) (finrankInProof_2 U c z j)) =
      (∑ l, detIdentity ((Matrix.of (U z)).mulVec fun a => spaceInProof_3 (X z) l ⬝ᵥ sumEqRange C.field (X z) (c z a))) /
        detIdentity (X z) := by
  simp_rw [detIdentityIdentity_16 hClosedBallMembership, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← fieldEqMatrix]
  rfl

private theorem distBoundIdentity_16 (hPL : PairPtsCondition) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R}
    {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (l : Fin N) :
    distBound_4 (Matrix.of (valueConjTranspose C.value h L X z)) (fun a => spaceInProof_3 (X z) l ⬝ᵥ sumEqRange C.field (X z) (c z a)) =
      distBound_4 (ConjTransposeContDiffTheory.matrixInProof_115 h (X z)) fun i => spaceInProof_3 (X z) l ⬝ᵥ fun k =>
        MvPolynomial.eval (X z) (C.field i k) := by
  rw [mvPolynomialEqValue_3 hPL hX hz (valueEqZero_721 (hX.1 z hz).1.1 l)]
  exact distBoundIdentity_3 _ _ _

theorem detIdentityLeField (hPL : PairPtsCondition) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R} {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, detIdentity (X z) ^ β * distBound_4 (Matrix.of (valueConjTranspose C.value h L X z)) w ≤
      detIdentity ((Matrix.of (U z)).mulVec w)) :
    detIdentity (X z) ^ β * expBound C.field h (X z) ≤ ∑ j, measurableEqCons (X z) (sumEqRange C.field (X z) (finrankInProof_2 U c z j)) := by
  have hClosedBallMembership := (hX.1 z hz).1.1
  rw [fieldEqDetIdentity hClosedBallMembership, expBound, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (arithmeticPos_2 hClosedBallMembership).le
  rw [← distBoundIdentity_16 hPL h hX hz l]
  exact hle _

theorem fieldEqExpBound (hPL : PairPtsCondition) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R} {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hSphereMembership_3 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (valueConjTranspose C.value h L X z)) :
    ∑ j, measurableEqCons (X z) (sumEqRange C.field (X z) (finrankInProof_2 U c z j)) = expBound C.field h (X z) := by
  rw [fieldEqDetIdentity (hX.1 z hz).1.1, expBound]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [detIdentityEqDistBound, hSphereMembership_3, distBoundIdentity_16 hPL h hX hz l]

end Arithmetic.Hyperbolic.Log.ConjTransposeSuccInjTheory
