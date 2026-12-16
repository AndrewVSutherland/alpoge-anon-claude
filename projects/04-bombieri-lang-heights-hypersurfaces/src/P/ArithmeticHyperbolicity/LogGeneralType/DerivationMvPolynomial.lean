import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HyperbolicCones.MvPolynomialIdentity

noncomputable section

open Metric Set Filter Topology MvPolynomial

namespace Arithmetic.Hyperbolic.Log.TaylorSeriesEqOnBallHPQTheory

def derivationMvPolynomial_12 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space R) :
    Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) :=
  ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) • pderiv l

theorem mvPolynomialIdentity_397 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space R)
    (P : MvPolynomial (Fin N) ℂ) :
    derivationMvPolynomial_12 σ c P = ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) * pderiv l P := by
  simp [derivationMvPolynomial_12]

theorem evalIdentity_299 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space R)
    (P : MvPolynomial (Fin N) ℂ) (z : Space N) :
    eval z (derivationMvPolynomial_12 σ c P) = evalLeUniv P z ⬝ᵥ sumEqRange σ z c := by
  simp only [mvPolynomialIdentity_397, map_sum, map_mul, eval_C, evalLeUniv, sumEqRange, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem evalIdentity_368 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Space R) (P : MvPolynomial (Fin N) ℂ) (z : Space N) :
    eval z (derivationMvPolynomial_12 σ c P) = ∑ i, c i * eval z (∑ j, σ i j * pderiv j P) := by
  simp only [mvPolynomialIdentity_397, map_sum, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem hasDerivAtGtMvPolynomial_2 {N : ℕ} {g : ℂ → Space N} {V : Space N} {t : ℂ} (hg : HasDerivAt g V t)
    (P : MvPolynomial (Fin N) ℂ) : HasDerivAt (fun s => eval (g s) P) (evalLeUniv P (g t) ⬝ᵥ V) t := by
  obtain ⟨L, hL, basisInProof_18⟩ := EvalContinuousLinearMapHasStrictTheory.evalGt_7 P (g t)
  have h := hL.hasFDerivAt.comp_hasDerivAt t hg
  rw [basisInProof_18] at h
  exact h

private theorem iteratedDerivEqEval_2 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space R)
    {g : ℂ → Space N} {U : Set ℂ} (hU : IsOpen U) (hg : ∀ t ∈ U, HasDerivAt g (sumEqRange σ (g t) c) t)
    (k : ℕ) : ∀ (P : MvPolynomial (Fin N) ℂ), ∀ t ∈ U,
      iteratedDeriv k (fun s => eval (g s) P) t = eval (g t) ((derivationMvPolynomial_12 σ c)^[k] P) := by
  induction k with
  | zero => intro P t _; simp
  | succ k ih =>
    intro P t ht
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (derivationMvPolynomial_12 σ c P) t ht]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [hU.mem_nhds ht] with s hs
    rw [(hasDerivAtGtMvPolynomial_2 (hg s hs) P).deriv, evalIdentity_299]

private theorem evalEqZero_201 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space R)
    {g : ℂ → Space N} (hg : ∀ t ∈ ball (0 : ℂ) 3, HasDerivAt g (sumEqRange σ (g t) c) t)
    (P : MvPolynomial (Fin N) ℂ) {a b : ℂ} {r : ℝ} (hsub : ball a r ⊆ ball 0 3) (hb : b ∈ ball a r)
    (h : ∀ k, eval (g a) ((derivationMvPolynomial_12 σ c)^[k] P) = 0) : eval (g b) P = 0 := by
  have ha : a ∈ ball (0 : ℂ) 3 := hsub (mem_ball_self (pos_of_mem_ball hb))
  have hd : DifferentiableOn ℂ (fun s => eval (g s) P) (ball a r) := fun s hs =>
    (hasDerivAtGtMvPolynomial_2 (hg s (hsub hs)) P).differentiableAt.differentiableWithinAt
  rw [← Complex.taylorSeries_eq_on_ball' hb hd]
  simp [iteratedDerivEqEval_2 σ c isOpen_ball hg _ P a ha, h]

private theorem valueEqZero_1008 (hC : ConeIsCompactCondition) {N n : ℕ} (C : Cone N n) {P : MvPolynomial (Fin N) ℂ}
    (hP : ∀ z ∈ C.pts, eval z P = 0) {z : Space N} (hz : z ∈ C.pts) {V : Space N} (hV : C.EqnCondition z V) :
    evalLeUniv P z ⬝ᵥ V = 0 := by
  obtain ⟨evalEqNatDegree, ⟨V₀, hframe⟩, hspanImpl, hparImpl, -⟩ := (hC N n C).2.2 z hz
  obtain ⟨L, hL, basisInProof_18⟩ := EvalContinuousLinearMapHasStrictTheory.evalGt_7 P z
  obtain ⟨χ, hχ, matrixInProof_954, logHeightLeFinrank⟩ := hparImpl V₀ hframe
  have hValueEqZero_20 : χ 0 = z := by simpa [spaceInProof] using congrFun matrixInProof_954 0
  have hkerImpl : ∀ a, L ((Fin.cons z V₀ : Fin (n + 1) → Space N) a) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · have h1 : HasDerivAt (fun s : ℂ => s • z) z 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
      have hd : HasDerivAt (fun s : ℂ => eval (s • z) P) (L z) 1 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℂ) h1 (by simp)
      have hzeroImpl : (fun s : ℂ => eval (s • z) P) =ᶠ[𝓝 1] fun _ => 0 := by
        filter_upwards [eventually_ne_nhds one_ne_zero] with s hs
        exact hP _ (evalEqNatDegree s hs).1
      simpa using hd.unique ((hasDerivAt_const (1 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hzeroImpl)
    · have hj : fderiv ℂ χ 0 (tendstoGtAtTop_3 j) = V₀ j := by simpa [spaceInProof] using congrFun matrixInProof_954 j.succ
      have h1 : HasDerivAt (fun s : ℂ => s • (tendstoGtAtTop_3 j : Space n)) (tendstoGtAtTop_3 j) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (tendstoGtAtTop_3 j : Space n)
      have h2 : HasDerivAt (fun s : ℂ => χ (s • tendstoGtAtTop_3 j)) (fderiv ℂ χ 0 (tendstoGtAtTop_3 j)) 0 :=
        hχ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h1 (by simp)
      have hd : HasDerivAt (fun s : ℂ => eval (χ (s    • tendstoGtAtTop_3 j)) P) (L (fderiv ℂ χ 0 (tendstoGtAtTop_3 j))) 0 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)   h2 (by simp [hValueEqZero_20])
      have ht : Tendsto (fun s : ℂ => s • (tendstoGtAtTop_3 j : Space n)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun s : ℂ => s • (tendstoGtAtTop_3 j : Space n) := continuous_id.smul continuous_const
        simpa using hc.tendsto 0
      have hzeroImpl : (fun s : ℂ => eval (χ (s • tendstoGtAtTop_3 j)) P) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ht.eventually logHeightLeFinrank] with s hs
        exact hP _ hs.1
      have := hd.unique ((hasDerivAt_const (0 : ℂ) (0  : ℂ)).congr_of_eventuallyEq hzeroImpl)
      simpa [hj] using this
  have hle : Submodule.span ℂ (Set.range (Fin.cons z V₀ : Fin (n + 1) → Space N)) ≤
      LinearMap.ker (L : Space N →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hkerImpl a
  rw [← basisInProof_18]
  exact hle (hspanImpl _ hframe V hV)

private theorem evalEqZero_199 (hC : ConeIsCompactCondition) {N n : ℕ} (C : Pair N n) (c : Space C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : ∀ z ∈ C.pts, eval z P = 0) :
    ∀ z ∈ C.pts, eval z (derivationMvPolynomial_12 C.field c P) = 0 := fun z hz => by
  rw [evalIdentity_299]
  exact valueEqZero_1008 hC C.toCone hP hz ((C.fibre z hz).1 c)

private theorem ptsEqZero (hC : ConeIsCompactCondition) {N n : ℕ} (C : Pair N n) (c : Space C.R) (k : ℕ) :
    ∀ {P : MvPolynomial (Fin N) ℂ}, (∀ z ∈ C.pts, eval z P = 0) →
      ∀ z ∈ C.pts, eval z ((derivationMvPolynomial_12 C.field c)^[k] P) = 0 := by
  induction k with
  | zero => intro P hP; simpa using hP
  | succ k ih =>
    intro P hP
    rw [Function.iterate_succ_apply]
    exact ih (evalEqZero_199 hC C c hP)

theorem insertMembership (hC : ConeIsCompactCondition) {N n : ℕ} (C : Pair N n) (c : Space C.R) (g : ℂ → Space N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (sumEqRange C.field (g t) c) t) (h0 : g 0 ∈ C.pts) :
    g 1 ∈ insert 0 C.pts := by
  by_cases h1 : g 1 = 0
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, fun j => ?_⟩)
  have hmem : (1 : ℂ) ∈ ball (0 : ℂ) 3 := by rw [mem_ball, dist_zero_right, norm_one]; norm_num
  exact evalEqZero_201 C.field c hg _ subset_rfl hmem fun k =>
    ptsEqZero hC C c k (fun z hz => hz.2 j) _ h0

private def mvPolynomialInProof_782 {N n : ℕ} (C : Pair N n) : Set (MvPolynomial (Fin N) ℂ) :=
  {P | ∃ Q ∈ Ideal.span (Set.range C.boundaryFrom), ∀ z ∈ C.pts, eval z P = eval z Q}

private theorem qMemMvPolynomial {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.boundaryFrom)) : Q ∈ mvPolynomialInProof_782 C :=
  ⟨Q, hQ, fun _ _ => rfl⟩

private theorem mvPolynomialMembership_69 {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ mvPolynomialInProof_782 C) (h : ∀ z ∈ C.pts, eval z P' = eval z P) : P' ∈ mvPolynomialInProof_782 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨Q, hQ, fun z hz => (h z hz).trans (hPQ z hz)⟩

private theorem addMemMvPolynomial {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ mvPolynomialInProof_782 C) (hP' : P' ∈ mvPolynomialInProof_782 C) : P + P' ∈ mvPolynomialInProof_782 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  obtain ⟨Q', hQ', hPQ'⟩ := hP'
  exact ⟨Q + Q', add_mem hQ hQ', fun z hz => by simp [hPQ z hz, hPQ' z hz]⟩

private theorem mulMemMvPolynomial_5 {N n : ℕ} {C : Pair N n} (A : MvPolynomial (Fin N) ℂ)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ mvPolynomialInProof_782 C) : A * P ∈ mvPolynomialInProof_782 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨A * Q, Ideal.mul_mem_left _ A hQ, fun z hz => by simp [hPQ z hz]⟩

private theorem fieldMemMvPolynomial {N n : ℕ} (C : Pair N n) (c : Space C.R) (l : Fin C.s) :
    derivationMvPolynomial_12 C.field c (C.boundaryFrom l) ∈ mvPolynomialInProof_782 C := by
  choose A hA using fun i => C.comapBound i l
  refine mvPolynomialMembership_69 (P := ∑ i, MvPolynomial.C (c i) * ∑ l', A i l' * C.boundaryFrom l')
    (qMemMvPolynomial (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.sum_mem _ fun l' _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l', rfl⟩)))) fun z hz => ?_
  rw [evalIdentity_368, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA i z hz, map_mul, eval_C]

private theorem fieldMemMvPolynomial_3 {N n : ℕ} (C : Pair N n) (c : Space C.R)
    {Q : MvPolynomial (Fin N) ℂ} (hQ : Q ∈ Ideal.span (Set.range C.boundaryFrom)) :
    derivationMvPolynomial_12 C.field c Q ∈ mvPolynomialInProof_782 C := by
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact fieldMemMvPolynomial C c l
  | zero => simpa using qMemMvPolynomial (Ideal.zero_mem _)
  | add x y _ _ hx hy => simpa using addMemMvPolynomial hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact addMemMvPolynomial (mulMemMvPolynomial_5 a ih)
      (qMemMvPolynomial (Ideal.mul_mem_right _ _ hx))

private theorem fieldMemMvPolynomial_2 {N n : ℕ} (hC : ConeIsCompactCondition) (C : Pair N n) (c : Space C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ mvPolynomialInProof_782 C) : derivationMvPolynomial_12 C.field c P ∈ mvPolynomialInProof_782 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  have hsplit : derivationMvPolynomial_12 C.field c P = derivationMvPolynomial_12 C.field c (P - Q) + derivationMvPolynomial_12 C.field c Q := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  refine addMemMvPolynomial (mvPolynomialMembership_69 (qMemMvPolynomial (Ideal.zero_mem _))
    fun z hz => ?_) (fieldMemMvPolynomial_3 C c hQ)
  rw [evalEqZero_199 hC C c (fun w hw => by simp [hPQ w hw]) z hz, map_zero]

private theorem evalEqZero_113 {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.boundaryFrom)) {z : Space N} (hz : ∀ l, eval z (C.boundaryFrom l) = 0) : eval z Q = 0 := by
  have hle : Ideal.span (Set.range C.boundaryFrom) ≤ RingHom.ker (eval z) := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hz l
  exact hle hQ

theorem insertMembership_3 (hC : ConeIsCompactCondition) {N n : ℕ} (C : Pair N n) (c : Space C.R) (g : ℂ → Space N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (sumEqRange C.field (g t) c) t) (h0 : g 0 ∈ C.valuationBound_6) :
    g 1 ∈ insert 0 C.valuationBound_6 := by
  rcases Set.mem_insert_iff.mp (insertMembership hC C c g hg h0.1) with h1 | h1
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, ?_⟩)
  by_contra hb
  simp only [not_exists, ne_eq, not_not] at hb
  obtain ⟨l, hl⟩ := h0.2
  apply hl
  have hsub : ball (1 : ℂ) 2 ⊆ ball 0 3 := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht
    rw [mem_ball, dist_zero_right]
    have := norm_sub_norm_le t 1
    rw [norm_one] at this
    linarith
  have hmem : (0 : ℂ) ∈ ball (1 : ℂ) 2 := by rw [mem_ball, dist_comm, dist_zero_right, norm_one]; norm_num
  have hiterImpl : ∀ k, (derivationMvPolynomial_12 C.field c)^[k] (C.boundaryFrom l) ∈ mvPolynomialInProof_782 C := by
    intro k
    induction k with
    | zero => exact qMemMvPolynomial (Ideal.subset_span ⟨l, rfl⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact fieldMemMvPolynomial_2 hC C c ih
  refine evalEqZero_201 C.field c hg (C.boundaryFrom l) hsub hmem fun k => ?_
  obtain ⟨Q, hQ, hPQ⟩ := hiterImpl k
  rw [hPQ _ h1, evalEqZero_113 hQ hb]

end Arithmetic.Hyperbolic.Log.TaylorSeriesEqOnBallHPQTheory
