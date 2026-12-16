import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace natDegreeInProof_4

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem isIntegralAdjoin_59 (j : K →ₐ[k] k⸨X⸩) {φ f : K} (hφ : (j φ).order < 0)
    (hf : ValuationSubringAlgebraMapCondition j f) : IsIntegral (Algebra.adjoin k {φ}) f := by
  have hmem : f ∈
      (integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {φ})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    exact hf V.1 (fun a => V.2 (Or.inl ⟨a, rfl⟩)) ⟨φ, V.2 (Or.inr rfl), hφ⟩
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

def existsMvPolynomialAeval (j : K →ₐ[k] k⸨X⸩) : Subalgebra k K where
  carrier := {f | ValuationSubringAlgebraMapCondition j f}
  mul_mem' ha hb P h1 h2 := P.mul_mem _ _ (ha P h1 h2) (hb P h1 h2)
  add_mem' ha hb P h1 h2 := P.add_mem _ _ (ha P h1 h2) (hb P h1 h2)
  algebraMap_mem' a _ h1 _ := h1 a

theorem iffIff_11 {j : K →ₐ[k] k⸨X⸩} {f : K} : f ∈ existsMvPolynomialAeval j ↔ ValuationSubringAlgebraMapCondition j f := Iff.rfl

theorem algebraMapNotMem {j : K →ₐ[k] k⸨X⸩} {φ : K} (hφ : (j φ).order < 0) :
    φ ∉ (algebraMap k K).range := by
  rintro ⟨a, rfl⟩
  rw [AlgHom.commutes] at hφ
  have h : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
    exact LaurentSeries.algebraMap_apply (K := k) a
  by_cases ha : a = 0
  · simp [ha] at hφ
  · rw [h, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

theorem pNeAeval_3 [CharZero k] (e : DegreeMvPolynomialCondition) (j : K →ₐ[k] k⸨X⸩) {g : ℕ}
    (hK : AlgebraMapRangeCondition k K g) {φ c : K} (hφ : (j φ).order < 0) (hahnSeries_11 : ValuationSubringAlgebraMapCondition j φ) (hc : c ≠ 0)
    (hcoImpl : ValuationSubringAlgebraMapCondition j c) : ∃ P : k[X], P ≠ 0 ∧ ∃ q : K, ValuationSubringAlgebraMapCondition j q ∧ aeval φ P = c * q := by
  obtain ⟨htrImpl, hfd, -⟩ := hK.2 φ (algebraMapNotMem hφ)
  obtain ⟨-, -, hint, -, -⟩ := e.closure k K φ htrImpl hfd
  obtain ⟨r, hr, hr0, m, hm, hMLeR_2⟩ := hint c⁻¹
  set n := m.natDegree
  have h1 : ∑ i ∈ Finset.range (n + 1), (m.coeff i : K) * (r * c⁻¹) ^ i = 0 := by
    rw [← hMLeR_2, eval₂_eq_sum_range]; rfl
  have key : ∀ i < n, (m.coeff i : K) * (r * c⁻¹) ^ i * c ^ n =
      c * ((m.coeff i : K) * r ^ i * c ^ (n - 1 - i)) := by
    intro i hi
    have : c ^ n = c ^ i * c * c ^ (n - 1 - i) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [this, mul_pow, inv_pow]; field_simp
  have last : (m.coeff n : K) * (r * c⁻¹) ^ n * c ^ n = r ^ n := by
    rw [hm.coeff_natDegree, OneMemClass.coe_one, mul_pow, inv_pow]; field_simp
  have h2 : r ^ n = c * -∑ i ∈ Finset.range n, (m.coeff i : K) * r ^ i * c ^ (n - 1 - i) := by
    have h3 := congrArg (· * c ^ n) h1
    simp only [Finset.sum_range_succ, add_mul, Finset.sum_mul, zero_mul] at h3
    rw [last, Finset.sum_congr rfl (fun i hi => key i (Finset.mem_range.1 hi)),
      ← Finset.mul_sum] at h3
    linear_combination h3
  have hA : Algebra.adjoin k {φ} ≤ existsMvPolynomialAeval j := Algebra.adjoin_le (Set.singleton_subset_iff.2 hahnSeries_11)
  refine ?_
  obtain ⟨P0, hP0⟩ := (AlgHom.mem_range _).1 (show r ∈ (aeval (R := k) φ).range by
    rwa [← Algebra.adjoin_singleton_eq_range_aeval])
  refine ⟨P0 ^ n, ?_, _, ?_, by rw [map_pow, hP0, h2]⟩
  · intro h
    apply hr0
    rw [← hP0, pow_eq_zero_iff'.1 h |>.1, map_zero]
  · refine (iffIff_11).1 (Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ => ?_))
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hA (m.coeff i).2) ?_) ?_
    · exact Subalgebra.pow_mem _ (hA hr) _
    · exact Subalgebra.pow_mem _ hcoImpl _


theorem subsetAdjoinMem_6 (j : K →ₐ[k] k⸨X⸩) {f : K} (hf : ValuationSubringAlgebraMapCondition j f) : j f ∈ regularOff j :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

def powerSeriesExpand (j : K →ₐ[k] k⸨X⸩) : existsMvPolynomialAeval j →ₐ[k] regularOff j :=
  (j.comp (existsMvPolynomialAeval j).val).codRestrict (regularOff j) fun f => subsetAdjoinMem_6 j f.2

def pull (j : K →ₐ[k] k⸨X⸩) (χ : regularOff j →+* ℂ) : existsMvPolynomialAeval j →+* ℂ :=
  χ.comp (powerSeriesExpand j).toRingHom

theorem pullEqPow (j : K →ₐ[k] k⸨X⸩) (χ : regularOff j →+* ℂ) {f : K} (hf : f ∈ existsMvPolynomialAeval j) :
    pull j χ ⟨f, hf⟩ = χ ⟨j f, subsetAdjoinMem_6 j hf⟩ := rfl

theorem pullIdentity_9 (j : K →ₐ[k] k⸨X⸩) {σ : k →+* ℂ} (χ : regularOff j →+* ℂ)
    (hχ : χ.comp (algebraMap k (regularOff j)) = σ) :
    (pull j χ).comp (algebraMap k (existsMvPolynomialAeval j)) = σ := by
  rw [← hχ]
  ext a
  simp only [pull, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

theorem mvPolynomialIdentity_35 {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k B) = σ) (b : B) (P : k[X]) :
    ε (aeval b P) = (P.map σ).eval (ε b) := by
  rw [aeval_def, hom_eval₂, hε, eval_map]

theorem evalEqZero_104 {j : K →ₐ[k] k⸨X⸩} (ε : existsMvPolynomialAeval j →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k (existsMvPolynomialAeval j)) = σ) {φ c q : K} (hahnSeries_11 : φ ∈ existsMvPolynomialAeval j) (hcoImpl : c ∈ existsMvPolynomialAeval j)
    (hQMembership_3 : q ∈ existsMvPolynomialAeval j) {P : k[X]} (hP : aeval φ P = c * q) (h : ε ⟨c, hcoImpl⟩ = 0) :
    (P.map σ).eval (ε ⟨φ, hahnSeries_11⟩) = 0 := by
  have e : aeval (⟨φ, hahnSeries_11⟩ : existsMvPolynomialAeval j) P = ⟨c, hcoImpl⟩ * ⟨q, hQMembership_3⟩ := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, ← hP]
    exact Polynomial.aeval_subalgebra_coe P (existsMvPolynomialAeval j) ⟨φ, hahnSeries_11⟩
  rw [← mvPolynomialIdentity_35 ε hε, e, map_mul, h, zero_mul]

theorem laurentSeriesEqOne_2 :
    LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  ext n
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 (HahnSeries.single (1 : ℤ) (1 : k)) n
  simp only [Function.iterate_one] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn; simp
  · have : n + 1 ≠ 1 := by omega
    simp [this, hn]

theorem aevalIdentity_499 (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 y0Impl f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : y0Impl ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * y0Impl) :
    D f * (2 * y0Impl * aeval x0 s ^ 2) = 2 * y0Impl * ((aeval x0 (derivative p) +
      aeval x0 (derivative q) * y0Impl) * aeval x0 s - (aeval x0 p + aeval x0 q * y0Impl) *
        aeval x0 (derivative s)) + aeval x0 q * aeval x0 (derivative G) * aeval x0 s := by
  have h1 := congrArg D hf
  have h2 := congrArg D hy
  simp only [Derivation.leibniz, Derivation.map_add, Derivation.map_aeval, hx, smul_eq_mul,
    mul_one] at h1
  simp only [Derivation.leibniz_pow, Derivation.map_aeval, hx, smul_eq_mul, nsmul_eq_mul,
    mul_one] at h2
  linear_combination (2 * y0Impl * aeval x0 s) * h1 + (aeval x0 q * aeval x0 s) * h2 -
    (2 * y0Impl * aeval x0 (derivative s)) * hf

section Eval
variable {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ} {c x : K} (hc : c ∈ B) (hcx : c * x ∈ B)

theorem addGtAlgebraMap (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) :
    c ^ N * aeval x r = ∑ i ∈ Finset.range (N + 1),
      algebraMap k K (r.coeff i) * (c * x) ^ i * c ^ (N - i) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Algebra.smul_def, mul_pow, ← pow_sub_mul_pow c hi']
  ring

include hc hcx in
theorem aevalMembership_2 (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) : c ^ N * aeval x r ∈ B := by
  rw [addGtAlgebraMap r hN]
  exact B.sum_mem fun i _ =>
    B.mul_mem (B.mul_mem (B.algebraMap_mem _) (B.pow_mem hcx _)) (B.pow_mem hc _)

theorem aevalMembershipEqEval (hε : ε.comp (algebraMap k B) = σ) (r : k[X]) {N : ℕ}
    (hN : r.natDegree ≤ N) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    ε ⟨_, aevalMembership_2 hc hcx r hN⟩ =
      ε ⟨c, hc⟩ ^ N * (r.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have he : (⟨_, aevalMembership_2 hc hcx r hN⟩ : B) = ∑ i ∈ Finset.range (N + 1),
      algebraMap k B (r.coeff i) * (⟨_, hcx⟩ : B) ^ i * (⟨c, hc⟩ : B) ^ (N - i) := by
    apply Subtype.ext
    simp [addGtAlgebraMap r hN]
  have hσ : ∀ a, ε (algebraMap k B a) = σ a := fun a => by rw [← hε]; rfl
  rw [he, eval_map, eval₂_eq_sum_range' σ (Nat.lt_succ_of_le hN), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_mul, map_pow, map_pow, hσ, div_pow, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hi']
  field_simp

include hc hcx in
theorem evalIdentity_395 (hε : ε.comp (algebraMap k B) = σ) {y : K} (hcyImpl : c * y ∈ B) {f : K}
    (hf : f ∈ B) {s p q : k[X]} (hfr : f * aeval x s = aeval x p + aeval x q * y)
    (h0 : ε ⟨c, hc⟩ ≠ 0) (hs : (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) ≠ 0) :
    ε ⟨f, hf⟩ = ((p.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) +
      (q.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) * (ε ⟨_, hcyImpl⟩ / ε ⟨c, hc⟩)) /
        (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  set N := max s.natDegree (max p.natDegree q.natDegree)
  have hsN : s.natDegree ≤ N := le_max_left _ _
  have coprimeCard : p.natDegree ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNatDegreeBound : q.natDegree ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have key : (⟨_, aevalMembership_2 hc hcx s hsN⟩ : B) * ⟨f, hf⟩ * ⟨c, hc⟩ =
      ⟨c, hc⟩ * ⟨_, aevalMembership_2 hc hcx p coprimeCard⟩ +
        ⟨_, aevalMembership_2 hc hcx q hNatDegreeBound⟩ * ⟨_, hcyImpl⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    linear_combination (c ^ N * c) * hfr
  have h := congrArg ε key
  simp only [map_mul, map_add] at h
  rw [aevalMembershipEqEval ε hc hcx hε s hsN h0, aevalMembershipEqEval ε hc hcx hε p coprimeCard h0,
    aevalMembershipEqEval ε hc hcx hε q hNatDegreeBound h0] at h
  have hC : ε ⟨c, hc⟩ ^ N ≠ 0 := pow_ne_zero _ h0
  have hY : ε ⟨_, hcyImpl⟩ = ε ⟨c, hc⟩ * (ε ⟨_, hcyImpl⟩ / ε ⟨c, hc⟩) := (mul_div_cancel₀ _ h0).symm
  rw [hY] at h
  rw [eq_div_iff hs]
  apply mul_left_cancel₀ (mul_ne_zero hC h0)
  linear_combination h

include hc hcx in
theorem evalRingHomIdentity_4 (hε : ε.comp (algebraMap k B) = σ) {y : K} (hcyImpl : c * y ∈ B) {G : k[X]}
    (hy : y ^ 2 = aeval x G) (hG : 2 ≤ G.natDegree) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    (ε ⟨_, hcyImpl⟩ / ε ⟨c, hc⟩) ^ 2 = (G.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have key : (⟨_, aevalMembership_2 hc hcx G le_rfl⟩ : B) =
      ⟨_, hcyImpl⟩ ^ 2 * ⟨c, hc⟩ ^ (G.natDegree - 2) := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← hy]
    rw [← pow_sub_mul_pow c hG]
    ring
  have h := congrArg ε key
  rw [aevalMembershipEqEval ε hc hcx hε G le_rfl h0, map_mul, map_pow, map_pow] at h
  apply mul_left_cancel₀ (pow_ne_zero G.natDegree h0)
  rw [h, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hG, div_pow]
  field_simp

end Eval

section pullInProof_28

def mvPolynomialPolynomial_2 (i : Fin 4) (k : ℤ) : ℂ := ((3 * k + (i : ℕ) : ℤ) : ℂ)

def toExtLeMatrix (n : ℤ) : Set ℂ := {u | (n : ℝ) < u.re ∧ u.re < n + 1}

theorem isOpenInProof_30 (n : ℤ) : IsOpen (toExtLeMatrix n) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

def comapDistinct (u : ℂ) : Fin 4 × ℤ := (⟨(⌊u.re⌋ % 4).toNat, by omega⟩, ⌊u.re⌋ / 4)

theorem comapDistinctIdentity_3 {u : ℂ} {i : Fin 4} {k : ℤ} (hu : u ∈ toExtLeMatrix (4 * k + (i : ℕ))) : comapDistinct u = (i, k) := by
  have hf : ⌊u.re⌋ = 4 * k + (i : ℕ) := by
    rw [Int.floor_eq_iff]
    obtain ⟨h1, h2⟩ := hu
    push_cast at h1 h2 ⊢
    exact ⟨h1.le, h2⟩
  have hi := i.2
  simp only [comapDistinct, hf, Prod.mk.injEq]
  constructor
  · ext; simp only; omega
  · omega

theorem addIffSub_2 {u : ℂ} {i : Fin 4} {k : ℤ} :
    u ∈ toExtLeMatrix (4 * k + (i : ℕ)) ↔ u - mvPolynomialPolynomial_2 i k ∈ toExtLeMatrix k := by
  simp only [toExtLeMatrix, mvPolynomialPolynomial_2, Set.mem_ofPred_eq, Complex.sub_re, Complex.intCast_re]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

def iteratedPreimage (U : Fin 4 → Set ℂ) (p : Fin 4 × ℤ) : Set ℂ :=
  toExtLeMatrix (4 * p.2 + (p.1 : ℕ)) ∩ (fun u => u - mvPolynomialPolynomial_2 p.1 p.2) ⁻¹' U p.1

def matrixInProof_15 (U : Fin 4 → Set ℂ) : Set ℂ := ⋃ p, iteratedPreimage U p

def gramEqDet {β : Type} (F : Fin 4 → ℂ → β) (u : ℂ) : β := F (comapDistinct u).1 (u - mvPolynomialPolynomial_2 (comapDistinct u).1 (comapDistinct u).2)

theorem isOpenMatrix_5 {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) : IsOpen (matrixInProof_15 U) :=
  isOpen_iUnion fun p => (isOpenInProof_30 _).inter ((hU p.1).preimage (by fun_prop))

theorem submoduleIdentity_36 {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ toExtLeMatrix (4 * k + (i : ℕ))) : gramEqDet F u = F i (u - mvPolynomialPolynomial_2 i k) := by
  simp only [gramEqDet, comapDistinctIdentity_3 hu]

theorem nhdsIdentity_2 {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ toExtLeMatrix (4 * k + (i : ℕ))) : gramEqDet F =ᶠ[nhds u] fun v => F i (v - mvPolynomialPolynomial_2 i k) :=
  Filter.eventually_of_mem ((isOpenInProof_30 _).mem_nhds hu) fun _ hvImpl => submoduleIdentity_36 F hvImpl

theorem matrixIffAdd {U : Fin 4 → Set ℂ} {u : ℂ} :
    u ∈ matrixInProof_15 U ↔ ∃ (i : Fin 4) (k : ℤ), u ∈ toExtLeMatrix (4 * k + (i : ℕ)) ∧ u - mvPolynomialPolynomial_2 i k ∈ U i := by
  simp only [matrixInProof_15, iteratedPreimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Prod.exists]

theorem aevalAevalStrictBound (Φ : Fin 4 → ℂ → ℂ) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ toExtLeMatrix (4 * k + (i : ℕ))) : deriv (gramEqDet Φ) u = deriv (Φ i) (u - mvPolynomialPolynomial_2 i k) := by
  rw [(nhdsIdentity_2 Φ hu).deriv_eq, deriv_comp_sub_const]

theorem differentiableOnMatrix {U : Fin 4 → Set ℂ} {Φ : Fin 4 → ℂ → ℂ} (hU : ∀ i, IsOpen (U i))
    (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) : DifferentiableOn ℂ (gramEqDet Φ) (matrixInProof_15 U) := by
  intro u hu
  obtain ⟨i, k, hs, hm⟩ := matrixIffAdd.1 hu
  have hd : DifferentiableAt ℂ (fun v => Φ i (v - mvPolynomialPolynomial_2 i k)) u :=
    ((hΦ i _ hm).differentiableAt ((hU i).mem_nhds hm)).comp u (by fun_prop)
  exact (hd.congr_of_eventuallyEq (nhdsIdentity_2 Φ hs)).differentiableWithinAt

theorem measurableInProof_30 {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    Measurable (gramEqDet h) := by
  have : gramEqDet h = (fun q : ℂ × ℤ =>
      h (comapDistinct (q.2 : ℂ)).1 (q.1 - mvPolynomialPolynomial_2 (comapDistinct (q.2 : ℂ)).1 (comapDistinct (q.2 : ℂ)).2))
      ∘ fun u => (u, ⌊u.re⌋) := by
    funext u
    simp [gramEqDet, comapDistinct]
  rw [this]
  refine Measurable.comp ?_ (measurable_id.prodMk (Int.measurable_floor.comp Complex.measurable_re))
  exact measurable_from_prod_countable_left fun n =>
    (hh (comapDistinct (n : ℂ)).1).comp (measurable_id.sub_const (mvPolynomialPolynomial_2 (comapDistinct (n : ℂ)).1 (comapDistinct (n : ℂ)).2))

end pullInProof_28

section OrderDualCondition

theorem pairwiseOnFun : Pairwise (Function.onFun Disjoint toExtLeMatrix) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  rintro u ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith

theorem iteratedPreimageEqStep (U : Fin 4 → Set ℂ) (i : Fin 4) (k : ℤ) :
    iteratedPreimage U (i, k) = (fun u => u - mvPolynomialPolynomial_2 i k) ⁻¹' (toExtLeMatrix k ∩ U i) := by
  ext u
  simp only [iteratedPreimage, Set.mem_inter_iff, Set.mem_preimage, addIffSub_2]

theorem matrixLeDeriv {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) (Φ : Fin 4 → ℂ → ℂ)
    {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    ∫⁻ u in matrixInProof_15 U, gramEqDet h u * ‖deriv (gramEqDet Φ) u‖ₑ ^ 2 ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  refine (lintegral_iUnion_le _ _).trans ?_
  have hp : ∀ p : Fin 4 × ℤ, ∫⁻ u in iteratedPreimage U p, gramEqDet h u * ‖deriv (gramEqDet Φ) u‖ₑ ^ 2 =
      ∫⁻ z in toExtLeMatrix p.2 ∩ U p.1, h p.1 z * ‖deriv (Φ p.1) z‖ₑ ^ 2 := by
    rintro ⟨i, k⟩
    have hm : MeasurableSet (toExtLeMatrix k ∩ U i) := ((isOpenInProof_30 k).inter (hU i)).measurableSet
    show _ = ∫⁻ z in toExtLeMatrix k ∩ U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2
    rw [← (measurePreserving_sub_right volume (mvPolynomialPolynomial_2 i k)).setLIntegral_comp_preimage hm
      (f := fun z => h i z * ‖deriv (Φ i) z‖ₑ ^ 2)
      ((hh i).mul ((measurable_deriv (Φ i)).enorm.pow_const 2)), ← iteratedPreimageEqStep]
    refine setLIntegral_congr_fun ((iteratedPreimageEqStep U i k) ▸ hm.preimage (by fun_prop)) fun u hu => ?_
    rw [submoduleIdentity_36 h hu.1, aevalAevalStrictBound Φ hu.1]
  simp_rw [hp]
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  rw [← lintegral_iUnion (fun k => ((isOpenInProof_30 k).inter (hU i)).measurableSet)
    (fun m n hmn => (pairwiseOnFun hmn).mono Set.inter_subset_left Set.inter_subset_left)]
  exact lintegral_mono_set (Set.iUnion_subset fun k => Set.inter_subset_right)

def evalIdentity_9 : Set ℂ := {z | ∃ n : ℤ, z.re = n}

theorem volumeEqZero_14 : volume evalIdentity_9 = 0 := by
  have hl : evalIdentity_9 = ⋃ n : ℤ, Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [evalIdentity_9]
  rw [hl, measure_iUnion_null_iff]
  intro n
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := {(n : ℝ)} ×ˢ Set.univ)
    ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet
  have e : Complex.measurableEquivRealProd ⁻¹' ({(n : ℝ)} ×ˢ Set.univ) =
      Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [e] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem volumeEqZero_12 {U : Set ℂ} {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U) :
    volume (Φ '' (U ∩ evalIdentity_9)) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    ((hΦ.mono Set.inter_subset_left).restrictScalars ℝ)
    (measure_mono_null Set.inter_subset_right volumeEqZero_14)

theorem underEqLog {U : Fin 4 → Set ℂ} (Φ : Fin 4 → ℂ → ℂ) (h : Fin 4 → ℂ → ℝ≥0∞) {T : ℂ}
    (hT : T ∉ ⋃ i, Φ i '' (U i ∩ evalIdentity_9)) :
    ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑' u : {u ∈ matrixInProof_15 U | gramEqDet Φ u = T ∧ deriv (gramEqDet Φ) u ≠ 0}, gramEqDet h u := by
  have hl : ∀ i (z : ℂ), z ∈ U i → Φ i z = T → z.re ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro i z hz hzT ⟨n, hn⟩
    exact hT (Set.mem_iUnion.2 ⟨i, z, ⟨hz, n, hn.symm⟩, hzT⟩)
  have hs : ∀ i (z : ℂ), z ∈ U i → Φ i z = T →
      z + mvPolynomialPolynomial_2 i ⌊z.re⌋ ∈ toExtLeMatrix (4 * ⌊z.re⌋ + (i : ℕ)) := by
    intro i z hz hzT
    rw [addIffSub_2, add_sub_cancel_right]
    exact ⟨lt_of_le_of_ne (Int.floor_le z.re) fun e => hl i z hz hzT ⟨_, e⟩,
      Int.lt_floor_add_one z.re⟩
  let e : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) →
      {u ∈ matrixInProof_15 U | gramEqDet Φ u = T ∧ deriv (gramEqDet Φ) u ≠ 0} := fun x =>
    ⟨x.2.1 + mvPolynomialPolynomial_2 x.1 ⌊x.2.1.re⌋, by
      obtain ⟨i, z, hz, hzT, hd⟩ := x
      have hm := hs i z hz hzT
      refine ⟨matrixIffAdd.2 ⟨i, _, hm, by rwa [add_sub_cancel_right]⟩, ?_, ?_⟩
      · rw [submoduleIdentity_36 Φ hm, add_sub_cancel_right, hzT]
      · rw [aevalAevalStrictBound Φ hm, add_sub_cancel_right]; exact hd⟩
  have he : Function.Injective e := by
    rintro ⟨i, z, hz, hzT, hd⟩ ⟨i', z', hz', hZMembership_3, hd'⟩ hee
    have hu : z + mvPolynomialPolynomial_2 i ⌊z.re⌋ = z' + mvPolynomialPolynomial_2 i' ⌊z'.re⌋ := congrArg Subtype.val hee
    have h1 := comapDistinctIdentity_3 (hs i z hz hzT)
    have h2 := comapDistinctIdentity_3 (hs i' z' hz' hZMembership_3)
    rw [hu, h2] at h1
    obtain ⟨rfl, hk⟩ := Prod.mk.inj h1
    rw [hk] at hu
    exact Sigma.subtype_ext rfl (add_right_cancel hu)
  calc ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z
      = ∑' x : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), gramEqDet h (e x) := by
        rw [ENNReal.tsum_sigma', tsum_fintype]
        refine Finset.sum_congr rfl fun i _ => tsum_congr fun z => ?_
        obtain ⟨z, hz, hzT, hd⟩ := z
        simp only [e]
        rw [submoduleIdentity_36 h (hs i z hz hzT), add_sub_cancel_right]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective he (fun u => gramEqDet h u.1)

theorem derivBound_3 (pullInProof_26 : MeasurableSetAnalyticAtCondition) {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i))
    {Φ : Fin 4 → ℂ → ℂ} (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) {h : Fin 4 → ℂ → ℝ≥0∞}
    (hh : ∀ i, Measurable (h i)) :
    ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  have hN : volume (⋃ i, Φ i '' (U i ∩ evalIdentity_9)) = 0 :=
    measure_iUnion_null fun i => volumeEqZero_12 (hΦ i)
  calc _ ≤ ∫⁻ T, ∑' u : {u ∈ matrixInProof_15 U | gramEqDet Φ u = T ∧ deriv (gramEqDet Φ) u ≠ 0}, gramEqDet h u := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with T hT
        exact underEqLog Φ h hT
    _ ≤ ∫⁻ u in matrixInProof_15 U, gramEqDet h u * ‖deriv (gramEqDet Φ) u‖ₑ ^ 2 :=
        pullInProof_26 _ _ _ (isOpenMatrix_5 hU) (differentiableOnMatrix hU hΦ) (measurableInProof_30 hh)
    _ ≤ _ := matrixLeDeriv hU Φ hh

end OrderDualCondition

section SubalgebraCoeffConditionCondition_3

def natDegreeInProof_21 (i : Fin 4) : ℂ := if (i : ℕ) < 2 then 1 else -1

def natDegreeInProof_25 (i : Fin 4) : ℂ :=
  (if (i : ℕ) < 2 then 1 else Complex.I) * (if (i : ℕ) % 2 = 0 then 1 else -1)

theorem powEqOne_38 (i : Fin 4) : natDegreeInProof_25 i ^ 2 * natDegreeInProof_21 i = 1 := by
  fin_cases i <;> simp [natDegreeInProof_25, natDegreeInProof_21]

def colIdentity (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : ℂ := natDegreeInProof_25 i * (natDegreeInProof_21 i * Gc.eval z) ^ (2⁻¹ : ℂ)

def mvPolynomialEqAdjoin (Gc : ℂ[X]) (i : Fin 4) : Set ℂ := {z | natDegreeInProof_21 i * Gc.eval z ∈ Complex.slitPlane}

theorem isOpenInProof_9 (Gc : ℂ[X]) (i : Fin 4) : IsOpen (mvPolynomialEqAdjoin Gc i) :=
  Complex.isOpen_slitPlane.preimage (continuous_const.mul (Polynomial.continuous Gc))

theorem colIdentityEqEval (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : colIdentity Gc i z ^ 2 = Gc.eval z := by
  rw [colIdentity, mul_pow, Complex.cpow_ofNat_inv_pow, ← mul_assoc, powEqOne_38, one_mul]

theorem colIdentityNeZero {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ mvPolynomialEqAdjoin Gc i) : colIdentity Gc i z ≠ 0 := by
  intro h
  have h2 := colIdentityEqEval Gc i z
  rw [h, zero_pow two_ne_zero] at h2
  have : natDegreeInProof_21 i * Gc.eval z = 0 := by rw [← h2, mul_zero]
  exact Complex.slitPlane_ne_zero hz this

theorem hasDerivAtColIdentity {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ mvPolynomialEqAdjoin Gc i) :
    HasDerivAt (colIdentity Gc i) ((derivative Gc).eval z / (2 * colIdentity Gc i z)) z := by
  have hd : HasDerivAt (fun z => natDegreeInProof_21 i * Gc.eval z) (natDegreeInProof_21 i * (derivative Gc).eval z) z :=
    (Gc.hasDerivAt z).const_mul _
  have h := (hd.cpow_const (c := 2⁻¹) hz).const_mul (natDegreeInProof_25 i)
  refine h.congr_deriv ?_
  have hb := colIdentityNeZero hz
  have hs : (natDegreeInProof_21 i * Gc.eval z) ^ (2⁻¹ : ℂ) ≠ 0 := by
    intro h0; apply hb; rw [colIdentity, h0, mul_zero]
  have e1 : (natDegreeInProof_21 i * Gc.eval z) ^ ((2⁻¹ : ℂ) - 1) =
      ((natDegreeInProof_21 i * Gc.eval z) ^ (2⁻¹ : ℂ))⁻¹ := by
    rw [show (2⁻¹ : ℂ) - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
  rw [e1, colIdentity]
  have hk := powEqOne_38 i
  have hbf : natDegreeInProof_25 i ≠ 0 := by
    intro h0; rw [h0] at hk; simp at hk
  generalize (natDegreeInProof_21 i * Gc.eval z) ^ (2⁻¹ : ℂ) = r at hs ⊢
  calc natDegreeInProof_25 i * (2⁻¹ * r⁻¹ * (natDegreeInProof_21 i * (derivative Gc).eval z))
      = (natDegreeInProof_25 i ^ 2 * natDegreeInProof_21 i) * (derivative Gc).eval z / (2 * (natDegreeInProof_25 i * r)) := by
        field_simp
    _ = _ := by rw [hk, one_mul]

theorem colIdentityEqW {Gc : ℂ[X]} {z w : ℂ} (hw : w ^ 2 = Gc.eval z) (h0 : w ≠ 0) :
    ∃ i, z ∈ mvPolynomialEqAdjoin Gc i ∧ colIdentity Gc i z = w := by
  have key : ∀ i, z ∈ mvPolynomialEqAdjoin Gc i → colIdentity Gc i z = w ∨ colIdentity Gc i z = -w := by
    intro i _
    have h := colIdentityEqEval Gc i z
    rw [← hw] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hneg : ∀ i : Fin 4, natDegreeInProof_25 (i + 1 + 1 - 1 - 1) = natDegreeInProof_25 i := fun i => by simp
  by_cases hs : Gc.eval z ∈ Complex.slitPlane
  · have h0Impl : z ∈ mvPolynomialEqAdjoin Gc 0 := by simpa [mvPolynomialEqAdjoin, natDegreeInProof_21] using hs
    have h1Impl : z ∈ mvPolynomialEqAdjoin Gc 1 := by simpa [mvPolynomialEqAdjoin, natDegreeInProof_21] using hs
    rcases key 0 h0Impl with h | h
    · exact ⟨0, h0Impl, h⟩
    · refine ⟨1, h1Impl, ?_⟩
      have : colIdentity Gc 1 z = -colIdentity Gc 0 z := by simp [colIdentity, natDegreeInProof_25, natDegreeInProof_21]
      rw [this, h, neg_neg]
  · have hG : Gc.eval z ≠ 0 := by rw [← hw]; exact pow_ne_zero 2 h0
    have hs' : -Gc.eval z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      simp only [not_or, not_lt, ne_eq, not_not] at hs
      left
      simp only [Complex.neg_re]
      have : (Gc.eval z).re ≠ 0 := fun hreImpl => hG (Complex.ext hreImpl hs.2)
      exact neg_pos.2 (lt_of_le_of_ne hs.1 this)
    have h2' : z ∈ mvPolynomialEqAdjoin Gc 2 := by simpa [mvPolynomialEqAdjoin, natDegreeInProof_21] using hs'
    have h3Impl : z ∈ mvPolynomialEqAdjoin Gc 3 := by simpa [mvPolynomialEqAdjoin, natDegreeInProof_21] using hs'
    rcases key 2 h2' with h | h
    · exact ⟨2, h2', h⟩
    · refine ⟨3, h3Impl, ?_⟩
      have : colIdentity Gc 3 z = -colIdentity Gc 2 z := by simp [colIdentity, natDegreeInProof_25, natDegreeInProof_21]
      rw [this, h, neg_neg]

end SubalgebraCoeffConditionCondition_3

section SubgroupCoreConditionCondition

def derivativeInProof_2 {R : Type} [CommRing R] (G Q S : R[X]) : R[X] :=
  2 * derivative Q * S * G - 2 * Q * derivative S * G + Q * derivative G * S

def derivativeInProof_5 {R : Type} [CommRing R] (P S : R[X]) : R[X] := 2 * derivative P * S - 2 * P * derivative S

theorem derivativeIdentity_43 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (G Q S : R[X]) :
    (derivativeInProof_2 G Q S).map f = derivativeInProof_2 (G.map f) (Q.map f) (S.map f) := by
  simp [derivativeInProof_2, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem derivativeIdentity_33 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P S : R[X]) :
    (derivativeInProof_5 P S).map f = derivativeInProof_5 (P.map f) (S.map f) := by
  simp [derivativeInProof_5, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem derivativeNeZero [CharZero k] {f : k⸨X⸩} (hf : f.order < 0) :
    LaurentSeries.derivative k f ≠ 0 := by
  have rEqZero : f ≠ 0 := by intro h; simp [h] at hf
  intro hd
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 f (f.order - 1)
  simp only [Function.iterate_one, hd, HahnSeries.coeff_zero] at h
  have hc : f.coeff f.order ≠ 0 := fun h0 => rEqZero (HahnSeries.coeff_order_eq_zero.1 h0)
  simp [descPochhammer_one] at h
  rcases h with h | h
  · omega
  · exact rEqZero h

theorem hasDerivAtGtIdeal {Gc idealInProof_3 AevalIdentitySubmoduleSystem Sc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ mvPolynomialEqAdjoin Gc i)
    (hS : Sc.eval z ≠ 0) :
    HasDerivAt (fun z => (idealInProof_3.eval z + AevalIdentitySubmoduleSystem.eval z * colIdentity Gc i z) / Sc.eval z)
      (((derivativeInProof_2 Gc AevalIdentitySubmoduleSystem Sc).eval z + (derivativeInProof_5 idealInProof_3 Sc).eval z * colIdentity Gc i z) /
        (2 * colIdentity Gc i z * Sc.eval z ^ 2)) z := by
  have h := ((idealInProof_3.hasDerivAt z).add ((AevalIdentitySubmoduleSystem.hasDerivAt z).mul (hasDerivAtColIdentity hz))).div
    (Sc.hasDerivAt z) hS
  refine h.congr_deriv ?_
  have hb := colIdentityNeZero hz
  have hsq := colIdentityEqEval Gc i z
  simp only [Pi.add_apply, Pi.mul_apply, derivativeInProof_2, derivativeInProof_5, eval_add, eval_sub, eval_mul, eval_ofNat]
  field_simp
  linear_combination
    (2 * (derivative AevalIdentitySubmoduleSystem).eval z * Sc.eval z - 2 * AevalIdentitySubmoduleSystem.eval z * (derivative Sc).eval z) * hsq

theorem aevalIdentity_498 (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 y0Impl f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : y0Impl ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * y0Impl) :
    D f * (2 * y0Impl * aeval x0 s ^ 2) = aeval x0 (derivativeInProof_2 G q s) + aeval x0 (derivativeInProof_5 p s) * y0Impl := by
  rw [aevalIdentity_499 D hx hy hf]
  simp only [derivativeInProof_2, derivativeInProof_5, map_sub, map_add, map_mul, map_ofNat]
  linear_combination (2 * aeval x0 (derivative q) * aeval x0 s -
    2 * aeval x0 q * aeval x0 (derivative s)) * hy

theorem tagIdentity_2 {B : Subalgebra k K} {σ : k →+* ℂ} (ε₁ ε₂ : B →+* ℂ)
    (h₁ : ε₁.comp (algebraMap k B) = σ) (h₂ : ε₂.comp (algebraMap k B) = σ) {ι : Type}
    [Fintype ι] (φ D : B) (E : ι → B) (hφ : ε₁ φ = ε₂ φ) (hD : ε₁ D = ε₂ D) (hD0 : ε₁ D ≠ 0)
    (hE : ∀ l, ε₁ (E l) = ε₂ (E l))
    (hspanImpl : ∀ f : B, ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l) (f : B) :
    ε₁ f = ε₂ f := by
  obtain ⟨R, hR⟩ := hspanImpl f
  have e₁ := congrArg ε₁ hR
  have e₂ := congrArg ε₂ hR
  simp only [map_mul, map_sum, mvPolynomialIdentity_35 ε₁ h₁, mvPolynomialIdentity_35 ε₂ h₂] at e₁ e₂
  simp only [hφ, hE, ← e₂, hD] at e₁
  exact mul_left_cancel₀ (hD ▸ hD0) e₁

theorem combIdentity [CharZero k] (e : DegreeMvPolynomialCondition) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : AlgebraMapRangeCondition k K g)
    (hOrderDistinct : ∀ f : K, ∃ c ≠ 0, ValuationSubringAlgebraMapCondition j c ∧ ValuationSubringAlgebraMapCondition j (c * f)) {φ : K} (hφ : (j φ).order < 0) :
    ∃ (ι : Type) (_ : Fintype ι) (D : K) (E : ι → K), D ≠ 0 ∧ ValuationSubringAlgebraMapCondition j D ∧
      (∀ l, ValuationSubringAlgebraMapCondition j (E l)) ∧ ∀ f, ValuationSubringAlgebraMapCondition j f → ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l := by
  classical
  obtain ⟨htrImpl, hfd, -⟩ := hK.2 φ (algebraMapNotMem hφ)
  obtain ⟨hfin, -, -, -, -⟩ := e.closure k K φ htrImpl hfd
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose d hd0Impl hsMem torsionPoints using fun l : s => hOrderDistinct (l.1 : K)
  refine ⟨s, inferInstance, ∏ l, d l, fun l => (∏ l, d l) * (l.1 : K),
    Finset.prod_ne_zero_iff.2 fun l _ => hd0Impl l, ?_, ?_, ?_⟩
  · exact (iffIff_11).1 (Subalgebra.prod_mem _ fun l _ => hsMem l)
  · intro l
    have : (∏ l, d l) * (l.1 : K) = (∏ l' ∈ Finset.univ.erase l, d l') * (d l * l.1) := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ l)]; ring
    show ValuationSubringAlgebraMapCondition j ((∏ l, d l) * (l.1 : K))
    rw [this]
    exact (iffIff_11).1 (Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun l' _ => hsMem l') (torsionPoints l))
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin k {φ}) f := isIntegralAdjoin_59 j hφ hf
    have hm : (⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
        Submodule.span (Algebra.adjoin k {φ}) (s : Set _) := by rw [hs]; trivial
    obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.1 hm
    have hr' : f = ∑ a ∈ s, (r a : K) * (a : K) := by
      rw [show f = ((⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) : K) from rfl, ← hr]
      simp [Algebra.smul_def]
    choose R hR using fun l : s => (AlgHom.mem_range _).1
      (show (r l : K) ∈ (aeval (R := k) φ).range by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (r l).2)
    refine ⟨R, ?_⟩
    rw [hr', Finset.mul_sum, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hR l]; ring

theorem algebraMapEqPull [CharZero k] (e : DegreeMvPolynomialCondition) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : AlgebraMapRangeCondition k K g)
    {φ : K} (hφ : (j φ).order < 0) (hahnSeries_11 : ValuationSubringAlgebraMapCondition j φ) (σ : k →+* ℂ) {u : K} (hu0 : u ≠ 0)
    (huo : ValuationSubringAlgebraMapCondition j u) :
    {T : ℂ | ∃ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ ∧
      χ ⟨j φ, subsetAdjoinMem_6 j hahnSeries_11⟩ = T ∧ pull j χ ⟨u, huo⟩ = 0}.Countable := by
  obtain ⟨P, hP0, q, hQMembership_3, hP⟩ := pNeAeval_3 e j hK hφ hahnSeries_11 hu0 huo
  refine (Polynomial.finite_setOfPred_isRoot
    (Polynomial.map_ne_zero (f := σ) hP0)).countable.mono ?_
  rintro T ⟨χ, hχ, rfl, h0⟩
  exact evalEqZero_104 (pull j χ) (pullIdentity_9 j χ hχ) hahnSeries_11 huo hQMembership_3 hP h0

theorem normBoundInProof_138 {p w d G : ℂ} (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 ≤ ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
  by_cases hd : d = 0
  · simp [hd]
  refine le_of_eq ?_
  calc ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 = ‖p ^ 2 * (w ^ 2)⁻¹‖ₑ := by
        rw [← enorm_pow, ← enorm_pow, ← enorm_mul]
        congr 1
        field_simp
    _ = ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
        rw [enorm_mul, enorm_pow, hw, enorm_inv (hw ▸ pow_ne_zero 2 hw0), div_eq_mul_inv]

theorem aevalIdentity_65 {aevalIdentitySubmoduleMatrix_3 aevalIdentitySubmoduleMatrix aevalIdentitySubmoduleMatrix_2 primrecGtEncode TotalDegreeCondition submoduleMatrix N2 w : ℂ} (hsdImpl : aevalIdentitySubmoduleMatrix_2 ≠ 0) (hS : TotalDegreeCondition ≠ 0) (hw : w ≠ 0)
    (hd : aevalIdentitySubmoduleMatrix_3 + aevalIdentitySubmoduleMatrix * w ≠ 0) (hp : submoduleMatrix + N2 * w ≠ 0) (hm : submoduleMatrix - N2 * w ≠ 0) :
    (aevalIdentitySubmoduleMatrix_3 * (2 * primrecGtEncode * TotalDegreeCondition ^ 2 * submoduleMatrix) + aevalIdentitySubmoduleMatrix * -(2 * primrecGtEncode * TotalDegreeCondition ^ 2 * N2) * w ^ 2 +
      (aevalIdentitySubmoduleMatrix_3 * -(2 * primrecGtEncode * TotalDegreeCondition ^ 2 * N2) + aevalIdentitySubmoduleMatrix * (2 * primrecGtEncode * TotalDegreeCondition ^ 2 * submoduleMatrix)) * w) /
        (aevalIdentitySubmoduleMatrix_2 * (submoduleMatrix ^ 2 - N2 ^ 2 * w ^ 2)) / ((aevalIdentitySubmoduleMatrix_3 + aevalIdentitySubmoduleMatrix * w) / aevalIdentitySubmoduleMatrix_2) =
      primrecGtEncode / (w * ((submoduleMatrix + N2 * w) / (2 * w * TotalDegreeCondition ^ 2))) := by
  have e : aevalIdentitySubmoduleMatrix_3 * (2 * primrecGtEncode * TotalDegreeCondition ^ 2 * submoduleMatrix) + aevalIdentitySubmoduleMatrix * -(2 * primrecGtEncode * TotalDegreeCondition ^ 2 * N2) * w ^ 2 +
      (aevalIdentitySubmoduleMatrix_3 * -(2 * primrecGtEncode * TotalDegreeCondition ^ 2 * N2) + aevalIdentitySubmoduleMatrix * (2 * primrecGtEncode * TotalDegreeCondition ^ 2 * submoduleMatrix)) * w =
      2 * primrecGtEncode * TotalDegreeCondition ^ 2 * (aevalIdentitySubmoduleMatrix_3 + aevalIdentitySubmoduleMatrix * w) * (submoduleMatrix - N2 * w) := by ring
  have e2 : submoduleMatrix ^ 2 - N2 ^ 2 * w ^ 2 = (submoduleMatrix + N2 * w) * (submoduleMatrix - N2 * w) := by ring
  have hm' : submoduleMatrix - w * N2 ≠ 0 := by rwa [mul_comm w]
  have hp' : submoduleMatrix + w * N2 ≠ 0 := by rwa [mul_comm w]
  rw [e, e2]
  field_simp

end SubgroupCoreConditionCondition

end natDegreeInProof_4

theorem natDegreeInProof_4 : SubalgebraConditionCondition := by
  intro e powEqZero_6 inlEqMvPolynomial pullInProof_26 k K _ _ _ _ g G p x y a b j hG hH hgen hat hp σ hENNRealGt
  classical
  obtain ⟨h2, hsep, hdegImpl, -⟩ := hG
  have hMatrixIdentity_2 : 0 < G.natDegree := by omega
  have hG2Impl : 2 ≤ G.natDegree := by omega
  have hG0Impl : G ≠ 0 := fun h => by simp [h] at hdegImpl
  obtain ⟨hTraceIdentity_3, hy, -⟩ := id hH
  have hax : ∀ r : k[X], r ≠ 0 → aeval x r ≠ 0 := fun r hr h => hTraceIdentity_3 ⟨r, hr, h⟩
  have hy0 : y ≠ 0 := by
    intro h; apply hax G hG0Impl; rw [← hy, h, zero_pow two_ne_zero]
  have ht : (j (x - algebraMap k K a)).order = 1 := by
    rw [map_sub, AlgHom.commutes, hat.1, add_sub_cancel_left]; simp
  obtain ⟨toOverBaseChange, hahnSeries_11, hφ⟩ := e.dimensionInProof_3 k K g j hgen ⟨_, ht⟩
  obtain ⟨-, -, hOrderDistinct⟩ := e.cardLeDistBound k K g j hgen ⟨_, ht⟩
  obtain ⟨hplImpl, -⟩ := e.haveIPrime k K g j hgen ⟨_, ht⟩
  obtain ⟨-, hind, hrep⟩ := inlEqMvPolynomial k K G x y h2 hsep hMatrixIdentity_2 hH
  obtain ⟨c1, hC1Nonneg, hPull_29, hPull_31⟩ := hOrderDistinct x
  obtain ⟨c2, hC2Nonneg, hPull_26, hPull_25⟩ := hOrderDistinct y
  have hc0 : c1 * c2 ≠ 0 := mul_ne_zero hC1Nonneg hC2Nonneg
  have hcoImpl : c1 * c2 ∈ natDegreeInProof_4.existsMvPolynomialAeval j := Subalgebra.mul_mem _ hPull_29 hPull_26
  have hcx : c1 * c2 * x ∈ natDegreeInProof_4.existsMvPolynomialAeval j := by
    rw [show c1 * c2 * x = c1 * x * c2 by ring]; exact Subalgebra.mul_mem _ hPull_31 hPull_26
  have hcyImpl : c1 * c2 * y ∈ natDegreeInProof_4.existsMvPolynomialAeval j := by
    rw [show c1 * c2 * y = c1 * (c2 * y) by ring]; exact Subalgebra.mul_mem _ hPull_29 hPull_25
  obtain ⟨⟨P, Q, S, hS0, huvInProof⟩, -⟩ := hrep toOverBaseChange
  obtain ⟨D, hD⟩ := powEqZero_6 k
  have hDx : D (j x) = 1 := by
    rw [hat.1, map_add, D.map_algebraMap, zero_add, hD, natDegreeInProof_4.laurentSeriesEqOne_2]
  have hyjImpl : (j y) ^ 2 = aeval (j x) G := by rw [← map_pow, hy, aeval_algHom_apply]
  have hAevalIdentity_62 : j toOverBaseChange * aeval (j x) S = aeval (j x) P + aeval (j x) Q * j y := by
    simpa [← aeval_algHom_apply] using congrArg j huvInProof
  have hAevalIdentity_23 := natDegreeInProof_4.aevalIdentity_498 D hDx hyjImpl hAevalIdentity_62
  set n1 := natDegreeInProof_4.derivativeInProof_2 G Q S with hn1
  set n2Impl := natDegreeInProof_4.derivativeInProof_5 P S with hn2
  set ν := aeval x n1 + aeval x n2Impl * y with hν
  have hMulEqLeTrans_6 : j ν = aeval (j x) n1 + aeval (j x) n2Impl * j y := by
    simp only [hν, map_add, map_mul, ← aeval_algHom_apply]
  have hS1 : aeval x S ≠ 0 := hax S hS0
  have hjSImpl : aeval (j x) S ≠ 0 := by rw [aeval_algHom_apply]; exact (map_ne_zero j).2 hS1
  have hjy : j y ≠ 0 := (map_ne_zero j).2 hy0
  have hNatDegreeDistinct_3 : D (j toOverBaseChange) ≠ 0 := by rw [hD]; exact natDegreeInProof_4.derivativeNeZero hφ
  have realInProof_32 : ν ≠ 0 := by
    intro h
    have h' : j ν = 0 := by rw [h, map_zero]
    rw [hMulEqLeTrans_6, ← hAevalIdentity_23] at h'
    have hPowEqPowLePowRight_3 : (2 : k⸨X⸩) ≠ 0 := by
      have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
    exact mul_ne_zero hNatDegreeDistinct_3 (mul_ne_zero (mul_ne_zero hPowEqPowLePowRight_3 hjy) (pow_ne_zero 2 hjSImpl)) h'
  have hν' : aeval x n1 - aeval x n2Impl * y ≠ 0 := by
    intro h
    have h' := hind n1 (-n2Impl) (by rw [map_neg]; linear_combination h)
    apply realInProof_32; rw [hν, h'.1, neg_eq_zero.1 h'.2]; simp
  set m := n1 ^ 2 - n2Impl ^ 2 * G with hMEqAdd
  have hm : aeval x m = ν * (aeval x n1 - aeval x n2Impl * y) := by
    simp only [hMEqAdd, hν, map_sub, map_mul, map_pow]; linear_combination (aeval x n2Impl) ^ 2 * hy
  have hm0 : aeval x m ≠ 0 := by rw [hm]; exact mul_ne_zero realInProof_32 hν'
  set f := 2 * aeval x p * aeval x S ^ 2 / ν with hfdefImpl
  have hfr : f * aeval x m = aeval x (2 * p * S ^ 2 * n1) +
      aeval x (-(2 * p * S ^ 2 * n2Impl)) * y := by
    rw [hm, hfdefImpl]; simp only [map_mul, map_neg, map_pow, map_ofNat]; field_simp; ring
  obtain ⟨d, hd0Impl, hsMem, hPull_27⟩ := hOrderDistinct f
  obtain ⟨⟨pd, fderivGt, sd, hFactorMk, hdr⟩, -⟩ := hrep d
  set A := 2 * p * S ^ 2 * n1 with hA
  set B := -(2 * p * S ^ 2 * n2Impl) with hB
  have hAevalIdentity_187 : d * f * aeval x (sd * m) = aeval x (pd * A + fderivGt * B * G) +
      aeval x (pd * B + fderivGt * A) * y := by
    have e1 : d * f * aeval x (sd * m) = (d * aeval x sd) * (f * aeval x m) := by
      rw [map_mul]; ring
    rw [e1, hdr, hfr]
    simp only [map_add, map_mul]
    linear_combination (aeval x fderivGt * aeval x B) * hy
  have hφA : j toOverBaseChange ∈ regularOff j := natDegreeInProof_4.subsetAdjoinMem_6 j hahnSeries_11
  have hdA : j d ∈ regularOff j := natDegreeInProof_4.subsetAdjoinMem_6 j hsMem
  have hHbasis_3 : j (d * f) ∈ regularOff j := natDegreeInProof_4.subsetAdjoinMem_6 j hPull_27
  refine ⟨⟨j toOverBaseChange, hφA⟩, ⟨j (d * f), hHbasis_3⟩, ⟨j d, hdA⟩, ?_, ?_, ?_⟩
  · intro h; exact hd0Impl ((map_eq_zero j).1 (congrArg Subtype.val h))
  · show j d * j (aeval x p / y) = j (d * f) * LaurentSeries.derivative k (j toOverBaseChange) ^ 1
    rw [pow_one, ← hD]
    have hNeInProof : 2 * j y * aeval (j x) S ^ 2 ≠ 0 := by
      have hPowEqPowLePowRight_3 : (2 : k⸨X⸩) ≠ 0 := by
        have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
      exact mul_ne_zero (mul_ne_zero hPowEqPowLePowRight_3 hjy) (pow_ne_zero 2 hjSImpl)
    have hAevalIdentity_200 : D (j toOverBaseChange) = j (ν / (2 * y * aeval x S ^ 2)) := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_ofNat, ← aeval_algHom_apply, eq_div_iff hNeInProof,
        hMulEqLeTrans_6]
      exact hAevalIdentity_23
    rw [hAevalIdentity_200, ← map_mul, ← map_mul]
    congr 1
    have h2K : (2 : K) ≠ 0 := by
      have := (map_ne_zero (algebraMap k K)).2 h2; rwa [map_ofNat] at this
    rw [hfdefImpl]
    field_simp
  · have hex : ((2 : ℝ) / ((1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    simp only [hex, ENNReal.rpow_natCast]
    obtain ⟨ι, _, Dd, E, hHspanNatDegree, hHspanNatDegree_2, hPowIdentity_19, hspanImpl⟩ := natDegreeInProof_4.combIdentity e j hgen hOrderDistinct hφ
    obtain ⟨⟨sumInProof, naturalInProof_52, sD, hSum_5, hDr⟩, -⟩ := hrep Dd
    choose pE rangeNatDegree_23 toNNRealInProof toNNRealInProof_35 hMulEqJ using fun l => (hrep (E l)).1
    set c := c1 * c2 with hCEqAdd
    set Gc := G.map σ with hCoeffMemSubring
    set idealInProof_3 := P.map σ with hPc
    set AevalIdentitySubmoduleSystem := Q.map σ with hQc
    set Sc := S.map σ with hSc
    set pc := p.map σ with hpc
    let U : Fin 4 → Set ℂ := fun i => natDegreeInProof_4.mvPolynomialEqAdjoin Gc i ∩ {z | Sc.eval z ≠ 0}
    let Φ : Fin 4 → ℂ → ℂ := fun i z => (idealInProof_3.eval z + AevalIdentitySubmoduleSystem.eval z * natDegreeInProof_4.colIdentity Gc i z) / Sc.eval z
    let hh : Fin 4 → ℂ → ℝ≥0∞ := fun i z =>
      ‖pc.eval z / (natDegreeInProof_4.colIdentity Gc i z * deriv (Φ i) z)‖ₑ ^ 2
    have hUo : ∀ i, IsOpen (U i) := fun i =>
      (natDegreeInProof_4.isOpenInProof_9 Gc i).inter (isOpen_ne_fun (Polynomial.continuous _) continuous_const)
    have hNatDegreeLeG : ∀ i, DifferentiableOn ℂ (Φ i) (U i) := fun i z hz =>
      (natDegreeInProof_4.hasDerivAtGtIdeal hz.1 hz.2).differentiableAt.differentiableWithinAt
    have measurableInProof_44 : ∀ i, Measurable (hh i) := fun i => by
      have hbrImpl : Measurable (natDegreeInProof_4.colIdentity Gc i) := by
        unfold natDegreeInProof_4.colIdentity
        exact measurable_const.mul
          ((measurable_const.mul (Polynomial.continuous Gc).measurable).pow_const _)
      exact ((Polynomial.continuous _).measurable.div
        (hbrImpl.mul (measurable_deriv _))).enorm.pow_const 2
    have hNatDegreeIdentity_40 : ∀ r : k[X], c ^ r.natDegree * aeval x r ∈ natDegreeInProof_4.existsMvPolynomialAeval j := fun r =>
      natDegreeInProof_4.aevalMembership_2 hcoImpl hcx r le_rfl
    have hNatDegreeDistinct : ∀ r : k[X], r ≠ 0 → c ^ r.natDegree * aeval x r ≠ 0 := fun r hr =>
      mul_ne_zero (pow_ne_zero _ hc0) (hax r hr)
    have hmp : m ≠ 0 := fun h => hm0 (by rw [h, map_zero])
    let good : (regularOff j →+* ℂ) → Prop := fun χ =>
      natDegreeInProof_4.pull j χ ⟨c, hcoImpl⟩ ≠ 0 ∧ natDegreeInProof_4.pull j χ ⟨c * y, hcyImpl⟩ ≠ 0 ∧
      natDegreeInProof_4.pull j χ ⟨_, hNatDegreeIdentity_40 S⟩ ≠ 0 ∧ natDegreeInProof_4.pull j χ ⟨_, hNatDegreeIdentity_40 m⟩ ≠ 0 ∧
      natDegreeInProof_4.pull j χ ⟨d, hsMem⟩ ≠ 0 ∧ natDegreeInProof_4.pull j χ ⟨_, hNatDegreeIdentity_40 sd⟩ ≠ 0 ∧
      natDegreeInProof_4.pull j χ ⟨Dd, hHspanNatDegree_2⟩ ≠ 0 ∧ natDegreeInProof_4.pull j χ ⟨_, hNatDegreeIdentity_40 sD⟩ ≠ 0 ∧
      ∀ l, natDegreeInProof_4.pull j χ ⟨_, hNatDegreeIdentity_40 (toNNRealInProof l)⟩ ≠ 0
    let supportLeLog : Set ℂ := {T | ∃ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ ∧
      χ ⟨j toOverBaseChange, hφA⟩ = T ∧ ¬ good χ}
    have hUnivGtGood : supportLeLog.Countable := by
      have Z := fun (u : K) (hu0 : u ≠ 0) (huo : ValuationSubringAlgebraMapCondition j u) =>
        natDegreeInProof_4.algebraMapEqPull e j hgen hφ hahnSeries_11 σ hu0 huo
      refine (((((((((Z _ hc0 hcoImpl).union (Z _ (mul_ne_zero hc0 hy0) hcyImpl)).union
        (Z _ (hNatDegreeDistinct S hS0) (hNatDegreeIdentity_40 S))).union (Z _ (hNatDegreeDistinct m hmp) (hNatDegreeIdentity_40 m))).union
        (Z _ hd0Impl hsMem)).union (Z _ (hNatDegreeDistinct sd hFactorMk) (hNatDegreeIdentity_40 sd))).union (Z _ hHspanNatDegree hHspanNatDegree_2)).union
        (Z _ (hNatDegreeDistinct sD hSum_5) (hNatDegreeIdentity_40 sD))).union
        (Set.countable_iUnion fun l => Z _ (hNatDegreeDistinct (toNNRealInProof l) (toNNRealInProof_35 l)) (hNatDegreeIdentity_40 (toNNRealInProof l)))).mono ?_
      rintro T ⟨χ, h1, h2, hg⟩
      simp only [good, not_and_or, not_not, not_forall] at hg
      rcases hg with h | h | h | h | h | h | h | h | ⟨l, h⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))
      · exact Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))
      · exact Or.inl (Or.inr (⟨χ, h1, h2, h⟩))
      · exact Or.inr (Set.mem_iUnion.2 ⟨l, ⟨χ, h1, h2, h⟩⟩)
    have hSLeUniv : ∀ T, T ∉ supportLeLog → (∑' χ : {χ : regularOff j →+* ℂ //
        χ.comp (algebraMap k (regularOff j)) = σ ∧ χ ⟨j toOverBaseChange, hφA⟩ = T},
          ‖χ.1 ⟨j (d * f), hHbasis_3⟩ / χ.1 ⟨j d, hdA⟩‖ₑ ^ 2) ≤
        ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
      intro T hT
      have hgood : ∀ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ →
          χ ⟨j toOverBaseChange, hφA⟩ = T → good χ :=
        fun χ h1 h2 => by_contra fun hg => hT ⟨χ, h1, h2, hg⟩
      let zc : (regularOff j →+* ℂ) → ℂ := fun χ =>
        natDegreeInProof_4.pull j χ ⟨c * x, hcx⟩ / natDegreeInProof_4.pull j χ ⟨c, hcoImpl⟩
      let analyticAtEqDet : (regularOff j →+* ℂ) → ℂ := fun χ =>
        natDegreeInProof_4.pull j χ ⟨c * y, hcyImpl⟩ / natDegreeInProof_4.pull j χ ⟨c, hcoImpl⟩
      have key : ∀ χ : {χ : regularOff j →+* ℂ //
          χ.comp (algebraMap k (regularOff j)) = σ ∧ χ ⟨j toOverBaseChange, hφA⟩ = T},
          ∃ i : Fin 4, ∃ hz : zc χ.1 ∈ U i, Φ i (zc χ.1) = T ∧ deriv (Φ i) (zc χ.1) ≠ 0 ∧
            natDegreeInProof_4.colIdentity Gc i (zc χ.1) = analyticAtEqDet χ.1 ∧
            ‖χ.1 ⟨j (d * f), hHbasis_3⟩ / χ.1 ⟨j d, hdA⟩‖ₑ ^ 2 = hh i (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩
        obtain ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem, subDep_3, finrankPosTransLe⟩ := hgood χ h1 h2
        have hε := natDegreeInProof_4.pullIdentity_9 j χ h1
        have hw2Impl := natDegreeInProof_4.evalRingHomIdentity_4 (natDegreeInProof_4.pull j χ) hcoImpl hcx hε hcyImpl hy hG2Impl g1
        have hw0 : analyticAtEqDet χ ≠ 0 := div_ne_zero g2 g1
        obtain ⟨i, hzi, hbrImpl⟩ := natDegreeInProof_4.colIdentityEqW hw2Impl hw0
        have ev := fun r : k[X] =>
          natDegreeInProof_4.aevalMembershipEqEval (natDegreeInProof_4.pull j χ) hcoImpl hcx hε r (le_refl r.natDegree) g1
        have hLogLeZ : Sc.eval (zc χ) ≠ 0 := by
          intro h0; apply continuousLinearMapInProof; rw [ev S, h0, mul_zero]
        have mulRightInProof : (m.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply subgroupInProof_2; rw [ev m, h0, mul_zero]
        have hEvalDistinct_18 : (sd.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply liftExistsNatGe; rw [ev sd, h0, mul_zero]
        have expInProof_152 := natDegreeInProof_4.evalIdentity_395 (natDegreeInProof_4.pull j χ) hcoImpl hcx hε hcyImpl hahnSeries_11 huvInProof g1 hLogLeZ
        have hDistStrictBound := natDegreeInProof_4.evalIdentity_395 (natDegreeInProof_4.pull j χ) hcoImpl hcx hε hcyImpl hsMem hdr g1 hEvalDistinct_18
        have hNatDegreeIdentity_48 := natDegreeInProof_4.evalIdentity_395 (natDegreeInProof_4.pull j χ) hcoImpl hcx hε hcyImpl hPull_27 hAevalIdentity_187 g1
          (by rw [Polynomial.map_mul, eval_mul]; exact mul_ne_zero hEvalDistinct_18 mulRightInProof)
        have hderImpl := (natDegreeInProof_4.hasDerivAtGtIdeal (idealInProof_3 := idealInProof_3) (AevalIdentitySubmoduleSystem := AevalIdentitySubmoduleSystem) hzi hLogLeZ).deriv
        have hN : (m.map σ).eval (zc χ) = (natDegreeInProof_4.derivativeInProof_2 Gc AevalIdentitySubmoduleSystem Sc).eval (zc χ) ^ 2 -
            (natDegreeInProof_4.derivativeInProof_5 idealInProof_3 Sc).eval (zc χ) ^ 2 * Gc.eval (zc χ) := by
          simp only [hMEqAdd, hn1, hn2, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
            natDegreeInProof_4.derivativeIdentity_43, natDegreeInProof_4.derivativeIdentity_33, eval_sub, eval_mul, eval_pow]
          rfl
        have hMatrixNonneg_4 : (natDegreeInProof_4.derivativeInProof_2 Gc AevalIdentitySubmoduleSystem Sc).eval (zc χ) +
            (natDegreeInProof_4.derivativeInProof_5 idealInProof_3 Sc).eval (zc χ) * analyticAtEqDet χ ≠ 0 := by
          intro h0; apply mulRightInProof; rw [hN, ← hw2Impl]; linear_combination
            ((natDegreeInProof_4.derivativeInProof_2 Gc AevalIdentitySubmoduleSystem Sc).eval (zc χ) - (natDegreeInProof_4.derivativeInProof_5 idealInProof_3 Sc).eval (zc χ) * analyticAtEqDet χ) * h0
        have hAbsNegIdentity : (natDegreeInProof_4.derivativeInProof_2 Gc AevalIdentitySubmoduleSystem Sc).eval (zc χ) -
            (natDegreeInProof_4.derivativeInProof_5 idealInProof_3 Sc).eval (zc χ) * analyticAtEqDet χ ≠ 0 := by
          intro h0; apply mulRightInProof; rw [hN, ← hw2Impl]; linear_combination
            ((natDegreeInProof_4.derivativeInProof_2 Gc AevalIdentitySubmoduleSystem Sc).eval (zc χ) + (natDegreeInProof_4.derivativeInProof_5 idealInProof_3 Sc).eval (zc χ) * analyticAtEqDet χ) * h0
        have h2C : (2 : ℂ) ≠ 0 := two_ne_zero
        refine ⟨i, ⟨hzi, hLogLeZ⟩, ?_, ?_, hbrImpl, ?_⟩
        · show (idealInProof_3.eval _ + AevalIdentitySubmoduleSystem.eval _ * natDegreeInProof_4.colIdentity Gc i _) / Sc.eval _ = T
          rw [hbrImpl]
          exact expInProof_152.symm.trans h2
        · show deriv (fun z => (idealInProof_3.eval z + AevalIdentitySubmoduleSystem.eval z * natDegreeInProof_4.colIdentity Gc i z) / Sc.eval z)
            (zc χ) ≠ 0
          rw [hderImpl, hbrImpl]
          exact div_ne_zero hMatrixNonneg_4 (mul_ne_zero (mul_ne_zero h2C hw0) (pow_ne_zero 2 hLogLeZ))
        · show ‖χ ⟨j (d * f), hHbasis_3⟩ / χ ⟨j d, hdA⟩‖ₑ ^ 2 = ‖pc.eval (zc χ) /
            (natDegreeInProof_4.colIdentity Gc i (zc χ) * deriv (fun z => (idealInProof_3.eval z + AevalIdentitySubmoduleSystem.eval z *
              natDegreeInProof_4.colIdentity Gc i z) / Sc.eval z) (zc χ))‖ₑ ^ 2
          congr 2
          have ha : χ ⟨j (d * f), hHbasis_3⟩ = natDegreeInProof_4.pull j χ ⟨d * f, hPull_27⟩ := rfl
          have hb : χ ⟨j d, hdA⟩ = natDegreeInProof_4.pull j χ ⟨d, hsMem⟩ := rfl
          have hnum : (pd.map σ).eval (zc χ) + (fderivGt.map σ).eval (zc χ) * analyticAtEqDet χ ≠ 0 := by
            intro h0; apply decayLog; rw [hDistStrictBound, h0, zero_div]
          rw [ha, hb, hNatDegreeIdentity_48, hDistStrictBound, hderImpl, hbrImpl]
          have hw2Impl_2 : analyticAtEqDet χ ^ 2 = (G.map σ).eval (zc χ) := hw2Impl
          have hNatDegreeDerivative : (natDegreeInProof_4.derivativeInProof_2 (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) +
              (natDegreeInProof_4.derivativeInProof_5 (P.map σ) (S.map σ)).eval (zc χ) * analyticAtEqDet χ ≠ 0 := hMatrixNonneg_4
          have hNatDegreeDerivative_2 : (natDegreeInProof_4.derivativeInProof_2 (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) -
              (natDegreeInProof_4.derivativeInProof_5 (P.map σ) (S.map σ)).eval (zc χ) * analyticAtEqDet χ ≠ 0 := hAbsNegIdentity
          have hEvalDistinct_2 : (S.map σ).eval (zc χ) ≠ 0 := hLogLeZ
          have hEAImpl : (A.map σ).eval (zc χ) = 2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (natDegreeInProof_4.derivativeInProof_2 Gc AevalIdentitySubmoduleSystem Sc).eval (zc χ) := by
            rw [hA, hn1]
            simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat, eval_mul,
              eval_pow, eval_ofNat, natDegreeInProof_4.derivativeIdentity_43]
            rfl
          have algebraMapInProof_155 : (B.map σ).eval (zc χ) = -(2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (natDegreeInProof_4.derivativeInProof_5 idealInProof_3 Sc).eval (zc χ)) := by
            rw [hB, hn2]
            simp only [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_ofNat, eval_neg, eval_mul, eval_pow, eval_ofNat, natDegreeInProof_4.derivativeIdentity_33]
            rfl
          simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
          have hNatDegreeDerivative_3 : (natDegreeInProof_4.derivativeInProof_2 Gc AevalIdentitySubmoduleSystem Sc).eval (zc χ) ^ 2 -
              (natDegreeInProof_4.derivativeInProof_5 idealInProof_3 Sc).eval (zc χ) ^ 2 * analyticAtEqDet χ ^ 2 ≠ 0 := by
            rw [hw2Impl]; rwa [hN] at mulRightInProof
          rw [hEAImpl, algebraMapInProof_155, hN, ← hw2Impl_2]
          exact natDegreeInProof_4.aevalIdentity_65 hEvalDistinct_18 hLogLeZ hw0 hnum hMatrixNonneg_4 hAbsNegIdentity
      have hform : ∀ χ : {χ : regularOff j →+* ℂ //
          χ.comp (algebraMap k (regularOff j)) = σ ∧ χ ⟨j toOverBaseChange, hφA⟩ = T},
          ∀ (u : K) (hu : u ∈ natDegreeInProof_4.existsMvPolynomialAeval j) (pu aLePow injectiveIdentity : k[X]),
          u * aeval x injectiveIdentity = aeval x pu + aeval x aLePow * y →
          natDegreeInProof_4.pull j χ.1 ⟨_, hNatDegreeIdentity_40 injectiveIdentity⟩ ≠ 0 →
          natDegreeInProof_4.pull j χ.1 ⟨u, hu⟩ = ((pu.map σ).eval (zc χ.1) +
            (aLePow.map σ).eval (zc χ.1) * analyticAtEqDet χ.1) / (injectiveIdentity.map σ).eval (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩ u hu pu aLePow injectiveIdentity hr hNeInProof
        have hε := natDegreeInProof_4.pullIdentity_9 j χ h1
        have g1 := (hgood χ h1 h2).1
        have heightLeFinrank : (injectiveIdentity.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply hNeInProof
          rw [natDegreeInProof_4.aevalMembershipEqEval (natDegreeInProof_4.pull j χ) hcoImpl hcx hε injectiveIdentity le_rfl g1, h0,
            mul_zero]
        exact natDegreeInProof_4.evalIdentity_395 (natDegreeInProof_4.pull j χ) hcoImpl hcx hε hcyImpl hu hr g1 heightLeFinrank
      choose ii hzi hAevalEqChart hdi hwi hsum using key
      let emb : {χ : regularOff j →+* ℂ //
          χ.comp (algebraMap k (regularOff j)) = σ ∧ χ ⟨j toOverBaseChange, hφA⟩ = T} →
          (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) :=
        fun χ => ⟨ii χ, zc χ.1, hzi χ, hAevalEqChart χ, hdi χ⟩
      have hembImpl : Function.Injective emb := by
        intro hAevalEqRingHom hMetricIdentity_3 h12
        have hi : ii hAevalEqRingHom = ii hMetricIdentity_3 := congrArg Sigma.fst h12
        have hz : zc hAevalEqRingHom.1 = zc hMetricIdentity_3.1 :=
          congrArg (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => (s.2 : ℂ)) h12
        have hw : analyticAtEqDet hAevalEqRingHom.1 = analyticAtEqDet hMetricIdentity_3.1 := by rw [← hwi hAevalEqRingHom, ← hwi hMetricIdentity_3, hi, hz]
        obtain ⟨-, -, -, -, -, -, hHgood_3, hHgood_8, hHgood_5⟩ := hgood hAevalEqRingHom.1 hAevalEqRingHom.2.1 hAevalEqRingHom.2.2
        obtain ⟨-, -, -, -, -, -, -, hHgood_4, hHgood_6⟩ := hgood hMetricIdentity_3.1 hMetricIdentity_3.2.1 hMetricIdentity_3.2.2
        have hagImpl := natDegreeInProof_4.tagIdentity_2 (natDegreeInProof_4.pull j hAevalEqRingHom.1) (natDegreeInProof_4.pull j hMetricIdentity_3.1)
          (natDegreeInProof_4.pullIdentity_9 j hAevalEqRingHom.1 hAevalEqRingHom.2.1) (natDegreeInProof_4.pullIdentity_9 j hMetricIdentity_3.1 hMetricIdentity_3.2.1)
          ⟨toOverBaseChange, hahnSeries_11⟩ ⟨Dd, hHspanNatDegree_2⟩ (fun l => ⟨E l, hPowIdentity_19 l⟩) (hAevalEqRingHom.2.2.trans hMetricIdentity_3.2.2.symm)
          (by rw [hform hAevalEqRingHom Dd hHspanNatDegree_2 sumInProof naturalInProof_52 sD hDr hHgood_8, hform hMetricIdentity_3 Dd hHspanNatDegree_2 sumInProof naturalInProof_52 sD hDr hHgood_4, hz, hw])
          hHgood_3
          (fun l => by
            rw [hform hAevalEqRingHom (E l) (hPowIdentity_19 l) (pE l) (rangeNatDegree_23 l) (toNNRealInProof l) (hMulEqJ l) (hHgood_5 l),
              hform hMetricIdentity_3 (E l) (hPowIdentity_19 l) (pE l) (rangeNatDegree_23 l) (toNNRealInProof l) (hMulEqJ l) (hHgood_6 l), hz, hw])
          (fun f => by
            obtain ⟨R, hR⟩ := hspanImpl f.1 f.2
            refine ⟨R, Subtype.ext ?_⟩
            simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum,
              Polynomial.aeval_subalgebra_coe]
            exact hR)
        apply Subtype.ext
        ext v
        obtain ⟨f, hfo, hfv⟩ := (hplImpl v.1).1 v.2
        have hvImpl : v = ⟨j f, natDegreeInProof_4.subsetAdjoinMem_6 j hfo⟩ := Subtype.ext hfv.symm
        rw [hvImpl]
        exact hagImpl ⟨f, hfo⟩
      calc _ = ∑' χ, (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) =>
            hh s.1 s.2) (emb χ) := tsum_congr fun χ => hsum χ
        _ ≤ ∑' s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), hh s.1 s.2 :=
            ENNReal.tsum_comp_le_tsum_of_injective hembImpl
              (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => hh s.1 s.2)
        _ = _ := by rw [ENNReal.tsum_sigma', tsum_fintype]
    calc _ ≤ ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
          refine lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hUnivGtGood.measure_zero volume)] with T hT
          exact hSLeUniv T hT
      _ ≤ ∑ i, ∫⁻ z in U i, hh i z * ‖deriv (Φ i) z‖ₑ ^ 2 := natDegreeInProof_4.derivBound_3 pullInProof_26 hUo hNatDegreeLeG measurableInProof_44
      _ ≤ ∑ _i : Fin 4, eNNRealLeMetric pc Gc := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (setLIntegral_mono' (hUo i).measurableSet fun z hz => ?_).trans
            (setLIntegral_le_lintegral _ _)
          exact natDegreeInProof_4.normBoundInProof_138 (natDegreeInProof_4.colIdentityEqEval Gc i z) (natDegreeInProof_4.colIdentityNeZero hz.1)
      _ = 4 * eNNRealLeMetric pc Gc := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ ≤ 1 := hENNRealGt

end Arithmetic.MilnorWood.SharpnessExamples
