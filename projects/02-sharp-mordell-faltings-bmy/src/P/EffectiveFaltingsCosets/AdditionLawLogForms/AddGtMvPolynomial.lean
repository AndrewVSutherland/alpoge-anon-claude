module
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.PointSubringCondition
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MvPolynomialLawCondition_2
open MvPolynomial

section cardinalInProof_3
variable {k : Type} [Field k] {r : ℕ}

private theorem finsuppEqDegree_6 (α : Fin (r + 1) ⊕ Fin (r + 1) →₀ ℕ) :
    Finsupp.weight elimInProof_81 α + Finsupp.weight elimInProof_82 α = α.degree := by
  simp only [Finsupp.weight_apply, Finsupp.degree, ← Finsupp.sum_add]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i <;> simp [elimInProof_81, elimInProof_82]

theorem mvPolynomialInProof_581 (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    IsWeightedHomogeneousElimCondition (mvPolynomialInProof_321 d e p) d e := by
  refine ⟨?_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
  intro α hα
  rw [mvPolynomialInProof_321, coeff_weightedHomogeneousComponent] at hα
  split_ifs at hα with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hα
  · exact absurd rfl hα

private theorem mvPolynomialEqFinsupp_5 (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (α) :
    (mvPolynomialInProof_321 d e p).coeff α =
      if Finsupp.weight elimInProof_82 α = e then (if Finsupp.weight elimInProof_81 α = d then p.coeff α else 0)
      else 0 := by
  rw [mvPolynomialInProof_321, coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]

theorem mvPolynomialSubsetSupport (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    (mvPolynomialInProof_321 d e p).support ⊆ p.support := by
  intro α hα
  rw [mem_support_iff, mvPolynomialEqFinsupp_5] at hα
  rw [mem_support_iff]
  split_ifs at hα <;> simp_all

theorem mvPolynomialEqCoeff_15 {d e : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {α}
    (hα : α ∈ (mvPolynomialInProof_321 d e p).support) : (mvPolynomialInProof_321 d e p).coeff α = p.coeff α := by
  rw [mem_support_iff, mvPolynomialEqFinsupp_5] at hα
  rw [mvPolynomialEqFinsupp_5]
  split_ifs at hα ⊢ <;> simp_all

private theorem rangeEqP_2 {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {g : ℕ} (hp : p.totalDegree ≤ g) :
    ∑ d ∈ Finset.range (g + 1), ∑ e ∈ Finset.range (g + 1), mvPolynomialInProof_321 d e p = p := by
  ext α
  simp only [coeff_sum, mvPolynomialEqFinsupp_5]
  by_cases h : p.coeff α = 0
  · simp [h]
  · have hdegImpl : α.degree ≤ g := (le_totalDegree (mem_support_iff.mpr h)).trans hp
    have hw := finsuppEqDegree_6 α
    have h1 : Finsupp.weight elimInProof_81 α < g + 1 := by omega
    have h2 : Finsupp.weight elimInProof_82 α < g + 1 := by omega
    simp only [Finset.sum_ite_eq, Finset.mem_range, h1, h2, if_true]

private theorem aevalEqAlgebraMap_2 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem aevalIdentity_438 {q : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hq : IsWeightedHomogeneousElimCondition q d e) {L : Type} [CommRing L] [Algebra k L] (t s : L) (x y : Fin (r + 1) → L) :
    aeval (Sum.elim (t • x) (s • y)) q = t ^ d * s ^ e * aeval (Sum.elim x y) q := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have h1 : ∑ m, α (Sum.inl m) = d := by
    have := hq.1 (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type, elimInProof_81] using this
  have h2 : ∑ m, α (Sum.inr m) = e := by
    have := hq.2 (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type, elimInProof_82] using this
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1, h2]
  ring

theorem aevalIdentity_414 {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ} (hp : IsWeightedHomogeneousElimCondition p d e)
    {L : Type} [Field L] [Algebra k L] (t : L) (x : Fin (r + 1) → L) :
    aeval (t • x) (wittVector_3 p) = t ^ (d + e) * aeval x (wittVector_3 p) := by
  rw [aevalIdentity_128, aevalIdentity_128, aevalIdentity_438 hp, pow_add]

private theorem pderivEqZero_39 {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (hp : p.IsWeightedHomogeneous elimInProof_81 0) (m : Fin (r + 1)) : pderiv (Sum.inl m) p = 0 := by
  ext α
  rw [coeff_pderiv]
  by_cases h : p.coeff (α + Finsupp.single (Sum.inl m) 1) = 0
  · simp [h]
  · exfalso
    have := hp h
    have key : Finsupp.weight elimInProof_81 (Finsupp.single (Sum.inl m : Fin (r + 1) ⊕ Fin (r + 1)) 1) = 1 := by
      simp [Finsupp.weight_apply, Finsupp.sum_single_index, elimInProof_81]
    rw [map_add, key] at this
    omega

private theorem aevalIdentity_315 {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hp : IsWeightedHomogeneousElimCondition p d e) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) :
    ∑ m, x m * aeval x (wittVector_3 (pderiv (Sum.inl m) p)) = d * aeval x (wittVector_3 p) := by
  have h := congrArg (aeval (Sum.elim x x)) hp.1.sum_weight_X_mul_pderiv
  simp only [Fintype.sum_sum_type, elimInProof_81, Sum.elim_inl, Sum.elim_inr, one_smul, zero_smul,
    Finset.sum_const_zero, add_zero, map_sum, map_mul, aeval_X, map_nsmul, nsmul_eq_mul] at h
  simpa [aevalIdentity_128] using h

theorem lamIdentity_53 {lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hlam : ∀ i, IsWeightedHomogeneousElimCondition (lam i) d e) {R L : Type} [CommRing R] [Field L] [Algebra k L] [Algebra R L]
    (D : Derivation R L L) (o i : Fin (r + 1)) (t : L) (x : Fin (r + 1) → L) :
    aevalMvPolynomial_3 lam o i (t • x) D = t ^ (2 * (d + e)) * aevalMvPolynomial_3 lam o i x D := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ j m, pderiv (Sum.inl m) (lam j) = 0 := fun j m => pderivEqZero_39 (hlam j).1 m
    simp [aevalMvPolynomial_3, mvPolynomialInProof_319, h0, wittVector_3]
  · have hP : ∀ j m, aeval (t • x) (wittVector_3 (pderiv (Sum.inl m) (lam j))) =
        t ^ (d - 1 + e) * aeval x (wittVector_3 (pderiv (Sum.inl m) (lam j))) := fun j m =>
      aevalIdentity_414 ⟨(hlam j).1.pderiv (by simp [elimInProof_81]; omega), (hlam j).2.pderiv (by simp [elimInProof_82])⟩ t x
    have hQ : ∀ j, aeval (t • x) (wittVector_3 (lam j)) = t ^ (d + e) * aeval x (wittVector_3 (lam j)) := fun j =>
      aevalIdentity_414 (hlam j) t x
    have hD : ∀ m, D ((t • x) m) = t * D (x m) + x m * D t := fun m => by
      rw [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      try ring
    have hsum : ∑ m, aeval x (mvPolynomialInProof_319 lam o i m) * x m = 0 := by
      simp only [mvPolynomialInProof_319, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
      have e1 : ∑ m, aeval x (wittVector_3 (pderiv (Sum.inl m) (lam i))) * aeval x (wittVector_3 (lam o)) * x m =
          (∑ m, x m * aeval x (wittVector_3 (pderiv (Sum.inl m) (lam i)))) * aeval x (wittVector_3 (lam o)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
      have e2 : ∑ m, aeval x (wittVector_3 (lam i)) * aeval x (wittVector_3 (pderiv (Sum.inl m) (lam o))) * x m =
          aeval x (wittVector_3 (lam i)) * ∑ m, x m * aeval x (wittVector_3 (pderiv (Sum.inl m) (lam o))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [e1, e2, aevalIdentity_315 (hlam i), aevalIdentity_315 (hlam o)]
      ring
    set u := t ^ (d - 1 + e)
    have ht : t ^ (2 * (d + e)) = u * t ^ (d + e) * t := by
      rw [show 2 * (d + e) = (d - 1 + e) + (d + e) + 1 by omega, pow_add, pow_add, pow_one]
    have htermImpl : ∀ m, aeval (t • x) (mvPolynomialInProof_319 lam o i m) * D ((t • x) m) =
        t ^ (2 * (d + e)) * (aeval x (mvPolynomialInProof_319 lam o i m) * D (x m)) +
          u * t ^ (d + e) * D t * (aeval x (mvPolynomialInProof_319 lam o i m) * x m) := fun m => by
      simp only [mvPolynomialInProof_319, map_sub, map_mul, hP, hQ, hD]
      rw [ht]
      ring
    have hzeroImpl : ∑ m, u * t ^ (d + e) * D t * (aeval x (mvPolynomialInProof_319 lam o i m) * x m) = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    unfold aevalMvPolynomial_3
    rw [Finset.sum_congr rfl fun m _ => htermImpl m, Finset.sum_add_distrib, hzeroImpl, add_zero, Finset.mul_sum]

end cardinalInProof_3

private theorem valueEqZero_1296 {E : Type} [Field E] [Infinite E] {g : ℕ} (a : ℕ → E)
    (h : ∀ t : E, t ≠ 0 → ∑ d ∈ Finset.range (g + 1), t ^ d * a d = 0) : ∀ d ≤ g, a d = 0 := by
  classical
  intro d hd
  let p : Polynomial E := ∑ d ∈ Finset.range (g + 1), Polynomial.C (a d) * Polynomial.X ^ d
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_univ.diff (Set.finite_singleton (0 : E)))
    intro t ht
    have ht0Impl : t ≠ 0 := fun h0 => ht.2 h0
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, p, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h t ht0Impl]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have hc := congrArg (fun q : Polynomial E => q.coeff d) hp
  simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  simpa [Finset.mem_range, Nat.lt_succ_of_le hd] using hc

theorem addGtMvPolynomial_2 (S : UltrafilterTendstoTendstoCharZero) {m n g : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : Homogeneous σ) {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hL : PointSubringCondition S σ law) (hdegImpl : ∀ j l, (law j l).totalDegree ≤ g) :
    PointSubringCondition S σ fun (J : Fin n × Fin (g + 1) × Fin (g + 1)) l => mvPolynomialInProof_321 J.2.1 J.2.2 (law J.1 l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Infinite S.E := Infinite.of_injective (Nat.cast : ℕ → S.E) Nat.cast_injective
  intro P Q x y hP hQ hx hy
  obtain ⟨⟨j0Impl, analyticAtInProof, h0⟩, hs⟩ := hL P Q x y hP hQ hx hy
  have hdec : ∀ j l, ∑ d ∈ Finset.range (g + 1), ∑ e ∈ Finset.range (g + 1), mvPolynomialInProof_321 d e (law j l) = law j l :=
    fun j l => rangeEqP_2 (hdegImpl j l)
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply h0
    rw [← hdec j0Impl analyticAtInProof, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    simpa using hc (j0Impl, ⟨d, Finset.mem_range.mp hd⟩, ⟨e, Finset.mem_range.mp he⟩) analyticAtInProof
  · rintro ⟨j, d, e⟩ l hJImpl
    simp only at hJImpl ⊢
    have hw : (P - Q).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim x y) (law j0Impl l) := hs j0Impl analyticAtInProof h0
    set w : Fin (S.r + 1) → S.E := fun l => aeval (Sum.elim x y) (law j0Impl l) with algebraMapInProof_188
    set c : Fin (S.r + 1) → S.E := fun l => aeval (Sum.elim x y) (mvPolynomialInProof_321 d e (law j l)) with submoduleInProof_696
    have hminImpl : ∀ t s : S.E, t ≠ 0 → s ≠ 0 → ∀ a b, w a * aeval (Sum.elim (t • x) (s • y)) (law j b) =
        w b * aeval (Sum.elim (t • x) (s • y)) (law j a) := by
      intro t s ht hs0 a b
      obtain ⟨-, hs'⟩ := hL P Q (t • x) (s • y) hP hQ (hx.smul ht) (hy.smul hs0)
      by_cases hz : ∀ l, aeval (Sum.elim (t • x) (s • y)) (law j l) = 0
      · rw [hz a, hz b, mul_zero, mul_zero]
      · push Not at hz
        obtain ⟨l1, hl1Impl⟩ := hz
        obtain ⟨u, -, hu⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hw (hs' j l1 hl1Impl)
        have ha := congrFun hu a
        have hb := congrFun hu b
        simp only [Pi.smul_apply, smul_eq_mul] at ha hb
        rw [ha, hb]
        ring
    have hexpImpl : ∀ t s : S.E, ∀ b, aeval (Sum.elim (t • x) (s • y)) (law j b) =
        ∑ d' ∈ Finset.range (g + 1), t ^ d' * ∑ e' ∈ Finset.range (g + 1),
          s ^ e' * aeval (Sum.elim x y) (mvPolynomialInProof_321 d' e' (law j b)) := by
      intro t s b
      conv_lhs => rw [← hdec j b]
      simp only [map_sum, aevalIdentity_438 (mvPolynomialInProof_581 _ _ _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ => by ring
    have hcoefImpl : ∀ a b, w a * c b = w b * c a := by
      intro a b
      let F : ℕ → ℕ → S.E := fun d' e' => w a * aeval (Sum.elim x y) (mvPolynomialInProof_321 d' e' (law j b)) -
        w b * aeval (Sum.elim x y) (mvPolynomialInProof_321 d' e' (law j a))
      have hF : ∀ t s : S.E, t ≠ 0 → s ≠ 0 →
          ∑ d' ∈ Finset.range (g + 1), t ^ d' * ∑ e' ∈ Finset.range (g + 1), s ^ e' * F d' e' = 0 := by
        intro t s ht hs0
        have := hminImpl t s ht hs0 a b
        rw [hexpImpl, hexpImpl, ← sub_eq_zero] at this
        rw [← this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e' _ => by ring
      have hd : ∀ s : S.E, s ≠ 0 → ∀ d' ≤ g, ∑ e' ∈ Finset.range (g + 1), s ^ e' * F d' e' = 0 :=
        fun s hs0 => valueEqZero_1296 _ fun t ht => hF t s ht hs0
      have := valueEqZero_1296 (fun e' => F d e') (fun s hs0 => hd s hs0 d (by omega)) e (by omega)
      simp only [F, sub_eq_zero] at this
      exact this
    obtain ⟨a0, ha0⟩ : ∃ a0, w a0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw.lamNeZero (funext h)
    have hc0 : c a0 ≠ 0 := by
      intro h
      apply hJImpl
      have := hcoefImpl a0 l
      rw [h, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left ha0
    have algebraMapInProof_149 : c = (c a0 / w a0) • w := funext fun b => by
      simp only [Pi.smul_apply, smul_eq_mul]
      have := hcoefImpl a0 b
      field_simp
      linear_combination this
    change (P - Q).SrcCompatAevalIffTgtData c
    rw [algebraMapInProof_149]
    exact hw.smul (div_ne_zero hc0 ha0)

end Corollaries.LogCotangent.MvPolynomialLawCondition_2
