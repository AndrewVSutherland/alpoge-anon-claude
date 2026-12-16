import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData
import P.MilnorWoodMethod.HurwitzSystems.RangeEqMul
import P.MilnorWoodMethod.HurwitzSystems.CardQuotient
import P.MilnorWoodMethod.HurwitzSystems.ColOrder

open Equiv Equiv.Perm Function Finset Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.submoduleMatrix_2.PairwiseLeFinRangePowApplyEqSelfOfTheory

namespace Arithmetic.MilnorWood.TranspositionSystems



section Core
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma colEqOne_2 {col : Fin (d + 2) → ℕ} :
    cardLeAdd ({j | col j < 0} : Finset (Fin (d + 2))) = 1 := by
  have h : ({j | col j < 0} : Finset (Fin (d + 2))) = ∅ := by
    ext j
    simp
  rw [h, addEqOne_3]

omit [Fintype V] in
private lemma univIdentity_92 {ε : Fin (d + 2) → Sym2 V} {col : Fin (d + 2) → ℕ} {v : V}
    (hno : ∀ n t : ℕ, ¬subalgebraMvPolynomial ε univ v (cardLeAdd univ ^ n * cardLeAdd ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (n t : ℕ) : ∃ m : ℤ, endInProof_2 ε v (cardLeAdd univ ^ n * cardLeAdd ({j | col j < t} : Finset (Fin (d + 2)))) =
      endInProof_2 ε v (cardLeAdd univ ^ m) := by
  rcases t with _ | s
  · refine ⟨n, ?_⟩
    rw [colEqOne_2, mul_one, zpow_natCast]
  · have h := hno n s
    unfold subalgebraMvPolynomial at h
    push Not at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    convert hm using 4
    ext j
    simp only [mem_filter, mem_univ, true_and]
    omega

private lemma subLeRexp (hW : ForAllDataGenCondition) {ε : Fin (d + 2) → Sym2 V} (hr : IsDiagUnivCondition ε) {col : Fin (d + 2) → ℕ}
    (hcol : Monotone col) {v : V}
    (hno : ∀ n t : ℕ, ¬subalgebraMvPolynomial ε univ v (cardLeAdd univ ^ n * cardLeAdd ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (w : V) (t : ℕ) : ∃ m : ℤ, endInProof_2 ε w (cardLeAdd ({j | col j = t} : Finset (Fin (d + 2)))) =
      endInProof_2 ε w (cardLeAdd univ ^ m) := by
  obtain ⟨n, hn⟩ := hr.2 v (subalgebraMatrixInl ε w (cardLeAdd ({j | col j < t} : Finset (Fin (d + 2))))⁻¹)
  obtain ⟨m₀, h₀⟩ := univIdentity_92 hno n t
  obtain ⟨m₁, h₁⟩ := univIdentity_92 hno n (t + 1)
  have hw : subalgebraMatrixInl ε v (cardLeAdd univ ^ n * cardLeAdd ({j | col j < t} : Finset (Fin (d + 2)))) = w := by
    rw [mulIdentity_471 hW, hn, ← mulIdentity_471 hW, inv_mul_cancel, wIdentity_17 hW]
  have hw₀ : subalgebraMatrixInl ε v (cardLeAdd univ ^ m₀) = w := by
    rw [← arithmeticSubmoduleMatrixEq hW, ← h₀, arithmeticSubmoduleMatrixEq hW, hw]
  refine ⟨m₁ - m₀, ?_⟩
  have e1 := h₁
  rw [colIdentity_7 hcol, ← mul_assoc, mulIdentity_437 hW, h₀, hw] at e1
  have e2 : endInProof_2 ε v (cardLeAdd univ ^ m₁) =
      endInProof_2 ε v (cardLeAdd univ ^ m₀) * endInProof_2 ε w (cardLeAdd univ ^ (m₁ - m₀)) := by
    rw [← hw₀, ← mulIdentity_437 hW, ← zpow_add]
    congr 2
    omega
  rw [e2] at e1
  exact mul_left_cancel e1

private lemma rangeEqCard_6 (hW : ForAllDataGenCondition) (hC : MvPolynomialReflMoveIntegerCases) {ε : Fin (d + 2) → Sym2 V} (hr : IsDiagUnivCondition ε)
    {v : V} (hvImpl : ¬ClosedImpl ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ} (hT : ∀ j, col j < T)
    (M : V → ℕ → ℤ)
    (hM : ∀ w t, endInProof_2 ε w (cardLeAdd ({j | col j = t} : Finset (Fin (d + 2)))) = endInProof_2 ε w (cardLeAdd univ ^ M w t)) :
    ∑ t ∈ range T, ∑ u, M u t = Fintype.card V := by
  have hinj : ∀ w, Function.Injective fun m : ℤ => endInProof_2 ε w (cardLeAdd univ ^ m) :=
    fun w => ((hC d V ε univ w).1 (notClosedUniv hW hr hvImpl w)).1
  have hSeqEqRange : ∀ w t, endInProof_2 ε w (cardLeAdd ({j | col j < t} : Finset (Fin (d + 2)))) =
      endInProof_2 ε w (cardLeAdd univ ^ ∑ s ∈ range t, M (subalgebraMatrixInl ε w (cardLeAdd ({j | col j < s} : Finset (Fin (d + 2))))) s) := by
    intro w t
    induction t with
    | zero => rw [colEqOne_2, range_zero, sum_empty, zpow_zero]
    | succ t ih =>
      have hd : subalgebraMatrixInl ε w (cardLeAdd univ ^ ∑ s ∈ range t,
          M (subalgebraMatrixInl ε w (cardLeAdd ({j | col j < s} : Finset (Fin (d + 2))))) s) =
          subalgebraMatrixInl ε w (cardLeAdd ({j | col j < t} : Finset (Fin (d + 2)))) := by
        rw [← arithmeticSubmoduleMatrixEq hW, ← ih, arithmeticSubmoduleMatrixEq hW]
      rw [colIdentity_7 hcol, mulIdentity_437 hW, ih, hM, sum_range_succ, zpow_add,
        mulIdentity_437 hW _ w (cardLeAdd univ ^ _), hd]
  have h1 : ∀ w, ∑ s ∈ range T, M (subalgebraMatrixInl ε w (cardLeAdd ({j | col j < s} : Finset (Fin (d + 2))))) s = 1 := by
    intro w
    apply hinj w
    simp only
    rw [← hSeqEqRange, colEqUniv hT, zpow_one]
  calc ∑ t ∈ range T, ∑ u, M u t
      = ∑ t ∈ range T, ∑ w, M (subalgebraMatrixInl ε w (cardLeAdd ({j | col j < t} : Finset (Fin (d + 2))))) t := by
        refine sum_congr rfl fun t _ => ?_
        exact (Equiv.sum_comp (permInProof_3 hW ε (cardLeAdd ({j | col j < t} : Finset (Fin (d + 2)))))
          (fun u => M u t)).symm
    _ = ∑ w, ∑ t ∈ range T, M (subalgebraMatrixInl ε w (cardLeAdd ({j | col j < t} : Finset (Fin (d + 2))))) t := sum_comm
    _ = ∑ _w : V, (1 : ℤ) := sum_congr rfl fun w _ => h1 w
    _ = Fintype.card V := by simp

private lemma powEqUniv_2 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, endInProof_2 ε w (cardLeAdd S) = endInProof_2 ε w (cardLeAdd univ ^ M w)) (w : V) (n : ℕ) :
    endInProof_2 ε w (cardLeAdd S ^ n) = endInProof_2 ε w (cardLeAdd univ ^
      ∑ j ∈ range n, M ((permInProof_3 hW ε (cardLeAdd S))^[j] w)) := by
  induction n with
  | zero => simp [oneIdentity_94 hW]
  | succ n ih =>
    have hx : subalgebraMatrixInl ε w (cardLeAdd univ ^ ∑ j ∈ range n, M ((permInProof_3 hW ε (cardLeAdd S))^[j] w)) =
        (permInProof_3 hW ε (cardLeAdd S))^[n] w := by
      rw [← arithmeticSubmoduleMatrixEq hW ε w (cardLeAdd univ ^ _), ← ih, arithmeticSubmoduleMatrixEq hW, permEqPow_2 hW]
    rw [pow_succ, mulIdentity_437 hW, ih, ← permEqPow_2 hW ε (cardLeAdd S) n w, hM, Finset.sum_range_succ,
      zpow_add, mulIdentity_437 hW, hx]

private lemma minimalPeriodEqUniv (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, endInProof_2 ε w (cardLeAdd S) = endInProof_2 ε w (cardLeAdd univ ^ M w)) (w : V) :
    endInProof_2 ε w (cardLeAdd S ^ minimalPeriod (permInProof_3 hW ε (cardLeAdd S)) w) = endInProof_2 ε w (cardLeAdd univ ^
      ∑ j ∈ range (minimalPeriod (permInProof_3 hW ε (cardLeAdd S)) w), M ((permInProof_3 hW ε (cardLeAdd S))^[j] w)) :=
  powEqUniv_2 hW ε S M hM w _

omit [DecidableEq V] in
private lemma minimalPeriodPos (τ : Perm V) (v : V) : 0 < minimalPeriod τ v := by
  have h : IsPeriodicPt τ (orderOf τ) v := by
    show τ^[orderOf τ] v = v
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  exact h.minimalPeriod_pos (orderOf_pos τ)

private lemma minimalPeriodEqW (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (w : V) : subalgebraMatrixInl ε w (cardLeAdd S ^ minimalPeriod (permInProof_3 hW ε (cardLeAdd S)) w) = w := by
  rw [← permEqPow_2 hW]
  exact isPeriodicPt_minimalPeriod _ w

private lemma rangeIffClosed (hW : ForAllDataGenCondition) (hC : MvPolynomialReflMoveIntegerCases) {ε : Fin (d + 2) → Sym2 V} (hr : IsDiagUnivCondition ε)
    {v : V} (hvImpl : ¬ClosedImpl ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, endInProof_2 ε w (cardLeAdd S) = endInProof_2 ε w (cardLeAdd univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (permInProof_3 hW ε (cardLeAdd S)) w), M ((permInProof_3 hW ε (cardLeAdd S))^[j] w) = 0 ↔
      ClosedImpl ε S w := by
  set ℓ := minimalPeriod (permInProof_3 hW ε (cardLeAdd S)) w
  set s := ∑ j ∈ range ℓ, M ((permInProof_3 hW ε (cardLeAdd S))^[j] w)
  have hℓ : 0 < ℓ := minimalPeriodPos _ w
  have hretImpl := minimalPeriodEqW hW ε S w
  have hγ : endInProof_2 ε w (cardLeAdd S ^ ℓ) = endInProof_2 ε w (cardLeAdd univ ^ s) := minimalPeriodEqUniv hW ε S M hM w
  have hds : subalgebraMatrixInl ε w (cardLeAdd univ ^ s) = w := by
    rw [← arithmeticSubmoduleMatrixEq hW ε w (cardLeAdd univ ^ s), ← hγ, arithmeticSubmoduleMatrixEq hW, hretImpl]
  have hinj := ((hC d V ε univ w).1 (notClosedUniv hW hr hvImpl w)).1
  constructor
  · intro h0
    refine ⟨ℓ, hℓ, ?_⟩
    rw [hγ, h0, zpow_zero, oneIdentity_94 hW]
  · rintro ⟨n, hn, h1⟩
    have hdn : subalgebraMatrixInl ε w (cardLeAdd S ^ n) = w := by rw [← arithmeticSubmoduleMatrixEq hW, h1, wIdentity_17 hW]
    have e1 : endInProof_2 ε w (cardLeAdd S ^ (ℓ * n)) = (endInProof_2 ε w (cardLeAdd univ ^ s)) ^ n := by
      rw [pow_mul, powIdentity_175 hW ε _ w hretImpl, hγ]
    have e2 : endInProof_2 ε w (cardLeAdd S ^ (ℓ * n)) = 1 := by
      rw [mul_comm, pow_mul, powIdentity_175 hW ε _ w hdn, h1, one_pow]
    have e3Impl : (endInProof_2 ε w (cardLeAdd univ ^ s)) ^ n = endInProof_2 ε w (cardLeAdd univ ^ (s * (n : ℤ))) := by
      rw [← powIdentity_175 hW ε _ w hds, zpow_mul, zpow_natCast]
    have h3 : endInProof_2 ε w (cardLeAdd univ ^ (s * (n : ℤ))) = endInProof_2 ε w (cardLeAdd univ ^ (0 : ℤ)) := by
      rw [← e3Impl, ← e1, e2, zpow_zero, oneIdentity_94 hW]
    rcases mul_eq_zero.1 (hinj h3) with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hn.ne')

private lemma rangeEqCard_8 (hB : AnalyticOnNhdSubfieldCondition) (hW : ForAllDataGenCondition) (hC : MvPolynomialReflMoveIntegerCases) {ε : Fin (d + 2) → Sym2 V}
    (hr : IsDiagUnivCondition ε) {v : V} (hvImpl : ¬ClosedImpl ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, endInProof_2 ε w (cardLeAdd S) = endInProof_2 ε w (cardLeAdd univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (permInProof_3 hW ε (cardLeAdd S)) w), M ((permInProof_3 hW ε (cardLeAdd S))^[j] w) = 0 ∨
      (Fintype.card V : ℤ) ≤ ∑ j ∈ range (minimalPeriod (permInProof_3 hW ε (cardLeAdd S)) w),
        M ((permInProof_3 hW ε (cardLeAdd S))^[j] w) := by
  have hiff := rangeIffClosed hW hC hr hvImpl S M hM w
  set ℓ := minimalPeriod (permInProof_3 hW ε (cardLeAdd S)) w
  set s := ∑ j ∈ range ℓ, M ((permInProof_3 hW ε (cardLeAdd S))^[j] w)
  have hℓ : 0 < ℓ := minimalPeriodPos _ w
  have hretImpl := minimalPeriodEqW hW ε S w
  have hγ : endInProof_2 ε w (cardLeAdd S ^ ℓ) = endInProof_2 ε w (cardLeAdd univ ^ s) := minimalPeriodEqUniv hW ε S M hM w
  have hds : subalgebraMatrixInl ε w (cardLeAdd univ ^ s) = w := by
    rw [← arithmeticSubmoduleMatrixEq hW ε w (cardLeAdd univ ^ s), ← hγ, arithmeticSubmoduleMatrixEq hW, hretImpl]
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exfalso
    have hnS : ¬ClosedImpl ε S w := fun h => hs.ne (hiff.2 h)
    set γ := endInProof_2 ε w (cardLeAdd univ ^ s) with gcdInProof_6
    have hS2 := ((hC d V ε S w).1 hnS).2 (ℓ : ℤ) ((2 * ℓ : ℕ) : ℤ) (by push_cast; omega)
      (Or.inl (by exact_mod_cast hℓ))
    have a1 : endInProof_2 ε w (cardLeAdd S ^ (ℓ : ℤ)) = γ := by rw [zpow_natCast, hγ]
    have a2 : endInProof_2 ε w (cardLeAdd S ^ ((2 * ℓ : ℕ) : ℤ)) = γ ^ 2 := by
      rw [zpow_natCast, mul_comm, pow_mul, powIdentity_175 hW ε _ w hretImpl, hγ]
    have hU := ((hC d V ε univ w).1 (notClosedUniv hW hr hvImpl w)).2 (2 * s) s (by omega) (Or.inr hs)
    have b1Impl : endInProof_2 ε w (cardLeAdd univ ^ (2 * s)) = γ ^ 2 := by
      have : (cardLeAdd univ ^ (2 * s) : Order.DualNumberInProof (d + 2)) = (cardLeAdd univ ^ s) ^ 2 := by
        rw [pow_two, ← zpow_add, two_mul]
      rw [this, powIdentity_175 hW ε _ w hds]
    rw [a1, a2] at hS2
    rw [b1Impl, ← gcdInProof_6] at hU
    unfold cardIdentity_7 at hS2 hU
    have i1Impl : γ⁻¹ * γ ^ 2 = γ := by group
    have i2Impl : (γ ^ 2)⁻¹ * γ = γ⁻¹ := by group
    rw [i1Impl] at hS2
    rw [i2Impl, (hB (d + 2)).2.2.1] at hU
    omega
  · exact Or.inl hs
  · right
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s = k := ⟨s.toNat, (Int.toNat_of_nonneg hs.le).symm⟩
    rw [hk, zpow_natCast] at hds
    rw [hk]
    exact_mod_cast cardLeN_6 hW hr w k (by omega) hds

omit [DecidableEq V] in
private lemma sameCycleIffMinimalPeriod (τ : Perm V) (v w : V) :
    SameCycle τ v w ↔ ∃ j < minimalPeriod τ v, τ^[j] v = w := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % minimalPeriod τ v, Nat.mod_lt _ (minimalPeriodPos τ v), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hn]
  · rintro ⟨j, -, rfl⟩
    exact ⟨j, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

open scoped Classical in
private lemma sumEqQuotient (τ : Perm V) (f : V → ℤ) :
    ∑ v, f v = ∑ q : Quotient (SameCycle.setoid τ), ∑ j ∈ range (minimalPeriod τ q.out), f (τ^[j] q.out) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ))) f]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hsetImpl : Finset.univ.filter (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ)) = q) =
      (Finset.range (minimalPeriod τ q.out)).image (τ^[·] q.out) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [← (sameCycleIffMinimalPeriod τ q.out v)]
    conv_lhs => rw [← Quotient.out_eq q]
    rw [Quotient.eq]
    exact ⟨fun hvImpl => hvImpl.symm, fun hvImpl => hvImpl.symm⟩
  rw [hsetImpl, Finset.sum_image fun a ha b hb e => iterate_injOn_Iio_minimalPeriod (by simpa using ha)
    (by simpa using hb) e]

private lemma rangeEqCard_7 (hB : AnalyticOnNhdSubfieldCondition) (hW : ForAllDataGenCondition) (hC : MvPolynomialReflMoveIntegerCases) {ε : Fin (d + 2) → Sym2 V}
    (hr : IsDiagUnivCondition ε) {v : V} (hvImpl : ¬ClosedImpl ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ}
    (hT : ∀ j, col j < T) (M : V → ℕ → ℤ)
    (hM : ∀ w t, endInProof_2 ε w (cardLeAdd ({j | col j = t} : Finset (Fin (d + 2)))) = endInProof_2 ε w (cardLeAdd univ ^ M w t)) :
    ∃ t₀ < T, ∃ u₀, ∑ j ∈ range (minimalPeriod (permInProof_3 hW ε (cardLeAdd ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀),
        M ((permInProof_3 hW ε (cardLeAdd ({j | col j = t₀} : Finset (Fin (d + 2)))))^[j] u₀) t₀ = Fintype.card V ∧
      ∀ t < T, ∀ w, ¬ClosedImpl ε ({j | col j = t} : Finset (Fin (d + 2))) w →
        t = t₀ ∧ SameCycle (permInProof_3 hW ε (cardLeAdd ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀ w := by
  classical
  set τ : ℕ → Perm V := fun t => permInProof_3 hW ε (cardLeAdd ({j | col j = t} : Finset (Fin (d + 2)))) with hτ
  set sublatticeSub : ℕ → V → ℤ := fun t w => ∑ j ∈ range (minimalPeriod (τ t) w), M ((τ t)^[j] w) t with hCS
  have hnn : ∀ t w, 0 ≤ sublatticeSub t w := fun t w => by
    rcases rangeEqCard_8 hB hW hC hr hvImpl _ (M · t) (hM · t) w with h | h
    · exact h.ge
    · exact le_trans (by positivity) h
  have hgeImpl : ∀ t w, sublatticeSub t w ≠ 0 → (Fintype.card V : ℤ) ≤ sublatticeSub t w := fun t w h0 =>
    (rangeEqCard_8 hB hW hC hr hvImpl _ (M · t) (hM · t) w).resolve_left h0
  have hzeroImpl : ∀ t w, sublatticeSub t w = 0 ↔ ClosedImpl ε ({j | col j = t} : Finset (Fin (d + 2))) w := fun t w =>
    rangeIffClosed hW hC hr hvImpl _ (M · t) (hM · t) w
  have hsum := rangeEqCard_6 hW hC hr hvImpl hcol hT M hM
  have hcyc : ∀ t, ∑ u, M u t = ∑ q : Quotient (SameCycle.setoid (τ t)), sublatticeSub t q.out := fun t =>
    sumEqQuotient (τ t) (M · t)
  simp only [hcyc] at hsum
  have hcard : (0 : ℤ) < Fintype.card V := by
    have : Nonempty V := ⟨v⟩
    exact_mod_cast Fintype.card_pos
  obtain ⟨t₀, ht₀, q₀, hq₀⟩ : ∃ t₀ ∈ range T, ∃ q₀ : Quotient (SameCycle.setoid (τ t₀)), sublatticeSub t₀ q₀.out ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun q _ => h t ht q] at hsum
    omega
  have hF : ∀ t, 0 ≤ ∑ q : Quotient (SameCycle.setoid (τ t)), sublatticeSub t q.out := fun t =>
    Finset.sum_nonneg fun q _ => hnn t q.out
  rw [← Finset.add_sum_erase _ _ ht₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)] at hsum
  have hSumNonnegIdentity_27 := Finset.sum_nonneg fun t (_ : t ∈ (range T).erase t₀) => hF t
  have hSumNonnegIdentity_28 := Finset.sum_nonneg fun q (_ : q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀) =>
    hnn t₀ q.out
  have hOutIdentity_3 := hgeImpl t₀ q₀.out hq₀
  have hr1 : ∑ t ∈ (range T).erase t₀, ∑ q : Quotient (SameCycle.setoid (τ t)), sublatticeSub t q.out = 0 := by linarith
  have hr2Impl : ∑ q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀, sublatticeSub t₀ q.out = 0 := by
    linarith
  have hout : ∀ t (w : V), ClosedImpl ε ({j | col j = t} : Finset (Fin (d + 2)))
      (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out → ClosedImpl ε ({j | col j = t} : Finset (Fin (d + 2))) w := by
    intro t w h
    have hs : SameCycle (τ t) (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out w := Quotient.mk_out (s := SameCycle.setoid (τ t)) w
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk, ← Equiv.Perm.iterate_eq_pow]
    clear hk hs
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact closedInProof_11 hW ε _ _ ih
  refine ⟨t₀, Finset.mem_range.1 ht₀, q₀.out, by linarith, fun t ht w hw => ?_⟩
  have hNeInProof : sublatticeSub t (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out ≠ 0 := fun h0 => hw (hout t w ((hzeroImpl t _).1 h0))
  have httImpl : t = t₀ := by
    by_contra httImpl
    have hmem : t ∈ (range T).erase t₀ := Finset.mem_erase.2 ⟨httImpl, Finset.mem_range.2 ht⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hF t).1 hr1 t hmem
    exact hNeInProof ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 h1 _ (Finset.mem_univ _))
  subst httImpl
  refine ⟨rfl, ?_⟩
  have hq : (⟦w⟧ : Quotient (SameCycle.setoid (τ t))) = q₀ := by
    by_contra hq
    exact hNeInProof ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 hr2Impl _
      (Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩))
  rw [← hq]
  exact Quotient.mk_out (s := SameCycle.setoid (τ t)) w

omit [DecidableEq V] in
private lemma rangeIdentity_253 (τ : Perm V) (f : V → ℤ) (w : V) (m : ℕ) :
    ∑ j ∈ range (minimalPeriod τ (τ^[m] w)), f (τ^[j] (τ^[m] w)) =
      ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, Function.iterate_succ_apply']
    generalize τ^[m] w = x
    have hx : x ∈ periodicPts τ := mk_mem_periodicPts (minimalPeriodPos τ x) (isPeriodicPt_minimalPeriod τ x)
    rw [minimalPeriod_apply hx]
    obtain ⟨k, hk⟩ : ∃ k, minimalPeriod τ x = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (minimalPeriodPos τ x).ne'
    have h2 : τ^[k + 1] x = x := by rw [← hk]; exact isPeriodicPt_minimalPeriod τ x
    rw [hk]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    have h1 : ∀ j, τ^[j] (τ x) = τ^[j + 1] x := fun j => (Function.iterate_succ_apply τ j x).symm
    simp only [h1, h2, Function.iterate_zero_apply]

private lemma cardEqAdd_17 (hN : MvPolynomialHouseExpHouseData) (hB : AnalyticOnNhdSubfieldCondition) (hW : ForAllDataGenCondition) (hBC : ForAllDataIccCondition)
    {ε : Fin (d + 2) → Sym2 V} (hr : IsDiagUnivCondition ε) {v : V} (hvImpl : ¬ClosedImpl ε univ v) (S : Finset (Fin (d + 2))) (u₀ : V)
    (minimalPeriodInProof : endInProof_2 ε u₀ (cardLeAdd S ^ minimalPeriod (permInProof_3 hW ε (cardLeAdd S)) u₀) =
      endInProof_2 ε u₀ (cardLeAdd univ ^ Fintype.card V))
    (hnc : ¬ClosedImpl ε S u₀)
    (hclImpl : ∀ w, ¬SameCycle (permInProof_3 hW ε (cardLeAdd S)) u₀ w →
      endInProof_2 ε w (cardLeAdd S ^ minimalPeriod (permInProof_3 hW ε (cardLeAdd S)) w) = 1) :
    S.card + cardQuotInProof_2 ε S = d + 3 := by
  classical
  set τ := permInProof_3 hW ε (cardLeAdd S) with hτ
  set σ := permInProof_3 hW ε (cardLeAdd (univ : Finset (Fin (d + 2)))) with hσ
  set codRestrictDual : V → ℤ := fun w => ((existsNumberFieldFinrank (endInProof_2 ε w (cardLeAdd S))).length : ℤ) with hkS
  set kUImpl : V → ℤ := fun w => ((existsNumberFieldFinrank (endInProof_2 ε w (cardLeAdd (univ : Finset (Fin (d + 2)))))).length : ℤ) with hLeRflIdentity
  have hNeInProof : ∀ i, ∃ x, x ∈ ε i := fun i => Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) (ε i)
  have hFinitePlaceEqLog : ∑ w, codRestrictDual w = 2 * S.card := by
    have h := (hBC d V ε S).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ S | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = S := by
      ext i
      simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
      exact fun _ => hNeInProof i
    rw [hf] at h
    simp only [hkS]
    exact_mod_cast h
  have hLogEqBy_25 : ∑ w, kUImpl w = 2 * (d + 2) := by
    have h := (hBC d V ε univ).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ (univ : Finset (Fin (d + 2))) | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact hNeInProof i
    rw [hf, card_univ, Fintype.card_fin] at h
    simp only [hLeRflIdentity]
    exact_mod_cast h
  have hMinimalPeriodIdentity : 0 < minimalPeriod τ u₀ := minimalPeriodPos τ u₀
  obtain ⟨n, hn⟩ : ∃ n, minimalPeriod τ u₀ = n + 1 := ⟨minimalPeriod τ u₀ - 1, by omega⟩
  have hwS := (hBC d V ε S).1 u₀ n (fun j hj h1 => hnc ⟨j, by simp at hj; omega, h1⟩)
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have hnuImpl := notClosedUniv hW hr hvImpl u₀
  have hwUImpl := (hBC d V ε univ).1 u₀ m (fun j hj h1 => hnuImpl ⟨j, by simp at hj; omega, h1⟩)
  rw [← hn, minimalPeriodInProof, hm] at hwS
  rw [hwS] at hwUImpl
  have hp : Fintype.card V ≤ minimalPeriod σ u₀ := by
    apply cardLeN_6 hW hr u₀ _ (minimalPeriodPos σ u₀)
    rw [← permEqPow_2 hW]
    exact isPeriodicPt_minimalPeriod σ u₀
  have hinj : ∀ a ∈ range (Fintype.card V), ∀ b ∈ range (Fintype.card V), σ^[a] u₀ = σ^[b] u₀ → a = b := by
    intro a ha b hb e
    simp only [mem_range] at ha hb
    exact iterate_injOn_Iio_minimalPeriod (by simp; omega) (by simp; omega) e
  have himgImpl : (range (Fintype.card V)).image (fun j => σ^[j] u₀) = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun a ha b hb e => hinj a ha b hb e), card_range]
  have hU : ∑ j ∈ range (m + 1), kUImpl (subalgebraMatrixInl ε u₀ (cardLeAdd univ ^ j)) = 2 * (d + 2) := by
    rw [← hm, ← hLogEqBy_25, ← himgImpl, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [permEqPow_2 hW]
  have hL : ∑ j ∈ range (minimalPeriod τ u₀), codRestrictDual (τ^[j] u₀) =
      2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 * (minimalPeriod τ u₀ : ℤ) := by
    have e : ∑ j ∈ range (minimalPeriod τ u₀), codRestrictDual (τ^[j] u₀) =
        ∑ j ∈ range (n + 1), ((existsNumberFieldFinrank (endInProof_2 ε (subalgebraMatrixInl ε u₀ (cardLeAdd S ^ j)) (cardLeAdd S))).length : ℤ) := by
      rw [hn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hkS, hτ, permEqPow_2 hW]
    rw [e, hn, hm]
    rw [hn] at hwUImpl
    simp only [hLeRflIdentity] at hU
    push_cast
    linarith
  have hcyc : ∀ w, ¬SameCycle τ u₀ w →
      ∑ j ∈ range (minimalPeriod τ w), codRestrictDual (τ^[j] w) = 2 * (minimalPeriod τ w : ℤ) - 2 := by
    intro w hw
    have hminImpl : ∀ j, 0 < j → j < minimalPeriod τ w → endInProof_2 ε w (cardLeAdd S ^ j) ≠ 1 := by
      intro j hj hAddLeN h
      have hd : τ^[j] w = w := by
        rw [hτ, permEqPow_2 hW, ← arithmeticSubmoduleMatrixEq hW, h, wIdentity_17 hW]
      exact absurd ((IsPeriodicPt.minimalPeriod_le hj hd)) (by omega)
    have h := Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.RelOfPairwiseConsIsChainTheory_2.rangeEqMul_5 hN hB hW hBC ε S w
      (minimalPeriod τ w) (minimalPeriodPos τ w) (hclImpl w hw) hminImpl
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hkS, hτ, permEqPow_2 hW]
  set c : ℤ := 2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 with hc
  set f : V → ℤ := fun w => codRestrictDual w - 2 - if w = u₀ then c else 0 with hf
  have hfc : ∀ w, ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) = -2 := by
    intro w
    by_cases h : SameCycle τ u₀ w
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow] at hk
      rw [← hk, rangeIdentity_253]
      simp only [hf, Finset.sum_sub_distrib, hL, Finset.sum_const, card_range, nsmul_eq_mul]
      have honeImpl : ∑ j ∈ range (minimalPeriod τ u₀), (if τ^[j] u₀ = u₀ then c else 0) = c := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          rw [ite_eq_right_iff]
          intro e
          simp only [mem_range] at hj
          exact absurd (IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hj0) e) (by omega)
        · intro h0
          simp at h0
          omega
      rw [honeImpl, hc]
      ring
    · have hz : ∀ j, (if τ^[j] w = u₀ then c else 0) = 0 := by
        intro j
        rw [ite_eq_right_iff]
        intro e
        exact (h ⟨-(j : ℤ), by rw [← e, zpow_neg, zpow_natCast, Equiv.Perm.iterate_eq_pow]; simp⟩).elim
      simp only [hf, Finset.sum_sub_distrib, hcyc w h, hz, Finset.sum_const_zero, Finset.sum_const, card_range,
        nsmul_eq_mul]
      ring
  have coeffInProof_52 := Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.NotIsPeriodicPtOfPosOfLtMinimalTheory.sumEqCardQuotient τ f (-2) hfc
  have hcc : cardQuotInProof_2 ε S = Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.NotIsPeriodicPtOfPosOfLtMinimalTheory.cardQuotient τ :=
    Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.NotIsPeriodicPtOfPosOfLtMinimalTheory.cardEqCardQuotient τ
  simp only [hf, Finset.sum_sub_distrib, hFinitePlaceEqLog, Finset.sum_const, card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', mem_univ, ite_true] at coeffInProof_52
  rw [hcc]
  have : (S.card : ℤ) + (Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.NotIsPeriodicPtOfPosOfLtMinimalTheory.cardQuotient τ : ℤ) = d + 3 := by
    rw [hc] at coeffInProof_52
    linarith
  exact_mod_cast this

private lemma powIdentity_1052 (hW : ForAllDataGenCondition) (hC : MvPolynomialReflMoveIntegerCases) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (u₀ : V) (hclImpl : ∀ w, ¬SameCycle (permInProof_3 hW ε (cardLeAdd S)) u₀ w → ClosedImpl ε S w) (w : V)
    (g : Order.DualNumberInProof (d + 2)) (hg : g ∈ intermediateFieldGt S) : ∃ n : ℕ, subalgebraMatrixInl ε w g = subalgebraMatrixInl ε w (cardLeAdd S ^ n) := by
  have hA : ∀ x, ClosedImpl ε S x → ∀ h ∈ intermediateFieldGt S, SameCycle (permInProof_3 hW ε (cardLeAdd S)) x (subalgebraMatrixInl ε x h) := by
    intro x hx h hh
    have hExpIdentity_24 : ¬subalgebraMvPolynomial ε S x h := fun hoff => ((hC d V ε S x).2 h hh hoff).1 hx
    simp only [subalgebraMvPolynomial, not_forall, not_not] at hExpIdentity_24
    obtain ⟨n, hn⟩ := hExpIdentity_24
    refine ⟨n, ?_⟩
    rw [permEqPow_3, ← arithmeticSubmoduleMatrixEq hW ε x h, hn, arithmeticSubmoduleMatrixEq hW]
  have hscImpl : SameCycle (permInProof_3 hW ε (cardLeAdd S)) w (subalgebraMatrixInl ε w g) := by
    by_cases hw : ClosedImpl ε S w
    · exact hA w hw g hg
    have hw' : SameCycle (permInProof_3 hW ε (cardLeAdd S)) u₀ w := by
      by_contra h
      exact hw (hclImpl w h)
    by_cases hx : ClosedImpl ε S (subalgebraMatrixInl ε w g)
    · have h := hA _ hx g⁻¹ (inv_mem hg)
      rw [← mulIdentity_471 hW, mul_inv_cancel, wIdentity_17 hW] at h
      exact h.symm
    · have hx' : SameCycle (permInProof_3 hW ε (cardLeAdd S)) u₀ (subalgebraMatrixInl ε w g) := by
        by_contra h
        exact hx (hclImpl _ h)
      exact hw'.symm.trans hx'
  obtain ⟨n, hn⟩ := hscImpl.exists_nat_pow_eq
  exact ⟨n, by rw [← hn, permEqPow]⟩

end Core

theorem colUniv : SubmoduleMatrixCondition_22 := by
  intro hN hB hW hC hBC d V _ _ ε col v hr hcol hvImpl
  classical
  by_cases hoff : ∃ n t : ℕ, subalgebraMvPolynomial ε univ v (cardLeAdd univ ^ n * cardLeAdd ({j | col j ≤ t} : Finset (Fin (d + 2))))
  · exact Or.inl hoff
  right
  push Not at hoff
  choose M hM using subLeRexp hW hr hcol hoff
  set T := (univ : Finset (Fin (d + 2))).sup col + 1 with hTdef
  have hT : ∀ j, col j < T := fun j => Nat.lt_succ_of_le (le_sup (mem_univ j))
  obtain ⟨t₀, ht₀, u₀, minimalPeriodInProof, huniq⟩ := rangeEqCard_7 hB hW hC hr hvImpl hcol hT M hM
  set B : Finset (Fin (d + 2)) := {j | col j = t₀} with hBdefImpl
  have extInProof_2 : ∀ w, endInProof_2 ε w (cardLeAdd B) = endInProof_2 ε w (cardLeAdd univ ^ M w t₀) := fun w => hM w t₀
  have : Nonempty V := ⟨v⟩
  have hcvImpl : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have hnc : ¬ClosedImpl ε B u₀ := by
    rw [← rangeIffClosed hW hC hr hvImpl B (M · t₀) extInProof_2 u₀, minimalPeriodInProof]
    exact_mod_cast hcvImpl
  have hclImpl : ∀ w, ¬SameCycle (permInProof_3 hW ε (cardLeAdd B)) u₀ w → ClosedImpl ε B w := by
    intro w hw
    by_contra h
    exact hw (huniq t₀ ht₀ w h).2
  obtain ⟨i, hi⟩ : ∃ i, col i = t₀ := by
    by_contra h
    push Not at h
    have hB0 : B = ∅ := by
      ext j
      simp [hBdefImpl, h j]
    have : ClosedImpl ε B u₀ := ⟨1, one_pos, by rw [hB0, addEqOne_3, one_pow, oneIdentity_94 hW]⟩
    exact hnc this
  have hSumEqZero : elimEqMatrix col i = B := by
    ext j
    simp [elimEqMatrix, hBdefImpl, hi]
  refine ⟨i, ?_, ?_, ?_⟩
  · intro j hj w
    by_contra h
    have hj' : elimEqMatrix col j = ({j' | col j' = col j} : Finset (Fin (d + 2))) := rfl
    rw [hj'] at h
    exact hj ((huniq (col j) (hT j) w h).1.trans hi.symm)
  · rw [hSumEqZero]
    refine cardEqAdd_17 hN hB hW hBC hr hvImpl B u₀ ?_ hnc ?_
    · rw [minimalPeriodEqUniv hW ε B (M · t₀) extInProof_2 u₀, minimalPeriodInProof, zpow_natCast]
    · intro w hw
      have h0 := (rangeIffClosed hW hC hr hvImpl B (M · t₀) extInProof_2 w).2 (hclImpl w hw)
      rw [minimalPeriodEqUniv hW ε B (M · t₀) extInProof_2 w, h0, zpow_zero, oneIdentity_94 hW]
  · rw [hSumEqZero]
    exact powIdentity_1052 hW hC ε B u₀ hclImpl

end Arithmetic.MilnorWood.TranspositionSystems
