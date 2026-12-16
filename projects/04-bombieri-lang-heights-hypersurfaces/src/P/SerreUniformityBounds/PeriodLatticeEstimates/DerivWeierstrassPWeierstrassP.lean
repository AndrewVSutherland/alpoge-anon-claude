module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence

open MvPolynomial Filter Topology

namespace MvPolynomialTotalDegreeCondition_36

noncomputable def l1InProof {σ : Type*} (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

variable {σ : Type*}

theorem coeffIdentity_7 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    l1InProof P = ∑ m ∈ s, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem supportBound (P Q : MvPolynomial σ ℤ) : l1InProof (P + Q) ≤ l1InProof P + l1InProof Q := by
  classical
  rw [coeffIdentity_7 (s := P.support ∪ Q.support) support_add,
    coeffIdentity_7 (s := P.support ∪ Q.support) Finset.subset_union_left,
    coeffIdentity_7 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem supportBound_2 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1InProof (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1InProof (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1InProof]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (supportBound _ _).trans (Nat.add_le_add_left ih _)

theorem monomialEqNatAbs (m : σ →₀ ℕ) (c : ℤ) : l1InProof (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, l1InProof]
  · simp [l1InProof, support_monomial, hc]

theorem sumEqDegree (m : Fin 3 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 + m 2 := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_three]

noncomputable def mvPolynomialInProof_805 (P : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) ℤ :=
  pderiv 0 P * X 1 + pderiv 1 P * (6 * X 0 ^ 2 - X 2)

theorem mvPolynomialEqMonomial_19 (m : Fin 3 →₀ ℕ) (c : ℤ) :
    mvPolynomialInProof_805 (monomial m c) =
      monomial (m - Finsupp.single 0 1 + Finsupp.single 1 1) (c * m 0) +
      (monomial (m - Finsupp.single 1 1 + Finsupp.single 0 2) (6 * (c * m 1)) +
      monomial (m - Finsupp.single 1 1 + Finsupp.single 2 1) (-(c * m 1))) := by
  have h6Impl : (6 * X 0 ^ 2 - X 2 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.single 0 2) 6 + monomial (Finsupp.single 2 1) (-1) := by
    rw [X_pow_eq_monomial, X, sub_eq_add_neg, ← map_neg, show (6 : MvPolynomial (Fin 3) ℤ) = C 6 from rfl,
      C_mul_monomial, mul_one]
  rw [mvPolynomialInProof_805, pderiv_monomial, pderiv_monomial, h6Impl, X, mul_add, monomial_mul_monomial, monomial_mul_monomial,
    monomial_mul_monomial]
  rw [mul_one, mul_neg_one, mul_comm _ (6 : ℤ)]

theorem mvPolynomialIdentity_422 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) ℤ) :
    mvPolynomialInProof_805 (∑ i ∈ s, f i) = ∑ i ∈ s, mvPolynomialInProof_805 (f i) := by
  simp only [mvPolynomialInProof_805, map_sum, Finset.sum_mul, Finset.sum_add_distrib]

theorem monomialLeAdd (m : Fin 3 →₀ ℕ) (i j : Fin 3) (e : ℕ) (a : ℤ) :
    (monomial (m - Finsupp.single i 1 + Finsupp.single j e) (a * m i)).totalDegree ≤
      m 0 + m 1 + m 2 + e - 1 := by
  by_cases hi : m i = 0
  · simp [hi]
  · refine (totalDegree_monomial_le _ _).trans ?_
    refine (le_of_eq (sumEqDegree _)).trans ?_
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> omega

theorem mvPolynomialLeTotalDegree_29 (P : MvPolynomial (Fin 3) ℤ) :
    (mvPolynomialInProof_805 P).totalDegree ≤ P.totalDegree + 1 := by
  conv_lhs => rw [P.as_sum, mvPolynomialIdentity_422]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  have hm' := le_totalDegree hm
  rw [sumEqDegree] at hm'
  rw [mvPolynomialEqMonomial_19]
  have h6Impl : 6 * (P.coeff m * m 1) = (6 * P.coeff m) * m 1 := by ring
  have hn : -(P.coeff m * m 1) = (-P.coeff m) * m 1 := by ring
  rw [h6Impl, hn]
  refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_add _ _).trans (max_le ?_ ?_))) <;>
    refine (monomialLeAdd _ _ _ _ _).trans ?_ <;> omega

theorem mvPolynomialLeTotalDegree_21 (P : MvPolynomial (Fin 3) ℤ) :
    l1InProof (mvPolynomialInProof_805 P) ≤ 7 * P.totalDegree * l1InProof P := by
  conv_lhs => rw [P.as_sum, mvPolynomialIdentity_422]
  refine (supportBound_2 _ _).trans ?_
  rw [l1InProof, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' := le_totalDegree hm
  rw [sumEqDegree] at hm'
  rw [mvPolynomialEqMonomial_19]
  refine (supportBound _ _).trans ((Nat.add_le_add_left (supportBound _ _) _).trans ?_)
  simp only [monomialEqNatAbs, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  norm_num
  nlinarith [Nat.zero_le (P.coeff m).natAbs]

noncomputable def mvPolynomialInProof_931 (k : ℕ) : MvPolynomial (Fin 3) ℤ := mvPolynomialInProof_805^[k] (X 0)

theorem mvPolynomialBound_52 (k : ℕ) :
    (mvPolynomialInProof_931 k).totalDegree ≤ k + 1 ∧ l1InProof (mvPolynomialInProof_931 k) ≤ 7 ^ k * k.factorial := by
  induction k with
  | zero => simp [mvPolynomialInProof_931, l1InProof, support_X]
  | succ k ih =>
    rw [mvPolynomialInProof_931, Function.iterate_succ_apply', ← mvPolynomialInProof_931]
    refine ⟨(mvPolynomialLeTotalDegree_29 _).trans (by omega), (mvPolynomialLeTotalDegree_21 _).trans ?_⟩
    rw [Nat.factorial_succ, pow_succ]
    calc 7 * (mvPolynomialInProof_931 k).totalDegree * l1InProof (mvPolynomialInProof_931 k) ≤ 7 * (k + 1) * (7 ^ k * k.factorial) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = 7 ^ k * 7 * ((k + 1) * k.factorial) := by ring

open PeriodPair in
theorem derivWeierstrassPIdentity_4 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    ¬ (Λ.derivWeierstrassP =ᶠ[𝓝 z] 0) := by
  intro h
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hconn : IsPreconnected (Λ.lattice : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (Set.countable_coe_iff.mp (countable_of_Lindelof_of_discrete (X := Λ.lattice)))).isPreconnected
  have hzeroImpl : Set.EqOn Λ.derivWeierstrassP 0 (Λ.lattice : Set ℂ)ᶜ :=
    Λ.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz h
  have hconst : Set.EqOn Λ.weierstrassP (fun _ => Λ.weierstrassP z) (Λ.lattice : Set ℂ)ᶜ := by
    refine hopen.eqOn_of_deriv_eq hconn Λ.analyticOnNhd_weierstrassP.differentiableOn
      (differentiableOn_const _) (fun w hw => ?_) hz rfl
    simpa [deriv_weierstrassP] using hzeroImpl hw
  have valuationAlgebraMap_5 : Λ.weierstrassP =ᶠ[𝓝[≠] 0] fun _ => Λ.weierstrassP z := by
    filter_upwards [nhdsWithin_le_nhds (Λ.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    exact hconst fun hl => hw ⟨hl, hw0⟩
  have hordImpl := Λ.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr valuationAlgebraMap_5, meromorphicOrderAt_const] at hordImpl
  split_ifs at hordImpl
  · exact WithTop.top_ne_coe (a := (-2 : ℤ)) hordImpl
  · simp at hordImpl

open PeriodPair in
theorem hasDerivAtDerivWeierstrassP (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    HasDerivAt Λ.derivWeierstrassP (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) z := by
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hprodImpl : ∀ w ∉ Λ.lattice, Λ.derivWeierstrassP w *
      (deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2)) = 0 := by
    intro w hw
    have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP w) w := by
      simpa using ((Λ.analyticOnNhd_weierstrassP w hw).differentiableAt).hasDerivAt
    have hQ := ((Λ.analyticOnNhd_derivWeierstrassP w hw).differentiableAt).hasDerivAt
    have hL := hQ.pow 2
    have hR := ((hP.pow 3).const_mul 4).sub (hP.const_mul Λ.g₂) |>.sub_const Λ.g₃
    have hE : (fun v => Λ.derivWeierstrassP v ^ 2) =ᶠ[𝓝 w]
        fun v => 4 * Λ.weierstrassP v ^ 3 - Λ.g₂ * Λ.weierstrassP v - Λ.g₃ := by
      filter_upwards [hopen.mem_nhds hw] with v hvImpl using Λ.derivWeierstrassP_sq v hvImpl
    have := hL.unique (hR.congr_of_eventuallyEq hE)
    push_cast at this
    linear_combination this / 2
  have h1 := Λ.analyticOnNhd_weierstrassP z hz
  have h2 := (Λ.analyticOnNhd_derivWeierstrassP z hz).deriv
  have hA : AnalyticAt ℂ (fun w => deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2)) z := by
    fun_prop
  have hvalImpl : deriv Λ.derivWeierstrassP z = 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
    rcases (Λ.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h (derivWeierstrassPIdentity_4 Λ hz)
    · have hlim : Tendsto (fun w => deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2))
          (𝓝[≠] z) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h, nhdsWithin_le_nhds (hopen.mem_nhds hz)] with w hw hw'
        exact ((mul_eq_zero.mp (hprodImpl w hw')).resolve_left hw).symm
      exact sub_eq_zero.mp (tendsto_nhds_unique (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim)
  exact hvalImpl ▸ ((Λ.analyticOnNhd_derivWeierstrassP z hz).differentiableAt).hasDerivAt

noncomputable def finrankEqLogHeight (Λ : PeriodPair) (z : ℂ) : Fin 3 → ℂ :=
  ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2]

theorem hasDerivAtGtAeval_4 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) (P : MvPolynomial (Fin 3) ℤ) :
    HasDerivAt (fun w => aeval (finrankEqLogHeight Λ w) P) (aeval (finrankEqLogHeight Λ z) (mvPolynomialInProof_805 P)) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [mvPolynomialInProof_805] using hasDerivAt_const z (algebraMap ℤ ℂ a)
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    simp only [mvPolynomialInProof_805, map_add, add_mul]
    ring
  | mul_X p i hp =>
    have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP z) z := by
      simpa using ((Λ.analyticOnNhd_weierstrassP z hz).differentiableAt).hasDerivAt
    fin_cases i
    · convert hp.mul hP using 1
      · funext w; simp [finrankEqLogHeight]
      · simp [mvPolynomialInProof_805, finrankEqLogHeight, pderiv_X]; ring
    · convert hp.mul (hasDerivAtDerivWeierstrassP Λ hz) using 1
      · funext w; simp [finrankEqLogHeight]
      · simp [mvPolynomialInProof_805, finrankEqLogHeight, pderiv_X]; ring
    · convert hp.mul (hasDerivAt_const z (Λ.g₂ / 2)) using 1
      · funext w; simp [finrankEqLogHeight]
      · simp [mvPolynomialInProof_805, finrankEqLogHeight, pderiv_X]; ring

theorem iteratedDerivEqAeval (Λ : PeriodPair) (k : ℕ) {z : ℂ} (hz : z ∉ Λ.lattice) :
    iteratedDeriv k Λ.weierstrassP z = aeval (finrankEqLogHeight Λ z) (mvPolynomialInProof_931 k) := by
  induction k generalizing z with
  | zero => simp [mvPolynomialInProof_931, finrankEqLogHeight]
  | succ k ih =>
    have hE : iteratedDeriv k Λ.weierstrassP =ᶠ[𝓝 z] fun w => aeval (finrankEqLogHeight Λ w) (mvPolynomialInProof_931 k) := by
      filter_upwards [Λ.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ, hE.deriv_eq, (hasDerivAtGtAeval_4 Λ hz _).deriv]
    simp only [mvPolynomialInProof_931, Function.iterate_succ_apply']

end MvPolynomialTotalDegreeCondition_36

theorem mvPolynomialInProof_587 : MvPolynomialTotalDegreeCondition_36 := fun k =>
  ⟨MvPolynomialTotalDegreeCondition_36.mvPolynomialInProof_931 k, (MvPolynomialTotalDegreeCondition_36.mvPolynomialBound_52 k).1,
    (MvPolynomialTotalDegreeCondition_36.mvPolynomialBound_52 k).2, fun Λ _ hz => MvPolynomialTotalDegreeCondition_36.iteratedDerivEqAeval Λ k hz⟩

end Corollaries.EllipticTranscendence
