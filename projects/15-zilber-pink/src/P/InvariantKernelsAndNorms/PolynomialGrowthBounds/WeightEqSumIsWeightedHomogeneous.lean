import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SpanIsWeightedHomogeneous
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ValuationBound
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.PderivNone

set_option autoImplicit false
noncomputable section
namespace PureShimura.W.LtPowSelfAddOneLeExpTheory.H
export PureShimura.AevalIdentityDenseConditionCondition (PowLePowRightOneLeTwoCondition CardCondition RangeFinrankCondition SubmoduleMvPolynomialCondition subringInProof_5 MvPolynomialCardCondition CardConditionSpanBoundCondition CastTraceCondition ContainsSpecialLinearCardCondition_2 PosDefSubmoduleCondition BtImpl ModelEmbZetaZetaData MvPolynomialMemEvalIsPrimeData IntermediateFieldAevalIffCondition IsHomogeneousAdjoinCondition SubmonoidEndIntermediateField ContainsSpecialLinearSubmonoidEnd FamImpl NumberFieldGeneralPositionCondition DetSubmonoidEndCondition AddSubgroupFamCondition AddSubgroupLinearIndependent)
open MvPolynomial Matrix
variable {A κ : Type} [Fintype κ] {Y : Set A} {a : A → ℂ} {b : A → κ → ℂ} {k e Δ Q : ℕ} {B : ℝ}

omit [Fintype κ] in
theorem _root_.PureShimura.AevalIdentityDenseConditionCondition.subringInProof_5.toLexIdentity {σ : Type} {w : σ → ℕ} {z : A → σ → ℂ} (h : subringInProof_5 Y w z e Δ Q B) : W.subringInProof_5 Y w z e Δ Q B :=
  ⟨h.vanishingIdealEqIdeal, h.deg, h.pts.imp fun _ a => ⟨a.1, fun y m => (a.2.1 y m).imp fun _ b => ⟨b.1, fun i => (b.2 i).toLexIdentity⟩, a.2.2⟩⟩
theorem small (h : subringInProof_5 Y (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ Q B) (hB : 0 ≤ B)
    (M : Fin (e + 1) → κ → ℤ) (n : ℕ) (H : MvPolynomial (Option (Fin (e + 1))) ℂ) (B₁ : ℝ) (b1Impl : 0 ≤ B₁)
    (hM : ∀ j, ∑ i, |(M j i : ℝ)| ≤ Real.exp B₁) (hQ : n * k ≤ Q) (n0 : 0 < n)
    (h1 : IsWeightedHomogeneous (fun o : Option (Fin (e + 1)) => o.elim k fun _ => 1) H (n * k))
    (h2 : ∀ μ ∈ H.support, μ none ≤ n) (h3 : H.coeff (Finsupp.single none n) = 1)
    (h4 : ∀ y ∈ Y, eval (fun o : Option _ => o.elim (a y) (natDegreeEqQ M (b y))) H = 0) (ρ : ℕ) (hρ : (n * k + n + 1) ^ (e + 2) ≤ ρ) :
    ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition (ρ * ((n * k + n : ℕ) * (B₁ + B) + ρ)) d ∧
      W.SubmoduleMvPolynomialCondition Y (ρ + (n * (ρ * ((n * k + n : ℕ) * (B₁ + B) + ρ)) + k * B₁)) k (fun y => d * a y) b ∧
      ∃ G : MvPolynomial (Option (Fin (e + 1))) ℂ, G.support ⊆ H.support ∧ G.coeff (Finsupp.single none n) = d ∧
        (∀ μ, PowLePowRightOneLeTwoCondition (ρ * ((n * k + n : ℕ) * (B₁ + B) + ρ)) (G.coeff μ)) ∧
        ∀ y ∈ Y, eval (fun o : Option _ => o.elim (a y) (natDegreeEqQ M (b y))) G = 0 := by
  classical
  obtain ⟨S, sY, s1, s2⟩ := h.pts
  choose! l analyticAtInProof l1 using s1
  set w' : Option (Fin (e + 1)) → ℕ := fun o => o.elim k fun _ => 1
  let u : A → Option (Fin (e + 1)) → ℂ := fun y o => o.elim (a y) (natDegreeEqQ M (b y))
  have wt : ∀ μ ∈ H.support, μ none * k + ∑ j, μ (some j) = n * k := fun μ hμ => by
    have := h1 (mem_support_iff.1 hμ)
    simpa [Finsupp.weight_eq_sum, Fintype.sum_option, w'] using this
  have sz : ∀ μ ∈ H.support, ∑ o, μ o ≤ n * k + n := fun μ hμ => by
    have := wt μ hμ
    have := h2 μ hμ
    rw [Fintype.sum_option]; omega
  have cd : H.support.card ≤ ρ := by
    refine le_trans (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (n * k + n + 1))
      (fun μ => (μ : _ → ℕ)) (fun μ hμ => ?_) fun μ _ ν _ h => DFunLike.coe_injective h) (by simpa using hρ)
    exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (sz μ hμ))))
  let m : S → H.support → ℂ := fun y μ => ∏ o, (l y ^ w' o * u y o) ^ μ.1 o
  let G : (H.support → ℂ) → MvPolynomial (Option (Fin (e + 1))) ℂ := fun v => ∑ μ, monomial μ.1 (v μ)
  have submoduleInProof_71 : ∀ v, IsWeightedHomogeneous w' (G v) (n * k) := fun v => IsWeightedHomogeneous.sum _ _ _ fun μ _ =>
    isWeightedHomogeneous_monomial _ _ _ (h1 (mem_support_iff.1 μ.2))
  have ge : ∀ v x, eval x (G v) = ∑ μ, v μ * ∏ o, x o ^ μ.1 o := fun v x => by
    simp only [G, map_sum, eval_monomial, Finsupp.prod_pow]
  have idealIdentity : ∀ v (y : S), m y ⬝ᵥ v = l y ^ (n * k) * eval (u y) (G v) := fun v y => by
    rw [dotProduct_comm]
    exact (ge v _).symm.trans (NsmulLeNsmulLeftAddNsmulTheory.evalIff (RingHom.id ℂ) (submoduleInProof_71 v) _ _)
  have hz : ∀ y μ, PowLePowRightOneLeTwoCondition ((n * k + n : ℕ) * (B₁ + B)) (m y μ) := fun y μ => by
    refine AevalIdentityDenseConditionCondition.P.mono (AevalIdentityDenseConditionCondition.P.inlMemInr _ _ (fun o => μ.1 o * (B₁ + B)) fun o _ => AevalIdentityDenseConditionCondition.P.pow ?_ _) ?_
    · cases o with
      | none => exact AevalIdentityDenseConditionCondition.P.mono (l1 y y.2 none) (by linarith)
      | some j =>
        have := AevalIdentityDenseConditionCondition.P.natDegreeNeEval Finset.univ (M j) _ (fun i _ => l1 y y.2 (some i)) (hM j)
        simpa [u, w', natDegreeEqQ, Finset.mul_sum, mul_left_comm] using this
    · rw [← Finset.sum_mul, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (sz _ μ.2)) (by linarith)
  let μ₀ : H.support := ⟨Finsupp.single none n, mem_support_iff.2 (h3 ▸ one_ne_zero)⟩
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := ConsInjectiveIffLinearIndependentTheory.comapEqValuation (AevalIdentityDenseConditionCondition.P.hzkImpl _ _ m _ ρ (by positivity) hz ((Submodule.finrank_le _).trans (by simpa using cd))
    (fun μ => H.coeff μ.1) fun y => by
      rw [idealIdentity, show G _ = H from (Finset.sum_coe_sort H.support fun μ => monomial μ (H.coeff μ)).trans H.as_sum.symm,
        h4 y (sY y.2), mul_zero]) (j := μ₀) (h3 ▸ one_ne_zero)
  have ev : ∀ y, eval (fun o : Option κ => o.elim (a y) (b y)) (aeval (fun o : Option (Fin (e + 1)) =>
      o.elim (X none) (natDegreeEqQ M fun i => (X (some i) : MvPolynomial (Option κ) ℂ))) (G v)) = eval (u y) (G v) := fun y => by
    refine (comp_aeval_apply _ (aeval _) _).trans ?_
    rw [← aeval_eq_eval (u y)]
    congr 2
    funext o
    cases o <;> simp [toRingHomIdentity_2, u]
  have evalIff_4 : ∀ y ∈ Y, eval (u y) (G v) = 0 := fun y hy => by
    rw [← ev]
    refine s2 _ hQ _ (NsmulLeNsmulLeftAddNsmulTheory.isWeightedHomogeneousAeval (fun o => ?_) (submoduleInProof_71 v)) (fun x hx => ?_) y hy
    · cases o
      exacts [isWeightedHomogeneous_X ℂ _ none, isWeightedHomogeneous_2 _ M _ (fun i => isWeightedHomogeneous_X ℂ _ (some i)) _]
    · rw [ev]
      exact (mul_eq_zero.1 ((idealIdentity v ⟨x, hx⟩).symm.trans (v1 _))).resolve_left (pow_ne_zero _ (analyticAtInProof x hx))
  have lt : ∀ μ ∈ Finset.univ.erase μ₀, μ.1 none < n := fun μ hμ => lt_of_le_of_ne (h2 _ μ.2) fun e => by
    have := wt _ μ.2
    rw [e, Nat.add_eq_left, Finset.sum_eq_zero_iff] at this
    refine (Finset.mem_erase.1 hμ).1 (Subtype.ext (Finsupp.ext fun o => ?_))
    cases o
    · simp [μ₀, e]
    · simp [μ₀, this]
  have smImpl : ∀ μ : H.support, ∑ j, μ.1 (some j) = (n - μ.1 none) * k := fun μ => by
    have := wt _ μ.2
    rw [Nat.sub_mul]; omega
  have g0Impl : ∀ μ ∉ H.support, (G v).coeff μ = 0 := fun μ hμ => by
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun ν _ => by rw [coeff_monomial, if_neg fun e : ν.1 = μ => hμ (e ▸ ν.2)]
  have g1 : ∀ μ : H.support, (G v).coeff μ.1 = v μ := fun μ => by
    simp only [G, coeff_sum, coeff_monomial, Subtype.val_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  generalize frameInProof_3 : (ρ : ℝ) * ((n * k + n : ℕ) * (B₁ + B) + ρ) = B₃ at v2
  have b3Impl : 0 ≤ B₃ := by rw [← frameInProof_3]; positivity
  have zeroLocusGt : ∀ μ : H.support, PowLePowRightOneLeTwoCondition (n * B₃) (v μ * v μ₀ ^ (n - 1 - μ.1 none)) := fun μ => by
    refine AevalIdentityDenseConditionCondition.P.mono (AevalIdentityDenseConditionCondition.P.mul (v2 μ) (AevalIdentityDenseConditionCondition.P.pow (v2 μ₀) _)) ?_
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) b3Impl
  refine ⟨v μ₀, v0, v2 _, NsmulLeNsmulLeftAddNsmulTheory.dominatesComap Y _ (Real.exp (n * B₃ + k * B₁)) k n _ _ (Finset.univ.erase μ₀) (fun μ => μ.1 none)
    (fun μ => C (v μ * v μ₀ ^ (n - 1 - μ.1 none)) * ∏ j, natDegreeEqQ M X j ^ μ.1 (some j)) lt (fun μ _ => ⟨?_, ?_⟩) (fun y hy => ?_)
    (Real.exp_pos _).le (fun σ x μ hμ => ?_) ?_, G v, fun μ hμ => by_contra fun hn => mem_support_iff.1 hμ (g0Impl μ hn), g1 μ₀,
    fun μ => by
      by_cases hμ : μ ∈ H.support
      · exact (g1 ⟨μ, hμ⟩).symm ▸ v2 _
      · exact (g0Impl μ hμ).symm ▸ AevalIdentityDenseConditionCondition.P.aevalIff, evalIff_4⟩
  · rw [← smImpl]
    refine IsHomogeneous.C_mul (IsHomogeneous.prod _ _ _ fun j _ => ?_) _
    simpa using IsHomogeneous.pow (isWeightedHomogeneous_2 1 M X (fun i => isHomogeneous_X ℂ i) j) (μ.1 (some j))
  · exact mul_mem (NsmulLeNsmulLeftAddNsmulTheory.mapCMapXMem (zeroLocusGt μ).1) (prod_mem fun j _ => pow_mem (sum_mem fun i _ =>
      mul_mem (intCast_mem _ _) (NsmulLeNsmulLeftAddNsmulTheory.mapXFactorialMem i)) _)
  · have h5 := congrArg (v μ₀ ^ (n - 1) * ·) (evalIff_4 y hy)
    simp only [ge, mul_zero] at h5
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ₀), mul_add, Finset.mul_sum] at h5
    refine Eq.trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun μ hμ => ?_)) h5
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
      have : ∏ o, u y o ^ μ₀.1 o = a y ^ (n' + 1) := by simp [μ₀, u, Fintype.prod_option]
      rw [this, Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt (lt μ hμ))
      simp only [map_mul, eval_C, map_prod, map_pow, toRingHomIdentity_2, eval_X, Fintype.prod_option, u, Option.elim, hd,
        Nat.add_sub_cancel_left]
      ring
  · have h5 : ∀ j, ‖eval₂Hom σ.toRingHom x (natDegreeEqQ M X j)‖ ≤ Real.exp B₁ * ‖x‖ := fun j => by
      rw [toRingHomIdentity_2, natDegreeEqQ]
      refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _)))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_intCast, eval₂Hom_X']
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)
    rw [map_mul, eval₂Hom_C, map_prod, norm_mul, norm_prod, Real.exp_add, mul_assoc, mul_pow, Real.exp_nat_mul B₁,
      ← mul_pow (Real.exp B₁), ← pow_mul, mul_comm k, ← smImpl, ← Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul (((zeroLocusGt μ).2 σ).trans (le_self_pow₀ (Real.one_le_exp (by positivity)) (by have := lt μ hμ; omega)))
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_) (by positivity) (by positivity)
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h5 j) _
  · rw [Real.exp_add ρ]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (Real.add_one_le_exp _)) (Real.exp_pos _).le
    have : (Finset.univ.erase μ₀).card ≤ ρ := Finset.card_erase_le.trans (by simpa using cd)
    exact_mod_cast Nat.succ_le_succ this
theorem mvPolynomialEqAdjoin {M : Fin (e + 1) → κ → ℤ} {n : ℕ} {H G : MvPolynomial (Option (Fin (e + 1))) ℂ} {d : ℂ} {B₃ : ℝ} (mvPolynomialInProof : 0 < k)
    (h : W.SubmoduleMvPolynomialCondition Y B k (fun y => d * a y) b) (h1 : IsWeightedHomogeneous (fun o : Option (Fin (e + 1)) => o.elim k fun _ => 1) H (n * k))
    (h2 : ∀ μ ∈ H.support, μ none ≤ n) (g1 : G.support ⊆ H.support) (d0 : d ≠ 0) (g2 : G.coeff (Finsupp.single none n) = d)
    (continuousLinearMapInProof : ∀ μ, PowLePowRightOneLeTwoCondition B₃ (G.coeff μ)) (subgroupInProof_2 : ∀ y ∈ Y, eval (fun o : Option _ => o.elim (a y) (natDegreeEqQ M (b y))) G = 0) (b3Impl : 0 ≤ B₃)
    (l : ((n * k + n + 1 : ℕ) : ℝ) ^ (e + 2) + B₃ + Fintype.card κ + n ≤ B) : SubmoduleMvPolynomialCondition Y B k (fun y => d * a y) b := by
  classical
  refine ⟨h, fun y hy s β z => ?_⟩
  have submoduleInProof_71 : IsWeightedHomogeneous (AlgebraicCoordinates.A.valuationSubringInProof_3 k) G (n * k) := fun μ m => h1 (mem_support_iff.1 (g1 (mem_support_iff.2 m)))
  have wt : ∀ μ ∈ G.support, μ none * k + ∑ j, μ (some j) = n * k := fun μ m => by
    simpa [Finsupp.weight_eq_sum, Fintype.sum_option] using submoduleInProof_71 (mem_support_iff.1 m)
  have cd : G.support.card ≤ (n * k + n + 1) ^ (e + 2) := by
    refine le_trans (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (n * k + n + 1))
      (fun μ => (μ : _ → ℕ)) (fun μ m => ?_) fun μ _ ν _ h => DFunLike.coe_injective h) (by simp)
    have := wt μ m
    have := h2 μ (g1 m)
    exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (by rw [Fintype.sum_option]; omega))))
  have o := FixedLocusForms.ModCastBetaReduceTheory.totalDegreeEqElim h hy fun i => (z i).toLexIdentity
  by_cases hValuePos_27 : β < 0
  · refine ⟨o.1, o.2, .inl (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e0 => ?_))⟩
    have := (FixedLocusForms.ModCastBetaReduceTheory.totalDegreeEqElim h hy (l := s) (β' := (Real.log ε - B) / k) fun i => by
      rw [by_contra fun c => hValuePos_27.not_ge ((z i).nonnegativeInProof c)]; exact W.ConsInjectiveIffLinearIndependentTheory.aevalIff).2 (RingEquiv.refl ℂ)
    rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 mvPolynomialInProof.ne'), add_sub_cancel, Real.exp_log e0, ← zero_add ε] at this
  rw [not_lt] at hValuePos_27
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [AevalIdentityDenseConditionCondition.valueNeZero_15 x]
  obtain ⟨K, k1Impl, k2Impl⟩ := AevalIdentityDenseConditionCondition.expMembership_4 G.support (fun μ _ => continuousLinearMapInProof μ) b3Impl (by positivity) (le_trans (by exact_mod_cast cd)
    (ex (((n * k + n + 1 : ℕ) : ℝ) ^ (e + 2))))
  obtain ⟨L, l1, l2Impl⟩ := AevalIdentityDenseConditionCondition.expMembership_4 Finset.univ (fun i _ => z i) hValuePos_27 (Nat.cast_nonneg (Fintype.card κ)) (ex _)
  have c1 : ∀ μ, G.coeff μ ∈ K ⊔ L := fun μ => by
    by_cases m : μ ∈ G.support
    exacts [(le_sup_left : K ≤ _) (k2Impl μ m), by rw [notMem_support_iff.1 m]; exact zero_mem _]
  have c2 : (optionEquivLeft ℂ _ G).coeff n = C d := MvPolynomial.ext _ _ fun ν => by
    rw [optionEquivLeft_coeff_coeff, coeff_C]
    split_ifs with c
    · rw [← c, ← g2]
      exact congrArg G.coeff (Finsupp.ext fun o => by cases o <;> simp)
    · refine by_contra fun m => c (Finsupp.ext fun j => Eq.symm ?_)
      have := wt _ (mem_support_iff.2 m)
      simp only [Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some, Nat.add_eq_left] at this
      exact Finset.sum_eq_zero_iff.1 this j (Finset.mem_univ j)
  obtain ⟨N, n1, n2Impl, toNNRealSubmodule⟩ := (k1Impl.submoduleEqTop l1).pNeNatDegree (p := InvariantKernel.SubringMvPolynomialCarrier.aevalIdentity_2 G (natDegreeEqQ M fun i => s * b y i)) (d := s ^ k * a y) (y := n)
    (fun c => d0 (by simpa [InvariantKernel.SubringMvPolynomialCarrier.aevalIdentity_2, c2] using congrArg (Polynomial.coeff · n) c)) (fun i => by
      rw [InvariantKernel.SubringMvPolynomialCarrier.aevalIdentity_2, Polynomial.coeff_map]
      exact eval₂_mem (fun μ _ => by rw [optionEquivLeft_coeff_coeff]; exact c1 _) fun j => sum_mem fun i _ =>
        mul_mem (intCast_mem _ _) ((le_sup_right : L ≤ _) (l2Impl i (Finset.mem_univ i))))
    ((InvariantKernel.SubringMvPolynomialCarrier.aevalIdentityEqMvPolynomial G fun o => o.elim (s ^ k * a y) (natDegreeEqQ M fun i => s * b y i)).trans (Eq.trans (congrArg (eval · G) (funext fun o => by
      cases o <;> simp [natDegreeEqQ, Finset.mul_sum, mul_left_comm])) ((NsmulLeNsmulLeftAddNsmulTheory.evalIff (RingHom.id ℂ) submoduleInProof_71 s _).trans (mul_eq_zero_of_right _ (subgroupInProof_2 y hy)))))
    (le_trans (Nat.cast_le.2 (Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft ℂ G).le.trans
      (degreeOf_le_iff.2 fun μ m => h2 μ (g1 m))))) (ex n))
  refine .subringLinearMap o n1 (mul_left_comm d _ _ ▸ mul_mem (n2Impl (g2 ▸ c1 _)) toNNRealSubmodule) ((add_le_add (AevalIdentityDenseConditionCondition.expBound_6 (by positivity) (by positivity)) (AevalIdentityDenseConditionCondition.valueNeZero_15 _)).trans
    ((AevalIdentityDenseConditionCondition.expBound_6 (by positivity) (by positivity)).trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)))
  have := mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 mvPolynomialInProof : (1 : ℝ) ≤ k) hValuePos_27
  linarith
theorem rel : MvPolynomialCardCondition := by
  refine fun e => ⟨((e + 1) ^ (e + 1) + 3) * (2 * e + 10 + 2), fun A κ _ Y a b k Δ B mvPolynomialIff hB h ⟨I, hI⟩ hi => ?_⟩
  obtain ⟨M, n, H, m1, n1, n0, h1, h2, h3, h4⟩ := factorialBound h.toLexIdentity I hI hi
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  generalize hδ : (e + 1) * (Δ * (e + 1) ^ e) = δ at m1
  have d0 : n ≤ δ := n1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  have d1 : δ + 1 ≤ (Δ + k + 2) ^ (E + 1) := by
    have : E < (Δ + k + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : (δ + 1) * (k + 2) ≤ (Δ + k + 2) ^ (E + 3) :=
    (Nat.mul_le_mul d1 (by omega : k + 2 ≤ Δ + k + 2)).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have d3 : n * k + n + 1 ≤ (δ + 1) * (k + 2) := by nlinarith [Nat.mul_le_mul_right k d0]
  obtain ⟨d, mulLePow, valuationIdentity_8, valueEqZero_18, G, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := small h hB M n H (Fintype.card κ * (2 * (δ + 1))) (by positivity) (fun j => by
    rw [Real.exp_nat_mul]
    refine le_trans (by exact_mod_cast m1 j) (pow_le_pow_left₀ (a := 2 * ((δ : ℝ) + 1)) (by positivity) ?_ _)
    linarith [Real.add_one_le_exp (2 * ((δ : ℝ) + 1))])
    (le_trans (by omega) (d2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))))) n0 h1 h2 h3 h4 _ le_rfl
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have mvPolynomialInProof : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have D0Impl : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  rw [pow_mul]
  have w1Impl : (Δ + k + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  have w2Impl : ∀ x : ℕ, x ≤ (δ + 1) * (k + 2) → (x : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) := fun x hx =>
    le_trans (by exact_mod_cast hx.trans d2) (pow_le_pow_left₀ (a := (Δ + k + 2 : ℝ)) (by positivity) (by linarith) _)
  generalize (Δ + k + Fintype.card κ + B + 2 : ℝ) ^ (E + 3) = W at w1Impl w2Impl ⊢
  obtain ⟨r1, r2⟩ := ackBound W ((n * k + n + 1) ^ (e + 2) : ℕ) (n * k + n : ℕ) n k B (Fintype.card κ * (2 * (δ + 1))) e (by linarith)
    (by positivity) hB (by positivity) (by positivity) (by exact_mod_cast n0) mvPolynomialInProof
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (w2Impl _ d3) _) (w2Impl _ (by omega)) (w2Impl _ (by omega))
    (by linarith) (by linarith) (by
      rw [sq]
      exact mul_le_mul (by linarith) (by exact_mod_cast w2Impl (2 * (δ + 1)) (by nlinarith)) (by positivity) (by linarith))
  have u : ∀ i ≤ 2 * e + 10, W ^ i ≤ W ^ (2 * e + 10) := fun i => pow_le_pow_right₀ (by linarith)
  have u0 : 2 ≤ W := by linarith
  have u1 := u 1 (by omega)
  have primrecGtUnpair := (pow_le_pow_left₀ (by positivity) (w2Impl _ d3) (e + 2)).trans (u _ (by omega))
  have wittVector := w2Impl n (by omega)
  have u4 : 4 * W ^ (2 * e + 10) ≤ W ^ (2 * e + 10 + 2) := by
    rw [pow_add W (2 * e + 10) 2, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ W ^ 2 by nlinarith) (by positivity)
  rw [pow_one] at u1
  have hNLeT_2 : W ^ (2 * e + 10) ≤ W ^ (2 * e + 10 + 2) := by linarith
  exact ⟨d, mulLePow, AevalIdentityDenseConditionCondition.P.mono valuationIdentity_8 (r1.trans hNLeT_2), mvPolynomialEqAdjoin mvPolynomialIff (dimBound_4 valueEqZero_18 (r2.trans hNLeT_2)) h1 h2 g1 mulLePow g2 (fun μ => AevalIdentityDenseConditionCondition.P.mono (continuousLinearMapInProof μ) r1) subgroupInProof_2
    (by linarith) (by linarith)⟩

end PureShimura.W.LtPowSelfAddOneLeExpTheory.H
