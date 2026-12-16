import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Metric

namespace ExistsMemEqInfComapDomainApplyTheory

variable {d : Type}

def submoduleInProof_2 (m : Option d →₀ ℕ) : d →₀ ℕ := Finsupp.comapDomain some m (Option.some_injective d).injOn

theorem submoduleIdentity_249 (m : Option d →₀ ℕ) (i : d) : submoduleInProof_2 m i = m (some i) := by
  simp [submoduleInProof_2, Finsupp.comapDomain_apply]

theorem mvPolynomialEqSupport_28 [Fintype d] (p : MvPolynomial d ℤ) (x : d → ℂ) :
    MvPolynomial.eval x (mvPolynomialInProof_16 p) = ∑ m ∈ p.support, ((p.coeff m : ℤ) : ℂ) * ∏ i, x i ^ m i := by
  rw [mvPolynomialInProof_16, MvPolynomial.eval_eq', MvPolynomial.support_map_of_injective _ (RingHom.injective_int _)]
  simp [MvPolynomial.coeff_map]

theorem mvPolynomialIdentity_377 [Fintype d] (p : MvPolynomial d ℤ) (a : d → ℤ) :
    MvPolynomial.eval (fun i => (a i : ℂ)) (mvPolynomialInProof_16 p) = ((MvPolynomial.eval a p : ℤ) : ℂ) := by
  rw [mvPolynomialEqSupport_28, MvPolynomial.eval_eq']
  push_cast
  rfl

theorem mvPolynomialNeZero_14 [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ) (hX : 2 ≤ X) (hS : CardNatAbsCondition X h) (h0 : h ≠ 0) :
    ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
      ‖z‖ ≤ Real.exp (-X ^ 3) → MvPolynomial.eval (fun i => Option.elim i z y) (mvPolynomialInProof_16 h) ≠ 0 := by
  classical
  obtain ⟨hdegImpl, hsum⟩ := hS
  set S := h.support with hSdef
  have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun e => h0 (MvPolynomial.support_eq_empty.1 e))
  set mvPolynomialInProof := S.inf' hSn (fun m => m none) with hk0Impl
  obtain ⟨m0, hExistsMemEqInf_2, hm0⟩ := Finset.exists_mem_eq_inf' hSn (fun m => m none)
  set S0 := S.filter (fun m => m none = mvPolynomialInProof) with hS0
  have hMemFilterIdentity_20 : m0 ∈ S0 := Finset.mem_filter.2 ⟨hExistsMemEqInf_2, hm0.symm⟩
  set J : MvPolynomial d ℤ := ∑ m ∈ S0, MvPolynomial.monomial (submoduleInProof_2 m) (h.coeff m) with hJImpl
  have hMIdentity_5 : ∀ m ∈ S0, ∀ m' ∈ S0, submoduleInProof_2 m = submoduleInProof_2 m' → m = m' := by
    intro m hm m' hm' e
    ext i
    cases i with
    | none => rw [(Finset.mem_filter.1 hm).2, (Finset.mem_filter.1 hm').2]
    | some i =>
      have := DFunLike.congr_fun e i
      rwa [submoduleIdentity_249, submoduleIdentity_249] at this
  have hJcImpl : J.coeff (submoduleInProof_2 m0) = h.coeff m0 := by
    rw [hJImpl, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m0]
    · simp
    · intro m hm hNeInProof
      rw [if_neg]
      intro e
      exact hNeInProof (hMIdentity_5 m hm m0 hMemFilterIdentity_20 e)
    · intro hn
      exact absurd hMemFilterIdentity_20 hn
  have hJ0Impl : J ≠ 0 := by
    intro e
    have k := hJcImpl
    rw [e, MvPolynomial.coeff_zero] at k
    exact (MvPolynomial.mem_support_iff.1 hExistsMemEqInf_2) k.symm
  set N := ⌊X⌋₊ with hN
  have hDLeN : h.totalDegree ≤ N := Nat.le_floor hdegImpl
  have hMinpolyIdentity_6 : ∀ m ∈ S, ∑ i : d, m (some i) ≤ N := by
    intro m hm
    have k := MvPolynomial.le_totalDegree hm
    have k2Impl : ∑ i : d, m (some i) ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
      omega
    exact k2Impl.trans ((le_of_eq_of_le (by rfl) k).trans hDLeN)
  have hCardEqBy_39 : ∀ i, J.degreeOf i < ((Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)).card := by
    intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    have hs2Impl := MvPolynomial.support_sum hs
    rw [Finset.mem_biUnion] at hs2Impl
    obtain ⟨m, hm, hsmImpl⟩ := hs2Impl
    have := MvPolynomial.support_monomial_subset hsmImpl
    rw [Finset.mem_singleton] at this
    subst this
    rw [submoduleIdentity_249]
    have k := hMinpolyIdentity_6 m (Finset.mem_filter.1 hm).1
    exact (Finset.single_le_sum (f := fun i : d => m (some i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans k
  obtain ⟨a, ha, hInrEqEval⟩ : ∃ a : d → ℤ, (∀ i, a i ∈ (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)) ∧
      MvPolynomial.eval a J ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hJ0Impl (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset J _ hCardEqBy_39 hc)
  have hAStrictBound_2 : ∀ i, |(a i : ℝ)| ≤ X := by
    intro i
    obtain ⟨n, hn, e⟩ := Finset.mem_image.1 (ha i)
    rw [← e, Finset.mem_range] at *
    have : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hn
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact this.trans (Nat.floor_le (by linarith))
  set ofRealIdentity_2 : d → ℂ := fun i => (a i : ℂ) with matrixIdentity_56
  have hMvPolynomialEqBy_23 : 1 ≤ ‖MvPolynomial.eval ofRealIdentity_2 (mvPolynomialInProof_16 J)‖ := by
    rw [matrixIdentity_56, mvPolynomialIdentity_377, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hInrEqEval
  have hcont : Continuous fun y : d → ℂ => MvPolynomial.eval y (mvPolynomialInProof_16 J) := MvPolynomial.continuous_eval _
  obtain ⟨δ, hδ, hLe_2⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := ofRealIdentity_2)) (1 / 2) (by norm_num)
  refine ⟨a, min δ 1, lt_min hδ one_pos, hAStrictBound_2, fun y hy z hz0Impl hz => ?_⟩
  have hDistEqLtOfLtOfLe : dist y ofRealIdentity_2 < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : dist y ofRealIdentity_2 < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hMvPolynomialEqBy : 1 / 2 ≤ ‖MvPolynomial.eval y (mvPolynomialInProof_16 J)‖ := by
    have k := hLe_2 hDistEqLtOfLtOfLe
    rw [dist_eq_norm] at k
    have k2Impl := norm_sub_norm_le (MvPolynomial.eval ofRealIdentity_2 (mvPolynomialInProof_16 J)) (MvPolynomial.eval y (mvPolynomialInProof_16 J))
    rw [norm_sub_rev] at k2Impl
    linarith
  have hyb : ∀ i, ‖y i‖ ≤ Real.exp X := by
    intro i
    have k1Impl : ‖y i - ofRealIdentity_2 i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm (y - ofRealIdentity_2) i) (by rwa [← dist_eq_norm])
    have k2Impl : ‖ofRealIdentity_2 i‖ ≤ X := by
      rw [matrixIdentity_56]
      simp only [Complex.norm_intCast]
      exact hAStrictBound_2 i
    have k3 : ‖y i‖ ≤ ‖y i - ofRealIdentity_2 i‖ + ‖ofRealIdentity_2 i‖ := by
      have := norm_add_le (y i - ofRealIdentity_2 i) (ofRealIdentity_2 i)
      rwa [sub_add_cancel] at this
    have k4 := Real.add_one_le_exp X
    linarith
  have hz1Impl : ‖z‖ ≤ 1 := hz.trans (by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ X ^ 3 := pow_nonneg (by linarith) 3
    linarith)
  set F : (Option d →₀ ℕ) → ℂ := fun m => ((h.coeff m : ℤ) : ℂ) * (z ^ m none * ∏ i, y i ^ m (some i)) with hF
  have hE1 : MvPolynomial.eval (fun i => Option.elim i z y) (mvPolynomialInProof_16 h) = ∑ m ∈ S, F m := by
    rw [mvPolynomialEqSupport_28]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hF, Fintype.prod_option]
    simp
  have hMvPolynomialEqCoeff : MvPolynomial.eval y (mvPolynomialInProof_16 J) = ∑ m ∈ S0, ((h.coeff m : ℤ) : ℂ) * ∏ i, y i ^ m (some i) := by
    rw [hJImpl, mvPolynomialInProof_16, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [submoduleIdentity_249]
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun m => m none = mvPolynomialInProof) F).symm
  set T := ∑ m ∈ S.filter (fun m => ¬ m none = mvPolynomialInProof), F m with hT
  have hE : MvPolynomial.eval (fun i => Option.elim i z y) (mvPolynomialInProof_16 h) = z ^ mvPolynomialInProof * MvPolynomial.eval y (mvPolynomialInProof_16 J) + T := by
    rw [hE1, hsplit, hMvPolynomialEqCoeff, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hF]
    rw [(Finset.mem_filter.1 hm).2]
    ring
  set B : ℝ := Real.exp X ^ N with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (Real.one_le_exp (by linarith))
  have hT : ‖T‖ ≤ ‖z‖ ^ (mvPolynomialInProof + 1) * B * Real.exp X := by
    rw [hT]
    refine (norm_sum_le _ _).trans ?_
    have k : ∀ m ∈ S.filter (fun m => ¬ m none = mvPolynomialInProof), ‖F m‖ ≤ |((h.coeff m : ℤ) : ℝ)| * (‖z‖ ^ (mvPolynomialInProof + 1) * B) := by
      intro m hm
      obtain ⟨hmSImpl, hNeInProof⟩ := Finset.mem_filter.1 hm
      have hgeImpl : mvPolynomialInProof ≤ m none := Finset.inf'_le _ hmSImpl
      have hgt : mvPolynomialInProof + 1 ≤ m none := by omega
      rw [hF, norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hz1Impl hgt) ?_ (by positivity) (by positivity)
      calc ∏ i, ‖y i ^ m (some i)‖ = ∏ i, ‖y i‖ ^ m (some i) := by simp [norm_pow]
        _ ≤ ∏ i, Real.exp X ^ m (some i) := by
          gcongr with i
          exact hyb i
        _ = Real.exp X ^ ∑ i, m (some i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B := pow_le_pow_right₀ (Real.one_le_exp (by linarith)) (hMinpolyIdentity_6 m hmSImpl)
    refine (Finset.sum_le_sum k).trans ?_
    rw [← Finset.sum_mul]
    have k2Impl : ∑ m ∈ S.filter (fun m => ¬ m none = mvPolynomialInProof), |((h.coeff m : ℤ) : ℝ)| ≤ Real.exp X :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans hsum
    calc (∑ m ∈ S.filter (fun m => ¬ m none = mvPolynomialInProof), |((h.coeff m : ℤ) : ℝ)|) * (‖z‖ ^ (mvPolynomialInProof + 1) * B)
        ≤ Real.exp X * (‖z‖ ^ (mvPolynomialInProof + 1) * B) := mul_le_mul_of_nonneg_right k2Impl (by positivity)
      _ = ‖z‖ ^ (mvPolynomialInProof + 1) * B * Real.exp X := by ring
  have finsuppSingle_53 : ‖z‖ * B * Real.exp X < 1 / 2 := by
    have k1Impl : B ≤ Real.exp (X * X) := by
      rw [hB, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
      nlinarith
    have k2Impl : ‖z‖ * B * Real.exp X ≤ Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X :=
      mul_le_mul_of_nonneg_right (mul_le_mul hz k1Impl (by positivity) (by positivity)) (by positivity)
    have k3 : Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X ≤ Real.exp (-2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg X, mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2) (by positivity : (0 : ℝ) ≤ X ^ 2 + X + 1)]
    have k4 : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  rw [hE]
  intro e
  have k1Impl : ‖z ^ mvPolynomialInProof * MvPolynomial.eval y (mvPolynomialInProof_16 J)‖ = ‖T‖ := by
    rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  rw [norm_mul, norm_pow] at k1Impl
  have hPowEqPolynomial_2 : 0 < ‖z‖ ^ mvPolynomialInProof := pow_pos (norm_pos_iff.2 hz0Impl) _
  have k2Impl : ‖z‖ ^ mvPolynomialInProof * (1 / 2) ≤ ‖z‖ ^ mvPolynomialInProof * ‖MvPolynomial.eval y (mvPolynomialInProof_16 J)‖ :=
    mul_le_mul_of_nonneg_left hMvPolynomialEqBy hPowEqPolynomial_2.le
  have k3 : ‖z‖ ^ (mvPolynomialInProof + 1) * B * Real.exp X = ‖z‖ ^ mvPolynomialInProof * (‖z‖ * B * Real.exp X) := by ring
  have k4 : ‖z‖ ^ mvPolynomialInProof * (‖z‖ * B * Real.exp X) < ‖z‖ ^ mvPolynomialInProof * (1 / 2) := mul_lt_mul_of_pos_left finsuppSingle_53 hPowEqPolynomial_2
  linarith


end ExistsMemEqInfComapDomainApplyTheory

theorem normIntCast : MvPolynomialBallCondition_2 := fun d _ h X hX hS h0 => ExistsMemEqInfComapDomainApplyTheory.mvPolynomialNeZero_14 h X hX hS h0

end SiegelModularVarieties.GaloisOrbitLemmas
