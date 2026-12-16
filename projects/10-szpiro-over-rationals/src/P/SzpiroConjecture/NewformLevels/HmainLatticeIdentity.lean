module
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane CongruenceSubgroup

private theorem latticeIffMul_2 (Λ : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  let S : AddSubgroup ℝ := Λ.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hS : ∀ x : ℝ, x ∈ S ↔ (x : ℂ) ∈ Λ.lattice := fun x => Iff.rfl
  have hdisc : DiscreteTopology S := by
    let e : S → Λ.lattice := fun x => ⟨((x : ℝ) : ℂ), (hS x).1 x.2⟩
    have hc : Continuous e :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
    have hi : Function.Injective e := by
      intro x y h
      exact Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))
    exact DiscreteTopology.of_continuous_injective hc hi
  have hcyc : IsAddCyclic S := AddSubgroup.discrete_iff_addCyclic.mpr hdisc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  refine ⟨(g : ℝ), fun x => ?_⟩
  rw [← hS]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
    refine ⟨n, ?_⟩
    have h := congrArg Subtype.val hn
    simp only [AddSubgroup.coe_zsmul] at h
    rw [← h, zsmul_eq_mul]
  · rintro ⟨n, rfl⟩
    rw [← zsmul_eq_mul]
    exact S.zsmul_mem g.2 n

private theorem isOpenIsOpenLtLt {L G : ℂ → ℂ} {σ : ℝ} (hσ : σ < 2)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re}) (hG : Differentiable ℂ G)
    (h : ∀ s : ℂ, 2 < s.re → L s = G s) : ∀ s : ℂ, σ < s.re → L s = G s := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have lamInProof_78 := hL.analyticOnNhd hU
  have hPolynomialEqZero_2 : AnalyticOnNhd ℂ G {s : ℂ | σ < s.re} := fun s _ => hG.analyticAt s
  have hpre : IsPreconnected {s : ℂ | σ < s.re} := (convex_halfSpace_re_gt σ).isPreconnected
  have h3 : (3 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (3 : ℂ).re
    norm_num
    linarith
  have logHeightLeFinrank : L =ᶠ[nhds (3 : ℂ)] G := by
    have hmem : {s : ℂ | (2 : ℝ) < s.re} ∈ nhds (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    exact h s hs
  intro s hs
  exact lamInProof_78.eqOn_of_preconnected_of_eventuallyEq hPolynomialEqZero_2 hpre h3 logHeightLeFinrank hs

open scoped Classical in
private theorem natAbsIdentity_41 (W : WeierstrassCurve ℤ) :
    corollariesInProof_3 W = ∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p := by
  unfold corollariesInProof_3 natAbsPrimeFactors
  exact Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl

private theorem oneBound_113 (W : WeierstrassCurve ℤ) : 1 ≤ corollariesInProof_3 W := by
  unfold corollariesInProof_3 natAbsPrimeFactors
  change 0 < _
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs <;> positivity

private theorem logStrictBound_24 : Real.log 110592 < 12 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : Real.exp 12 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  calc (110592 : ℝ) < 2.7182818283 ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 12

private theorem logNonneg_106 {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (h : (M : ℝ) ≤ 110592 * N) :
    0 ≤ 1 + Real.log M ∧ 1 + Real.log M ≤ 13 + Real.log N := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ Real.log M := Real.log_nonneg hM'
  refine ⟨by linarith, ?_⟩
  have h1 : Real.log M ≤ Real.log (110592 * N) := Real.log_le_log (by linarith) h
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  linarith [logStrictBound_24]

private theorem powBoundInProof_1827 {M N : ℕ} (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / 4 : ℝ) ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  calc (M : ℝ) ^ (1 / 4 : ℝ) ≤ (110592 * N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = (110592 : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / 4 : ℝ) ≤ ((19 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 19 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num

private theorem powBoundInProof_405 {M N : ℕ} (n : ℕ) (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have he0 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have he1 : (1 / (n + 1) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  calc (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 * N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.rpow_le_rpow (by positivity) h he0
    _ = (110592 : ℝ) ^ (1 / (n + 1) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
          _ = 110592 := Real.rpow_one _

private theorem powBoundInProof_1617 {a b x y S : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hx0 : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≤ 19 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S ≤ 10 ^ 15 * b ^ 4 * y * S := by
  have hb0Impl : 0 ≤ b := ha0.trans hab
  have h1 : a ^ 4 * x ≤ b ^ 4 * (19 * y) := by gcongr
  have hP : 0 ≤ b ^ 4 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S = 10 ^ 13 * (a ^ 4 * x) * S := by ring
    _ ≤ 10 ^ 13 * (b ^ 4 * (19 * y)) * S := by gcongr
    _ = 19 / 100 * (10 ^ 15 * b ^ 4 * y * S) := by ring
    _ ≤ 10 ^ 15 * b ^ 4 * y * S := by nlinarith

private theorem powBoundInProof_1922 {C a b x y S : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hx0 : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ 110592 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 15 * C * b ^ 3 * y * S := by
  have hb0Impl : 0 ≤ b := ha0.trans hab
  have hP : 0 ≤ C * b ^ 3 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 9 * b ^ 3 * (C * (110592 * y)) * S := by gcongr
    _ = 110592 / 10 ^ 6 * (10 ^ 15 * C * b ^ 3 * y * S) := by ring
    _ ≤ 10 ^ 15 * C * b ^ 3 * y * S := by nlinarith

private theorem sizeRootNonneg {ε K : ℝ} (hK : 1 ≤ K) (N : ℕ) : 0 ≤ sizeRoot ε K N := by
  unfold sizeRoot
  have : 0 ≤ K * (36 * (N : ℝ)) ^ (1 + ε) := mul_nonneg (by linarith) (by positivity)
  positivity

private theorem latticeIdentity_14 (hquotInProof_2 : NaturalInequalityAtWeierstrass_2) (hLinearIndependentGt : CuspFormPrimeConditionCondition) (primeCharP : WeierstrassCurvePrimeCondition_2)
    (argumentInProof_43 : CuspFormMellinConvergentCondition) (modularGroup_2 : WeierstrassCurveIsGloballyMinimal) {ε K : ℝ} (hε : 0 < ε) (hLtInProof_11 : ε < 1 / 5)
    (hK : 1 ≤ K) (naturalInequalityAt_7 : AbcStatement.NaturalInequalityAt ε K) (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ) (σ : ℝ) (L : ℂ → ℂ) (hΔ : W.Δ ≠ 0)
    (hminImpl : ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|)
    (hg₂ : Λ.g₂ = (W.c₄ : ℂ) / 12) (hg₃ : Λ.g₃ = (W.c₆ : ℂ) / 216) (hM : 1 ≤ M)
    (hq : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
      (((W.baseChange ℚ).LFunction n : ℤ) : ℂ))
    (hw : w = 1 ∨ w = -1) (hf : ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ)
    (hσ : σ < 1) (hDifferentiableOnStrictBound : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (hBaseChangeIdentity_2 : ∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) (hL1Impl : L 1 ≠ 0) :
    ∃ G : ℂ → ℂ, (∀ s : ℂ, σ < s.re → L s = G s) ∧ CorollariesCondition_16 f ∧
      (M : ℝ) ≤ 110592 * corollariesInProof_3 W ∧ ∀ B : ℝ, FactorialLogCondition f G 0 B →
        ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧ ∀ r : ℚ, L 1 = r * Ω →
          |(r.num : ℝ)| ≤ 10 ^ 9 * (1 + Real.log M) ^ 3 * B * sizeRoot ε K (corollariesInProof_3 W) := by
  have hper : CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) Λ :=
    ⟨by rw [hg₂, WeierstrassCurve.map_c₄]; simp, by rw [hg₃, WeierstrassCurve.map_c₆]; simp⟩
  have hCoeffInProof_9 : IsGloballyMinimalCastRingHom W Λ f := ⟨hΔ, hminImpl, hper, hM, hq⟩
  have hfr : CorollariesCondition_16 f := by
    rcases hw with rfl | rfl
    · exact ⟨1, by simpa using hf⟩
    · exact ⟨-1, by simpa using hf⟩
  have hAevalIdentity_28 := modularGroup_2 W hΔ hminImpl
  have hIsLeastSubsetS := hLinearIndependentGt M f _ hM hq (by rw [hAevalIdentity_28.2.1]; norm_num) hfr
  have hdvd := primeCharP W _ M hΔ hAevalIdentity_28 hIsLeastSubsetS
  have hN1 := oneBound_113 W
  have hMN : M ≤ 110592 * corollariesInProof_3 W :=
    Nat.le_of_dvd (by positivity) (by simpa using hdvd)
  obtain ⟨G, hG⟩ := (argumentInProof_43 M f _ hM hq).1
  have monicInProof_37 : ∀ s : ℂ, σ < s.re → L s = G s := by
    refine isOpenIsOpenLtLt (by linarith) hDifferentiableOnStrictBound hG.1 fun s hs => ?_
    rw [hBaseChangeIdentity_2 s (by linarith), hG.2 s hs]
    rfl
  refine ⟨G, monicInProof_37, hfr, by exact_mod_cast hMN, fun B hB => ?_⟩
  obtain ⟨Ω, mvPowerSeriesPderiv⟩ := latticeIffMul_2 Λ
  refine ⟨Ω, mvPowerSeriesPderiv, fun r hr => ?_⟩
  have h1 : L 1 = G 1 := monicInProof_37 1 (by simpa using hσ)
  rw [h1] at hr hL1Impl
  exact hquotInProof_2 ε K hε hLtInProof_11 hK naturalInequalityAt_7 W Λ M f G B hCoeffInProof_9 hG hB Ω mvPowerSeriesPderiv r hr hL1Impl

theorem hmainLatticeIdentity : CorollariesCondition_479 := by
  intro hquotInProof_2 hLinearIndependentGt primeCharP argumentInProof_43 modularGroup_2 ε K hε hLtInProof_11 hK naturalInequalityAt_7
  refine ⟨?_, fun n => ?_⟩
  · intro W Λ M f w σ L hΔ hminImpl hg₂ hg₃ hM hq hw hf hσ hDifferentiableOnStrictBound hBaseChangeIdentity_2 _ hL1Impl
    obtain ⟨G, -, hfr, hMN, hmainImpl⟩ := latticeIdentity_14 hquotInProof_2 hLinearIndependentGt primeCharP argumentInProof_43 modularGroup_2 hε hLtInProof_11 hK naturalInequalityAt_7
      W Λ M f w σ L hΔ hminImpl hg₂ hg₃ hM hq hw hf hσ hDifferentiableOnStrictBound hBaseChangeIdentity_2 hL1Impl
    obtain ⟨Ω, mvPowerSeriesPderiv, hbdImpl⟩ := hmainImpl _ (Or.inl ⟨hfr, rfl⟩)
    refine ⟨Ω, mvPowerSeriesPderiv, fun r hr => (hbdImpl r hr).trans ?_⟩
    rw [← natAbsIdentity_41]
    obtain ⟨ha0, hab⟩ := logNonneg_106 hM (oneBound_113 W) hMN
    have hx := powBoundInProof_1827 hMN
    have hS := sizeRootNonneg (ε := ε) hK (corollariesInProof_3 W)
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, zero_add, pow_one]
    exact powBoundInProof_1617 ha0 hab (by positivity) (by positivity) hx hS
  · intro W Λ M f w σ L hΔ hminImpl hg₂ hg₃ hM hq hw hf hσ hDifferentiableOnStrictBound hBaseChangeIdentity_2 hZImpl hL1Impl
    obtain ⟨G, monicInProof_37, -, hMN, hmainImpl⟩ := latticeIdentity_14 hquotInProof_2 hLinearIndependentGt primeCharP argumentInProof_43 modularGroup_2 hε hLtInProof_11 hK naturalInequalityAt_7
      W Λ M f w σ L hΔ hminImpl hg₂ hg₃ hM hq hw hf hσ hDifferentiableOnStrictBound hBaseChangeIdentity_2 hL1Impl
    have mvPolynomialEval_42 : ∀ s : ℂ, 1 < s.re → G s ≠ 0 := fun s hs => by
      rw [← monicInProof_37 s (by linarith)]
      exact hZImpl s hs
    obtain ⟨Ω, mvPowerSeriesPderiv, hbdImpl⟩ := hmainImpl _ (Or.inr ⟨mvPolynomialEval_42, n, rfl⟩)
    refine ⟨Ω, mvPowerSeriesPderiv, fun r hr => (hbdImpl r hr).trans ?_⟩
    rw [← natAbsIdentity_41]
    obtain ⟨ha0, hab⟩ := logNonneg_106 hM (oneBound_113 W) hMN
    have hx := powBoundInProof_405 n hMN
    have hS := sizeRootNonneg (ε := ε) hK (corollariesInProof_3 W)
    exact powBoundInProof_1922 (Nat.cast_nonneg _) ha0 hab (by positivity) (by positivity) hx hS

end Corollaries
