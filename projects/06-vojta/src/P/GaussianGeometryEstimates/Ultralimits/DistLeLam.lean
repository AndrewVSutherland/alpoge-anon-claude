module

public import P.GaussianGeometryEstimates.Ultralimits.LamBound2
import P.MetricUltralimits.CAT0Ultralimits.DistBound

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) {u : ℕ → ℕ}

theorem primeFactorsIff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valueEqZero_7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem logPos_5 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ valueEqZero_7 m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (primeFactorsIff.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)

theorem factorizationEqLog_2 (m : ℕ) : ∑ ℓ ∈ valueEqZero_7 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

theorem valueNonneg_224 (n n' : S.MvPolynomialAevalCondition) (i : ℕ) : 0 ≤ S.logFactorization u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (logPos_5 h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))

theorem nBound_24 (n n' n'' : S.MvPolynomialAevalCondition) (i : ℕ) : S.logFactorization u n n'' i ≤ 2 * S.logFactorization u n n' i + 2 * S.logFactorization u n' n'' i := by
  simp only [logFactorization, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have triImpl := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := triImpl.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (logPos_5 h).le]

theorem distLeLog_15 (n n' : S.MvPolynomialAevalCondition) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ valueEqZero_7 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.logFactorization u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (valueEqZero_7 (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (logPos_5 h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using logPos_5 h
    field_simp
  · rw [factorizationEqLog_2, logFactorization]
    field_simp

theorem _root_.ArithmeticProofFramework.Ultralimits.suppEqSum {A : ArithmeticGaussianGeometry} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).integralIdentity (n k ℓ) = 0) :
    ∃ (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ valueEqZero_7 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ valueEqZero_7 (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ valueEqZero_7 (v k') → ℓ ∈ valueEqZero_7 (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ valueEqZero_7 (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => valueEqZero_7 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_,
    fun _ => rfl, fun isRelPrimeBind f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have disjointSpan : Pairwise fun k k' => Disjoint (valueEqZero_7 (v k)) (valueEqZero_7 (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (isRelPrimeBind h).disjoint_primeFactors (primeFactorsIff.1 h₁) (primeFactorsIff.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => disjointSpan h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (disjointSpan h) (hc ℓ k hℓ) hℓ
    rw [← e]

variable (hu : (valuationSubringInProof.fin u).SubringLamCondition R)
include hu

theorem tendstoGtLog :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.fin u).depth R)) :=
  hu.2.1.filterGtLog.1

theorem finIdentity_5 : S.IntegralIdentityFilterCondition u (fun _ _ => L2Point.o) ∧ (S.surjectiveIffValuation (.fin u)).ν 0 = S.mvPolynomialEqAeval u fun _ _ => L2Point.o := by
  simpa only [RadialMetricAction.valueEqZero_10, GeometryPlace.integralIdentityEq] using (S.finInProof_3 hu).inlCondition_2 0 _ repEqZero_2

theorem existsLinkFin (Γ : ℕ → Subgroup subgroupEquiv) (p : (S.surjectiveIffValuation (.fin u)).B)
    (hp : ∀ h : ProjectiveVarietiesImpl, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.IntegralIdentityFilterCondition u n ∧ S.mvPolynomialEqAeval u n = p ∧ ∀ i, ∀ ℓ ∈ valueEqZero_7 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.finInProof_3 hu
  obtain ⟨n, valuationLePow, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => IsCompleteCAT0.distBound_87 (G := Γ i) (X := S.A.X) (valueEqZero_7 (u i)) (fun _ => logPos_5)
    (fun ℓ => (S.A.pl ℓ).integralIdentityIdentity_5) (fun _ => L2Point.o) (fun g ℓ => (S.A.integralIdentityIdentity_3 ℓ g.1 L2Point.o).2) (n i)
    fun g ℓ => ⟨S.A.B_pl_eq_univ ℓ ▸ Set.mem_univ _, (S.A.integralIdentityIdentity_3 ℓ g.1 _).1.trans (valuationLePow.1 i ℓ)⟩
  choose n' h mem fix isOpenMemTarget using one
  obtain ⟨existsCharZeroDet, submoduleGt_4⟩ := link.existsSmulInvSmulCastNeZero (fun i => h i) n valuationLePow
  have existsMatrixFull := link.distEqPow _ _ existsCharZeroDet valuationLePow
  rw [← submoduleGt_4, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at existsMatrixFull
  have close : Tendsto (S.logFactorization u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.valueNonneg_224 _ _) (fun i => ?_) (by simpa using existsMatrixFull.const_mul 2)
    rw [logFactorization, logFactorization, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (isOpenMemTarget i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have sumGtNorm : S.IntegralIdentityFilterCondition u n' := by
    obtain ⟨C, hC⟩ := valuationLePow.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.nBound_24 (u := u) n' n (fun _ _ => L2Point.o) i]
  refine ⟨n', sumGtNorm, ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.distEqPow _ _ sumGtNorm valuationLePow) close))

theorem tendstoGtLog_11 {x : S.X} {y} {n : S.MvPolynomialAevalCondition} (hy : S.InlCondition y x.1) (hn : S.IntegralIdentityFilterCondition u n) :
    Tendsto (fun i => (∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.fin u).depth R * (S.surjectiveIffValuation (.fin u)).limUnderAtTop x (S.mvPolynomialEqAeval u n))) := by
  refine ((tendstoGtLog hu).mul ((S.finInProof_3 hu).hTendstoGt x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp

theorem distLeLam_2 {n : S.MvPolynomialAevalCondition} (hn : S.IntegralIdentityFilterCondition u n) {a : ℝ}
    (ha : (valuationSubringInProof.fin u).depth R * dist (S.mvPolynomialEqAeval u n) ((S.surjectiveIffValuation (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ valueEqZero_7 (u i), dist (n i ℓ) L2Point.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (valuationSubringInProof.fin u).depth R * dist (S.mvPolynomialEqAeval u n) ((S.surjectiveIffValuation (.fin u)).ν 0) :=
    mul_nonneg hu.2.1.filterGtLog.2 dist_nonneg
  have lim := ((tendstoGtLog hu).pow 2).mul ((S.finInProof_3 hu).distEqPow _ _ hn (S.finIdentity_5 hu).1)
  rw [← (S.finIdentity_5 hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.oneLeLam_3]
    with i hi h2 ⟨hl, hJImpl, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.distLeLog_15 (u := u) n (fun _ _ => L2Point.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp

end IndepCondition
end ArithmeticProofFramework.Ultralimits
