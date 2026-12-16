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

theorem primeFactorsIff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valueEqZero_7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := by
  unfold valueEqZero_7
  exact Finset.mem_subtype

private theorem factorizationStrictBound {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ valueEqZero_7 m) :
    (0 : ℝ) < m.factorization ℓ := by
  obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.1 (primeFactorsIff.1 h)
  exact_mod_cast hp.factorization_pos_of_dvd hm hd

theorem logPos_5 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ valueEqZero_7 m) : 0 < Real.log ℓ / m.factorization ℓ :=
  div_pos (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)) (factorizationStrictBound h)

theorem factorizationEqLog_2 (m : ℕ) : ∑ ℓ ∈ valueEqZero_7 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  unfold valueEqZero_7
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

private theorem logNonneg_5 (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ / m.factorization ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem logNonneg_81 (i : ℕ) : 0 ≤ Real.log (u i) * (S.lam i : ℝ) ^ 2 :=
  mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)

theorem valueNonneg_224 (n n' : S.MvPolynomialAevalCondition) (i : ℕ) : 0 ≤ S.logFactorization u n n' i :=
  div_nonneg (Finset.sum_nonneg fun ℓ _ => mul_nonneg (logNonneg_5 _ ℓ) (sq_nonneg _))
    (S.logNonneg_81 i)

theorem nBound_24 (n n' n'' : S.MvPolynomialAevalCondition) (i : ℕ) : S.logFactorization u n n'' i ≤ 2 * S.logFactorization u n n' i + 2 * S.logFactorization u n' n'' i := by
  unfold logFactorization
  rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ _ => ?_) (S.logNonneg_81 i)
  have hw := logNonneg_5 (u i) ℓ
  have ht := dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)
  have h₀ := dist_nonneg (x := n i ℓ) (y := n'' i ℓ)
  have h2 : dist (n i ℓ) (n'' i ℓ) ^ 2 ≤
      2 * dist (n i ℓ) (n' i ℓ) ^ 2 + 2 * dist (n' i ℓ) (n'' i ℓ) ^ 2 := by
    nlinarith [sq_nonneg (dist (n i ℓ) (n' i ℓ) - dist (n' i ℓ) (n'' i ℓ))]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

theorem distLeLog_15 (n n' : S.MvPolynomialAevalCondition) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ valueEqZero_7 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.logFactorization u n n' i := by
  have differentiableOnEqExp : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  have hcs := Finset.sq_sum_div_le_sum_sq_div (valueEqZero_7 (u i))
    (fun ℓ => dist (n i ℓ) (n' i ℓ) * Real.log ℓ)
    (g := fun ℓ : Nat.Primes => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    fun ℓ hℓ => mul_pos (factorizationStrictBound hℓ) (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))
  rw [factorizationEqLog_2, div_le_iff₀ differentiableOnEqExp] at hcs
  refine hcs.trans (le_of_eq ?_)
  have hsum : ∑ ℓ ∈ valueEqZero_7 (u i), (dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 /
      (((u i).factorization ℓ : ℝ) * Real.log ℓ) =
      ∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2 := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hl : Real.log ℓ ≠ 0 := (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)).ne'
    have hvImpl := (factorizationStrictBound hℓ).ne'
    field_simp
  unfold logFactorization
  rw [hsum]
  field_simp

private theorem neOneEqOneOfDvdCoprimes {a b : ℕ} (h : Nat.Coprime a b) {ℓ : Nat.Primes} (ha : ℓ ∈ valueEqZero_7 a)
    (hb : ℓ ∈ valueEqZero_7 b) : False :=
  ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_of_mem_primeFactors (primeFactorsIff.1 ha))
    (Nat.dvd_of_mem_primeFactors (primeFactorsIff.1 hb)))

theorem _root_.ArithmeticProofFramework.Ultralimits.suppEqSum {A : ArithmeticGaussianGeometry} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).integralIdentity (n k ℓ) = 0) :
    ∃ (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ valueEqZero_7 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ valueEqZero_7 (v k), f ℓ (n k ℓ)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Nat.Primes → Fin m, ∀ ℓ k, ℓ ∈ valueEqZero_7 (v k) → ℓ ∈ valueEqZero_7 (v (c ℓ)) :=
    ⟨fun ℓ => if h : ∃ k, ℓ ∈ valueEqZero_7 (v k) then h.choose else ⟨0, hm⟩, fun ℓ k hk => by
      have h : ∃ k, ℓ ∈ valueEqZero_7 (v k) := ⟨k, hk⟩
      simpa only [h, ↓reduceDIte] using h.choose_spec⟩
  refine ⟨⟨Finset.univ.biUnion fun k => valueEqZero_7 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c,
    fun ℓ hℓ => ?_, fun _ => rfl, fun hvImpl f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have key : ∀ k, ∀ ℓ ∈ valueEqZero_7 (v k), c ℓ = k := fun k ℓ hℓ => by
      by_contra hNeInProof
      exact neOneEqOneOfDvdCoprimes (hvImpl hNeInProof) (hc ℓ k hℓ) hℓ
    rw [Finset.sum_biUnion fun k _ k' _ hkk' =>
      Finset.disjoint_left.2 fun ℓ h h' => neOneEqOneOfDvdCoprimes (hvImpl hkk') h h']
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => by
      dsimp only
      rw [key k ℓ hℓ]

variable (hu : (valuationSubringInProof.fin u).SubringLamCondition R)
include hu

theorem tendstoGtLog :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.fin u).depth R)) :=
  (UltrafilterFilterAtTopUniformOnData.FilterExpCondition_2.filterGtLog hu.2.1).1

theorem finIdentity_5 : S.IntegralIdentityFilterCondition u (fun _ _ => L2Point.o) ∧ (S.surjectiveIffValuation (.fin u)).ν 0 = S.mvPolynomialEqAeval u fun _ _ => L2Point.o := by
  refine ⟨⟨fun _ ℓ => GeometryPlace.integralIdentityEqZero _, 0, .of_forall fun i => by simp [logFactorization]⟩, ?_⟩
  have h := ((S.finInProof_3 hu).inlCondition_2 0 _ S.repEqZero_2).2
  simpa [GeometryPlace.integralIdentityEq] using h

theorem existsLinkFin (Γ : ℕ → Subgroup subgroupEquiv) (p : (S.surjectiveIffValuation (.fin u)).B)
    (hp : ∀ h : ProjectiveVarietiesImpl, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.IntegralIdentityFilterCondition u n ∧ S.mvPolynomialEqAeval u n = p ∧ ∀ i, ∀ ℓ ∈ valueEqZero_7 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  obtain ⟨n₀, hn₀, rfl⟩ := (S.finInProof_3 hu).surj p
  have step : ∀ i, ∃ (q : ∀ ℓ, S.A.X ℓ) (g₀ : Γ i), (∀ ℓ, (S.A.pl ℓ).integralIdentity (q ℓ) = 0) ∧
      (∀ ℓ ∈ valueEqZero_7 (u i), ∀ h ∈ Γ i, h • q ℓ = q ℓ) ∧
      ∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ / (u i).factorization ℓ * dist (q ℓ) (n₀ i ℓ) ^ 2 ≤
        2 * ∑ ℓ ∈ valueEqZero_7 (u i),
          Real.log ℓ / (u i).factorization ℓ * dist ((g₀ : subgroupEquiv) • n₀ i ℓ) (n₀ i ℓ) ^ 2 := by
    intro i
    have : ∀ ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun ℓ =>
      ⟨fun g => isometry_smul (S.A.X ℓ) (g : subgroupEquiv)⟩
    obtain ⟨q, g₀, hK, hfix, hle⟩ := IsCompleteCAT0.distBound_87 (G := Γ i) (valueEqZero_7 (u i))
      (w := fun ℓ => Real.log ℓ / (u i).factorization ℓ) (fun ℓ hℓ => logPos_5 hℓ)
      (K := fun ℓ => {n | n ∈ (S.A.pl ℓ).B ∧ (S.A.pl ℓ).integralIdentity n = 0}) (fun ℓ => GeometryPlace.integralIdentityIdentity_5 _)
      (fun _ => L2Point.o) (fun g ℓ => (S.A.integralIdentityIdentity_3 ℓ g L2Point.o).2) (n₀ i)
      (fun g ℓ => ⟨by rw [S.A.B_pl_eq_univ]; trivial, (S.A.integralIdentityIdentity_3 ℓ g _).1.trans (hn₀.1 i ℓ)⟩)
    exact ⟨q, g₀, fun ℓ => (hK ℓ).2, fun ℓ hℓ h hh => hfix ⟨h, hh⟩ ℓ hℓ, hle⟩
  choose q g₀ hq hfix hle using step
  let h : ProjectiveVarietiesImpl := fun i => (g₀ i : subgroupEquiv)
  obtain ⟨hNatDegreeEqNatDegreeComp, hptImpl⟩ := (S.finInProof_3 hu).existsSmulInvSmulCastNeZero h n₀ hn₀
  rw [hp h fun i => (g₀ i).2] at hptImpl
  have homogeneousComponentMemMove := (S.finInProof_3 hu).distEqPow _ _ hNatDegreeEqNatDegreeComp hn₀
  rw [← hptImpl, dist_self, sq, zero_mul] at homogeneousComponentMemMove
  have aevalInProof_80 : Tendsto (S.logFactorization u q n₀) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using homogeneousComponentMemMove.const_mul 2) (fun i => S.valueNonneg_224 _ _ i) fun i => ?_
    unfold logFactorization
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hle i) (S.logNonneg_81 i)
  have hq' : S.IntegralIdentityFilterCondition u q := by
    obtain ⟨C, hC⟩ := hn₀.2
    refine ⟨hq, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, aevalInProof_80.eventually (ge_mem_nhds one_pos)] with i hi hi'
    exact (S.nBound_24 q n₀ _ i).trans (by linarith)
  refine ⟨q, hq', ?_, hfix⟩
  have hd := (S.finInProof_3 hu).distEqPow q n₀ hq' hn₀
  have h0 := tendsto_nhds_unique hd aevalInProof_80
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

theorem tendstoGtLog_11 {x : S.X} {y} {n : S.MvPolynomialAevalCondition} (hy : S.InlCondition y x.1) (hn : S.IntegralIdentityFilterCondition u n) :
    Tendsto (fun i => (∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.fin u).depth R * (S.surjectiveIffValuation (.fin u)).limUnderAtTop x (S.mvPolynomialEqAeval u n))) := by
  refine ((tendstoGtLog hu).mul ((S.finInProof_3 hu).hTendstoGt x y n hy hn)).congr' ?_
  filter_upwards [hu.1, S.lamPos] with i hi hs
  have hL : Real.log (u i) ≠ 0 := (Real.log_pos (by exact_mod_cast hi)).ne'
  obtain ⟨hl, hJImpl⟩ := mul_ne_zero_iff.1 hs.ne'
  field_simp

theorem distLeLam_2 {n : S.MvPolynomialAevalCondition} (hn : S.IntegralIdentityFilterCondition u n) {a : ℝ}
    (ha : (valuationSubringInProof.fin u).depth R * dist (S.mvPolynomialEqAeval u n) ((S.surjectiveIffValuation (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ valueEqZero_7 (u i), dist (n i ℓ) L2Point.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  obtain ⟨ho, hν⟩ := S.finIdentity_5 hu
  have hw := (S.finInProof_3 hu).distEqPow n _ hn ho
  rw [← hν] at hw
  have hlim := (tendstoGtLog hu).mul (hw.sqrt)
  rw [Real.sqrt_sq dist_nonneg] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds ha), hu.1, S.lamPos] with i hi h2 hs
  obtain ⟨hl, hJImpl⟩ := mul_ne_zero_iff.1 hs.ne'
  have hlam : 0 < (S.lam i : ℝ) :=
    (Nat.cast_nonneg _).lt_of_ne' (pow_ne_zero_iff two_ne_zero |>.1 hl)
  have hJ' : 0 < R.J i := by
    have := hs
    rw [mul_comm] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have hcs := S.distLeLog_15 n (fun _ _ => L2Point.o) h2 hlam
  have hX : 0 ≤ Real.log (u i) * S.lam i := mul_nonneg (Real.log_natCast_nonneg _) hlam.le
  have hle : ∑ ℓ ∈ valueEqZero_7 (u i), dist (n i ℓ) L2Point.o * Real.log ℓ ≤
      Real.log (u i) * S.lam i * √(S.logFactorization u n (fun _ _ => L2Point.o) i) := by
    rw [← Real.sqrt_sq hX, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  refine hle.trans ?_
  have : Real.log (u i) * S.lam i * √(S.logFactorization u n (fun _ _ => L2Point.o) i) =
      Real.log (u i) / R.J i * √(S.logFactorization u n (fun _ _ => L2Point.o) i) * (S.lam i * R.J i) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hi.le (by positivity)

end IndepCondition
end ArithmeticProofFramework.Ultralimits
