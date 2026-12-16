module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial

section hleadInProof

private theorem powBoundInProof_1629 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (hq0Impl : q ≠ 0) (hq1Impl : q < 1) {a b : ℤ} (h : a ≤ b) : q ^ b ≤ q ^ a := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  rw [zpow_add₀ hq0Impl, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' hq1Impl.le n)

private theorem powStrictBound_45 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (hq0Impl : q ≠ 0) (hq1Impl : q < 1) {a b : ℤ} (h : a < b) : q ^ b < q ^ a := by
  calc q ^ b ≤ q ^ (a + 1) := powBoundInProof_1629 hq0Impl hq1Impl (Int.add_one_le_iff.2 h)
    _ = q * q ^ a := by rw [zpow_add_one₀ hq0Impl, mul_comm]
    _ < 1 * q ^ a := mul_lt_mul_of_pos_right hq1Impl (zero_lt_iff.2 (zpow_ne_zero a hq0Impl))
    _ = q ^ a := one_mul _

private theorem aLeB_27 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (hq0Impl : q ≠ 0) (hq1Impl : q < 1) {a b : ℤ} (h : q ^ b ≤ q ^ a) : a ≤ b :=
  not_lt.1 fun hba => (powStrictBound_45 hq0Impl hq1Impl hba).not_ge h

private theorem aLtB_11 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (hq0Impl : q ≠ 0) (hq1Impl : q < 1) {a b : ℤ} (h : q ^ b < q ^ a) : a < b :=
  not_le.1 fun hba => (powBoundInProof_1629 hq0Impl hq1Impl hba).not_gt h

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem isIntegralIff_7 (t x : K) :
    (∀ O : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ O) → t ∈ O → x ∈ O) ↔
      IsIntegral (Algebra.adjoin F {t}) x := by
  have key : x ∈ (integralClosure (Subring.closure (Set.range (algebraMap F K) ∪ {t})) K).toSubring
      ↔ IsIntegral (Algebra.adjoin F {t}) x := by
    rw [← Algebra.adjoin_eq_ring_closure, Subalgebra.mem_toSubring, mem_integralClosure_iff]
    exact Iff.rfl
  rw [← key, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  constructor
  · intro h V
    have hV := V.2
    simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff] at hV
    exact h V.1 hV.1 hV.2
  · intro h O hc ht
    refine h ⟨O, ?_⟩
    simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff]
    exact ⟨hc, ht⟩

private theorem aevalMemAdjoin {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K}
    (ht : t ∈ O) (p : F[X]) : aeval t p ∈ O := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hc _) (pow_mem ht _)

private theorem oMembership_5 {P : F[X][X]} {t y : K} (hP : P.Monic)
    (hy : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0) {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) : y ∈ O := by
  refine (isIntegralIff_7 (F := F) t y).2 ?_ O hc ht
  let φ : F[X] →+* Algebra.adjoin F {t} :=
    (aeval (⟨t, Algebra.self_mem_adjoin_singleton F t⟩ : Algebra.adjoin F {t})).toRingHom
  have hφ : (algebraMap (Algebra.adjoin F {t}) K).comp φ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext <;> intros <;> simp [φ]
  refine ⟨P.map φ, hP.map φ, ?_⟩
  rw [eval₂_map, hφ, hy]

private theorem eval₂_mem {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) {t y : K}
    (ht : t ∈ O) (hy : y ∈ O) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (aevalMemAdjoin hc ht (A.coeff i)) (pow_mem hy _)

private theorem valuationEqOne_194 {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K} (ht : t ∈ O) {p s : F[X]}
    (hps : IsCoprime p s) (hp : O.valuation (aeval t p) < 1) :
    O.valuation (aeval t s) = 1 := by
  obtain ⟨u, w, huw⟩ := hps
  have hle : ∀ q : F[X], O.valuation (aeval t q) ≤ 1 := fun q =>
    (O.valuation_le_one_iff _).2 (aevalMemAdjoin hc ht q)
  refine le_antisymm (hle s) (not_lt.1 fun hs => ?_)
  have h1 : O.valuation (aeval t (u * p + w * s)) < 1 := by
    rw [map_add, map_mul, map_mul]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left' (hle u)).trans_lt hp
    · rw [map_mul]; exact (mul_le_of_le_one_left' (hle w)).trans_lt hs
  rw [huw, map_one, map_one] at h1
  exact lt_irrefl _ h1

private theorem valuationLtIrreducible {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K} (ht : t ∈ O) (r : F[X]) :
    r ≠ 0 → O.valuation (aeval t r) < 1 →
      ∃ p : F[X], Irreducible p ∧ p ∣ r ∧ O.valuation (aeval t p) < 1 := by
  refine UniqueFactorizationMonoid.induction_on_prime r ?_ ?_ ?_
  · intro h; exact absurd rfl h
  · intro x hx _ hlt
    exact absurd (valuationEqOne_194 hc ht (isCoprime_self.2 hx) hlt) hlt.ne
  · intro a p ha hp ih _ hlt
    rw [map_mul, map_mul] at hlt
    by_cases hplImpl : O.valuation (aeval t p) < 1
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, hplImpl⟩
    · have hp1 : O.valuation (aeval t p) = 1 :=
        le_antisymm ((O.valuation_le_one_iff _).2 (aevalMemAdjoin hc ht p)) (not_lt.1 hplImpl)
      rw [hp1, one_mul] at hlt
      obtain ⟨q, hq, hqa, algebraMapInProof_162⟩ := ih ha hlt
      exact ⟨q, hq, hqa.mul_left p, algebraMapInProof_162⟩

private theorem natDegreeEqValuation {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K} (ht : t ∈ O) {r : F[X]} (hr : Squarefree r)
    (hlt : O.valuation (aeval t r) < 1) {Δ : F[X]} (hΔ : Δ ≠ 0) :
    ∃ a : ℕ, a ≤ Δ.natDegree ∧ O.valuation (aeval t Δ) = O.valuation (aeval t r) ^ a := by
  obtain ⟨p, hp, hpr, hplImpl⟩ := valuationLtIrreducible hc ht r hr.ne_zero hlt
  obtain ⟨s', rfl⟩ := hpr
  have hHasFPowerSeriesAtIdentity : ¬ p ∣ s' := fun h => hp.not_isUnit (hr p (mul_dvd_mul_left p h))
  have hrv : O.valuation (aeval t (p * s')) = O.valuation (aeval t p) := by
    rw [map_mul, map_mul,
      valuationEqOne_194 hc ht ((hp.coprime_iff_not_dvd).2 hHasFPowerSeriesAtIdentity) hplImpl, mul_one]
  obtain ⟨a, s, hps, rfl⟩ := WfDvdMonoid.max_power_factor hΔ hp
  refine ⟨a, ?_, ?_⟩
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hΔ
    rw [natDegree_mul (pow_ne_zero _ hp.ne_zero) hs0, natDegree_pow]
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hp)
    nlinarith
  · rw [hrv, map_mul, map_mul,
      valuationEqOne_194 hc ht ((hp.coprime_iff_not_dvd).2 hps) hplImpl, mul_one,
      map_pow, map_pow]

variable {D : Derivation F K K} {t : K} {r : F[X]}

private theorem aevalDerivativeMemS {S : Set K} {i : ℕ}
    (hS : ∀ (e' : ℕ) (g : K), g ∈ S → aevalDerivative_3 D t r e' i g ∈ S) :
    ∀ (n : ℕ) (g : K), g ∈ S → aevalDerivative_4 D t r i n g ∈ S
  | 0, _, hg => hg
  | n + 1, g, hg => hS (n + 1) _ (aevalDerivativeMemS hS n g hg)

private theorem oMembership_22 {S : Set K} {n : ℕ}
    (hS : ∀ (e' i : ℕ) (g : K), g ∈ S → aevalDerivative_3 D t r e' i g ∈ S) :
    ∀ (M : ℕ) (g : K), g ∈ S → aevalDerivative_2 D t r n M g ∈ S
  | 0, _, hg => hg
  | M + 1, g, hg =>
    oMembership_22 hS M _ (aevalDerivativeMemS (fun e' g hg => hS e' (M + 1) g hg) n g hg)

private theorem valuationBound_142 {O : ValuationSubring K} {π : K} (hValueNeZero : π ≠ 0)
    (primrecSuccPolynomial : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) {x : K} {j : ℤ}
    (hx : O.valuation x < O.valuation π ^ j) : O.valuation x ≤ O.valuation π ^ (j + 1) := by
  have hq0Impl : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hValueNeZero
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := hdisc x hx0
  rw [hm] at hx ⊢
  exact powBoundInProof_1629 hq0Impl primrecSuccPolynomial (Int.add_one_le_iff.2 (aLtB_11 hq0Impl primrecSuccPolynomial hx))

private theorem valuationIdentity_152 [CharZero K] {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {e : ℕ} {π : K} (he0 : 0 < e)
    (hValueNeZero : π ≠ 0) (primrecSuccPolynomial : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (hlead : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
        O.valuation f)
    (e' i : ℕ) (j : ℤ) (g : K) (hg : O.valuation g ≤ O.valuation π ^ j) :
    O.valuation (aevalDerivative_3 D t r e' i g) ≤ O.valuation π ^ j ∧
      (e' = e → (i : ℤ) = -j →
        O.valuation (aevalDerivative_3 D t r e' i g) ≤ O.valuation π ^ (j + 1)) := by
  have hq0Impl : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hValueNeZero
  by_cases hg0 : g = 0
  · have h0 : aevalDerivative_3 D t r e' i g = 0 := by simp [aevalDerivative_3, hg0]
    rw [h0, map_zero]
    exact ⟨zero_le, fun _ _ => zero_le⟩
  obtain ⟨m, hm⟩ := hdisc g hg0
  have hjm : j ≤ m := aLeB_27 hq0Impl primrecSuccPolynomial (by rw [← hm]; exact hg)
  have hlt := hlead g m hg0 hm
  set h := aeval t r * D g - (m : K) / e * (aeval t (derivative r) * g) with hh
  set c : K := (e' : K) * ((m : K) / e) + i with hc'
  have hsplit : aevalDerivative_3 D t r e' i g = (e' : K) * h + c * (aeval t (derivative r) * g) := by
    simp only [aevalDerivative_3, hh, hc']; ring
  have hOneBound_27 : O.valuation c ≤ 1 := by
    rw [O.valuation_le_one_iff]
    have : c = algebraMap F K ((e' : F) * ((m : F) / e) + i) := by simp [hc']
    rw [this]; exact hc _
  have hValuationEqValuationLeOneIff_4 : O.valuation (e' : K) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O e')
  have hValuationIdentity_28 : O.valuation (aeval t (derivative r)) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (aevalMemAdjoin hc ht _)
  have h1 : O.valuation ((e' : K) * h) < O.valuation g := by
    rw [map_mul]; exact (mul_le_of_le_one_left' hValuationEqValuationLeOneIff_4).trans_lt hlt
  have h2 : O.valuation (c * (aeval t (derivative r) * g)) ≤ O.valuation g := by
    rw [map_mul, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left' (mul_le_one' hOneBound_27 hValuationIdentity_28)
  have hmainImpl : O.valuation (aevalDerivative_3 D t r e' i g) ≤ O.valuation g := by
    rw [hsplit]; exact Valuation.map_add_le _ h1.le h2
  refine ⟨hmainImpl.trans hg, fun hee hij => valuationBound_142 hValueNeZero primrecSuccPolynomial hdisc ?_⟩
  rcases hjm.lt_or_eq with hjm | hjm
  · exact hmainImpl.trans_lt (hm ▸ powStrictBound_45 hq0Impl primrecSuccPolynomial hjm)
  · have he : (e : K) ≠ 0 := Nat.cast_ne_zero.2 he0.ne'
    have hILeK : ((i : ℤ) : K) = ((-m : ℤ) : K) := by rw [hij, hjm]
    push_cast at hILeK
    have hc0 : c = 0 := by rw [hc', hee, hILeK]; field_simp; ring
    rw [hsplit, hc0, zero_mul, add_zero]
    exact h1.trans_le hg

private theorem valuationBound_145 [CharZero K] {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {e : ℕ} {π : K} (he0 : 0 < e)
    (hValueNeZero : π ≠ 0) (primrecSuccPolynomial : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (hlead : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
        O.valuation f) (i : ℕ) :
    ∀ n : ℕ, e ≤ n → ∀ g : K, O.valuation g ≤ O.valuation π ^ (-(i : ℤ)) →
      O.valuation (aevalDerivative_4 D t r i n g) ≤ O.valuation π ^ (-(i : ℤ) + 1)
  | 0, hn, _, _ => absurd he0 (by omega)
  | n + 1, hn, g, hg => by
    have hfac := valuationIdentity_152 (D := D) hc ht he0 hValueNeZero primrecSuccPolynomial hdisc hlead (n + 1) i
    rcases Nat.lt_or_ge n e with hNeInProof | hNeInProof
    · have heq : n + 1 = e := by omega
      have hinImpl : aevalDerivative_4 D t r i n g ∈ {x : K | O.valuation x ≤ O.valuation π ^ (-(i : ℤ))} :=
        aevalDerivativeMemS (fun e' x         hx => (valuationIdentity_152 (D := D) hc ht he0 hValueNeZero primrecSuccPolynomial hdisc hlead
          e' i _ x hx).1) n g hg
      exact (hfac _ _ hinImpl).2 heq (by ring)
    · exact (hfac _ _ (valuationBound_145 hc ht he0 hValueNeZero primrecSuccPolynomial hdisc hlead i n hNeInProof g hg)).1

private theorem valuationBound_94 [CharZero K] {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {e n : ℕ} {π : K} (he0 : 0 < e)
    (residueEqZero_2 : e ≤ n) (hValueNeZero : π ≠ 0) (primrecSuccPolynomial : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (hlead : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
        O.valuation f) :
    ∀ (M : ℕ) (g : K), O.valuation g ≤ O.valuation π ^ (-(M : ℤ)) →
      O.valuation (aevalDerivative_2 D t r n M g) ≤ 1
  | 0, g, hg => by
    change O.valuation g ≤ 1
    simpa using hg
  | M + 1, g, hg => by
    refine valuationBound_94 hc ht he0 residueEqZero_2 hValueNeZero primrecSuccPolynomial hdisc hlead M _ ?_
    have h := valuationBound_145 hc ht he0 hValueNeZero primrecSuccPolynomial hdisc hlead (M + 1) n residueEqZero_2 g hg
    have hM : -((M + 1 : ℕ) : ℤ) + 1 = -(M : ℤ) := by push_cast; ring
    rw [hM] at h
    exact h

theorem liftCondition_125 : LiftCondition_144 := by
  intro hframesInProof F K _ _ _ _ P t y r D k M hK hmodImpl hmonImpl hDt hr hdvd hM f A hf
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  refine (isIntegralIff_7 (F := F) t _).1 ?_
  intro O hc ht
  obtain ⟨hunit, isDedekindDomainHeightOneSpectrum_8⟩ := hframesInProof F K P t y r D k O hK hmodImpl hmonImpl hDt hr hdvd hc ht
  have hAO := eval₂_mem hc ht (oMembership_5 hmonImpl hmodImpl.root hc ht) A
  have hle : ∀ q : F[X], O.valuation (aeval t q) ≤ 1 := fun q =>
    (O.valuation_le_one_iff _).2 (aevalMemAdjoin hc ht q)
  have hValueNonneg_26 : P.discr ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hdvd
    exact pow_ne_zero k hr.ne_zero hdvd
  rcases (hle r).lt_or_eq with hlt | heq
  · obtain ⟨e, π, he0, hEqnEqBy, hValueNeZero, primrecSuccPolynomial, hdisc, hreImpl, hlead⟩ := isDedekindDomainHeightOneSpectrum_8 hlt
    obtain ⟨a, hHlead_3, hva⟩ := natDegreeEqValuation hc ht hr hlt hValueNonneg_26
    have hq0Impl : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hValueNeZero
    have hN : O.valuation (aeval t P.discr) = O.valuation π ^ ((e * a : ℕ) : ℤ) := by
      rw [hva, hreImpl, zpow_natCast, pow_mul]
    have hprodImpl : O.valuation π ^ ((e * a : ℕ) : ℤ) * O.valuation f ≤ 1 := by
      rw [← hN, ← map_mul, hf]
      exact (O.valuation_le_one_iff _).2 hAO
    have hf1 : O.valuation f ≤ O.valuation π ^ (-((e * a : ℕ) : ℤ)) := by
      calc O.valuation f = O.valuation π ^ (-((e * a : ℕ) : ℤ)) *
            (O.valuation π ^ ((e * a : ℕ) : ℤ) * O.valuation f) := by
            rw [← mul_assoc, ← zpow_add₀ hq0Impl, neg_add_cancel, zpow_zero, one_mul]
        _ ≤ O.valuation π ^ (-((e * a : ℕ) : ℤ)) * 1 := by gcongr
        _ = _ := mul_one _
    have hSingleIdentityDivisibility : ((e * a : ℕ) : ℤ) ≤ M := by
      exact_mod_cast (Nat.mul_le_mul hEqnEqBy hHlead_3).trans hM
    have hf' : O.valuation f ≤ O.valuation π ^ (-(M : ℤ)) :=
      hf1.trans (powBoundInProof_1629 hq0Impl primrecSuccPolynomial (neg_le_neg hSingleIdentityDivisibility))
    rw [← O.valuation_le_one_iff]
    exact valuationBound_94 hc ht he0 hEqnEqBy hValueNeZero primrecSuccPolynomial hdisc hlead M f hf'
  · have hD := hunit heq
    obtain ⟨w, hw⟩ := hdvd
    have h1 : O.valuation (aeval t P.discr) * O.valuation (aeval t w) = 1 := by
      rw [← map_mul, ← map_mul, ← hw, map_pow, map_pow, heq, one_pow]
    have hLe_59 : O.valuation (aeval t P.discr) = 1 := by
      refine le_antisymm (hle _) (not_lt.1 fun h => ?_)
      have h2 := (mul_le_of_le_one_right' (hle w)).trans_lt h
      rw [h1] at h2
      exact lt_irrefl _ h2
    have hFMemO : f ∈ O := by
      rw [← O.valuation_le_one_iff]
      have h3 := (O.valuation_le_one_iff _).2 hAO
      rw [← hf, map_mul, hLe_59, one_mul] at h3
      exact h3
    refine oMembership_22 (S := (O : Set K)) (fun e' i g hg => ?_) M f hFMemO
    exact add_mem (mul_mem (natCast_mem O e') (mul_mem (aevalMemAdjoin hc ht r) (hD g hg)))
      (mul_mem (natCast_mem O i) (mul_mem (aevalMemAdjoin hc ht _) hg))

end hleadInProof

end Corollaries.Curves
