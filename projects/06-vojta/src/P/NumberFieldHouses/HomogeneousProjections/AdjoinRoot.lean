import P.NumberFieldHouses.HomogeneousProjections.IsAlgClosedPrimeCondition

noncomputable section
namespace Arithmetic.D
open Polynomial Module

section
variable {K : Type} [Field K]

def modByMonicHomLcoeff (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

theorem coeffIdentity_116 (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    modByMonicHomLcoeff G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [modByMonicHomLcoeff]

def rangeMonomial_3 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (modByMonicHomLcoeff G E i x)

def rangeMonomial_2 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

theorem xEqRangeMonomial {G : K[X][X]} (hG : G.Monic) {N : ℕ} (hN : G.natDegree = N) (inlInr : N ≠ 0)
    (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * rangeMonomial_2 G E N x + rangeMonomial_3 G E N x := by
  have hG1Impl : G ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at hN
    exact inlInr hN.symm
  have h2 : x %ₘ G = ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i) :=
    as_sum_range' _ _ (by rw [← hN]; exact natDegree_modByMonic_lt x hG hG1Impl)
  have h4 : x %ₘ G = C E * rangeMonomial_2 G E N x + rangeMonomial_3 G E N x := by
    conv_lhs => rw [h2]
    rw [rangeMonomial_2, rangeMonomial_3, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeffIdentity_116, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div ((x %ₘ G).coeff i) E]
  linear_combination -(modByMonic_add_div x G) + h4

theorem rangeMonomialIdentity_2 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (rangeMonomial_3 G E N x).coeff i = if i < N then modByMonicHomLcoeff G E i x else 0 := by
  simp [rangeMonomial_3, coeff_monomial]

def degreeLTInProof (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N, ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

theorem degreeLTEqMonomial (N M : ℕ) (v : Fin N → degreeLT K M) :
    degreeLTInProof N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [degreeLTInProof, LinearMap.sum_apply]

def adjoinRoot_7 (G : K[X][X]) (I : Ideal (AdjoinRoot G)) : K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h, Ideal.Quotient.mk_algebraMap]

theorem valueNeZero_155 {ι D Q : Type} [Fintype ι] [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K) (φ : D →ₗ[K] Q)
    (h : Fintype.card ι < finrank K (LinearMap.range φ)) : ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := by
    intro v hvImpl
    rw [LinearMap.mem_ker] at hvImpl ⊢
    by_contra hNeInProof
    exact hcon ⟨v, fun j => by simpa using congrFun hvImpl j, hNeInProof⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

theorem natDegreeLeM {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

theorem cardEqAdd_5 (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring


theorem adjoinRootEqIdeal (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    adjoinRoot_7 G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

theorem monicEqNatDegree_4 {Δ : K[X]} (h : Δ ≠ 0) (p : ℕ) :
    ∃ E : K[X], E.Monic ∧ E.natDegree = p * Δ.natDegree ∧ ∃ w : K, E = Δ ^ p * C w :=
  ⟨Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹, monic_mul_leadingCoeff_inv (pow_ne_zero _ h),
    by rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ h))), natDegree_pow], _, rfl⟩

end

theorem outPrime_7 (hS1 : IsAlgClosedPrimeCondition) : IsAlgClosedPrimeCondition_3 := by
  intro K _ _ p _ _ a N G b c Δ hA hp
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have ha := hA.a1
  have hN := hA.N2
  have inlInr : N ≠ 0 := by omega
  have hδ : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  have hValueNonneg_26 : Δ ≠ 0 := by
    intro h
    have h' := hA.hNatDegreeEqMul
    rw [h, natDegree_zero] at h'
    omega
  obtain ⟨E, rEPred_3, hFinrankEqBy_6, w, padicValNatInProof_3⟩ := monicEqNatDegree_4 hValueNonneg_26 p
  have hM : E.natDegree = p * (a * N * (N - 1)) := by rw [hFinrankEqBy_6, hA.hNatDegreeEqMul]
  have hE1 : E ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at hM
    exact (Nat.mul_pos hp0 hδ).ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.vanishingIdealEqIdeal)
  have hAdjoinRootIdentity_4 : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.hb
  have hb0Impl : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, hAdjoinRootIdentity_4, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 hValueNonneg_26)
    rw [natDegree_C, hA.deg] at h2
    omega
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)} with hI
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := by
    intro z
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [padicValNatInProof_3, map_mul, map_pow, hAdjoinRootIdentity_4]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) := Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, modByMonicHomLcoeff G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, coeffIdentity_116, ← degree_eq_natDegree rEPred_3.ne_zero]
    exact degree_modByMonic_lt _ rEPred_3
  have hlt : ∀ i x, (modByMonicHomLcoeff G E i x).natDegree < E.natDegree := fun i x => by
    rw [coeffIdentity_116]
    exact natDegree_modByMonic_lt _ rEPred_3 hE1
  have hsurj : LinearMap.range ((adjoinRoot_7 G I).comp (degreeLTInProof N E.natDegree)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨modByMonicHomLcoeff G E i x, hmem i x⟩, ?_⟩
    have h1 : degreeLTInProof N E.natDegree (fun i => ⟨modByMonicHomLcoeff G E i x, hmem i x⟩) = rangeMonomial_3 G E N x := by
      rw [degreeLTEqMonomial, rangeMonomial_3]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (modByMonicHomLcoeff G E i x)) N
    rw [LinearMap.comp_apply, h1, adjoinRootEqIdeal, Ideal.Quotient.eq, ← map_sub]
    have hx := xEqRangeMonomial hA.monic hA.deg inlInr E x
    have h2 : rangeMonomial_3 G E N x - x = -(C E * rangeMonomial_2 G E N x) - G * (x /ₘ G) := by linear_combination -hx
    rw [h2, map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range
      ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (vandermondeGtDet G ^ p)))).comp
        ((adjoinRoot_7 G I).comp (degreeLTInProof N E.natDegree)))) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact hS1 K p a N G b c Δ hA hp
  obtain ⟨k, hk⟩ : ∃ k, k = k1Impl p N + 2 * a * N := ⟨_, rfl⟩
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + 2 * p + a * i))) <
      p * (2 * N + 1) := by
    rw [cardEqAdd_5]
    have hk1Impl : k1Impl p N * (4 * N) + 1 ≤ p + 4 * N := by
      have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
      change (p + 4 * N - 1) / (4 * N) * (4 * N) + 1 ≤ p + 4 * N
      generalize (p + 4 * N - 1) / (4 * N) * (4 * N) = Z at h ⊢
      omega
    have hT : a * (N * (N - 1)) ≤ a * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hMulEqMulNonneg_11 : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
    have hp' : 12 * (a * (N * N)) < p := by nlinarith [hp]
    subst hk
    nlinarith
  obtain ⟨v, hvImpl, hφ⟩ := valueNeZero_155
    (Sum.elim
      (fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((modByMonicHomLcoeff G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp (degreeLTInProof N E.natDegree))))
      (fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((modByMonicHomLcoeff G E j.1).comp
          ((LinearMap.mulLeft K (-(b ^ p * vandermondeGtDet G ^ p))).comp (degreeLTInProof N E.natDegree)))))
    ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (vandermondeGtDet G ^ p)))).comp
        ((adjoinRoot_7 G I).comp (degreeLTInProof N E.natDegree)))
    (hcard.trans_le hrank)
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = degreeLTInProof N E.natDegree v := ⟨_, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, adjoinRootEqIdeal, ← hqs] at hφ
  have hAddStrictBound_3 : ∀ i (hi : i < N), ∀ m < k + a * i,
      (modByMonicHomLcoeff G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := hvImpl (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inl, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have hcond2 : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
      (modByMonicHomLcoeff G E i (-(b ^ p * vandermondeGtDet G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := hvImpl (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inr, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have hx1 := xEqRangeMonomial hA.monic hA.deg inlInr E (-(b ^ p * c) * qs)
  have hx2 := xEqRangeMonomial hA.monic hA.deg inlInr E (-(b ^ p * vandermondeGtDet G ^ p) * qs)
  have hMapMulIdentity_4 : C E = C (Δ ^ p) * C (C w) := by rw [padicValNatInProof_3, map_mul]
  rw [hMapMulIdentity_4] at hx1 hx2
  obtain ⟨cardLeIntermediateField, hqt⟩ : ∃ cardLeIntermediateField, cardLeIntermediateField = -(C (C w) * rangeMonomial_2 G E N (-(b ^ p * vandermondeGtDet G ^ p) * qs)) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = rangeMonomial_3 G E N (-(b ^ p * vandermondeGtDet G ^ p) * qs) := ⟨_, rfl⟩
  have hrep2 : G ∣ C (Δ ^ p) * cardLeIntermediateField - b ^ p * vandermondeGtDet G ^ p * qs - R' :=
    ⟨(-(b ^ p * vandermondeGtDet G ^ p) * qs) /ₘ G, by rw [hqt, hR']; linear_combination hx2⟩
  refine ⟨-(C (C w) * rangeMonomial_2 G E N (-(b ^ p * c) * qs)), qs, cardLeIntermediateField, rangeMonomial_3 G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, hrep2⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [rangeMonomialIdentity_2] at hi ⊢
    split_ifs at hi ⊢ with hiN
    · have h := natDegreeLeM (hlt _ _) (hAddStrictBound_3 i hiN) hi
      rw [hM, hk] at h
      have h' : (((modByMonicHomLcoeff G E i (-(b ^ p * c) * qs)).natDegree + (k1Impl p N + 2 * a * N + a * i) : ℕ) : ℤ) ≤
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro i hi
    rw [hR', rangeMonomialIdentity_2] at hi
    rw [hR', rangeMonomialIdentity_2]
    split_ifs at hi ⊢ with hiN
    · have h := natDegreeLeM (hlt _ _) (hcond2 i hiN) hi
      rw [hM, hk] at h
      have h' : (((modByMonicHomLcoeff G E i (-(b ^ p * vandermondeGtDet G ^ p) * qs)).natDegree + (k1Impl p N + 2 * a * N + 2 * p + a * i) :
          ℕ) : ℤ) ≤ ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro hdvd
    apply hφ
    have h3 : G ∣ C (Δ ^ p) * cardLeIntermediateField - b ^ p * vandermondeGtDet G ^ p * qs := by
      have h := dvd_add hrep2 hdvd
      rwa [sub_add_cancel] at h
    have h4 := AdjoinRoot.mk_eq_mk.mpr h3
    have h5 : AdjoinRoot.mk G (vandermondeGtDet G ^ p * qs) = AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G cardLeIntermediateField := by
      apply mul_left_cancel₀ (pow_ne_zero p hb0Impl)
      simp only [map_mul, map_pow, hAdjoinRootIdentity_4] at h4 ⊢
      linear_combination -h4
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end Arithmetic.D
