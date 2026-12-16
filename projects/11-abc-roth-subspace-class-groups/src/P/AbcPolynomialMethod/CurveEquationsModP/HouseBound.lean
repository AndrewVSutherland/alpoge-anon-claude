import P.AbcPolynomialMethod.CurveEquationsModP.CardBound

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial Module

section
variable {K : Type} [Field K]

private def modByMonicHomLcoeff (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

private theorem coeffIdentity_116 (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    modByMonicHomLcoeff G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [modByMonicHomLcoeff]

private def rangeMonomial_3 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (modByMonicHomLcoeff G E i x)

private def rangeMonomial_2 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

private theorem xEqRangeMonomial {G : K[X][X]} (hG : G.Monic) {N : ℕ}
    (hN : G.natDegree = N) (inlInr : N ≠ 0) (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * rangeMonomial_2 G E N x + rangeMonomial_3 G E N x := by
  have hG1Impl : G ≠ 1 := by
    rintro rfl
    exact inlInr (by simpa using hN.symm)
  have h : x %ₘ G = C E * rangeMonomial_2 G E N x + rangeMonomial_3 G E N x := by
    rw [as_sum_range' (x %ₘ G) N (hN ▸ natDegree_modByMonic_lt x hG hG1Impl), rangeMonomial_2, rangeMonomial_3,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeffIdentity_116, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div]
  linear_combination -(modByMonic_add_div x G) + h

private theorem rangeMonomialIdentity_2 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (rangeMonomial_3 G E N x).coeff i = if i < N then modByMonicHomLcoeff G E i x else 0 := by
  simp [rangeMonomial_3, coeff_monomial]

private def degreeLTInProof (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N,
    ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

private theorem degreeLTEqMonomial (N M : ℕ) (v : Fin N → degreeLT K M) :
    degreeLTInProof N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [degreeLTInProof, LinearMap.sum_apply]

private def adjoinRoot_7 (G : K[X][X]) (I : Ideal (AdjoinRoot G)) : K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq',
        RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h,
      Ideal.Quotient.mk_algebraMap]

private theorem adjoinRootEqIdeal (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    adjoinRoot_7 G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

private theorem valueNeZero_155 {ι D Q : Type} [Fintype ι] [AddCommGroup D]
    [Module K D] [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K)
    (φ : D →ₗ[K] Q) (h : Fintype.card ι < finrank K (LinearMap.range φ)) :
    ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := fun v hvImpl => by
    rw [LinearMap.mem_ker] at hvImpl ⊢
    by_contra hNeInProof
    exact hcon ⟨v, fun j => by simpa using congrFun hvImpl j, hNeInProof⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

private theorem natDegreeLeM {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

private theorem cardEqAdd_5 (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring

private theorem powStrictBound_14 {p a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hp : 12 * a * N ^ 2 < p) :
    2 * (N * (explicitBoundsCurves_8 p N + 2 * a * N)) + N * (2 * p) + a * (N * (N - 1)) <
      p * (2 * N + 1) := by
  have hk : explicitBoundsCurves_8 p N * (4 * N) + 1 ≤ p + 4 * N := by
    have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
    unfold explicitBoundsCurves_8
    omega
  have hT : a * (N * (N - 1)) ≤ a * (N * N) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hMulEqMulNonneg_11 : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
  have hp' : 12 * (a * (N * N)) < p := by nlinarith
  nlinarith

end

theorem houseBound_9 {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : OneLeTwoLeMonicAdjoinRootData p a N G b c Δ) (hp : 12 * a * N ^ 2 < p) :
    ∃ q qs cardLeIntermediateField R R' : K[X][X], ExplicitBoundsCondition_2 p G b c Δ q qs cardLeIntermediateField R R' ∧
      ExplicitBoundsCurvesCondition p a N ((explicitBoundsCurves_8 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G
        ∣ R' := by
  have inlInr : N ≠ 0 := by have := hA.two_le; omega
  have hδ : 0 < p * (a * N * (N - 1)) := Nat.mul_pos (Fact.out : p.Prime).pos
    (Nat.mul_pos (Nat.mul_pos hA.one_le (by omega)) (by have := hA.two_le; omega))
  have hValueNonneg_26 : Δ ≠ 0 := by
    rintro rfl
    have h := hA.hNatDegreeEqMul_2
    rw [natDegree_zero] at h
    exact hδ.ne' (by rw [← h, mul_zero])
  set E := Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹ with hE
  set w := (leadingCoeff (Δ ^ p))⁻¹
  have rEPred_3 : E.Monic := monic_mul_leadingCoeff_inv (pow_ne_zero _ hValueNonneg_26)
  have hM : E.natDegree = p * (a * N * (N - 1)) := by
    rw [hE, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ hValueNonneg_26))),
      natDegree_pow, hA.hNatDegreeEqMul_2]
  have hE1 : E ≠ 1 := by
    rintro h
    rw [h, natDegree_one] at hM
    exact hδ.ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      hA.irreducible)
  have hAdjoinRootIdentity_4 : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.hGDvdDerivative
  have hb0Impl : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, hAdjoinRootIdentity_4, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 hValueNonneg_26)
    rw [natDegree_C, hA.natDegree_eq] at h2
    exact inlInr (Nat.le_zero.1 h2)
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := fun z => by
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [hE, map_mul, map_pow, hAdjoinRootIdentity_4]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, modByMonicHomLcoeff G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, coeffIdentity_116, ← degree_eq_natDegree rEPred_3.ne_zero]
    exact degree_modByMonic_lt _ rEPred_3
  have hlt : ∀ i x, (modByMonicHomLcoeff G E i x).natDegree < E.natDegree := fun i x => by
    rw [coeffIdentity_116]
    exact natDegree_modByMonic_lt _ rEPred_3 hE1
  set S := degreeLTInProof N E.natDegree (K := K)
  have hsurj : LinearMap.range ((adjoinRoot_7 G I).comp S) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨modByMonicHomLcoeff G E i x, hmem i x⟩, ?_⟩
    have h1 : S (fun i => ⟨modByMonicHomLcoeff G E i x, hmem i x⟩) = rangeMonomial_3 G E N x := by
      rw [degreeLTEqMonomial, rangeMonomial_3]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (modByMonicHomLcoeff G E i x)) N
    have hx := xEqRangeMonomial hA.monic hA.natDegree_eq inlInr E x
    rw [LinearMap.comp_apply, h1, adjoinRootEqIdeal, Ideal.Quotient.eq, ← map_sub,
      show rangeMonomial_3 G E N x - x = -(C E * rangeMonomial_2 G E N x) - G * (x /ₘ G) by
        linear_combination -hx,
      map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  set φ := (LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (sumMonomial G ^ p)))).comp
    ((adjoinRoot_7 G I).comp S)
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range φ) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact cardBound_35 K p a N G b c Δ hA hp
  set k := explicitBoundsCurves_8 p N + 2 * a * N
  set embInProof_3 := fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
    ((modByMonicHomLcoeff G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp S))
  set derivInProof_5 := fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) =>
    (lcoeff K (E.natDegree - 1 - j.2)).comp
      ((modByMonicHomLcoeff G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * sumMonomial G ^ p))).comp S))
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕
      (Σ i : Fin N, Fin (k + 2 * p + a * i))) < p * (2 * N + 1) := by
    rw [cardEqAdd_5]
    exact powStrictBound_14 hA.one_le hA.two_le hp
  obtain ⟨v, hvImpl, hφ⟩ :=
    valueNeZero_155 (Sum.elim embInProof_3 derivInProof_5) φ (hcard.trans_le hrank)
  set qs := S v
  have hAddStrictBound_3 : ∀ i (hi : i < N), ∀ m < k + a * i,
      (modByMonicHomLcoeff G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => hvImpl (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have hcond2 : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
      (modByMonicHomLcoeff G E i (-(b ^ p * sumMonomial G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => hvImpl (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have hx1 := xEqRangeMonomial hA.monic hA.natDegree_eq inlInr E (-(b ^ p * c) * qs)
  have hx2 := xEqRangeMonomial hA.monic hA.natDegree_eq inlInr E
    (-(b ^ p * sumMonomial G ^ p) * qs)
  have hMapMulIdentity_7 : C E = C (Δ ^ p) * C (C w) := by rw [hE, map_mul]
  rw [hMapMulIdentity_7] at hx1 hx2
  set cardLeIntermediateField := -(C (C w) * rangeMonomial_2 G E N (-(b ^ p * sumMonomial G ^ p) * qs))
  set R' := rangeMonomial_3 G E N (-(b ^ p * sumMonomial G ^ p) * qs)
  have hrep2 : G ∣ C (Δ ^ p) * cardLeIntermediateField - b ^ p * sumMonomial G ^ p * qs - R' :=
    ⟨(-(b ^ p * sumMonomial G ^ p) * qs) /ₘ G, by linear_combination hx2⟩
  have finrankInProof_23 : ∀ (x : K[X][X]) (j : ℕ),
      (∀ i (hi : i < N), ∀ m < k + j + a * i,
        (modByMonicHomLcoeff G E i x).coeff (E.natDegree - 1 - m) = 0) →
      ArithmeticDeductionCondition a ((p * (a * N * (N - 1)) : ℕ) - (k : ℤ) - j) (rangeMonomial_3 G E N x) := by
    intro x j hc i hi
    rw [rangeMonomialIdentity_2] at hi ⊢
    split_ifs at hi ⊢ with hiN
    · have h := natDegreeLeM (hlt _ _) (hc i hiN) hi
      rw [hM] at h
      have h' : ((modByMonicHomLcoeff G E i x).natDegree + (k + j + a * i) : ℤ) ≤
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      linarith
    · exact absurd rfl hi
  refine ⟨-(C (C w) * rangeMonomial_2 G E N (-(b ^ p * c) * qs)), qs, cardLeIntermediateField,
    rangeMonomial_3 G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, hrep2⟩,
    ⟨by simpa using finrankInProof_23 _ 0 (by simpa using hAddStrictBound_3),
      by simpa [R'] using finrankInProof_23 _ (2 * p) hcond2⟩, ?_⟩
  intro hdvd
  apply hφ
  have h4 := AdjoinRoot.mk_eq_mk.mpr (by simpa using dvd_add hrep2 hdvd :
    G ∣ C (Δ ^ p) * cardLeIntermediateField - b ^ p * sumMonomial G ^ p * qs)
  have h5 : AdjoinRoot.mk G (sumMonomial G ^ p * qs) =
      AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G cardLeIntermediateField := by
    apply mul_left_cancel₀ (pow_ne_zero p hb0Impl)
    simp only [map_mul, map_pow, hAdjoinRootIdentity_4] at h4 ⊢
    linear_combination -h4
  simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, adjoinRootEqIdeal]
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end ExplicitBounds.CurvesImpl
