module

public import P.BombieriLangHeights.GeneralTypeModels.ArithmeticSchemeSettingCondition

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting.ContainsIffMemToFinsuppSupportTheory

open MvPolynomial Encodable Arithmetic.V.EffectiveForm

abbrev mvPolynomialInProof_243 (p : SearchProcedure) : MvPolynomial ℕ ℤ := p.val X

section Laws

variable (hL : SearchProcedureMvPolynomialCondition)
include hL

lemma mvPolynomialIdentity_123 (p q : SearchProcedure) : mvPolynomialInProof_243 (p ++ q) = mvPolynomialInProof_243 p + mvPolynomialInProof_243 q :=
  (hL p q).1

lemma mvPolynomialIdentity_100 (p q : SearchProcedure) : mvPolynomialInProof_243 (p.intermediateFieldGt q) = mvPolynomialInProof_243 p - mvPolynomialInProof_243 q :=
  (hL p q).2.1

lemma mvPolynomialIdentity_141 (p q : SearchProcedure) : mvPolynomialInProof_243 (p.mul q) = mvPolynomialInProof_243 p * mvPolynomialInProof_243 q :=
  (hL p q).2.2.1

lemma mvPolynomialEqPderiv_4 (p : SearchProcedure) (l : ℕ) :
    mvPolynomialInProof_243 (p.tendstoBound l) = pderiv l (mvPolynomialInProof_243 p) :=
  (hL p p).2.2.2.1 l

lemma mvPolynomialEqZero_7 (p : SearchProcedure) : p.allCountP = true ↔ mvPolynomialInProof_243 p = 0 :=
  (hL p p).2.2.2.2.1

lemma aevalMvPolynomial {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure) :
    p.val x = aeval x (mvPolynomialInProof_243 p) :=
  (hL p p).2.2.2.2.2.1 R x

lemma encIdentity (f : MvPolynomial ℕ ℤ) :
    ∃ r : SearchProcedure, mvPolynomialInProof_243 r = f ∧ ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support := by
  obtain ⟨r, h1, -, h3⟩ := (hL [] []).2.2.2.2.2.2 f
  exact ⟨r, h1, h3⟩

lemma mvPolynomialEqAllContains (f : MvPolynomial ℕ ℤ) (B : ℕ) (L : List ℕ)
    (hf : ∀ i ∈ f.vars, i < B ∨ i ∈ L) : ∃ r : SearchProcedure, mvPolynomialInProof_243 r = f ∧ r.allContains B L = true := by
  classical
  obtain ⟨r, hr, hm⟩ := encIdentity hL f
  refine ⟨r, hr, ?_⟩
  simp only [SearchProcedure.allContains, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  intro m hMLeR_2 i hi
  refine hf i ((mem_vars_iff_mem_support i).2 ⟨_, hm m hMLeR_2, ?_⟩)
  simpa [Multiset.toFinsupp_support] using hi

end Laws

section Reduction

lemma existsMvPolynomialSupported {K : Type} [Field K] (N L : ℕ) (ξ : ℕ → K)
    (W : MvPolynomial ℕ ℤ) (D p : Fin L → MvPolynomial ℕ ℤ)
    (hD : ∀ d, D d ∈ supported ℤ (Set.Iio N)) (hp : ∀ d, p d ∈ supported ℤ (Set.Iio (N + 1)))
    (aevalInProof_89 : ∀ d, aeval ξ (D d) ≠ 0) (hW : aeval ξ W = 0)
    (hξ : ∀ d : Fin L, aeval ξ (D d) * ξ (N + 1 + d) = aeval ξ (p d))
    (hkerImpl : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ξ f = 0 → W ∣ f)
    (q : MvPolynomial ℕ ℤ) (hq : q ∈ supported ℤ (Set.Iio (N + 1 + L))) (hq0Impl : aeval ξ q = 0) :
    ∃ E : MvPolynomial ℕ ℤ, E ∈ supported ℤ (Set.Iio N) ∧ aeval ξ E ≠ 0 ∧
      E * q ∈ Ideal.span (Set.range
        (Fin.cons W fun d : Fin L => D d * X (N + 1 + d) - p d :
          Fin (L + 1) → MvPolynomial ℕ ℤ)) := by
  classical
  set I := Ideal.span (Set.range
    (Fin.cons W fun d : Fin L => D d * X (N + 1 + d) - p d : Fin (L + 1) → MvPolynomial ℕ ℤ))
  set Δ := ∏ d, D d with hΔ
  have hmem : ∀ d : Fin L, D d * X (N + 1 + d) - p d ∈ I := fun d =>
    Ideal.subset_span ⟨d.succ, by simp⟩
  have dependsOnInProof_14 : W ∈ I := Ideal.subset_span ⟨0, by simp⟩
  have hsub : supported ℤ (Set.Iio N) ≤ supported ℤ (Set.Iio (N + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ N))
  have hSupportedEqSubalgebra : Δ ∈ supported ℤ (Set.Iio N) := Subalgebra.prod_mem _ fun d _ => hD d
  have key : ∀ q ∈ supported ℤ (Set.Iio (N + 1 + L)), ∃ k : ℕ,
      ∃ r ∈ supported ℤ (Set.Iio (N + 1)), Δ ^ k * q - r ∈ I := by
    intro q hq
    rw [supported_eq_adjoin_X] at hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      by_cases hNormEqLtOfLeOfLt : t < N + 1
      · exact ⟨0, X t, X_mem_supported.2 hNormEqLtOfLeOfLt, by simp⟩
      · have ht' : t - (N + 1) < L := by simp only [Set.mem_Iio] at ht; omega
        set d : Fin L := ⟨t - (N + 1), ht'⟩
        have htd : N + 1 + (d : ℕ) = t := by simp [d]; omega
        refine ⟨1, (∏ e ∈ Finset.univ.erase d, D e) * p d,
          Subalgebra.mul_mem _ (hsub (Subalgebra.prod_mem _ fun e _ => hD e)) (hp d), ?_⟩
        have : Δ ^ 1 * X t - (∏ e ∈ Finset.univ.erase d, D e) * p d =
            (∏ e ∈ Finset.univ.erase d, D e) * (D d * X (N + 1 + d) - p d) := by
          rw [htd, pow_one, hΔ, ← Finset.prod_erase_mul _ _ (Finset.mem_univ d)]
          ring
        rw [this]
        exact I.mul_mem_left _ (hmem d)
    | algebraMap z => exact ⟨0, algebraMap ℤ _ z, Subalgebra.algebraMap_mem _ z, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k1Impl, r1, hr1, h1⟩ := hx
      obtain ⟨k2Impl, r2, hr2Impl, h2⟩ := hy
      refine ⟨k1Impl + k2Impl, Δ ^ k2Impl * r1 + Δ ^ k1Impl * r2, Subalgebra.add_mem _
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hsub hSupportedEqSubalgebra) _) hr1)
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hsub hSupportedEqSubalgebra) _) hr2Impl), ?_⟩
      have : Δ ^ (k1Impl + k2Impl) * (x + y) - (Δ ^ k2Impl * r1 + Δ ^ k1Impl * r2) =
          Δ ^ k2Impl * (Δ ^ k1Impl * x - r1) + Δ ^ k1Impl * (Δ ^ k2Impl * y - r2) := by ring
      rw [this]
      exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
    | mul x y _ _ hx hy =>
      obtain ⟨k1Impl, r1, hr1, h1⟩ := hx
      obtain ⟨k2Impl, r2, hr2Impl, h2⟩ := hy
      refine ⟨k1Impl + k2Impl, r1 * r2, Subalgebra.mul_mem _ hr1 hr2Impl, ?_⟩
      have : Δ ^ (k1Impl + k2Impl) * (x * y) - r1 * r2 =
          (Δ ^ k2Impl * y) * (Δ ^ k1Impl * x - r1) + r1 * (Δ ^ k2Impl * y - r2) := by ring
      rw [this]
      exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
  have hkerImpl_2 : I ≤ RingHom.ker (aeval ξ : MvPolynomial ℕ ℤ →ₐ[ℤ] K).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun d => ?_) i
    · simpa using hW
    · simp [hξ d]
  obtain ⟨k, r, hr, hMulNonneg⟩ := key q hq
  have hr0 : aeval ξ r = 0 := by
    have h1 := hkerImpl_2 hMulNonneg
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
      map_pow, hq0Impl, mul_zero, zero_sub, neg_eq_zero] at h1
    exact h1
  obtain ⟨g, hg⟩ := hkerImpl r hr hr0
  refine ⟨Δ ^ k, Subalgebra.pow_mem _ hSupportedEqSubalgebra k, ?_, ?_⟩
  · rw [map_pow, hΔ, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun d _ => aevalInProof_89 d)
  · have : Δ ^ k * q = (Δ ^ k * q - r) + W * g := by rw [← hg]; ring
    rw [this]
    exact I.add_mem hMulNonneg (I.mul_mem_right _ dependsOnInProof_14)

end Reduction

section NumberFieldInfinitePlaceCondition_5

variable {K : Type} [Field K] [CharZero K]

lemma finitePlaceEqAlgebraMap {ι : Type} (w : ι → K) {c : K} (hc : c ∈ gen w) :
    ∃ s r : MvPolynomial ι ℤ, aeval w s ≠ 0 ∧ aeval w s * c = aeval w r := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, X i, by simp, by simp⟩
  | algebraMap q =>
    refine ⟨C (q.den : ℤ), C q.num, by simp [q.den_nz], ?_⟩
    simp only [map_natCast, map_intCast, eq_intCast]
    rw [show algebraMap ℚ K q = (q : K) from rfl, Rat.cast_def]
    have : (q.den : K) ≠ 0 := by exact_mod_cast q.den_nz
    field_simp
  | add x y _ _ hx hy =>
    obtain ⟨s1, r1, hs1, h1⟩ := hx
    obtain ⟨s2, r2, hs2Impl, h2⟩ := hy
    refine ⟨s1 * s2, s2 * r1 + s1 * r2, by simp [hs1, hs2Impl], ?_⟩
    simp only [map_mul, map_add, ← h1, ← h2]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨s1, r1, hs1, h1⟩ := hx
    obtain ⟨s2, r2, hs2Impl, h2⟩ := hy
    refine ⟨s1 * s2, r1 * r2, by simp [hs1, hs2Impl], ?_⟩
    simp only [map_mul, ← h1, ← h2]
    ring
  | inv x _ hx =>
    obtain ⟨s, r, hs, h⟩ := hx
    by_cases hx0 : x = 0
    · exact ⟨1, 0, by simp, by simp [hx0]⟩
    · have hr : aeval w r ≠ 0 := by rw [← h]; exact mul_ne_zero hs hx0
      refine ⟨r, s, hr, ?_⟩
      rw [← h]
      field_simp

lemma oneLeLog_10 {ι : Type} (w : ι → K) (S : Finset K) (hS : ∀ c ∈ S, c ∈ gen w) :
    ∃ s : MvPolynomial ι ℤ, aeval w s ≠ 0 ∧ ∀ c ∈ S, ∃ r : MvPolynomial ι ℤ,
      aeval w s * c = aeval w r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert c S hcSImpl ih =>
    obtain ⟨s, hs, h⟩ := ih fun c' hc' => hS c' (Finset.mem_insert_of_mem hc')
    obtain ⟨s', r', hs', h'⟩ := finitePlaceEqAlgebraMap w (hS c (Finset.mem_insert_self c S))
    refine ⟨s * s', by simp [hs, hs'], fun c'' hcImpl => ?_⟩
    rcases Finset.mem_insert.1 hcImpl with rfl | hcImpl
    · exact ⟨s * r', by simp only [map_mul, ← h']; ring⟩
    · obtain ⟨r, hr⟩ := h c'' hcImpl
      exact ⟨s' * r, by simp only [map_mul, ← hr]; ring⟩

lemma aevalIdentity_49 {a : ℕ} {σ : Type} (y : Fin a → K) (z : σ → K)
    (F : MvPolynomial σ (gen y)) (s : MvPolynomial (Fin a) ℤ)
    (hs : ∀ m, ∃ r : MvPolynomial (Fin a) ℤ, aeval y s * (F.coeff m : K) = aeval y r) :
    ∃ G : MvPolynomial (Fin a ⊕ σ) ℤ, aeval (Sum.elim y z) G = aeval y s * aeval z F := by
  classical
  choose r hr using hs
  refine ⟨∑ m ∈ F.support, rename Sum.inl (r m) * rename Sum.inr (monomial m 1), ?_⟩
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, map_mul, aeval_rename, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_monomial, ← hr, map_one, one_mul]
  rw [mul_assoc]
  rfl

lemma aevalNeMvPolynomial {a J : ℕ} (y : Fin a → K) (x z : Fin J → K)
    (hxz : ∀ j, x j * z j = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e : MvPolynomial (Fin a) ℤ, aeval y e ≠ 0 ∧ ∃ g : MvPolynomial (Fin a ⊕ Fin J) ℤ,
      g ∈ Ideal.span (X '' Set.range Sum.inr) ∧ aeval (Sum.elim y z) g = aeval y e := by
  classical
  set A : Subalgebra (gen y) K := Algebra.adjoin (gen y) (Set.range z)
  let onePointSubfield : Fin J → A.toSubring := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have htop : Ideal.span (Set.range onePointSubfield) = ⊤ := by
    by_contra hNeInProof
    obtain ⟨O, hAO, hn⟩ := Ideal.image_subset_nonunits_valuationSubring _ hNeInProof
    obtain ⟨j, hj⟩ := hcov O fun c hc => hAO (A.algebraMap_mem ⟨c, hc⟩)
    have hzO : z j ∈ O.nonunits := hn ⟨onePointSubfield j, Ideal.subset_span ⟨j, rfl⟩, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff] at hzO
    have hxO : O.valuation (x j) ≤ 1 := (O.valuation_le_one_iff _).2 hj
    have h1 : O.valuation (x j * z j) = 1 := by rw [hxz j, map_one]
    rw [map_mul] at h1
    have : O.valuation (x j) * O.valuation (z j) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hxO) hzO
    exact absurd h1 this.ne
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1
    ((Ideal.eq_top_iff_one _).1 htop)
  have hcKImpl : ∑ j, (c j : K) * z j = 1 := by
    have := congrArg Subtype.val hc
    simpa [onePointSubfield] using this
  have hF : ∀ j, ∃ F : MvPolynomial (Fin J) (gen y), aeval z F = (c j : K) := by
    intro j
    have : (c j : K) ∈ Algebra.adjoin (gen y) (Set.range z) := (c j).2
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨F, hF⟩ := this
    exact ⟨F, hF⟩
  choose F hF using hF
  set S : Finset K := Finset.univ.biUnion fun j => (F j).support.image fun m => ((F j).coeff m : K)
  obtain ⟨s, hs, hsS⟩ := oneLeLog_10 y S (by
    intro c hc
    simp only [S, Finset.mem_biUnion, Finset.mem_image] at hc
    obtain ⟨j, -, m, -, rfl⟩ := hc
    exact ((F j).coeff m).2)
  have hG : ∀ j, ∃ G : MvPolynomial (Fin a ⊕ Fin J) ℤ,
      aeval (Sum.elim y z) G = aeval y s * aeval z (F j) := by
    intro j
    refine aevalIdentity_49 y z (F j) s fun m => ?_
    by_cases hm : m ∈ (F j).support
    · exact hsS _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    · exact ⟨0, by simp [notMem_support_iff.1 hm]⟩
  choose G hG using hG
  refine ⟨s, hs, ∑ j, X (Sum.inr j) * G j, ?_, ?_⟩
  · exact Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨Sum.inr j, ⟨j, rfl⟩, rfl⟩)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inr, hG, hF]
    calc ∑ j, z j * (aeval y s * (c j : K)) = aeval y s * ∑ j, (c j : K) * z j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = aeval y s := by rw [hcKImpl, mul_one]

end NumberFieldInfinitePlaceCondition_5

end Arithmetic.V.SchemeSetting.ContainsIffMemToFinsuppSupportTheory
