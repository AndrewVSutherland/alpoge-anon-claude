module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition4

@[expose] public section

namespace Corollaries

open Polynomial Finset

section Weight

variable {R : Type*} [Semiring R] (ν : R → ℝ)

private noncomputable def expInProof_48 (p : R[X]) : ℝ :=
  ∑ i ∈ p.support, ν (p.coeff i)

variable {ν}

private theorem expEqCoeff (hν : ν 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) : expInProof_48 ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [notMem_support_iff.mp hi, hν]

private theorem coeffLeExp (hν : ν 0 = 0) (hpos : ∀ a, 0 ≤ ν a) (p : R[X])
    (s : Finset ℕ) : ∑ i ∈ s, ν (p.coeff i) ≤ expInProof_48 ν p := by
  rw [expEqCoeff hν (subset_union_right (s₁ := s))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => hpos _

private theorem expNonneg_17 (hpos : ∀ a, 0 ≤ ν a) (p : R[X]) : 0 ≤ expInProof_48 ν p :=
  sum_nonneg fun _ _ => hpos _

private theorem expInProof_101 : expInProof_48 ν (0 : R[X]) = 0 := by
  simp [expInProof_48]

private theorem expIdentity_245 (hν : ν 0 = 0) (n : ℕ) (c : R) :
    expInProof_48 ν (monomial n c) = ν c := by
  rw [expEqCoeff hν (support_monomial_subset n c), sum_singleton, coeff_monomial_same]

private theorem expBound_243 (hν : ν 0 = 0) (haddImpl : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (p q : R[X]) : expInProof_48 ν (p + q) ≤ expInProof_48 ν p + expInProof_48 ν q := by
  rw [expEqCoeff hν support_add,
    expEqCoeff hν (subset_union_left (s₂ := q.support)),
    expEqCoeff hν (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact haddImpl _ _

private theorem expBound_228 (hν : ν 0 = 0) (haddImpl : ∀ a b, ν (a + b) ≤ ν a + ν b)
    {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    expInProof_48 ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, expInProof_48 ν (f i) :=
  Finset.le_sum_of_subadditive (expInProof_48 ν) expInProof_101.le (expBound_243 hν haddImpl) s f

private theorem expBound_175 (hν : ν 0 = 0) (haddImpl : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (p q : R[X]) :
    expInProof_48 ν (p * q) ≤ expInProof_48 ν p * expInProof_48 ν q := by
  have hpq : expInProof_48 ν p * expInProof_48 ν q =
      ∑ i ∈ p.support, ∑ j ∈ q.support, ν (p.coeff i) * ν (q.coeff j) := by
    simp only [expInProof_48]; exact sum_mul_sum _ _ _ _
  rw [mul_eq_sum_sum, hpq]
  refine (expBound_228 hν haddImpl _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Polynomial.sum_def]
  refine (expBound_228 hν haddImpl _ _).trans (sum_le_sum fun j _ => ?_)
  rw [expIdentity_245 hν]
  exact hmul _ _

end Weight

section sylvesterInProof_4

private noncomputable def corollariesInProof_476 (z : ℤ) : ℝ := |(z : ℝ)|

private noncomputable def maxInProof_71 (p : ℤ[X]) : ℝ := expInProof_48 corollariesInProof_476 p

private theorem corollariesEqZero_2 : corollariesInProof_476 0 = 0 := by simp [corollariesInProof_476]

private theorem addBound_746 (a b : ℤ) : corollariesInProof_476 (a + b) ≤ corollariesInProof_476 a + corollariesInProof_476 b := by
  simp only [corollariesInProof_476, Int.cast_add]; exact abs_add_le _ _

private theorem mulBoundInProof_271 (a b : ℤ) : corollariesInProof_476 (a * b) ≤ corollariesInProof_476 a * corollariesInProof_476 b := by
  simp [corollariesInProof_476, abs_mul]

private theorem valueNonneg_300 (a : ℤ) : 0 ≤ corollariesInProof_476 a := abs_nonneg _

private theorem maxEqZero_7 : maxInProof_71 0 = 0 := expInProof_101

private theorem maxNonneg_6 (p : ℤ[X]) : 0 ≤ maxInProof_71 p :=
  expNonneg_17 valueNonneg_300 p

private theorem maxBound_195 (p q : ℤ[X]) : maxInProof_71 (p + q) ≤ maxInProof_71 p + maxInProof_71 q :=
  expBound_243 corollariesEqZero_2 addBound_746 p q

private theorem maxBound_152 (p q : ℤ[X]) : maxInProof_71 (p * q) ≤ maxInProof_71 p * maxInProof_71 q :=
  expBound_175 corollariesEqZero_2 addBound_746 mulBoundInProof_271 p q

private theorem maxIdentity_142 (n : ℕ) (c : ℤ) : maxInProof_71 (monomial n c) = |(c : ℝ)| :=
  expIdentity_245 corollariesEqZero_2 n c

private theorem maxEqOne_2 : maxInProof_71 1 = 1 := by
  rw [← monomial_zero_one, maxIdentity_142]; simp

private theorem maxIdentity_265 (u : ℤˣ) (p : ℤ[X]) : maxInProof_71 (u • p) = maxInProof_71 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [maxInProof_71, expInProof_48, corollariesInProof_476]

private theorem maxBound_108 {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    maxInProof_71 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, maxInProof_71 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [maxEqOne_2]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (maxBound_152 _ _).trans (mul_le_mul_of_nonneg_left ih (maxNonneg_6 _))

private theorem maxBound_122 {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ[X]) :
    maxInProof_71 M.det ≤ ∏ j, ∑ i, maxInProof_71 (M i j) := by
  rw [Matrix.det_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  calc maxInProof_71 (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin k), maxInProof_71 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
        Finset.le_sum_of_subadditive _ maxEqZero_7.le maxBound_195 _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, maxInProof_71 (M (σ i) i) :=
        sum_le_sum fun σ _ => by rw [maxIdentity_265]; exact maxBound_108 _ _
    _ = ∑ g ∈ univ.image (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)),
          ∏ i, maxInProof_71 (M (g i) i) := by
        rw [sum_image fun σ _ τ _ h => Equiv.coe_fn_injective h]
    _ ≤ ∑ g : Fin k → Fin k, ∏ i, maxInProof_71 (M (g i) i) :=
        sum_le_univ_sum_of_nonneg fun g => prod_nonneg fun i _ => maxNonneg_6 _

private theorem matrixIdentityLeENNReal (g : ℤ[X][X]) (c e k : ℕ) :
    ∑ i : Fin k, maxInProof_71 (if (i : ℕ) ∈ Set.Icc c (c + e) then g.coeff (i - c) else 0) ≤
      expInProof_48 maxInProof_71 g := by
  classical
  simp only [apply_ite maxInProof_71, maxEqZero_7]
  rw [← sum_filter, ← sum_image (f := fun t => maxInProof_71 (g.coeff t))
    (g := fun i : Fin k => (i : ℕ) - c)]
  · exact coeffLeExp maxEqZero_7 maxNonneg_6 g _
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_Icc] at hx hy
    exact Fin.ext (by simp only at hxy; omega)

private theorem maxLeExp_6 (f g : ℤ[X][X]) (m n : ℕ) (j : Fin (m + n)) :
    ∑ i, maxInProof_71 (sylvester f g m n i j) ≤ expInProof_48 maxInProof_71 f + expInProof_48 maxInProof_71 g := by
  have hf := expNonneg_17 maxNonneg_6 f
  have hg := expNonneg_17 maxNonneg_6 g
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    linarith [matrixIdentityLeENNReal g j n (m + n)]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    linarith [matrixIdentityLeENNReal f j m (m + n)]

private theorem maxLeExp_8 (f g : ℤ[X][X]) (m n : ℕ) :
    maxInProof_71 (resultant f g m n) ≤
      (expInProof_48 maxInProof_71 f + expInProof_48 maxInProof_71 g) ^ (m + n) := by
  refine (maxBound_122 _).trans ?_
  calc ∏ j, ∑ i, maxInProof_71 (sylvester f g m n i j)
      ≤ ∏ _j : Fin (m + n), (expInProof_48 maxInProof_71 f + expInProof_48 maxInProof_71 g) :=
        Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun i _ => maxNonneg_6 _)
          fun j _ => maxLeExp_6 f g m n j
    _ = _ := by simp

end sylvesterInProof_4

section Resultant

private theorem pIdentity_55 {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) (p q : R[X])
    (hp : p.degree < f.natDegree) (hq : q.degree < g.natDegree) (heq : f * q + g * p = 0) :
    p = 0 ∧ q = 0 := by
  have hq0Impl : q = 0 := by
    by_contra hNeInProof
    obtain ⟨r, hr⟩ := hdvd q ⟨-p, by linear_combination heq⟩
    have hg0 : g ≠ 0 := by rintro rfl; simp [hr] at hNeInProof
    have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at hNeInProof
    have h1 := (natDegree_lt_iff_degree_lt hNeInProof).mpr hq
    rw [hr, natDegree_mul hg0 hr0] at h1
    omega
  refine ⟨?_, hq0Impl⟩
  rw [hq0Impl, mul_zero, zero_add] at heq
  rcases mul_eq_zero.mp heq with hg0 | hp0
  · by_contra hNeInProof
    have h1 := (natDegree_lt_iff_degree_lt hNeInProof).mpr hp
    rw [hg hg0] at h1
    omega
  · exact hp0

private theorem resultantNeZero_8 {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) :
    resultant f g f.natDegree g.natDegree ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, hvImpl, hZInProof⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let F := sylvesterMap f g (le_refl f.natDegree) (le_refl g.natDegree)
  let b₁ := ((degreeLT.basis R f.natDegree).prod
    (degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let b₂ := degreeLT.basis R (f.natDegree + g.natDegree)
  let x := b₁.equivFun.symm v
  have hxv : ⇑(b₁.repr x) = v := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hstalk : F x = 0 := by
    have h := LinearMap.toMatrix_mulVec_repr b₁ b₂ F x
    rw [toMatrix_sylvesterMap', hxv, hZInProof] at h
    apply b₂.repr.injective
    ext i
    simpa using (congrFun h i).symm
  have hx0 : x ≠ 0 := by
    intro h
    apply hvImpl
    rw [← hxv, h, map_zero]
    rfl
  have heq : f * (x.2 : R[X]) + g * (x.1 : R[X]) = 0 := by
    simpa [F] using congrArg Subtype.val hstalk
  obtain ⟨hp0, hq0Impl⟩ := pIdentity_55 f g hdvd hg _ _ (mem_degreeLT.mp x.1.2)
    (mem_degreeLT.mp x.2.2) heq
  exact hx0 (Prod.ext (Subtype.ext hp0) (Subtype.ext hq0Impl))

end Resultant

section Bivariate

private noncomputable def mvPolynomialInProof_534 (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] R[X][X] :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def mvPolynomialInProof_571 : ℚ[X][X] →+* MvPolynomial (Fin 2) ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private theorem mvPolynomialEqA_3 (A : MvPolynomial (Fin 2) ℚ) : mvPolynomialInProof_571 (mvPolynomialInProof_534 ℚ A) = A := by
  have h : mvPolynomialInProof_571.comp (mvPolynomialInProof_534 ℚ).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp [mvPolynomialInProof_571, mvPolynomialInProof_534])
      (fun i => by fin_cases i <;> simp [mvPolynomialInProof_571, mvPolynomialInProof_534])
  exact congr($h A)

private theorem mvPolynomialEqP (p : ℚ[X][X]) : mvPolynomialInProof_534 ℚ (mvPolynomialInProof_571 p) = p := by
  have h1 : ((mvPolynomialInProof_534 ℚ).toRingHom.comp mvPolynomialInProof_571).comp Polynomial.C = Polynomial.C :=
    Polynomial.ringHom_ext (fun r => by simp [mvPolynomialInProof_571, mvPolynomialInProof_534]) (by simp [mvPolynomialInProof_571, mvPolynomialInProof_534])
  have h2 : (mvPolynomialInProof_534 ℚ).toRingHom.comp mvPolynomialInProof_571 = RingHom.id _ :=
    Polynomial.ringHom_ext' (by rw [h1]; rfl) (by simp [mvPolynomialInProof_571, mvPolynomialInProof_534])
  exact congr($h2 p)

private theorem mvPolynomialEqMonomial_15 (R : Type*) [CommRing R] (s : Fin 2 →₀ ℕ) (a : R) :
    mvPolynomialInProof_534 R (MvPolynomial.monomial s a) = monomial (s 1) (monomial (s 0) a) := by
  rw [mvPolynomialInProof_534, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
  ring

private theorem mvPolynomialEqSupport_32 (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) :
    mvPolynomialInProof_534 R A = ∑ s ∈ A.support, monomial (s 1) (monomial (s 0) (A.coeff s)) := by
  conv_lhs => rw [A.as_sum, map_sum]
  simp only [mvPolynomialEqMonomial_15]

private theorem mvPolynomialLeD_6 (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) (D : ℕ)
    (hA : ∀ s ∈ A.support, s 1 ≤ D) : (mvPolynomialInProof_534 R A).natDegree ≤ D := by
  rw [mvPolynomialEqSupport_32]
  exact natDegree_sum_le_of_forall_le _ _ fun s hs => (natDegree_monomial_le _).trans (hA s hs)

private theorem expLeSupport (A : MvPolynomial (Fin 2) ℤ) :
    expInProof_48 maxInProof_71 (mvPolynomialInProof_534 ℤ A) ≤ ∑ s ∈ A.support, |((A.coeff s : ℤ) : ℝ)| := by
  rw [mvPolynomialEqSupport_32]
  refine (expBound_228 maxEqZero_7 maxBound_195 _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun s _ => ?_
  rw [expIdentity_245 maxEqZero_7, maxIdentity_142]

private theorem mvPolynomialIdentity_389 (A : MvPolynomial (Fin 2) ℤ) :
    mvPolynomialInProof_534 ℚ (MvPolynomial.map (Int.castRingHom ℚ) A) =
      (mvPolynomialInProof_534 ℤ A).map (mapRingHom (Int.castRingHom ℚ)) := by
  have h : (mvPolynomialInProof_534 ℚ).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      (mapRingHom (mapRingHom (Int.castRingHom ℚ))).comp (mvPolynomialInProof_534 ℤ).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [mvPolynomialInProof_534])
      (fun i => by fin_cases i <;> simp [mvPolynomialInProof_534])
  exact congr($h A)

private theorem mvPolynomialIdentity_473 {K : Type*} [Field K] [CharZero K] (x y : K)
    (A : MvPolynomial (Fin 2) ℚ) :
    (mvPolynomialInProof_534 ℚ A).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y =
      MvPolynomial.aeval ![x, y] A := by
  have h : (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y).comp
      (mvPolynomialInProof_534 ℚ).toRingHom = (MvPolynomial.aeval ![x, y]).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [mvPolynomialInProof_534])
      (fun i => by fin_cases i <;> simp [mvPolynomialInProof_534])
  exact congr($h A)

private theorem isUnitInProof_75 {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    {d : ℚ[X][X]} (hA : d ∣ mvPolynomialInProof_534 ℚ A) (hB : d ∣ mvPolynomialInProof_534 ℚ B) : IsUnit d := by
  have hu : IsUnit (mvPolynomialInProof_571 d) :=
    h (by simpa [mvPolynomialEqA_3] using map_dvd mvPolynomialInProof_571 hA)
      (by simpa [mvPolynomialEqA_3] using map_dvd mvPolynomialInProof_571 hB)
  simpa [mvPolynomialEqP] using hu.map (mvPolynomialInProof_534 ℚ)

private theorem mvPolynomialDvdQ_2 {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    (q : ℚ[X][X]) (hq : mvPolynomialInProof_534 ℚ B ∣ mvPolynomialInProof_534 ℚ A * q) : mvPolynomialInProof_534 ℚ B ∣ q := by
  have h1 : B ∣ A * mvPolynomialInProof_571 q := by
    simpa [mvPolynomialEqA_3] using map_dvd mvPolynomialInProof_571 hq
  simpa [mvPolynomialEqP] using map_dvd (mvPolynomialInProof_534 ℚ) (h.symm.dvd_of_dvd_mul_left h1)

end Bivariate

section Main

private theorem mvPolynomialEqSupport {A : MvPolynomial (Fin 2) ℚ} {H : ℝ}
    (h : CoeffCondition_13 H A) :
    ∃ A' : MvPolynomial (Fin 2) ℤ, MvPolynomial.map (Int.castRingHom ℚ) A' = A ∧
      A'.support ⊆ A.support ∧ ∀ s, |((A'.coeff s : ℤ) : ℝ)| ≤ H := by
  classical
  choose z hz hHsizeIdentity_2 using h
  let A' : MvPolynomial (Fin 2) ℤ := ∑ s ∈ A.support, MvPolynomial.monomial s (z s)
  have hc : ∀ s, A'.coeff s = z s := by
    intro s
    simp only [A', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · have h0 : A.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [hz s] at h0
      exact_mod_cast h0.symm
  refine ⟨A', ?_, ?_, fun s => by rw [hc]; exact hHsizeIdentity_2 s⟩
  · ext s
    rw [MvPolynomial.coeff_map, hc, hz]
    simp
  · intro s hs
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rw [hc] at hs
    rw [hz]
    exact_mod_cast hs

private theorem supportLeTotalDegree {A : MvPolynomial (Fin 2) ℚ} {D : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ D) : A.support.card ≤ (D + 1) ^ 2 := by
  have h := Finset.card_le_card_of_injOn (fun s : Fin 2 →₀ ℕ => (s 0, s 1))
    (t := range (D + 1) ×ˢ range (D + 1))
    (by
      intro s hs
      simp only [Finset.mem_coe, mem_product, mem_range] at hs ⊢
      exact ⟨Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 0 hs).trans (hA 0)),
        Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 1 hs).trans (hA 1))⟩)
    (by
      intro s _ t _ hst
      simp only [Prod.mk.injEq] at hst
      ext i
      fin_cases i
      · exact hst.1
      · exact hst.2)
  simpa [sq] using h

theorem hAHB_3 : MvPolynomialIsRelPrimeCondition := by
  intro A B D H hH hAB hAD hBD hComputableGt_2 hCoeffBound
  obtain ⟨A', hA', hAs, hasCompactSupportInProof_5⟩ := mvPolynomialEqSupport hComputableGt_2
  obtain ⟨B', hB', hBs, hBc⟩ := mvPolynomialEqSupport hCoeffBound
  have hφ : Function.Injective (mapRingHom (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ Int.cast_injective
  have ha : mvPolynomialInProof_534 ℚ A = (mvPolynomialInProof_534 ℤ A').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hA', mvPolynomialIdentity_389]
  have hb : mvPolynomialInProof_534 ℚ B = (mvPolynomialInProof_534 ℤ B').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hB', mvPolynomialIdentity_389]
  have ham : (mvPolynomialInProof_534 ℚ A).natDegree = (mvPolynomialInProof_534 ℤ A').natDegree := by
    rw [ha, natDegree_map_eq_of_injective hφ]
  have hbmImpl : (mvPolynomialInProof_534 ℚ B).natDegree = (mvPolynomialInProof_534 ℤ B').natDegree := by
    rw [hb, natDegree_map_eq_of_injective hφ]
  have hres : resultant (mvPolynomialInProof_534 ℚ A) (mvPolynomialInProof_534 ℚ B) (mvPolynomialInProof_534 ℤ A').natDegree
      (mvPolynomialInProof_534 ℤ B').natDegree = mapRingHom (Int.castRingHom ℚ)
        (resultant (mvPolynomialInProof_534 ℤ A') (mvPolynomialInProof_534 ℤ B') (mvPolynomialInProof_534 ℤ A').natDegree
          (mvPolynomialInProof_534 ℤ B').natDegree) := by
    rw [ha, hb, resultant_map_map]
  have hSubmoduleIdentity_13 : (mvPolynomialInProof_534 ℤ A').natDegree ≤ D := mvPolynomialLeD_6 ℤ A' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hAs hs)).trans (hAD 1)
  have hMinpolyEqBy : (mvPolynomialInProof_534 ℤ B').natDegree ≤ D := mvPolynomialLeD_6 ℤ B' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hBs hs)).trans (hBD 1)
  have hH0 : 0 ≤ H := by linarith
  have hwA : expInProof_48 maxInProof_71 (mvPolynomialInProof_534 ℤ A') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (expLeSupport A').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => hasCompactSupportInProof_5 s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (A'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hAs).trans (supportLeTotalDegree hAD)
    exact mul_le_mul_of_nonneg_right hcard hH0
  have hwB : expInProof_48 maxInProof_71 (mvPolynomialInProof_534 ℤ B') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (expLeSupport B').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => hBc s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (B'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hBs).trans (supportLeTotalDegree hBD)
    exact mul_le_mul_of_nonneg_right hcard hH0
  refine ⟨resultant (mvPolynomialInProof_534 ℤ A') (mvPolynomialInProof_534 ℤ B') (mvPolynomialInProof_534 ℤ A').natDegree (mvPolynomialInProof_534 ℤ B').natDegree,
    ?_, ?_, ?_⟩
  · intro h0
    refine resultantNeZero_8 (mvPolynomialInProof_534 ℚ A) (mvPolynomialInProof_534 ℚ B) (mvPolynomialDvdQ_2 hAB) ?_ ?_
    · intro hB0
      have hu : IsUnit A := by
        rw [← mvPolynomialEqA_3 B, hB0, map_zero] at hAB
        exact isRelPrime_zero_right.mp hAB
      exact natDegree_eq_zero_of_isUnit (hu.map (mvPolynomialInProof_534 ℚ))
    · rw [ham, hbmImpl, hres, h0, map_zero]
  · change maxInProof_71 _ ≤ _
    refine (maxLeExp_8 _ _ _ _).trans ?_
    have hD1 : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [D.cast_nonneg (α := ℝ)])
    have h1 : 1 ≤ 2 * ((D : ℝ) + 1) ^ 2 * H := by nlinarith
    calc (expInProof_48 maxInProof_71 (mvPolynomialInProof_534 ℤ A') + expInProof_48 maxInProof_71 (mvPolynomialInProof_534 ℤ B')) ^
          ((mvPolynomialInProof_534 ℤ A').natDegree + (mvPolynomialInProof_534 ℤ B').natDegree)
        ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ ((mvPolynomialInProof_534 ℤ A').natDegree + (mvPolynomialInProof_534 ℤ B').natDegree) :=
          pow_le_pow_left₀ (add_nonneg (expNonneg_17 maxNonneg_6 _)
            (expNonneg_17 maxNonneg_6 _)) (by linarith) _
      _ ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_right₀ h1 (by omega)
      _ ≤ (4 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_left₀ (by linarith) (by nlinarith) _
  · intro K _ _ x y hA0Impl hB0
    rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, ← coe_mapRingHom, ← hres]
    by_cases hmn : (mvPolynomialInProof_534 ℤ A').natDegree = 0 ∧ (mvPolynomialInProof_534 ℤ B').natDegree = 0
    · exfalso
      have hEqCOfNatDegreeEqZeroIdentity := eq_C_of_natDegree_eq_zero (ham.trans hmn.1)
      have effectiveForm_25 := eq_C_of_natDegree_eq_zero (hbmImpl.trans hmn.2)
      have hcop : IsRelPrime ((mvPolynomialInProof_534 ℚ A).coeff 0) ((mvPolynomialInProof_534 ℚ B).coeff 0) := by
        intro d hdA hdB
        refine Polynomial.isUnit_C.mp (isUnitInProof_75 hAB ?_ ?_)
        · rw [hEqCOfNatDegreeEqZeroIdentity]; exact map_dvd Polynomial.C hdA
        · rw [effectiveForm_25]; exact map_dvd Polynomial.C hdB
      obtain ⟨u, v, huv⟩ := hcop.isCoprime
      have hα : ((mvPolynomialInProof_534 ℚ A).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← hA0Impl, ← mvPolynomialIdentity_473, hEqCOfNatDegreeEqZeroIdentity, eval₂_C, coeff_C_zero]
        rfl
      have hβ : ((mvPolynomialInProof_534 ℚ B).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← hB0, ← mvPolynomialIdentity_473, effectiveForm_25, eval₂_C, coeff_C_zero]
        rfl
      have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ K) x) huv
      rw [eval₂_add, eval₂_mul, eval₂_mul, hα, hβ, eval₂_one] at h1
      simp at h1
    · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (mvPolynomialInProof_534 ℚ A) (mvPolynomialInProof_534 ℚ B)
        ham.le hbmImpl.le (by omega)
      have h1 := congrArg (Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y) hpq
      rw [eval₂_add, eval₂_mul, eval₂_mul, mvPolynomialIdentity_473, mvPolynomialIdentity_473, hA0Impl, hB0, eval₂_C] at h1
      simpa [Polynomial.aeval_def] using h1.symm

end Main

end Corollaries
