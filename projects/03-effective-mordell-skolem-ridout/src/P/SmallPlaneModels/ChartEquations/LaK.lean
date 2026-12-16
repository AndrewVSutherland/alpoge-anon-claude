module
public import P.SmallPlaneModels.ChartEquations.DegreeLtDegreeCoeffConditionLaData
public import P.SmallPlaneModels.ChartEquations.SubringEqAeval
public import P.SmallPlaneModels.ChartEquations.Subring

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField AbcStatement Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

section SubgroupCoreConditionCondition

variable {α R : Type} [Fintype α] [CommRing R] {c : ℕ}

private abbrev CardZModCondition (n : ℕ) : Type := {p : Fin (n + 1) × Fin n // (p.1 : ℕ) + p.2 ≤ n}

private def mvPolynomialInProof_328 (l : α → Fin (c + 1)) : MvPolynomial α R :=
  ∑ a, MvPolynomial.C ((l a : ℕ) : R) * MvPolynomial.X a

private def mvPolynomialInProof_852 (la : Fin 3 → α → Fin (c + 1)) (n : ℕ) (p : CardZModCondition n) : MvPolynomial α R :=
  mvPolynomialInProof_328 (la 1) ^ (p.1.1 : ℕ) * mvPolynomialInProof_328 (la 2) ^ (p.1.2 : ℕ) * mvPolynomialInProof_328 (la 0) ^ (n - p.1.1 - p.1.2)

private def mvPolynomialInProof_1007 (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) : MvPolynomial α R :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    MvPolynomial.C ((q.coeff j).coeff i) * mvPolynomialInProof_328 (la 1) ^ i * mvPolynomialInProof_328 (la 2) ^ j * mvPolynomialInProof_328 (la 0) ^ (d - i - j)

private def arithmeticInProof_185 {n : ℕ} (f : CardZModCondition n → R) : R[X][Y] :=
  ∑ p, C (C (f p) * X ^ (p.1.1 : ℕ)) * Y ^ (p.1.2 : ℕ)

private theorem mvPolynomialMvPolynomial_10 (l : α → Fin (c + 1)) :
    (mvPolynomialInProof_328 l : MvPolynomial α R).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => by
    simpa using (MvPolynomial.isHomogeneous_C α ((l a : ℕ) : R)).mul (MvPolynomial.isHomogeneous_X R a)

private theorem mvPolynomialMvPolynomial_6 (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : CardZModCondition n) :
    (mvPolynomialInProof_852 la n p : MvPolynomial α R).IsHomogeneous n := by
  have h := (((mvPolynomialMvPolynomial_10 (R := R) (la 1)).pow p.1.1).mul
    ((mvPolynomialMvPolynomial_10 (la 2)).pow p.1.2)).mul ((mvPolynomialMvPolynomial_10 (la 0)).pow (n - p.1.1 - p.1.2))
  rwa [show 1 * (p.1.1 : ℕ) + 1 * p.1.2 + 1 * (n - p.1.1 - p.1.2) = n by have := p.2; omega] at h

private theorem mvPolynomialIsHomogeneous_58 (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    (mvPolynomialInProof_1007 la d q).IsHomogeneous d :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => by
    have h := (((MvPolynomial.isHomogeneous_C α ((q.coeff j).coeff i)).mul
      ((mvPolynomialMvPolynomial_10 (R := R) (la 1)).pow i)).mul ((mvPolynomialMvPolynomial_10 (la 2)).pow j)).mul
        ((mvPolynomialMvPolynomial_10 (la 0)).pow (d - i - j))
    rw [Finset.mem_range] at hi hj
    rwa [show 0 + 1 * i + 1 * j + 1 * (d - i - j) = d by omega] at h

private theorem degreeLtN {n : ℕ} (f : CardZModCondition n → R) : (arithmeticInProof_185 f).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [mem_degreeLT, C_mul_X_pow_eq_monomial]
  exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

private theorem coeffCondition_88 {n : ℕ} (f : CardZModCondition n → R) : CoeffCondition_5 n (arithmeticInProof_185 f) :=
  CoeffCondition_5.mprInProof _ fun p _ => ((coeffCondition_9 (natDegree_C_mul_X_pow_le _ _)).mul (coeffCondition_10.pow _)).mono
    (by have := p.2; simp only [mul_one]; omega)

private theorem coeffCondition_60 (n : ℕ) : CoeffCondition_5 n (Y ^ n : R[X][Y]) :=
  ((coeffCondition_10 (R := R)).pow n).mono (by simp)

private theorem mapRingHomIdentity_30 {S : Type} [CommRing S] (φ : R →+* S) {n : ℕ} (f : CardZModCondition n → R) :
    (arithmeticInProof_185 f).map (mapRingHom φ) = arithmeticInProof_185 (φ ∘ f) := by
  simp [arithmeticInProof_185, Polynomial.map_sum]

variable {F' K' : Type} [Field F'] [Field K'] [Algebra F' K']

private theorem mvPolynomialIdentity_664 (φ : R →+* F') (e : α → K') (l : α → Fin (c + 1)) :
    MvPolynomial.aeval e ((mvPolynomialInProof_328 l : MvPolynomial α R).map φ) = arithmeticInProof_28 e l := by
  simp [mvPolynomialInProof_328, arithmeticInProof_28]

private theorem mvPolynomialEqPow_18 (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : CardZModCondition n) :
    MvPolynomial.aeval e ((mvPolynomialInProof_852 la n p : MvPolynomial α R).map φ) =
      arithmeticInProof_11 e la 1 ^ (p.1.1 : ℕ) * arithmeticInProof_11 e la 2 ^ (p.1.2 : ℕ) * arithmeticInProof_11 e la 0 ^ (n - p.1.1 - p.1.2) := by
  simp [mvPolynomialInProof_852, mvPolynomialIdentity_664, arithmeticInProof_11]

private theorem mvPolynomialEqMapRingHom_4 (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    MvPolynomial.aeval e ((mvPolynomialInProof_1007 la d q).map φ) =
      rangeNatDegree_3 d (q.map (mapRingHom φ)) (arithmeticInProof_11 e la 0) (arithmeticInProof_11 e la 1) (arithmeticInProof_11 e la 2) := by
  simp [mvPolynomialInProof_1007, rangeNatDegree_3, mvPolynomialIdentity_664, arithmeticInProof_11, Polynomial.coeff_map]

private theorem submoduleMembership_95 {n : ℕ} (q : F'[X][Y]) (hq : q.coeff n = 0) (s : Fin 3 → K') :
    rangeNatDegree_3 n q (s 0) (s 1) (s 2) ∈ Submodule.span F' (Set.range fun p : CardZModCondition n =>
      s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hjn | rfl
  · rw [show algebraMap F' K' ((q.coeff j).coeff i) * s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j) =
      (q.coeff j).coeff i • (s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j)) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(⟨i, by omega⟩, ⟨j, hjn⟩), by simp; omega⟩, rfl⟩)
  · simp [hq]

private theorem aevalAevalEqSum {n : ℕ} (f : CardZModCondition n → F') (s : Fin 3 → K') (h0 : s 0 ≠ 0) :
    s 0 ^ n * aevalAeval (arithmeticInProof_6 s) (arithmeticInProof_10 s) (arithmeticInProof_185 f) =
      ∑ p, f p • (s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  simp only [arithmeticInProof_185, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hk : s 0 ^ n = s 0 ^ (p.1.1 : ℕ) * s 0 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2) := by
    rw [← pow_add, ← pow_add]; congr 1; have := p.2; omega
  simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.aeval_C, Polynomial.aeval_X, arithmeticInProof_6,
    arithmeticInProof_10, Algebra.smul_def, hk, div_pow]
  field_simp

private theorem powIdentity_1200 {K'' : Type} [Field K''] {s : K''} (hs : s ≠ 0) (m : ℕ) (a b : K'') :
    a * (s ^ m * b) = s ^ m * s * (a / s * b) := by
  field_simp

end SubgroupCoreConditionCondition

variable {g d : ℕ} {Ω : Type} {X : Ω → BaseRedAlgebraMapOnFunData g d} {J : Ω → ℝ} {e : ∀ o, Fin (corollariesLogCotangent g d) → (X o).K} {c : ℕ}
  {la : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)}

theorem existsSubringMonic (hg : 2 ≤ g) (he : ∀ o, (X o).SpanEqSubmoduleSpanReductionData (J o) (e o))
    (h : ∀ o, ∃ G, (X o).AlgebraMapMapRingHomCondition (e o) la G) :
    ∃ G : (subringInProof_31 (fun o => (X o).F) J)[X][Y], G.Monic ∧ CoeffCondition_5 (8 * g - 8) G ∧
      ∀ o, (X o).AlgebraMapMapRingHomCondition (e o) la (G.map (mapRingHom (subringInProof_31.valueImpl o))) := by
  classical
  choose G₀ hG₀ using h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn]
  have hs0 : ∀ o, arithmeticInProof_11 (e o) la 0 ≠ 0 := fun o => (hG₀ o).lamNeZero.1
  have hnatImpl : ∀ o, (G₀ o).natDegree = n := fun o => hn ▸ (hG₀ o).natDegreeEqDegree hg
  have coeffInProof_52 : ∀ o, CoeffCondition_5 n (G₀ o) := fun o => hn ▸ (hG₀ o).coeffCondition_5 hg
  have hΨ : (-(mvPolynomialInProof_328 (R := subringInProof_31 (fun o => (X o).F) J) (la 2) ^ n)).IsHomogeneous n := by
    have := ((mvPolynomialMvPolynomial_10 (R := subringInProof_31 (fun o => (X o).F) J) (la 2)).pow n).neg
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := subringInProof_31.subringEqAeval e (fun o => hn ▸ (he o).reductionInProof_2)
    (fun p : CardZModCondition n => mvPolynomialInProof_852 la n p) _ (fun p => mvPolynomialMvPolynomial_6 la p) hΨ (fun o => by
      have hP := (hG₀ o).fieldIdentity_2
      have hq : (G₀ o - Y ^ n).coeff n = 0 := by
        rw [coeff_sub, coeff_X_pow_self, ← hnatImpl o, hP.monic.coeff_natDegree, sub_self]
      have heq : rangeNatDegree_3 n (G₀ o - Y ^ n) (arithmeticInProof_11 (e o) la 0) (arithmeticInProof_11 (e o) la 1) (arithmeticInProof_11 (e o) la 2) =
          -(arithmeticInProof_11 (e o) la 2 ^ n) := by
        have h0 := hP.aeval_eq_zero
        simp only [arithmeticInProof_6, arithmeticInProof_10] at h0
        rw [((coeffInProof_52 o).intermediateFieldGt (coeffCondition_60 n)).aevalIdentity_66 (hs0 o), map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
          mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      have hvImpl : MvPolynomial.aeval (e o) ((-(mvPolynomialInProof_328 (R := subringInProof_31 (fun o => (X o).F) J) (la 2) ^ n)).map (subringInProof_31.valueImpl o)) =
          -(arithmeticInProof_11 (e o) la 2 ^ n) := by
        simp [mvPolynomialIdentity_664, arithmeticInProof_11]
      simp only [mvPolynomialEqPow_18]
      rw [hvImpl, ← heq]
      exact submoduleMembership_95 _ hq _)
  refine ⟨Y ^ n + arithmeticInProof_185 c, monic_X_pow_add (degreeLtN c), (coeffCondition_60 n).add (coeffCondition_88 c), fun o => ?_⟩
  have hP := (hG₀ o).fieldIdentity_2
  have hmapImpl : (Y ^ n + arithmeticInProof_185 c).map (mapRingHom (subringInProof_31.valueImpl o)) =
      Y ^ n + arithmeticInProof_185 fun p => (c p).1 o := by
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, mapRingHomIdentity_30]
    rfl
  rw [hmapImpl]
  convert hG₀ o
  rw [← sub_eq_zero]
  refine hP.uEqZero ?_ ?_
  · have hNeInProof := hP.monic.ne_zero
    have hdegImpl : (G₀ o - Y ^ n).degree < (n : WithBot ℕ) := by
      have := degree_sub_lt_left (p := G₀ o) (q := Y ^ n) (by
        rw [degree_eq_natDegree hNeInProof, hnatImpl o, degree_X_pow]) hNeInProof
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
      rwa [degree_eq_natDegree hNeInProof, hnatImpl o] at this
    rw [hnatImpl o, show Y ^ n + arithmeticInProof_185 (fun p => (c p).1 o) - G₀ o =
      arithmeticInProof_185 (fun p => (c p).1 o) - (G₀ o - Y ^ n) by ring]
    exact (degree_sub_le _ _).trans_lt (max_lt (degreeLtN _) hdegImpl)
  · have key := aevalAevalEqSum (fun p => (c p).1 o) _ (hs0 o)
    have hcoImpl := hc o
    simp only [map_neg, map_pow, mvPolynomialIdentity_664, mvPolynomialEqPow_18] at hcoImpl
    rw [← hcoImpl] at key
    have h1 : arithmeticInProof_11 (e o) la 0 ^ n * aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) (arithmeticInProof_10 (arithmeticInProof_11 (e o) la))
        (Y ^ n + arithmeticInProof_185 fun p => (c p).1 o) = 0 := by
      rw [map_add, mul_add, key, map_pow, aevalAeval_Y, arithmeticInProof_10, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      simp [arithmeticInProof_11]
    rw [map_sub, (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (hs0 o)), hP.aeval_eq_zero, sub_zero]

theorem subringGt_11 (hg : 2 ≤ g) (he : ∀ o, (X o).SpanEqSubmoduleSpanReductionData (J o) (e o))
    (h : ∀ o, ∃ G, (X o).AlgebraMapMapRingHomCondition (e o) la G) (a : Fin (corollariesLogCotangent g d)) :
    (fun o => e o a / arithmeticInProof_11 (e o) la 0) ∈ subringInProof_64 (fun o => (X o).F) J
      (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la) := by
  classical
  obtain ⟨G, -, evalRingHomInProof_6, hG⟩ := existsSubringMonic hg he h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn] at evalRingHomInProof_6
  have hs0 : ∀ o, arithmeticInProof_11 (e o) la 0 ≠ 0 := fun o => (hG o).lamNeZero.1
  have hvalImpl : ∀ o, MvPolynomial.aeval (e o) ((MvPolynomial.X a * mvPolynomialInProof_1007 la (n - 1) (derivative G)).map
      (subringInProof_31.valueImpl o)) = arithmeticInProof_11 (e o) la 0 ^ n * (e o a / arithmeticInProof_11 (e o) la 0 *
        aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) (arithmeticInProof_10 (arithmeticInProof_11 (e o) la))
          (derivative (G.map (mapRingHom (subringInProof_31.valueImpl o))))) := fun o => by
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
    rw [mvPolynomialEqMapRingHom_4, ← derivative_map,
      ((evalRingHomInProof_6.map _).derivPowerSeries).aevalIdentity_66 (hs0 o), ← pow_sub_one_mul (by omega : n ≠ 0)]
    exact powIdentity_1200 (hs0 o) _ _ _
  have hΨ : (MvPolynomial.X a * mvPolynomialInProof_1007 la (n - 1) (derivative G)).IsHomogeneous n := by
    have := (MvPolynomial.isHomogeneous_X _ a).mul (mvPolynomialIsHomogeneous_58 la (n - 1) (derivative G))
    rwa [show 1 + (n - 1) = n by omega] at this
  obtain ⟨c, hc⟩ := subringInProof_31.subringEqAeval e (fun o => hn ▸ (he o).reductionInProof_2)
    (fun p : CardZModCondition n => mvPolynomialInProof_852 la n p) _ (fun p => mvPolynomialMvPolynomial_6 la p) hΨ (fun o => by
      obtain ⟨A, gam_3, isIntegralInProof_181, hA⟩ := (hG o).evalEqDerivative hg (s := e o a)
        ((he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
      rw [← hn] at gam_3 isIntegralInProof_181
      rw [hvalImpl, hA]
      simp only [arithmeticInProof_6, arithmeticInProof_10]
      rw [← isIntegralInProof_181.aevalIdentity_66 (hs0 o)]
      simpa only [mvPolynomialEqPow_18, arithmeticInProof_11] using
        submoduleMembership_95 A (coeff_eq_zero_of_degree_lt gam_3) (arithmeticInProof_11 (e o) la))
  refine ⟨arithmeticInProof_185 c, derivative G, fun o => ⟨?_, ?_⟩⟩
  · rw [subringEqAevalAeval, ← derivative_map]
    exact (hG o).lamNeZero.2.1
  · rw [subringEqAevalAeval, subringEqAevalAeval, ← derivative_map]
    refine mul_left_cancel₀ (pow_ne_zero n (hs0 o)) ?_
    rw [← hvalImpl, hc o, mapRingHomIdentity_30, aevalAevalEqSum _ _ (hs0 o)]
    simp only [mvPolynomialEqPow_18]
    rfl

theorem laGt (hg : 2 ≤ g) (he : ∀ o, (X o).SpanEqSubmoduleSpanReductionData (J o) (e o))
    (h : ∀ o, ∃ G, (X o).AlgebraMapMapRingHomCondition (e o) la G) {c' : ℕ} (la' : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c' + 1)) :
    (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la')) ∈ subringInProof_64 (fun o => (X o).F) J
        (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) (fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la)) ∧
      (fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la')) ∈ subringInProof_64 (fun o => (X o).F) J
        (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la) := by
  have hs0 : ∀ o, arithmeticInProof_11 (e o) la 0 ≠ 0 := fun o => (h o).choose_spec.lamNeZero.1
  have hw : ∀ k, (fun o => arithmeticInProof_11 (e o) la' k / arithmeticInProof_11 (e o) la 0) ∈ subringInProof_64
      (fun o => (X o).F) J (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) (fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la)) := by
    intro k
    have : (fun o => arithmeticInProof_11 (e o) la' k / arithmeticInProof_11 (e o) la 0) =
        ∑ a, ((la' k a : ℕ) : ∀ o, (X o).K) * fun o => e o a / arithmeticInProof_11 (e o) la 0 := by
      funext o
      simp [arithmeticInProof_11, arithmeticInProof_28, Finset.sum_div, mul_div_assoc]
    rw [this]
    exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (subringGt_11 hg he h a)
  have hq : ∀ k k', (fun o => arithmeticInProof_11 (e o) la' k / arithmeticInProof_11 (e o) la' k') =
      fun o => arithmeticInProof_11 (e o) la' k / arithmeticInProof_11 (e o) la 0 / (arithmeticInProof_11 (e o) la' k' / arithmeticInProof_11 (e o) la 0) :=
    fun k k' => funext fun o => (div_div_div_cancel_right₀ (hs0 o) _ _).symm
  exact ⟨by simpa only [arithmeticInProof_6, hq] using subringInProof_64.presheafMemLocalRing (hw 1) (hw 0),
    by simpa only [arithmeticInProof_10, hq] using subringInProof_64.presheafMemLocalRing (hw 2) (hw 0)⟩

end Arithmetic.CurveReduction
