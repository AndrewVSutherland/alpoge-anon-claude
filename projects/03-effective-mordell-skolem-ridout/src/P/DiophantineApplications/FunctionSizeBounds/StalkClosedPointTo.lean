module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Module Polynomial IntermediateField

section Separation
variable {K : Type} [Field K]

private theorem valuationStrictBound_13 {A B : ValuationSubring K} (hAB : ¬ A ≤ B) (hBA : ¬ B ≤ A) :
    ∃ w : K, A.valuation w < 1 ∧ 1 < B.valuation w := by
  obtain ⟨p, hCoeffMemComap, hpB⟩ := Set.not_subset.1 hAB
  obtain ⟨q, coeffInProof_55, hqA⟩ := Set.not_subset.1 hBA
  have hValuationEqValuationLeOneIff_3 : A.valuation p ≤ 1 := (A.valuation_le_one_iff p).2 hCoeffMemComap
  have hValuationEqLtOfNotGe_2 : 1 < B.valuation p := lt_of_not_ge fun h => hpB ((B.valuation_le_one_iff p).1 h)
  have hValuationEqLtOfNotGe : 1 < A.valuation q := lt_of_not_ge fun h => hqA ((A.valuation_le_one_iff q).1 h)
  have hValuationEqValuationLeOneIff_2 : B.valuation q ≤ 1 := (B.valuation_le_one_iff q).2 coeffInProof_55
  have hq0Impl : q ≠ 0 := by rintro rfl; exact hqA A.zero_mem
  refine ⟨p * q⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hValuationEqValuationLeOneIff_3) (inv_lt_one_of_one_lt₀ hValuationEqLtOfNotGe)
  · rw [map_mul, map_inv₀]
    have hConstantCoeffEqZero_2 : B.valuation q ≠ 0 := (Valuation.ne_zero_iff _).2 hq0Impl
    exact lt_of_lt_of_le hValuationEqLtOfNotGe_2 (le_mul_of_one_le_right' (one_le_inv₀ (zero_lt_iff.2 hConstantCoeffEqZero_2) |>.2 hValuationEqValuationLeOneIff_2))

private theorem mEqN_7 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation K Γ₀} {z w : K} (h : 1 < v z ∨ 1 < v w) {m n : ℕ} (hm : v (z + w ^ m) ≤ 1)
    (hn : v (z + w ^ n) ≤ 1) : m = n := by
  rcases le_or_gt (v w) 1 with hw | hw
  · have hz : 1 < v z := h.resolve_right (not_lt.2 hw)
    have hlt : v (w ^ m) < v z := by
      rw [map_pow]; exact lt_of_le_of_lt (pow_le_one₀ zero_le hw) hz
    rw [Valuation.map_add_eq_of_lt_left _ hlt] at hm
    exact absurd hm (not_le.2 hz)
  · have key : ∀ {a b : ℕ}, a < b → v (z + w ^ a) ≤ 1 → v (z + w ^ b) ≤ 1 → False := by
      intro a b hab ha hb
      have hlt : v (w ^ a) < v (w ^ b) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_right₀ hw hab
      have h1 : v (w ^ b - w ^ a) = v w ^ b := by
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow]
      have h2 : v (w ^ b - w ^ a) ≤ 1 := by
        have : w ^ b - w ^ a = (z + w ^ b) - (z + w ^ a) := by ring
        rw [this]; exact le_trans (Valuation.map_sub _ _ _) (max_le hb ha)
      rw [h1] at h2
      exact absurd h2 (not_le.2 (one_lt_pow₀ hw (by omega)))
    rcases lt_trichotomy m n with hmn | hmn | hmn
    · exact (key hmn hm hn).elim
    · exact hmn
    · exact (key hmn hn hm).elim

private theorem oneLtValuation_4 {r : ℕ} (O : Fin r → ValuationSubring K)
    (hO : ∀ i j, i ≠ j → ¬ O i ≤ O j) (i : Fin r) (s : Finset (Fin r)) :
    ∃ y : K, (O i).valuation y < 1 ∧ ∀ j ∈ s, j ≠ i → 1 < (O j).valuation y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert k s hk ih =>
    obtain ⟨z, hzi, hz⟩ := ih
    by_cases hki : k = i
    · refine ⟨z, hzi, fun j hj hji => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact absurd hki hji
      · exact hz j hj hji
    obtain ⟨w, hwi, hwk⟩ := valuationStrictBound_13 (hO i k (Ne.symm hki)) (hO k i hki)
    have hsum : ∀ m : ℕ, (O i).valuation (z + w ^ (m + 1)) < 1 := fun m =>
      Valuation.map_add_lt _ hzi (by rw [map_pow]; exact pow_lt_one₀ zero_le hwi (by omega))
    by_contra hNeInProof
    push Not at hNeInProof
    have hUnivGtGood : ∀ m : Fin (r + 1), ∃ j : Fin r,
        j ∈ insert k s ∧ j ≠ i ∧ (O j).valuation (z + w ^ (m.val + 1)) ≤ 1 := fun m => by
      obtain ⟨j, hj, hji, hle⟩ := hNeInProof _ (hsum m.val)
      exact ⟨j, hj, hji, hle⟩
    choose f hf using hUnivGtGood
    obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have ha := hf a
    have hb := hf b
    rw [hfab] at ha
    have aMemB : 1 < (O (f b)).valuation z ∨ 1 < (O (f b)).valuation w := by
      rcases Finset.mem_insert.1 hb.1 with h | h
      · exact Or.inr (h ▸ hwk)
      · exact Or.inl (hz _ h hb.2.1)
    have := mEqN_7 aMemB ha.2.2 hb.2.2
    exact hab (Fin.ext (by omega))

private theorem isIntegralDistinct_3 {r : ℕ} (O : Fin r → ValuationSubring K)
    (hO : ∀ i j, i ≠ j → ¬ O i ≤ O j) (i : Fin r) :
    ∃ x : K, (O i).valuation (x - 1) < 1 ∧ ∀ j, j ≠ i → (O j).valuation x < 1 := by
  obtain ⟨y, hyi, hy⟩ := oneLtValuation_4 O hO i Finset.univ
  have h1 : (O i).valuation (1 + y) = 1 := Valuation.map_one_add_of_lt _ hyi
  have hNeInProof : 1 + y ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  refine ⟨(1 + y)⁻¹, ?_, fun j hj => ?_⟩
  · have : (1 + y)⁻¹ - 1 = -y * (1 + y)⁻¹ := by field_simp; ring
    rw [this, map_mul, map_inv₀, h1, inv_one, mul_one, Valuation.map_neg]
    exact hyi
  · have hyjImpl := hy j (Finset.mem_univ j) hj
    have h2 : (O j).valuation (1 + y) = (O j).valuation y :=
      Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hyjImpl)
    rw [map_inv₀, h2]
    exact inv_lt_one_of_one_lt₀ hyjImpl

end Separation

section Constants
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem wEqOne {O : ValuationSubring K}
    (hO : ∀ c : F, algebraMap F K c ∈ O) {c : F} (hc : c ≠ 0) :
    O.valuation (algebraMap F K c) = 1 := by
  refine le_antisymm (O.valuation_le_one ⟨_, hO c⟩) ?_
  calc (1 : _) = O.valuation (algebraMap F K c * algebraMap F K c⁻¹) := by
        rw [← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    _ ≤ O.valuation (algebraMap F K c) * 1 := by
        rw [map_mul]; exact mul_le_mul_right (O.valuation_le_one ⟨_, hO c⁻¹⟩) _
    _ = _ := mul_one _

private theorem polynomialMemO {O : ValuationSubring K} (hO : ∀ c : F, algebraMap F K c ∈ O)
    {t : K} (ht : t ∈ O) (Q : F[X]) : aeval t Q ∈ O := by
  induction Q using Polynomial.induction_on with
  | C c => simpa using hO c
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | monomial n c _ => simpa using O.mul_mem _ _ (hO c) (O.pow_mem ht (n + 1))

private theorem valuationLtOne_47 {O : ValuationSubring K}
    (hO : ∀ c : F, algebraMap F K c ∈ O) {t : K} (ht : t ∈ O) {a : F}
    (addBoundCls : O.valuation (t - algebraMap F K a) < 1) (Q : F[X]) :
    O.valuation (aeval t Q - algebraMap F K (Q.eval a)) < 1 := by
  obtain ⟨R, hR⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := Q)
  have h := congrArg (aeval t) hR
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h
  rw [h, map_mul]
  exact mul_lt_one_of_lt_of_le addBoundCls (O.valuation_le_one ⟨_, polynomialMemO hO ht R⟩)

private theorem aevalDistinct_21 {t : K} {y : K} (hy : y ∈ F⟮t⟯) :
    ∃ p q : F[X], aeval t q ≠ 0 ∧ y = aeval t p / aeval t q := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F y).1 hy
  by_cases hq : aeval t q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

section Family
variable {r : ℕ} {O : Fin r → ValuationSubring K} {t : K} {a : F} {x : Fin r → K}

private theorem evalEqZero_91 (hO : ∀ i, ∀ c : F, algebraMap F K c ∈ O i)
    (ht : ∀ i, t ∈ O i) (addBoundCls : ∀ i, (O i).valuation (t - algebraMap F K a) < 1)
    (hx1 : ∀ i, (O i).valuation (x i - 1) < 1) (hx0 : ∀ i j, j ≠ i → (O j).valuation (x i) < 1)
    {Q : Fin r → F[X]} (hQ : ∑ i, aeval t (Q i) * x i = 0) (i : Fin r) : (Q i).eval a = 0 := by
  by_contra hNeInProof
  set c := algebraMap F K ((Q i).eval a)
  have hc : (O i).valuation c ≤ 1 := (O i).valuation_le_one ⟨_, hO i _⟩
  have htermImpl : ∀ j, (O i).valuation (aeval t (Q j) * x j - if j = i then c else 0) < 1 := by
    intro j
    by_cases hj : j = i
    · subst hj
      have hLamIdentity_2 : (O j).valuation (x j) ≤ 1 := by
        have := Valuation.map_add ((O j).valuation) (x j - 1) 1
        rw [sub_add_cancel, map_one] at this
        exact this.trans (max_le (hx1 j).le le_rfl)
      simp only [↓reduceIte]
      rw [show aeval t (Q j) * x j - c = (aeval t (Q j) - c) * x j + c * (x j - 1) by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul]
        exact mul_lt_one_of_lt_of_le
          (valuationLtOne_47 (hO j) (ht j) (addBoundCls j) _) hLamIdentity_2
      · rw [map_mul, mul_comm]
        exact mul_lt_one_of_lt_of_le (hx1 j) hc
    · simp only [hj, ↓reduceIte, sub_zero]
      rw [map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le (hx0 j i (Ne.symm hj))
        ((O i).valuation_le_one ⟨_, polynomialMemO (hO i) (ht i) _⟩)
  have hsum : ∑ j, (aeval t (Q j) * x j - if j = i then c else 0) = -c := by
    rw [Finset.sum_sub_distrib, hQ, Finset.sum_ite_eq']
    simp
  have := Valuation.map_sum_lt (O i).valuation one_ne_zero (fun j (_ : j ∈ Finset.univ) => htermImpl j)
  rw [hsum, Valuation.map_neg, wEqOne (hO i) hNeInProof] at this
  exact lt_irrefl _ this

private theorem powDivisibility_9 (htrImpl : Transcendental F t)
    (hO : ∀ i, ∀ c : F, algebraMap F K c ∈ O i) (ht : ∀ i, t ∈ O i)
    (addBoundCls : ∀ i, (O i).valuation (t - algebraMap F K a) < 1)
    (hx1 : ∀ i, (O i).valuation (x i - 1) < 1) (hx0 : ∀ i j, j ≠ i → (O j).valuation (x i) < 1)
    {P : Fin r → F[X]} (hP : ∑ i, aeval t (P i) * x i = 0) (k : ℕ) (i : Fin r) :
    (X - C a) ^ k ∣ P i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    choose Q hQ using ih
    have hNeInProof : t - algebraMap F K a ≠ 0 :=
      sub_ne_zero.2 (fun h => htrImpl (h ▸ isAlgebraic_algebraMap a))
    have hsum : ∑ i, aeval t (Q i) * x i = 0 := by
      have : ∑ i, aeval t (P i) * x i = (t - algebraMap F K a) ^ k * ∑ i, aeval t (Q i) * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hQ i, map_mul, map_pow]
        simp [mul_assoc]
      rw [this] at hP
      exact (mul_eq_zero.1 hP).resolve_left (pow_ne_zero _ hNeInProof)
    rw [hQ i, pow_succ]
    exact mul_dvd_mul_left _
      (dvd_iff_isRoot.2 (evalEqZero_91 hO ht addBoundCls hx1 hx0 hsum i))

private theorem linearIndependentIntermediateField (htrImpl : Transcendental F t)
    (hO : ∀ i, ∀ c : F, algebraMap F K c ∈ O i) (ht : ∀ i, t ∈ O i)
    (addBoundCls : ∀ i, (O i).valuation (t - algebraMap F K a) < 1)
    (hx1 : ∀ i, (O i).valuation (x i - 1) < 1) (hx0 : ∀ i j, j ≠ i → (O j).valuation (x i) < 1) :
    LinearIndependent F⟮t⟯ x := by
  have hzeroImpl : ∀ {P : Fin r → F[X]}, ∑ i, aeval t (P i) * x i = 0 → ∀ i, P i = 0 := fun {P} hP i =>
    eq_zero_of_dvd_of_natDegree_lt
      (powDivisibility_9 htrImpl hO ht addBoundCls hx1 hx0 hP ((P i).natDegree + 1) i) (by simp)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  choose p q hq hpq using fun i => aevalDistinct_21 (g i).2
  set D := ∏ j, aeval t (q j)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hq j
  have hDiscrEqOne : ∀ i, aeval t (p i * ∏ j ∈ Finset.univ.erase i, q j) = (g i : K) * D := by
    intro i
    rw [map_mul, map_prod, hpq i,
      show D = aeval t (q i) * ∏ j ∈ Finset.univ.erase i, aeval t (q j) from
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm, ← mul_assoc, div_mul_cancel₀ _ (hq i)]
  have hP : ∑ i, aeval t (p i * ∏ j ∈ Finset.univ.erase i, q j) * x i = 0 := by
    have : ∑ i, (g i : K) * x i = 0 := by
      simpa [Algebra.smul_def] using congrArg (fun z : K => z) hg
    simp_rw [hDiscrEqOne, mul_right_comm _ D, ← Finset.sum_mul]
    rw [this, zero_mul]
  intro i
  have h0 := congrArg (aeval t) (hzeroImpl hP i)
  rw [hDiscrEqOne, map_zero] at h0
  exact Subtype.ext ((mul_eq_zero.1 h0).resolve_right hD)

end Family
end Constants

section Values
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem oIdentity_5 {O O' : ValuationSubring K} (hO : O ∈ pointsImpl F K)
    (hO' : O' ∈ pointsImpl F K) (hle : O ≤ O') : O = O' := by
  refine le_antisymm hle fun f hf => ?_
  obtain ⟨c, hc⟩ := hO'.2 f hf
  have hnon : f - algebraMap F K c ∈ O.nonunits :=
    (ValuationSubring.nonunits_le_nonunits.mpr hle) (O'.mem_nonunits_iff.mpr hc)
  have hmem : f - algebraMap F K c ∈ O :=
    (O.valuation_le_one_iff _).mp (le_of_lt (O.mem_nonunits_iff.mp hnon))
  simpa using O.add_mem _ _ hmem (hO.1 c)

private theorem valuationLtOne_72 (O : pointsImpl F K) {f : K} (hf : f ∈ O.1) :
    O.1.valuation (f - algebraMap F K (valueImpl O f)) < 1 := by
  simp only [valueImpl, hf, ↓reduceDIte]
  exact (O.2.2 f hf).choose_spec

private theorem valueEqC_4 (O : pointsImpl F K) {f : K} (hf : f ∈ O.1) {c : F}
    (hc : O.1.valuation (f - algebraMap F K c) < 1) : valueImpl O f = c := by
  by_contra hNeInProof
  have h1 := wEqOne O.2.1 (sub_ne_zero.2 hNeInProof)
  have heq : algebraMap F K (valueImpl O f - c) =
      (f - algebraMap F K c) - (f - algebraMap F K (valueImpl O f)) := by
    rw [map_sub]; ring
  rw [heq] at h1
  exact absurd h1 (ne_of_lt ((Valuation.map_sub _ _ _).trans_lt
    (max_lt hc (valuationLtOne_72 O hf))))

private theorem valueEqEval (O : pointsImpl F K) (c : F) : valueImpl O (algebraMap F K c) = c :=
  valueEqC_4 O (O.2.1 c) (by simp)

private theorem valueIdentity_2 (O : pointsImpl F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valueImpl O (f + g) = valueImpl O f + valueImpl O g := by
  refine valueEqC_4 O (O.1.add_mem _ _ hf hg) ?_
  rw [map_add (algebraMap F K),
    show f + g - (algebraMap F K (valueImpl O f) + algebraMap F K (valueImpl O g)) =
      (f - algebraMap F K (valueImpl O f)) + (g - algebraMap F K (valueImpl O g)) by ring]
  exact Valuation.map_add_lt _ (valuationLtOne_72 O hf) (valuationLtOne_72 O hg)

private theorem mulDistinct (O : pointsImpl F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valueImpl O (f * g) = valueImpl O f * valueImpl O g := by
  refine valueEqC_4 O (O.1.mul_mem _ _ hf hg) ?_
  rw [map_mul (algebraMap F K),
    show f * g - algebraMap F K (valueImpl O f) * algebraMap F K (valueImpl O g) =
      (f - algebraMap F K (valueImpl O f)) * g + algebraMap F K (valueImpl O f) *
        (g - algebraMap F K (valueImpl O g)) by ring]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    exact mul_lt_one_of_lt_of_le (valuationLtOne_72 O hf)
      ((O.1.valuation_le_one_iff g).2 hg)
  · rw [map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le (valuationLtOne_72 O hg)
      ((O.1.valuation_le_one_iff _).2 (O.2.1 _))

private theorem valueValuationMem (O : pointsImpl F K) {f : K} (hf : valueImpl O f ≠ 0) :
    f⁻¹ ∈ O.1 := by
  have hmem : f ∈ O.1 := by
    by_contra h
    exact hf (by simp [valueImpl, h])
  have h1 := wEqOne O.2.1 hf
  have hlt : O.1.valuation (f - algebraMap F K (valueImpl O f)) <
      O.1.valuation (algebraMap F K (valueImpl O f)) := by
    rw [h1]; exact valuationLtOne_72 O hmem
  have hvImpl : O.1.valuation f = 1 := by
    have := Valuation.map_add_eq_of_lt_left _ hlt
    rwa [add_sub_cancel, h1] at this
  refine (O.1.valuation_le_one_iff _).1 ?_
  rw [map_inv₀, hvImpl, inv_one]

private theorem pointsLeFinrank_2 {t : K} (htrImpl : Transcendental F t) (hfin : FiniteDimensional F⟮t⟯ K)
    (a : F) : {O : pointsImpl F K | t ∈ O.1 ∧ O.1.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank F⟮t⟯ K := by
  set S := {O : pointsImpl F K | t ∈ O.1 ∧ O.1.valuation (t - algebraMap F K a) < 1}
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have supportInProof_11 : T.Finite := Set.finite_of_encard_eq_coe hT
  have := supportInProof_11.fintype
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hT
  set e := Fintype.equivFin T
  set O : Fin (Fintype.card T) → ValuationSubring K := fun i => (e.symm i).1.1
  have hmem : ∀ i, (e.symm i).1 ∈ S := fun i => hTS (e.symm i).2
  have hMvPolynomialEqK : ∀ i j, i ≠ j → ¬ O i ≤ O j := fun i j hij hle =>
    hij (e.symm.injective (Subtype.ext (Subtype.ext
      (oIdentity_5 (e.symm i).1.2 (e.symm j).1.2 hle))))
  choose x hx1 hx0 using isIntegralDistinct_3 O hMvPolynomialEqK
  have hli := linearIndependentIntermediateField htrImpl (fun i => (e.symm i).1.2.1) (fun i => (hmem i).1)
    (fun i => (hmem i).2) hx1 hx0
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  have hcard : Fintype.card T = finrank F⟮t⟯ K + 1 := by exact_mod_cast hT
  omega

end Values

theorem stalkClosedPointToInProof : DerivationValuationCondition := by
  intro F K _ _ _ _
  refine ⟨fun O => ⟨{ toFun := fun f => valueImpl O f
                      map_one' := by simpa using valueEqEval O 1
                      map_mul' := fun f g => mulDistinct O f.2 g.2
                      map_zero' := by simpa using valueEqEval O 0
                      map_add' := fun f g => valueIdentity_2 O f.2 g.2 },
      fun f => rfl, valueEqEval O, fun f hf => valueValuationMem O hf⟩, ?_⟩
  intro t htrImpl hfin c
  have ht0Impl : t ≠ 0 := fun h => htrImpl (h ▸ isAlgebraic_zero)
  have hinv : F⟮t⁻¹⟯ = F⟮t⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self F t)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self F t⁻¹)))
  have ringKrullDimInProof : Transcendental F t⁻¹ := fun h => htrImpl (IsAlgebraic.inv_iff.1 h)
  have hfin' : FiniteDimensional F⟮t⁻¹⟯ K := by rw [hinv]; exact hfin
  have hsub : {O : pointsImpl F K | valueImpl O t = c} ⊆
      {O : pointsImpl F K | t ∈ O.1 ∧ O.1.valuation (t - algebraMap F K c) < 1} ∪
        {O : pointsImpl F K | t⁻¹ ∈ O.1 ∧ O.1.valuation (t⁻¹ - algebraMap F K 0) < 1} := by
    intro O hO
    have hO : valueImpl O t = c := hO
    by_cases hOMembership_3 : t ∈ O.1
    · left
      refine ⟨hOMembership_3, ?_⟩
      rw [← hO]
      exact valuationLtOne_72 O hOMembership_3
    · right
      have hvImpl : 1 < O.1.valuation t := lt_of_not_ge fun h => hOMembership_3 ((O.1.valuation_le_one_iff t).1 h)
      have hlt : O.1.valuation t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hvImpl
      refine ⟨(O.1.valuation_le_one_iff _).1 hlt.le, ?_⟩
      rwa [map_zero, sub_zero]
  calc {O : pointsImpl F K | valueImpl O t = c}.encard
      ≤ _ := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ finrank F⟮t⟯ K + finrank F⟮t⁻¹⟯ K := add_le_add (pointsLeFinrank_2 htrImpl hfin c)
        (pointsLeFinrank_2 ringKrullDimInProof hfin' 0)
    _ = (2 * finrank F⟮t⟯ K : ℕ) := by rw [hinv]; push_cast; ring

end Corollaries.Curves
