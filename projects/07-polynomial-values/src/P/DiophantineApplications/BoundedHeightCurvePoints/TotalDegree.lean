module
public import P.DiophantineApplications.BoundedHeightCurvePoints.BirationalData

@[expose] public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition
open NumberField Height Real Module Polynomial IntermediateField Arithmetic.V.EffectiveForm Corollaries.Curves

namespace CorollariesCondition_256

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev mvPolynomialAdjoin (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem algebraMapEqAeval_26 (t : K) :
    (algebraMap k⟮t⟯ K).comp (mvPolynomialAdjoin t) = (aeval t : k[X] →ₐ[k] K).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [mvPolynomialAdjoin]

theorem injectiveInProof_130 {t : K} (ht : Transcendental k t) : Function.Injective (mvPolynomialAdjoin (k := k) t) := by
  intro a b hab
  have h := congrArg (algebraMap k⟮t⟯ K) hab
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, algebraMapEqAeval_26] at h
  exact (transcendental_iff_injective.mp ht) h

theorem aevalEqEval_63 (t y : K) (G : k[X][X]) :
    aeval y (G.map (mvPolynomialAdjoin t)) = G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  rw [aeval_def, eval₂_map, algebraMapEqAeval_26]

theorem irreducibleIff_4 {t : K} (ht : Transcendental k t) (G : k[X][X]) :
    Irreducible (G.map (mvPolynomialAdjoin t)) ↔ Irreducible (G.map (algebraMap k[X] (RatFunc k))) := by
  have h : G.map (mvPolynomialAdjoin t) =
      mapEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv (G.map (algebraMap k[X] (RatFunc k))) := by
    rw [mapEquiv_apply, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun g => ?_
    simp [mvPolynomialAdjoin]
  rw [h]
  exact MulEquiv.irreducible_iff (mapEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv).toMulEquiv

theorem finrankEqMinpoly {t y : K} (htop : k⟮t, y⟯ = ⊤) (hy : IsIntegral k⟮t⟯ y) :
    finrank k⟮t⟯ K = (minpoly k⟮t⟯ y).natDegree := by
  have h : k⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top, htop]
  rw [← IntermediateField.adjoin.finrank hy, h, IntermediateField.finrank_top']

end Field

variable {K : Type} [Field K] [Algebra ℚ K]

theorem irreducibleInProof_21 {G : ℚ[X][X]} {t y : K} (hM : IsModel G t y) (hG : G.IsPrimitive) :
    Irreducible G := by
  rw [hG.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ),
    ← irreducibleIff_4 hM.transcendental]
  have hn : 0 < finrank ℚ⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional ℚ⟮t⟯ K := Module.finite_of_finrank_pos hn
  have hyi : IsIntegral ℚ⟮t⟯ y := IsIntegral.of_finite ℚ⟮t⟯ y
  have oneLeExpExp : aeval y (G.map (mvPolynomialAdjoin t)) = 0 := by rw [aevalEqEval_63]; exact hM.root
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ⟮t⟯ y oneLeExpExp
  have hdegImpl : (G.map (mvPolynomialAdjoin t)).natDegree = (minpoly ℚ⟮t⟯ y).natDegree := by
    rw [natDegree_map_eq_of_injective (injectiveInProof_130 hM.transcendental), hM.natDegree_eq,
      finrankEqMinpoly hM.adjoin_eq hyi]
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    rw [hr, natDegree_zero] at hdegImpl
    exact (minpoly.natDegree_pos hyi).ne' hdegImpl.symm
  have hr1 : r.natDegree = 0 := by
    have h := natDegree_mul (minpoly.ne_zero hyi) hr0
    rw [← hr, hdegImpl] at h
    omega
  have hu : IsUnit r := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hr0, hr1]; rfl
  rw [hr]
  exact (irreducible_mul_isUnit hu).mpr (minpoly.irreducible hyi)

theorem natDegreeEqFinrank_2 {G : ℚ[X][X]} {t y : K} (ht : Transcendental ℚ t) (htop : ℚ⟮t, y⟯ = ⊤)
    (hmo : G.Monic) (hG : Irreducible G) (oneLeExpExp : G.eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0) :
    G.natDegree = finrank ℚ⟮t⟯ K := by
  have hirr : Irreducible (G.map (mvPolynomialAdjoin t)) := (irreducibleIff_4 ht G).mpr
    ((hmo.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hG)
  have hHmonic_3 := hmo.map (mvPolynomialAdjoin t)
  have hr : aeval y (G.map (mvPolynomialAdjoin t)) = 0 := by rw [aevalEqEval_63]; exact oneLeExpExp
  have hyi : IsIntegral ℚ⟮t⟯ y := ⟨_, hHmonic_3, by rwa [aeval_def] at hr⟩
  rw [finrankEqMinpoly htop hyi, ← minpoly.eq_of_irreducible_of_monic hirr hr hHmonic_3,
    natDegree_map_eq_of_injective (injectiveInProof_130 ht)]

abbrev coeffCondition_81 (c : ℚ) : ℚ[X][X] := C X + C (C c) * X

def mvPolynomialDvdAeval (c : ℚ) : ℚ[X][X] →+* ℚ[X][X] := eval₂RingHom (eval₂RingHom (C.comp C) (coeffCondition_81 c)) X

theorem evalIdentity_474 {S : Type} [CommRing S] (f : ℚ[X] →+* S) (y : S) (c : ℚ) (P : ℚ[X][X]) :
    (mvPolynomialDvdAeval c P).eval₂ f y = P.eval₂ (eval₂RingHom (f.comp C) (f X + f (C c) * y)) y := by
  have h : (eval₂RingHom f y).comp (mvPolynomialDvdAeval c) = eval₂RingHom (eval₂RingHom (f.comp C) (f X + f (C c) * y)) y := by
    ext <;> simp [mvPolynomialDvdAeval]
  exact congrArg (fun φ : ℚ[X][X] →+* S => φ P) h

theorem evalEvalIdentity_5 (c u v : ℚ) (P : ℚ[X][X]) : (mvPolynomialDvdAeval c P).evalEval u v = P.evalEval (u + c * v) v := by
  rw [← eval₂_evalRingHom, ← eval₂_evalRingHom, evalIdentity_474]
  have h : eval₂RingHom ((evalRingHom u).comp C) ((evalRingHom u) X + (evalRingHom u) (C c) * v) =
      evalRingHom (u + c * v) := by
    ext <;> simp
  rw [h]

theorem evalIdentity_355 (c : ℚ) (t y : K) (P : ℚ[X][X]) :
    (mvPolynomialDvdAeval c P).eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y =
      P.eval₂ (aeval (t + algebraMap ℚ K c * y) : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  rw [evalIdentity_474]
  have h : eval₂RingHom ((aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom.comp C)
      ((aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom X + (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom (C c) * y) =
      (aeval (t + algebraMap ℚ K c * y) : ℚ[X] →ₐ[ℚ] K).toRingHom := by
    ext <;> simp
  rw [h]

theorem gIdentity_15 (c : ℚ) (P : ℚ[X][X]) : mvPolynomialDvdAeval (-c) (mvPolynomialDvdAeval c P) = P := by
  have h : (mvPolynomialDvdAeval (-c)).comp (mvPolynomialDvdAeval c) = RingHom.id _ := by
    ext <;> simp [mvPolynomialDvdAeval]
  exact congrArg (fun φ : ℚ[X][X] →+* ℚ[X][X] => φ P) h

def CoeffCondition_30 (Q : ℚ[X][X]) (m : ℕ) : Prop := ∀ i j, (Q.coeff i).coeff j ≠ 0 → i + j ≤ m

namespace CoeffCondition_30

theorem mono {Q : ℚ[X][X]} {m m' : ℕ} (h : CoeffCondition_30 Q m) (hm : m ≤ m') : CoeffCondition_30 Q m' :=
  fun i j hij => (h i j hij).trans hm

theorem aevalIff (m : ℕ) : CoeffCondition_30 0 m := fun i j h => by simp at h

theorem add {Q R : ℚ[X][X]} {m : ℕ} (hQ : CoeffCondition_30 Q m) (hR : CoeffCondition_30 R m) : CoeffCondition_30 (Q + R) m := by
  intro i j h
  rw [coeff_add, coeff_add] at h
  by_cases hq : (Q.coeff i).coeff j = 0
  · rw [hq, zero_add] at h; exact hR i j h
  · exact hQ i j hq

theorem mprInProof {ι : Type} (s : Finset ι) (f : ι → ℚ[X][X]) {m : ℕ} (h : ∀ a ∈ s, CoeffCondition_30 (f a) m) :
    CoeffCondition_30 (∑ a ∈ s, f a) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aevalIff m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem mul {Q R : ℚ[X][X]} {a b : ℕ} (hQ : CoeffCondition_30 Q a) (hR : CoeffCondition_30 R b) : CoeffCondition_30 (Q * R) (a + b) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff] at h
  obtain ⟨⟨k, l⟩, existsDenCast, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at h1
  obtain ⟨⟨k', l'⟩, hKlEqLog, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h3 := hQ k k' (left_ne_zero_of_mul h2)
  have h4 := hR l l' (right_ne_zero_of_mul h2)
  have e1 := Finset.HasAntidiagonal.mem_antidiagonal.mp existsDenCast
  have e2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hKlEqLog
  simp only at e1 e2 h3 h4
  omega

theorem const (q : ℚ) : CoeffCondition_30 (C (C q)) 0 := by
  intro i j h
  rcases i with _ | i
  · rcases j with _ | j
    · exact le_rfl
    · simp [coeff_C] at h
  · simp at h

theorem pow {Q : ℚ[X][X]} {a : ℕ} (hQ : CoeffCondition_30 Q a) (j : ℕ) : CoeffCondition_30 (Q ^ j) (j * a) := by
  induction j with
  | zero => rw [pow_zero, zero_mul]; simpa using const 1
  | succ j ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hQ

theorem polynomialMvPolynomial_16 (i : ℕ) : CoeffCondition_30 (X ^ i) i := by
  intro k j h
  by_cases hk : k = i
  · subst hk
    rcases j with _ | j
    · exact le_rfl
    · simp [coeff_X_pow, coeff_one] at h
  · simp [coeff_X_pow, hk] at h

theorem coeffCondition_81 (c : ℚ) : CoeffCondition_30 (coeffCondition_81 c) 1 := by
  intro i j h
  rcases i with _ | _ | i
  · have : j = 1 := by
      by_contra hj
      simp [CorollariesCondition_256.coeffCondition_81, coeff_X, Ne.symm hj] at h
    omega
  · have : j = 0 := by
      by_contra hj
      simp [CorollariesCondition_256.coeffCondition_81, coeff_C, hj] at h
    omega
  · simp [CorollariesCondition_256.coeffCondition_81] at h

theorem coeffEqZero_2 {Q : ℚ[X][X]} {m i : ℕ} (h : CoeffCondition_30 Q m) (hi : m < i) : Q.coeff i = 0 := by
  ext j
  by_contra hj
  have := h i j hj
  omega

theorem minpolyBound {Q : ℚ[X][X]} {m : ℕ} (h : CoeffCondition_30 Q m) : Q.natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => h.coeffEqZero_2 (by exact_mod_cast hi)

theorem coeffLeSub {Q : ℚ[X][X]} {m : ℕ} (h : CoeffCondition_30 Q m) (i : ℕ) : (Q.coeff i).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    by_contra hNeInProof
    have := h i j hNeInProof
    have : m < j := by exact_mod_cast hj
    omega

end CoeffCondition_30

theorem polynomialIdentity_15 (c : ℚ) (p : ℚ[X]) : mvPolynomialDvdAeval c (C p) = p.eval₂ (C.comp C) (coeffCondition_81 c) := by
  simp [mvPolynomialDvdAeval]

theorem addIdentity_518 (c : ℚ) : mvPolynomialDvdAeval c X = X := by
  simp [mvPolynomialDvdAeval]

theorem rangeIdentity_40 (c : ℚ) (P : ℚ[X][X]) : mvPolynomialDvdAeval c P = ∑ i ∈ Finset.range (P.natDegree + 1),
    ∑ j ∈ Finset.range ((P.coeff i).natDegree + 1), C (C ((P.coeff i).coeff j)) * coeffCondition_81 c ^ j * X ^ i := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, polynomialIdentity_15, addIdentity_518, eval₂_eq_sum_range, Finset.sum_mul,
    RingHom.comp_apply]

theorem coeffCondition_71 {P : ℚ[X][X]} {m : ℕ} (h : CoeffCondition_30 P m) (c : ℚ) : CoeffCondition_30 (mvPolynomialDvdAeval c P) m := by
  rw [rangeIdentity_40]
  refine CoeffCondition_30.mprInProof _ _ fun i _ => CoeffCondition_30.mprInProof _ _ fun j _ => ?_
  by_cases hq : (P.coeff i).coeff j = 0
  · rw [hq]; simpa using CoeffCondition_30.aevalIff m
  · have := h i j hq
    exact (((CoeffCondition_30.const _).mul ((CoeffCondition_30.coeffCondition_81 c).pow j)).mul (CoeffCondition_30.polynomialMvPolynomial_16 i)).mono (by omega)

def exteriorPowerAlternatingMapLinear_3 (P : ℚ[X][X]) (D : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C ((P.coeff i).coeff (D - i)) * X ^ (D - i)

theorem coeffEqPow_6 (c : ℚ) (j : ℕ) : (coeffCondition_81 c ^ j).coeff j = C (c ^ j) := by
  have h := coeff_pow_of_natDegree_le (p := coeffCondition_81 c) (m := j) (CoeffCondition_30.coeffCondition_81 c).minpolyBound
  rw [mul_one] at h
  rw [h]
  simp [coeffCondition_81, coeff_C]

theorem bindEqEval_2 {P : ℚ[X][X]} {D : ℕ} (h : CoeffCondition_30 P D) (c : ℚ) :
    (mvPolynomialDvdAeval c P).coeff D = C ((exteriorPowerAlternatingMapLinear_3 P D).eval c) := by
  rw [rangeIdentity_40, finsetSum_coeff, exteriorPowerAlternatingMapLinear_3, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsetSum_coeff, Finset.sum_eq_single (D - i)]
  · by_cases hi : i ≤ D
    · rw [coeff_mul_X_pow']
      simp only [hi, ↓reduceIte]
      rw [coeff_C_mul, coeffEqPow_6]
      simp
    · have hq : (P.coeff i).coeff (D - i) = 0 := by
        by_contra hq
        have := h i _ hq
        omega
      simp [hq]
  · intro j _ hj
    by_cases hq : (P.coeff i).coeff j = 0
    · simp [hq]
    · have hij := h i j hq
      rw [coeff_mul_X_pow']
      simp only [show i ≤ D by omega, ↓reduceIte]
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := coeffCondition_81 c ^ j), mul_zero]
      calc (coeffCondition_81 c ^ j).natDegree ≤ j * 1 := ((CoeffCondition_30.coeffCondition_81 c).pow j).minpolyBound
        _ < D - i := by omega
  · intro hj
    have hq : (P.coeff i).coeff (D - i) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hj; omega)
    simp [hq]

theorem natDegreeLeD_16 (P : ℚ[X][X]) (D : ℕ) : (exteriorPowerAlternatingMapLinear_3 P D).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

def totalDegreeImpl (P : ℚ[X][X]) : ℕ := P.support.sup fun i => i + (P.coeff i).natDegree

theorem coeffConditionTotalDegree (P : ℚ[X][X]) : CoeffCondition_30 P (totalDegreeImpl P) := by
  intro i j h
  have hi : i ∈ P.support := mem_support_iff.mpr fun h0 => h (by simp [h0])
  exact (Nat.add_le_add_left (le_natDegree_of_ne_zero h) i).trans
    (Finset.le_sup (f := fun i => i + (P.coeff i).natDegree) hi)

theorem totalDegreeNeZero_4 {P : ℚ[X][X]} (hP : P ≠ 0) : exteriorPowerAlternatingMapLinear_3 P (totalDegreeImpl P) ≠ 0 := by
  have hNeInProof : P.support.Nonempty := support_nonempty.mpr hP
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup P.support hNeInProof fun i => i + (P.coeff i).natDegree
  have conjInProof_3 := coeffConditionTotalDegree P
  have hD : totalDegreeImpl P = i₀ + (P.coeff i₀).natDegree := hmax
  intro h0
  have hc := congrArg (fun p => p.coeff (totalDegreeImpl P - i₀)) h0
  simp only [exteriorPowerAlternatingMapLinear_3, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · simp only [↓reduceIte] at hc
    rw [show totalDegreeImpl P - i₀ = (P.coeff i₀).natDegree by omega] at hc
    exact (mem_support_iff.mp hi₀) (leadingCoeff_eq_zero.mp hc)
  · intro i _ hne'
    split_ifs with heq
    · by_contra hq
      have := conjInProof_3 i _ hq
      omega
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i₀ hi₀))) h

theorem evalNeZero (h : ℚ[X]) (h0 : h ≠ 0) (N : ℕ) (hN : h.natDegree ≤ N) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ N + 1 ∧ h.eval (c : ℚ) ≠ 0 := by
  classical
  have hcard : h.roots.toFinset.card < ((Finset.Icc 1 (N + 1)).image fun c : ℕ => (c : ℚ)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    calc h.roots.toFinset.card ≤ Multiset.card h.roots := Multiset.toFinset_card_le _
      _ ≤ h.natDegree := card_roots' h
      _ < N + 1 + 1 - 1 := by omega
  obtain ⟨x, hx, hxr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_Icc] at hc
  refine ⟨c, hc.1, hc.2, fun he => hxr ?_⟩
  rw [Multiset.mem_toFinset, mem_roots h0]
  exact he

def zMod_26 (c : ℚ) : ℚ[X][X] ≃+* ℚ[X][X] :=
  RingEquiv.ofRingHom (mvPolynomialDvdAeval c) (mvPolynomialDvdAeval (-c))
    (RingHom.ext fun P => by simpa using gIdentity_15 (-c) P)
    (RingHom.ext fun P => gIdentity_15 c P)

theorem logHeightLeTotalWeight_5 (a b : ℚ) (c n : ℕ) (hc : 1 ≤ c) (hcnImpl : c ≤ 2 * n + 1) :
    logHeight₁ (a - c * b) ≤ logHeight₁ a + logHeight₁ b + (2 * n + 1) := by
  have : NeZero c := ⟨by omega⟩
  have hw : (totalWeight ℚ : ℝ) = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]; simp
  have h1 := logHeight₁_sub_le a ((c : ℚ) * b)
  have h2 := logHeight₁_mul_le (c : ℚ) b
  rw [Rat.logHeight₁_natCast] at h2
  have h3 : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < c))
  have h4 := Real.log_two_lt_d9
  have h5 : (c : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hcnImpl
  rw [hw] at h1
  linarith

theorem addLePow_10 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : 3 * G (2 * n + 1) ≤ G' n := by
  have hg := hG.1
  have h0 : n ≤ G^[1] n := hg.bLePow 1 n
  have h1 : n + 1 ≤ G^[1] n := by rw [Function.iterate_one]; exact hg.valuationStrictBound_2 n
  have h2 : 2 * n + 1 ≤ G^[2] n := by have := hg.add_memInProof h0 h1; rw [two_mul, add_assoc]; exact this
  have h3 : G (2 * n + 1) ≤ G^[3] n := hg.powBoundInProof_4 h2
  have h4 : 3 ≤ G^[3] n := hg.up ((by norm_num : 3 ≤ 1000).trans (hg.powBoundInProof_7 n)) (by norm_num)
  exact hG.le (hg.mulLeMax h4 h3) (by norm_num)

end CorollariesCondition_256

open CorollariesCondition_256 in
theorem hprimNatDegreePos (G G' : ℕ → ℕ) (hG : Lift G G') (monic : GenusDegreeLeCondition Polynomial.Monic G) :
    CorollariesCondition_256 G' := by
  intro n J K _ _ P x y T hJImpl hK hsmoothInProof hM hdegImpl hprim _ hT
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have conjInProof_3 := coeffConditionTotalDegree P
  have hTotalDegreeEqSupLe : totalDegreeImpl P ≤ 2 * n := Finset.sup_le fun i hi => by
    have := le_natDegree_of_mem_supp i hi
    have := hdegImpl.2 i
    have := hdegImpl.1
    omega
  have hNNRealIdentity : P.natDegree ≤ totalDegreeImpl P :=
    (Nat.le_add_right _ _).trans (Finset.le_sup (f := fun i => i + (P.coeff i).natDegree)
      (natDegree_mem_support_of_nonzero hP0))
  obtain ⟨c, hc1, hc2Impl, hc⟩ := evalNeZero _ (totalDegreeNeZero_4 hP0) (2 * n)
    ((natDegreeLeD_16 P _).trans hTotalDegreeEqSupLe)
  set a := (exteriorPowerAlternatingMapLinear_3 P (totalDegreeImpl P)).eval (c : ℚ)
  set P' := mvPolynomialDvdAeval c P * C (C a⁻¹) with hP'
  have hTotalDegreeEqConst : CoeffCondition_30 P' (totalDegreeImpl P) := ((coeffCondition_71 conjInProof_3 c).mul (CoeffCondition_30.const _)).mono (by omega)
  have hcoeff : P'.coeff (totalDegreeImpl P) = 1 := by
    rw [hP', coeff_mul_C, bindEqEval_2 conjInProof_3, ← C_mul, mul_inv_cancel₀ hc, C_1]
  have hnatImpl : P'.natDegree = totalDegreeImpl P :=
    le_antisymm hTotalDegreeEqConst.minpolyBound (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hmonic : P'.Monic := by rw [Monic, leadingCoeff, hnatImpl, hcoeff]
  have hirr : Irreducible P' := by
    have h1 : Irreducible (mvPolynomialDvdAeval c P) :=
      (MulEquiv.irreducible_iff (zMod_26 c).toMulEquiv).mpr (irreducibleInProof_21 hM hprim)
    exact (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_C.mpr (inv_ne_zero hc).isUnit))).mpr h1
  set x' := x - algebraMap ℚ K c * y with hx'
  have hx : x = x' + algebraMap ℚ K c * y := by rw [hx']; ring
  have oneLeExpExp : P'.eval₂ (aeval x' : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0 := by
    rw [hP', eval₂_mul, evalIdentity_355, ← hx, hM.root, zero_mul]
  have htop : ℚ⟮x', y⟯ = ⊤ := by
    rw [eq_top_iff, ← hM.adjoin_eq, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · rw [hx]
      exact add_mem (subset_adjoin _ _ (by simp))
        (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ (by simp)))
    · exact subset_adjoin _ _ (by simp)
  have htrImpl : Transcendental ℚ x' := by
    intro halg
    obtain ⟨q, hq⟩ := hK.2 x' halg
    have hIsAlgebraicEqBy : IsAlgebraic ℚ y := by
      refine ⟨P'.map (evalRingHom q), (hmonic.map _).ne_zero, ?_⟩
      rw [aeval_def, eval₂_map, ← oneLeExpExp]
      congr 1
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [← hq]
    apply hM.transcendental
    rw [hx, ← hq]
    exact (isAlgebraic_algebraMap q).add ((isAlgebraic_algebraMap (c : ℚ)).mul hIsAlgebraicEqBy)
  have hM' : IsModel P' x' y :=
    ⟨htrImpl, htop, oneLeExpExp, by have := hM.natDegree_pos; omega, natDegreeEqFinrank_2 htrImpl htop hmonic hirr oneLeExpExp⟩
  set T' := T.image fun z : ℚ × ℚ => (z.1 - c * z.2, z.2)
  have hcard : T'.card = T.card := by
    refine Finset.card_image_of_injective _ fun z w h => ?_
    simp only [Prod.mk.injEq] at h
    ext
    · linear_combination h.1 + (c : ℚ) * h.2
    · exact h.2
  have hZImpl : CountConditionCondition P' (2 * J + (2 * n + 1)) T' := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h1, h2, h3⟩ := hT z hz
    refine ⟨?_, by linarith, ?_⟩
    · have := logHeightLeTotalWeight_5 z.1 z.2 c n hc1 hc2Impl
      linarith
    · rw [hP', evalEval_mul, evalEvalIdentity_5, sub_add_cancel, h3, zero_mul]
  have hcountImpl := monic (2 * n + 1) (2 * J + (2 * n + 1)) K P' x' y T' (by positivity) hK hsmoothInProof hM'
    ⟨hTotalDegreeEqConst.minpolyBound.trans (by omega), fun i => (hTotalDegreeEqConst.coeffLeSub i).trans (by omega)⟩
    hmonic.isPrimitive hmonic hZImpl
  rw [hcard] at hcountImpl
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hexpImpl : exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) ≤ 3 * exp (J / (n + 1)) := by
    have hle : (2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1) ≤ J / (n + 1) + 1 := by
      rw [div_le_iff₀ (by positivity), add_mul, div_mul_eq_mul_div, mul_div_assoc]
      push_cast
      rw [show (2 * (n : ℝ) + 1 + 1) / (n + 1) = 2 by field_simp; ring]
      linarith
    calc exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.mpr hle
      _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
      _ ≤ 3 * exp (J / (n + 1)) := by
        gcongr
        have := Real.exp_one_lt_d9
        linarith
  have hG3 : (3 * G (2 * n + 1) : ℝ) ≤ G' n := by exact_mod_cast addLePow_10 hG n
  calc (T.card : ℝ) ≤ G (2 * n + 1) * exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) := hcountImpl
    _ ≤ G (2 * n + 1) * (3 * exp (J / (n + 1))) := by gcongr
    _ = 3 * G (2 * n + 1) * exp (J / (n + 1)) := by ring
    _ ≤ G' n * exp (J / (n + 1)) := by gcongr

end Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition
