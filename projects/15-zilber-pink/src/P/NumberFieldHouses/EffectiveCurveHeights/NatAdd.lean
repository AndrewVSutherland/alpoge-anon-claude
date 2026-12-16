import P.NumberFieldHouses.EffectiveCurveHeights.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.D
open Polynomial

section Ring
variable {R : Type} [CommRing R]

lemma filterRangeIdentity (P Q : R[X][X]) (e : ℕ × ℕ) : filterRange (P + Q) e = filterRange P e + filterRange Q e := by
  simp [filterRange]

lemma filterRangeIdentity_2 (P : R[X][X]) (e : ℕ × ℕ) : filterRange (-P) e = -filterRange P e := by
  simp [filterRange]

lemma filterRangeEqZero (e : ℕ × ℕ) : filterRange (0 : R[X][X]) e = 0 := by
  simp [filterRange]

lemma filterRangeIdentity_4 {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    filterRange (∑ i ∈ s, f i) e = ∑ i ∈ s, filterRange (f i) e := by
  simp [filterRange]

lemma filterRangeIdentity_3 (c : R) (P : R[X][X]) (e : ℕ × ℕ) : filterRange (C (C c) * P) e = c * filterRange P e := by
  simp [filterRange, coeff_C_mul]

lemma filterRangeIdentity_8 (e f : ℕ × ℕ) : filterRange (monomialInProof_4 e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  simp only [filterRange, monomialInProof_4, coeff_monomial, Prod.mk.injEq]
  by_cases h1 : e1 = f1 <;> by_cases h2 : e2 = f2 <;> simp [h1, h2, coeff_monomial]

lemma injectiveInProof_266 (A T : ℕ) : Function.Injective (finProdFinEquivInProof_4 A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [finProdFinEquivInProof_4, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private lemma ltSuccIffFinProdFinEquivLe (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : (finProdFinEquivInProof_4 A T k).1 ≤ A ∧ (finProdFinEquivInProof_4 A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2, Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

lemma eIdentity_25 {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) : ∃ k, finProdFinEquivInProof_4 A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩), by simp [finProdFinEquivInProof_4]⟩

def monomialInProof_9 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * monomialInProof_4 (finProdFinEquivInProof_4 A T k)

lemma filterRangeEqSum (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    filterRange (monomialInProof_9 A T v) e = ∑ k, if finProdFinEquivInProof_4 A T k = e then v k else 0 := by
  simp only [monomialInProof_9, filterRangeIdentity_4, filterRangeIdentity_3, filterRangeIdentity_8, mul_ite, mul_one, mul_zero]

lemma filterRangeIdentity_9 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (k : Fin ((A + 1) * (T + 1))) :
    filterRange (monomialInProof_9 A T v) (finProdFinEquivInProof_4 A T k) = v k := by
  rw [filterRangeEqSum, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(injectiveInProof_266 A T).ne hl]
  · simp

lemma filterRangeEqZero_2 {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : filterRange (monomialInProof_9 A T v) e = 0 := by
  rw [filterRangeEqSum]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  rw [← hk]
  exact ltSuccIffFinProdFinEquivLe A T k

lemma iffFilterRange {A T : ℕ} {P : R[X][X]} :
    NatDegreeCoeffCondition_4 A T P ↔ ∀ e : ℕ × ℕ, filterRange P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h1, h2⟩ e he
    refine ⟨?_, ?_⟩
    · by_contra h
      exact he (by simp [filterRange, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (not_le.mp h))])
    · by_contra h
      exact he (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h2 e.1) (not_le.mp h)))
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      rw [coeff_zero]
      by_contra hc
      exact absurd (h (i, j) hc).1 (not_le.mpr hi)
    · by_contra hc
      exact absurd (h (i, j) hc).2 (not_le.mpr hj)

lemma monomialInProof_19 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : NatDegreeCoeffCondition_4 A T (monomialInProof_9 A T v) :=
  iffFilterRange.mpr fun _ he => by_contra fun h => he (filterRangeEqZero_2 v h)

lemma filterRangeEqP_2 {A T : ℕ} {P : R[X][X]} (hP : NatDegreeCoeffCondition_4 A T P) :
    monomialInProof_9 A T (fun k => filterRange P (finProdFinEquivInProof_4 A T k)) = P := by
  ext i j
  change filterRange _ (i, j) = filterRange P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := eIdentity_25 (e := (i, j)) h.1 h.2
    rw [← hk, filterRangeIdentity_9]
  · rw [filterRangeEqZero_2 _ h]
    by_contra hc
    exact h (iffFilterRange.mp hP (i, j) (Ne.symm hc))

lemma pEqZero_24 {A T : ℕ} {P : R[X][X]} (hP : NatDegreeCoeffCondition_4 A T P)
    (h : ∀ k, filterRange P (finProdFinEquivInProof_4 A T k) = 0) : P = 0 := by
  rw [← filterRangeEqP_2 hP]
  simp [h, monomialInProof_9]

private lemma NatDegreeCoeffCondition_4.mono {A T A' T' : ℕ} {P : R[X][X]} (h : NatDegreeCoeffCondition_4 A T P) (hA : A ≤ A') (hT : T ≤ T') :
    NatDegreeCoeffCondition_4 A' T' P :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

lemma arithmeticInProof_308 {A T : ℕ} : NatDegreeCoeffCondition_4 A T (0 : R[X][X]) :=
  ⟨by simp, fun i => by simp⟩

lemma NatDegreeCoeffCondition_4.polynomialNatAbs {A T : ℕ} {P : R[X][X]} (c : R) (hP : NatDegreeCoeffCondition_4 A T P) : NatDegreeCoeffCondition_4 A T (C (C c) * P) :=
  iffFilterRange.mpr fun e he => iffFilterRange.mp hP e (by rw [filterRangeIdentity_3] at he; exact right_ne_zero_of_mul he)

private lemma NatDegreeCoeffCondition_4.add {A T : ℕ} {P Q : R[X][X]} (hP : NatDegreeCoeffCondition_4 A T P) (hQ : NatDegreeCoeffCondition_4 A T Q) : NatDegreeCoeffCondition_4 A T (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i => by
    rw [coeff_add]; exact natDegree_add_le_of_degree_le (hP.2 i) (hQ.2 i)⟩

private lemma NatDegreeCoeffCondition_4.existsCharZeroIsAlgClosed {A T : ℕ} {P : R[X][X]} (hP : NatDegreeCoeffCondition_4 A T P) : NatDegreeCoeffCondition_4 A T (-P) :=
  ⟨(natDegree_neg P).le.trans hP.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hP.2 i⟩

private lemma NatDegreeCoeffCondition_4.intermediateFieldGt {A T : ℕ} {P Q : R[X][X]} (hP : NatDegreeCoeffCondition_4 A T P) (hQ : NatDegreeCoeffCondition_4 A T Q) : NatDegreeCoeffCondition_4 A T (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.existsCharZeroIsAlgClosed

private lemma NatDegreeCoeffCondition_4.mul {A T A' T' : ℕ} {P Q : R[X][X]} (hP : NatDegreeCoeffCondition_4 A T P) (hQ : NatDegreeCoeffCondition_4 A' T' Q) :
    NatDegreeCoeffCondition_4 (A + A') (T + T') (P * Q) :=
  ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hP.2 _) (hQ.2 _))⟩

private lemma NatDegreeCoeffCondition_4.derivPowerSeries {A T : ℕ} {P : R[X][X]} (hP : NatDegreeCoeffCondition_4 A T P) : NatDegreeCoeffCondition_4 (A - 1) T (derivative P) := by
  refine ⟨(natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP.1 1), fun i => ?_⟩
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [coeff_derivative, hc]
  exact (natDegree_mul_C_le _ _).trans (hP.2 _)

private lemma coeffEqDerivative_3 (u : R[X][X]) (j : ℕ) : (valueNonnegUnfold_3 u).coeff j = derivative (u.coeff j) := by
  simp only [valueNonnegUnfold_3, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hj
    simp only [mem_support_iff, not_not] at hj
    simp [hj]

private lemma NatDegreeCoeffCondition_4.valueNonnegUnfold_3 {A T : ℕ} {P : R[X][X]} (hP : NatDegreeCoeffCondition_4 A T P) : NatDegreeCoeffCondition_4 A T (valueNonnegUnfold_3 P) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [coeffEqDerivative_3, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 hj), derivative_zero]
  · rw [coeffEqDerivative_3]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hP.2 i))

lemma addIdentity_878 (P Q : R[X][X]) : valueNonnegUnfold_3 (P + Q) = valueNonnegUnfold_3 P + valueNonnegUnfold_3 Q := by
  ext1 j; simp [coeffEqDerivative_3]

lemma mulIdentity_931 (c : R) (P : R[X][X]) : valueNonnegUnfold_3 (C (C c) * P) = C (C c) * valueNonnegUnfold_3 P := by
  ext1 j; simp [coeffEqDerivative_3, coeff_C_mul]

lemma addIdentity_489 (G P Q : R[X][X]) : derivativeInProof_4 G (P + Q) = derivativeInProof_4 G P + derivativeInProof_4 G Q := by
  simp only [derivativeInProof_4, derivativeInProof_9, addIdentity_878, derivative_add]; ring

lemma mulIdentity_743 (G : R[X][X]) (c : R) (P : R[X][X]) :
    derivativeInProof_4 G (C (C c) * P) = C (C c) * derivativeInProof_4 G P := by
  simp only [derivativeInProof_4, derivativeInProof_9, mulIdentity_931, derivative_C_mul]; ring

lemma sumIdentity_214 (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    derivativeInProof_4 G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * derivativeInProof_4 G (m k) := by
  classical
  refine Finset.induction_on s (by simp [derivativeInProof_4, derivativeInProof_9, valueNonnegUnfold_3]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, addIdentity_489, mulIdentity_743, ih]

lemma derivativeEqZero_2 (G : R[X][X]) : derivativeInProof_4 G (derivative G) = 0 := by
  simp [derivativeInProof_4]

lemma filterRangeIdentity_5 {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    filterRange (P.map (mapRingHom φ)) e = φ (filterRange P e) := by
  simp [filterRange, coeff_map]

lemma mapRingHomIdentity_19 {K : Type} [CommRing K] (φ : R →+* K) (u : R[X][X]) :
    (valueNonnegUnfold_3 u).map (mapRingHom φ) = valueNonnegUnfold_3 (u.map (mapRingHom φ)) := by
  ext1 j
  simp [coeffEqDerivative_3, coeff_map, derivative_map]

lemma mapRingHomIdentity_15 {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (derivativeInProof_4 G u).map (mapRingHom φ) = derivativeInProof_4 (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp only [derivativeInProof_4, derivativeInProof_9, Polynomial.map_sub, Polynomial.map_mul, mapRingHomIdentity_19, ← derivative_map]

lemma mapRingHomIdentity_40 {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (monomialInProof_4 e : R[X][X]).map (mapRingHom φ) = monomialInProof_4 e := by
  simp [monomialInProof_4]

lemma addCasesMotive {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ) c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

lemma mapRingHomIdentity_33 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (matrixInProof_257 a N G).map φ = matrixInProof_257 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, matrixInProof_257]
  rw [← filterRangeIdentity_5]
  erw [addCasesMotive]
  simp only [mapRingHomIdentity_15, mapRingHomIdentity_40, Polynomial.map_neg, Polynomial.map_mul]

lemma mapRingHomIdentity_44 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (matrixInProof_262 a N G).map φ = matrixInProof_262 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, matrixInProof_262]
  rw [← filterRangeIdentity_5]
  erw [addCasesMotive]
  simp only [mapRingHomIdentity_40, Polynomial.map_mul, derivative_map]

def addCasesMotive_2 (A T A' T' : ℕ) (u w : R[X][X]) : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => filterRange u (finProdFinEquivInProof_4 A T k)) (fun k => filterRange w (finProdFinEquivInProof_4 A' T' k))

def castAddInProof_5 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  monomialInProof_9 A T fun k => v (Fin.castAdd _ k)

def natAddInProof_3 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  monomialInProof_9 A' T' fun k => v (Fin.natAdd _ k)

section Pair
variable {A T A' T' : ℕ}

lemma castAddEqU_2 {u : R[X][X]} (w : R[X][X]) (hu : NatDegreeCoeffCondition_4 A T u) :
    castAddInProof_5 A T A' T' (addCasesMotive_2 A T A' T' u w) = u := by
  simp only [castAddInProof_5, addCasesMotive_2, Fin.addCases_left]
  exact filterRangeEqP_2 hu

lemma natAddEqW_2 (u : R[X][X]) {w : R[X][X]} (hw : NatDegreeCoeffCondition_4 A' T' w) :
    natAddInProof_3 A T A' T' (addCasesMotive_2 A T A' T' u w) = w := by
  simp only [natAddInProof_3, addCasesMotive_2, Fin.addCases_right]
  exact filterRangeEqP_2 hw

lemma castAddEqV_2 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    addCasesMotive_2 A T A' T' (castAddInProof_5 A T A' T' v) (natAddInProof_3 A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [addCasesMotive_2, castAddInProof_5, natAddInProof_3, filterRangeIdentity_9]

lemma mulIdentity_1062 (c : R) (u w : R[X][X]) :
    c • addCasesMotive_2 A T A' T' u w = addCasesMotive_2 A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [addCasesMotive_2, filterRangeIdentity_3]

lemma valueEqZero_855 : addCasesMotive_2 A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [addCasesMotive_2, filterRangeEqZero]

lemma uIdentity_43 {u w u' w' : R[X][X]} (hu : NatDegreeCoeffCondition_4 A T u) (hw : NatDegreeCoeffCondition_4 A' T' w) (hu' : NatDegreeCoeffCondition_4 A T u')
    (hw' : NatDegreeCoeffCondition_4 A' T' w') (h : addCasesMotive_2 A T A' T' u w = addCasesMotive_2 A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← castAddEqU_2 w hu, h, castAddEqU_2 w' hu'],
    by rw [← natAddEqW_2 u hw, h, natAddEqW_2 u' hw']⟩

lemma castAddInProof_6 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    NatDegreeCoeffCondition_4 A T (castAddInProof_5 A T A' T' v) :=
  monomialInProof_19 _ _ _

lemma natAddInProof_4 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    NatDegreeCoeffCondition_4 A' T' (natAddInProof_3 A T A' T' v) :=
  monomialInProof_19 _ _ _

end Pair

lemma mulVecEqFilterRange (a N : ℕ) (G : R[X][X]) (v : Fin (arithmeticInProof_61 a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (matrixInProof_257 a N G).mulVec v o = filterRange (derivativeInProof_4 G (castAddInProof_5 (N - 1) (a * N) (2 * N) (2 * a * N) v) -
      G * natAddInProof_3 (N - 1) (a * N) (2 * N) (2 * a * N) v) (finProdFinEquivInProof_4 (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)), matrixInProof_257 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [matrixInProof_257, Fin.addCases_left, Fin.addCases_right, castAddInProof_5, natAddInProof_3, monomialInProof_9, sumIdentity_214,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, filterRangeIdentity, filterRangeIdentity_4]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [filterRangeIdentity_3, mul_comm]
  · rw [mul_left_comm G, filterRangeIdentity_2, filterRangeIdentity_2, filterRangeIdentity_3]
    ring

lemma mulVecEqFilterRange_2 (a N : ℕ) (G : R[X][X]) (v : Fin (arithmeticInProof_63 a N) → R)
    (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (matrixInProof_262 a N G).mulVec v o = filterRange (castAddInProof_5 (N - 1) (a * N) (N - 1) (a * N) v * G +
      natAddInProof_3 (N - 1) (a * N) (N - 1) (a * N) v * derivative G) (finProdFinEquivInProof_4 (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)), matrixInProof_262 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [matrixInProof_262, Fin.addCases_left, Fin.addCases_right, castAddInProof_5, natAddInProof_3, monomialInProof_9, Finset.sum_mul,
    mul_assoc, filterRangeIdentity, filterRangeIdentity_4]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [filterRangeIdentity_3, mul_comm]

end Ring

section Field
variable {K : Type} [Field K]

lemma mulIff_62 (G u w : K[X][X]) : DerivativeCondition_2 G u w ↔ derivativeInProof_4 G u = G * w := Iff.rfl

variable {a N : ℕ} {G : K[X][X]}

lemma monoLeOfEq (hG : NatDegreeCoeffCondition_4 N (a * N) G) {u w : K[X][X]} (hu : NatDegreeCoeffCondition_4 (N - 1) (a * N) u)
    (hw : NatDegreeCoeffCondition_4 (2 * N) (2 * a * N) w) : NatDegreeCoeffCondition_4 (3 * N) (3 * a * N) (derivativeInProof_4 G u - G * w) := by
  have hg := hG.derivPowerSeries
  have evalRingHomInProof_6 := hG.valueNonnegUnfold_3
  have hgt := hg.valueNonnegUnfold_3
  have hdu : NatDegreeCoeffCondition_4 (2 * N) (2 * a * N) (derivativeInProof_9 G u) :=
    ((hg.mul hu.valueNonnegUnfold_3).mono (by omega) (le_of_eq (by ring))).intermediateFieldGt
      ((evalRingHomInProof_6.mul hu.derivPowerSeries).mono (by omega) (le_of_eq (by ring)))
  have torsionPoints : NatDegreeCoeffCondition_4 (2 * N) (2 * a * N) (derivativeInProof_9 G (derivative G)) :=
    ((hg.mul hgt).mono (by omega) (le_of_eq (by ring))).intermediateFieldGt
      ((evalRingHomInProof_6.mul hg.derivPowerSeries).mono (by omega) (le_of_eq (by ring)))
  exact (((hg.mul hdu).mono (by omega) (le_of_eq (by ring))).intermediateFieldGt
    ((hu.mul torsionPoints).mono (by omega) (le_of_eq (by ring)))).intermediateFieldGt ((hG.mul hw).mono (by omega) (le_of_eq (by ring)))

lemma derivativeInProof_20 (hG : NatDegreeCoeffCondition_4 N (a * N) G) {x y : K[X][X]} (hx : NatDegreeCoeffCondition_4 (N - 1) (a * N) x)
    (hy : NatDegreeCoeffCondition_4 (N - 1) (a * N) y) : NatDegreeCoeffCondition_4 (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (le_of_eq (by ring))).add
    ((hy.mul hG.derivPowerSeries).mono (by omega) (le_of_eq (by ring)))

lemma mulVecIffCastAdd (hG : NatDegreeCoeffCondition_4 N (a * N) G) (v : Fin (arithmeticInProof_61 a N) → K) :
    (matrixInProof_257 a N G).mulVec v = 0 ↔ DerivativeCondition_2 G (castAddInProof_5 (N - 1) (a * N) (2 * N) (2 * a * N) v)
      (natAddInProof_3 (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  rw [mulIff_62]
  constructor
  · intro h
    rw [← sub_eq_zero]
    have hu := castAddInProof_6 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hw := natAddInProof_4 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hP := monoLeOfEq hG hu hw
    refine pEqZero_24 hP fun o => ?_
    rw [← mulVecEqFilterRange, h, Pi.zero_apply]
  · intro h
    funext o
    rw [mulVecEqFilterRange, sub_eq_zero.mpr h, filterRangeEqZero, Pi.zero_apply]

lemma mulVecIffCastAdd_2 (hG : NatDegreeCoeffCondition_4 N (a * N) G) (v : Fin (arithmeticInProof_63 a N) → K) :
    (matrixInProof_262 a N G).mulVec v = 0 ↔ castAddInProof_5 (N - 1) (a * N) (N - 1) (a * N) v * G +
      natAddInProof_3 (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  constructor
  · intro h
    refine pEqZero_24 (derivativeInProof_20 hG (castAddInProof_6 (A' := N - 1) (T' := a * N) v)
      (natAddInProof_4 (A := N - 1) (T := a * N) v)) fun o => ?_
    rw [← mulVecEqFilterRange_2, h, Pi.zero_apply]
  · intro h
    funext o
    rw [mulVecEqFilterRange_2, h, filterRangeEqZero, Pi.zero_apply]

lemma rankEqN_3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

lemma finrankBound_85 {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) : 2 ≤ Module.finrank K p := by
  have hspImpl : Submodule.span K (Set.range ![x, y]) ≤ p := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h := Submodule.finrank_mono hspImpl
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

lemma oneLeFinrank_5 {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end Field

theorem finiteDimensionalLinearMap : MapRingHomDerivativeCondition := by
  intro a N R _ G K _ φ hN hG
  rw [mapRingHomIdentity_33, mapRingHomIdentity_44]
  have : FiniteDimensional K (Fin (arithmeticInProof_61 a N) → K) := inferInstance
  have : FiniteDimensional K (Fin (arithmeticInProof_63 a N) → K) := inferInstance
  have yEqToCols : ∀ v, v ∈ LinearMap.ker (matrixInProof_257 a N (G.map (mapRingHom φ))).mulVecLin ↔
      DerivativeCondition_2 (G.map (mapRingHom φ)) (castAddInProof_5 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (natAddInProof_3 (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVecIffCastAdd hG]
  have castRingHomIdentity_5 : ∀ v, v ∈ LinearMap.ker (matrixInProof_262 a N (G.map (mapRingHom φ))).mulVecLin ↔
      castAddInProof_5 (N - 1) (a * N) (N - 1) (a * N) v * G.map (mapRingHom φ) +
        natAddInProof_3 (N - 1) (a * N) (N - 1) (a * N) v * derivative (G.map (mapRingHom φ)) = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVecIffCastAdd_2 hG]
  have hMapRingHomRank_2 : (matrixInProof_257 a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (matrixInProof_257 a N (G.map (mapRingHom φ))).mulVecLin) = arithmeticInProof_61 a N :=
    rankEqN_3 _
  have hMapRingHomRank : (matrixInProof_262 a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (matrixInProof_262 a N (G.map (mapRingHom φ))).mulVecLin) = arithmeticInProof_63 a N :=
    rankEqN_3 _
  have hg : NatDegreeCoeffCondition_4 (N - 1) (a * N) (derivative (G.map (mapRingHom φ))) := hG.derivPowerSeries
  have hg0 : (addCasesMotive_2 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
      Fin (arithmeticInProof_61 a N) → K) ∈ LinearMap.ker (matrixInProof_257 a N (G.map (mapRingHom φ))).mulVecLin := by
    refine (yEqToCols _).mpr ?_
    rw [castAddEqU_2 _ hg, natAddEqW_2 _ arithmeticInProof_308, mulIff_62, derivativeEqZero_2, mul_zero]
  refine ⟨fun H => ?_, fun hd u w hu hw hR hNeInProof => ?_, fun H => ?_, fun x y hx hy hxy hNeInProof => ?_⟩
  · have hle : LinearMap.ker (matrixInProof_257 a N (G.map (mapRingHom φ))).mulVecLin ≤
        Submodule.span K {(addCasesMotive_2 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
          Fin (arithmeticInProof_61 a N) → K)} := by
      intro v hvImpl
      rw [yEqToCols] at hvImpl
      obtain ⟨hw0, c, hc⟩ := H _ _ (castAddInProof_6 (A' := 2 * N) (T' := 2 * a * N) v)
        (natAddInProof_4 (A := N - 1) (T := a * N) v) hvImpl
      refine (Submodule.mem_span_singleton (R := K) (M := Fin (arithmeticInProof_61 a N) → K)).mpr ⟨c, ?_⟩
      have e := castAddEqV_2 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← mulIdentity_1062] at e
      exact e
    have hfin : Module.Finite K (Submodule.span K {(addCasesMotive_2 (N - 1) (a * N) (2 * N) (2 * a * N)
        (derivative (G.map (mapRingHom φ))) 0 : Fin (arithmeticInProof_61 a N) → K)}) :=
      FiniteDimensional.finiteDimensional_submodule _
    have h1 := (@Submodule.finrank_mono _ _ _ _ _ _ _ _ hfin hle).trans (finrank_span_le_card _)
    rw [Set.toFinset_singleton, Finset.card_singleton] at h1
    have h1Impl : Module.finrank K (LinearMap.ker (matrixInProof_257 a N (G.map (mapRingHom φ))).mulVecLin) ≤ 1 := h1
    omega
  · have h1 : (addCasesMotive_2 (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (arithmeticInProof_61 a N) → K) ∈
        LinearMap.ker (matrixInProof_257 a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (yEqToCols _).mpr ?_
      rw [castAddEqU_2 _ hu, natAddEqW_2 _ hw]
      exact hR
    have hli : LinearIndependent K ![(addCasesMotive_2 (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (arithmeticInProof_61 a N) → K),
        addCasesMotive_2 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0] := by
      refine linearIndependent_fin2.mpr ⟨?_, fun c hc => ?_⟩
      · intro h0
        exact hd (uIdentity_43 hg arithmeticInProof_308 arithmeticInProof_308 arithmeticInProof_308 (h0.trans valueEqZero_855.symm)).1
      · change c • addCasesMotive_2 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 =
          addCasesMotive_2 (N - 1) (a * N) (2 * N) (2 * a * N) u w at hc
        rw [mulIdentity_1062, mul_zero] at hc
        have huw := uIdentity_43 (hg.polynomialNatAbs c) arithmeticInProof_308 hu hw hc
        rcases hNeInProof with h | h
        · exact h huw.2.symm
        · exact h c huw.1.symm
    have h2 := finrankBound_85 (V := Fin (arithmeticInProof_61 a N) → K) _ h1 hg0 hli
    have h2' : 2 ≤ Module.finrank K (LinearMap.ker (matrixInProof_257 a N (G.map (mapRingHom φ))).mulVecLin) := h2
    omega
  · have hbot : LinearMap.ker (matrixInProof_262 a N (G.map (mapRingHom φ))).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v hvImpl
      rw [castRingHomIdentity_5] at hvImpl
      obtain ⟨hx0, hy0⟩ := H _ _ (castAddInProof_6 (A' := N - 1) (T' := a * N) v)
        (natAddInProof_4 (A := N - 1) (T := a * N) v) hvImpl
      have hv' := castAddEqV_2 (A := N - 1) (T := a * N) (A' := N - 1) (T' := a * N) v
      rw [hx0, hy0, valueEqZero_855] at hv'
      exact (Submodule.mem_bot K).mpr hv'.symm
    rw [hbot, finrank_bot] at hMapRingHomRank
    omega
  · have hvImpl : (addCasesMotive_2 (N - 1) (a * N) (N - 1) (a * N) x y : Fin (arithmeticInProof_63 a N) → K) ∈
        LinearMap.ker (matrixInProof_262 a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (castRingHomIdentity_5 _).mpr ?_
      rw [castAddEqU_2 _ hx, natAddEqW_2 _ hy]
      exact hxy
    have hv0Impl : (addCasesMotive_2 (N - 1) (a * N) (N - 1) (a * N) x y : Fin (arithmeticInProof_63 a N) → K) ≠ 0 := by
      intro h0
      have hxy0 := uIdentity_43 hx hy arithmeticInProof_308 arithmeticInProof_308 (h0.trans valueEqZero_855.symm)
      rcases hNeInProof with h | h
      · exact h hxy0.1
      · exact h hxy0.2
    have h1 := oneLeFinrank_5 (V := Fin (arithmeticInProof_63 a N) → K) _ hvImpl hv0Impl
    have h1Impl : 1 ≤ Module.finrank K (LinearMap.ker (matrixInProof_262 a N (G.map (mapRingHom φ))).mulVecLin) := h1
    omega

end Arithmetic.D
