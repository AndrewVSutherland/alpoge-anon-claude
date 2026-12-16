module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Shift

@[expose] public section

noncomputable section

namespace Arithmetic.V.GrowthSteps

open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

section Weight

variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)

private def SupportFinsuppCondition_2 (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a

private lemma mvPolynomialInProof_413 (n : ℕ) : SupportFinsuppCondition_2 wt n (0 : MvPolynomial σ S) := by
  simp [SupportFinsuppCondition_2]

private lemma memUnionSupportAdd_2 {n : ℕ} {P Q : MvPolynomial σ S} (hP : SupportFinsuppCondition_2 wt n P)
    (hQ : SupportFinsuppCondition_2 wt n Q) : SupportFinsuppCondition_2 wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma arithmeticInProof_173 {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : SupportFinsuppCondition_2 wt n' P) : SupportFinsuppCondition_2 wt n P :=
  fun a ha => h.trans (hP a ha)

private lemma memAddSupportMul_2 {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : SupportFinsuppCondition_2 wt n P)
    (hQ : SupportFinsuppCondition_2 wt n' Q) : SupportFinsuppCondition_2 wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma sumMembership_34 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, SupportFinsuppCondition_2 wt n (f i)) : SupportFinsuppCondition_2 wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolynomialInProof_413 wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact memUnionSupportAdd_2 wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma memSupportIff {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : SupportFinsuppCondition_2 wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge

private lemma weightedHomogeneousComponentEqZero {n : ℕ} {P : MvPolynomial σ S} (h : SupportFinsuppCondition_2 wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra hNeInProof
      have := h d (mem_support_iff.2 hNeInProof)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]

private def PrimeAlgebraicNumbersPadicAlgClMul (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ SupportFinsuppCondition_2 wt (n + 1) (P - Q)

private lemma PrimeAlgebraicNumbersPadicAlgClMul.aevalEqZero_3 {n : ℕ} {P Q : MvPolynomial σ S} (h : PrimeAlgebraicNumbersPadicAlgClMul wt n P Q) :
    SupportFinsuppCondition_2 wt n P := by
  have := memUnionSupportAdd_2 wt (memSupportIff wt h.1) (arithmeticInProof_173 wt n.le_succ h.2)
  simpa using this

private lemma PrimeAlgebraicNumbersPadicAlgClMul.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : PrimeAlgebraicNumbersPadicAlgClMul wt n P Q)
    (h' : PrimeAlgebraicNumbersPadicAlgClMul wt n' P' Q') : PrimeAlgebraicNumbersPadicAlgClMul wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine memUnionSupportAdd_2 wt ?_ ?_
  · exact arithmeticInProof_173 wt (by omega) (memAddSupportMul_2 wt h.2 (h'.aevalEqZero_3 wt))
  · exact arithmeticInProof_173 wt (by omega) (memAddSupportMul_2 wt (memSupportIff wt h.1) h'.2)

private lemma PrimeAlgebraicNumbersPadicAlgClMul.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : PrimeAlgebraicNumbersPadicAlgClMul wt n P Q) (k : ℕ) :
    PrimeAlgebraicNumbersPadicAlgClMul wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact mvPolynomialInProof_413 wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (maxAbsoluteValue : τ → ℕ)

private lemma finsuppWeight_12 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgebraicNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    PrimeAlgebraicNumbersPadicAlgClMul maxAbsoluteValue (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C maxAbsoluteValue c, by rw [sub_self]; exact mvPolynomialInProof_413 maxAbsoluteValue _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow maxAbsoluteValue k).mul maxAbsoluteValue ih

private lemma monomialEqWeightedHomogeneous (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgebraicNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    SupportFinsuppCondition_2 maxAbsoluteValue n (f (monomial a c)) ∧ weightedHomogeneousComponent maxAbsoluteValue n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := finsuppWeight_12 wt maxAbsoluteValue f g hX a c
  refine ⟨arithmeticInProof_173 maxAbsoluteValue ha (hc.aevalEqZero_3 maxAbsoluteValue), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, weightedHomogeneousComponentEqZero maxAbsoluteValue hc.2,
      add_zero]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact weightedHomogeneousComponentEqZero maxAbsoluteValue (arithmeticInProof_173 maxAbsoluteValue h (hc.aevalEqZero_3 maxAbsoluteValue))

private lemma weightedHomogeneousComponentInProof (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgebraicNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : SupportFinsuppCondition_2 wt n P) :
    SupportFinsuppCondition_2 maxAbsoluteValue n (f P) ∧
      weightedHomogeneousComponent maxAbsoluteValue n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨sumMembership_34 maxAbsoluteValue _ _ fun a ha => (monomialEqWeightedHomogeneous wt maxAbsoluteValue f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (monomialEqWeightedHomogeneous wt maxAbsoluteValue f g hX a _ (hP a ha)).2⟩

end Weight

private lemma coeffIdentity_34 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

private lemma wittVectorEqCoeff_20 {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : Pt p ι S) (x' : Pt p ι (idealMvPowerSeries S fun _ : κ => m + 1))
    (φ : idealMvPowerSeries S (fun _ : ι => m + 1) →+* idealMvPowerSeries S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (hXv : ∀ v : elimInr (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + aevalIdentity p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine coeffIdentity_34 (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact hXv ⟨(l, i), hi⟩

theorem aevalWittVector : PrimeShiftCondition := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ hlinImpl
  let φ : idealMvPowerSeries S (fun _ : ι => m + 1) →ₐ[S] idealMvPowerSeries S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have logHeightLeFinrank : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, subfieldIdentity]
    unfold ev
    congr 2
    funext v
    exact (wittVectorEqCoeff_20 x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : elimInr (fun _ : ι => m + 1),
      PrimeAlgebraicNumbersPadicAlgClMul (fun v : elimInr (fun _ : κ => m + 1) => depInProof_2 p m v.1.2) (depInProof_2 p m v.1.2)
        (φ (X v)) (natDegreeNeEval p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [natDegreeNeEval, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : elimInr (fun _ : κ => m + 1) => depInProof_2 p m v.1.2)
          _).C_mul _
    · change HermiteCondition p m (depInProof_2 p m v.1.2 + 1) (φ (X v) - natDegreeNeEval p m J (X v))
      simpa [φ, aeval_X] using hlinImpl v
  rw [logHeightLeFinrank]
  exact weightedHomogeneousComponentInProof (fun v : elimInr (fun _ : ι => m + 1) => depInProof_2 p m v.1.2) _ φ (natDegreeNeEval p m J)
    hX hQ

end Arithmetic.V.GrowthSteps
