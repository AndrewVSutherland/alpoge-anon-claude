module
public import P.ArithmeticVariants.GrowthSteps.Regular
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.UniformlyEncardCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.V.UltrafilterLogDerivatives (elimPadicNorm)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}


variable {τ K : Type} [Field K] {w : τ → K}

theorem quotOfSize {g g' : ℕ} {x : K} (h : g ≤ g') (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hx
  exact ⟨a, b, MvPolynomialBoundedDegreeCondition.boundedDegree h ha, MvPolynomialBoundedDegreeCondition.boundedDegree h hb, hb0Impl, hab⟩

theorem boundedDegreeMvPolynomial_35 (g : ℕ) : Bounded g (1 : MvPolynomial τ ℤ) := by
  have := MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  simpa using this

theorem quotOfSizeAeval {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded g P) : QuotOfSize g w (aeval w P) :=
  ⟨P, 1, hP, boundedDegreeMvPolynomial_35 g, by simp, by simp⟩

theorem quotOfSize_14 (i : τ) : QuotOfSize 1 w (w i) := by
  simpa using quotOfSizeAeval (w := w) (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial i)

theorem quotOfSize_5 (g : ℕ) : QuotOfSize g w (0 : K) := by
  simpa using quotOfSizeAeval (w := w) (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 (σ := τ) g)

theorem quotOfSize_4 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g') w (x * y) := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hAlgebraMapNeMapNeZero, hab'⟩ := hy
  refine ⟨a * a', b * b', MvPolynomialBoundedDegreeCondition.boundedDegree_3 ha ha', MvPolynomialBoundedDegreeCondition.boundedDegree_3 hb hb', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hb0Impl hAlgebraMapNeMapNeZero
  · rw [map_mul, map_mul, ← hab, ← hab']; ring

theorem quotOfSize_17 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hAlgebraMapNeMapNeZero, hab'⟩ := hy
  have h1 := MvPolynomialBoundedDegreeCondition.boundedDegree_3 ha hb'
  have h2 := MvPolynomialBoundedDegreeCondition.boundedDegree_3 ha' hb
  rw [add_comm g' g] at h2
  refine ⟨a * b' + a' * b, b * b', MvPolynomialBoundedDegreeCondition.boundedDegree_6 h1 h2,
    MvPolynomialBoundedDegreeCondition.boundedDegree (Nat.le_succ _) (MvPolynomialBoundedDegreeCondition.boundedDegree_3 hb hb'), ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hb0Impl hAlgebraMapNeMapNeZero
  · rw [map_mul, map_add, map_mul, map_mul, ← hab, ← hab']; ring

theorem quotOfSize_18 {g : ℕ} {x : K} (hx : QuotOfSize g w x) : QuotOfSize g w (-x) := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hx
  exact ⟨-a, b, MvPolynomialBoundedDegreeCondition.boundedDegree_5 ha, hb, hb0Impl, by rw [map_neg, ← hab]; ring⟩

theorem quotOfSize_3 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g' + 1) w (x - y) := by
  simpa [sub_eq_add_neg] using quotOfSize_17 hx (quotOfSize_18 hy)

theorem quotOfSize_2 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) (hy0 : y ≠ 0) :
    QuotOfSize (g + g') w (x / y) := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hAlgebraMapNeMapNeZero, hab'⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero hAlgebraMapNeMapNeZero hy0
  refine ⟨a * b', b * a', MvPolynomialBoundedDegreeCondition.boundedDegree_3 ha hb', MvPolynomialBoundedDegreeCondition.boundedDegree_3 hb ha', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hb0Impl ha0
  · rw [map_mul, map_mul, ← hab, ← hab']; field_simp

theorem quotOfSize_12 {g : ℕ} {x : K} (hx : QuotOfSize g w x) (k : ℕ) : QuotOfSize (k * g) w (x ^ k) := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hx
  refine ⟨a ^ k, b ^ k, MvPolynomialBoundedDegreeCondition.boundedDegree_4 ha k, MvPolynomialBoundedDegreeCondition.boundedDegree_4 hb k, ?_, ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ hb0Impl
  · rw [map_pow, map_pow, ← hab]; ring

theorem quotOfSizeCard_2 {ι : Type} {g : ℕ} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, QuotOfSize g w (f i)) :
    QuotOfSize (S.card * (g + 1)) w (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using quotOfSize_5 (w := w) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine quotOfSize (le_of_eq (by ring)) (quotOfSize_17 (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem arithmeticEqAeval {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ)
    (hφ : w ∘ φ = Sum.elim c t) (Q : MvPolynomial (γ' ⊕ ι) ℤ) : Arithmetic.V.derivationInProof_2 c t Q = aeval w (rename φ Q) := by
  rw [aeval_rename, hφ]
  simp [Arithmetic.V.derivationInProof_2, aeval_def, algebraMap_int_eq]

theorem quotOfSizeArithmetic_2 {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {Q : MvPolynomial (γ' ⊕ ι) ℤ} (hQ : Bounded m Q) : QuotOfSize m w (Arithmetic.V.derivationInProof_2 c t Q) := by
  rw [arithmeticEqAeval c t φ hφ]
  exact quotOfSizeAeval (MvPolynomialBoundedDegreeCondition.boundedDegreeRename hQ φ)

theorem quotOfSizeArithmetic {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {ϑ : K} (hValuePos_4 : QuotOfSize m w ϑ) {P : Polynomial (MvPolynomial (γ' ⊕ ι) ℤ)} (hP : NatDegreeBoundedDegreeCondition m P) :
    QuotOfSize ((m + 1) ^ 3) w (Arithmetic.V.evalDerivation c t ϑ P) := by
  unfold Arithmetic.V.evalDerivation
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP.1)]
  refine quotOfSize ?_ (quotOfSizeCard_2 (g := m + m * m) _ _ fun i hi => ?_)
  · rw [Finset.card_range]
    have : m + m * m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    calc (m + 1) * (m + m * m + 1) ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (m + 1) ^ 3 := by ring
  · have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact quotOfSize (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _)
      (quotOfSize_4 (quotOfSizeArithmetic_2 c t φ hφ (hP.2 i)) (quotOfSize_12 hValuePos_4 i))

theorem polynomialDerivative {ι : Type} {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)} (hP : NatDegreeBoundedDegreeCondition m P) :
    NatDegreeBoundedDegreeCondition (2 * m) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := hP.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hn : n + 1 ≤ m
  · have hC : ((n : MvPolynomial ι ℤ) + 1) = C ((n : ℤ) + 1) := by simp
    rw [hC, two_mul]
    refine MvPolynomialBoundedDegreeCondition.boundedDegree_3 (hP.2 _) (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 ?_)
    have : n + 1 < 2 ^ m := lt_of_le_of_lt hn Nat.lt_two_pow_self
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), zero_mul]
    exact MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _

theorem sumEqPderiv {ι : Type} (k : ι) (P : Polynomial (MvPolynomial ι ℤ)) (j : ℕ) :
    (P.sum fun n b => Polynomial.monomial n (pderiv k b)).coeff j = pderiv k (P.coeff j) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem sumGtPolynomial {ι : Type} (k : ι) {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (hP : NatDegreeBoundedDegreeCondition m P) : NatDegreeBoundedDegreeCondition (2 * m) (P.sum fun n b => Polynomial.monomial n (pderiv k b)) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [sumEqPderiv, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), map_zero]
  · rw [sumEqPderiv]
    exact MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_5 (hP.2 j) k

omit [Fintype σ] [DecidableEq σ] in
theorem quotOfSizeCard_11 (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ ⊕ Fin s → K)
    (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t) {g₀ : ℕ} (hz : ∀ k, QuotOfSize 1 w (z k))
    (hValuePos_4 : QuotOfSize g₀ w ϑ) {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : NatDegreeBoundedDegreeCondition g₀ f)
    (hW : NatDegreeBoundedDegreeCondition g₀ 𝒮.W) (hPolynomialGtAlgebraMap : Arithmetic.V.evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) :
    QuotOfSize (2 * ((card γ + s) * ((2 * g₀ + 1) ^ 3 + 2)) + 2 * (2 * g₀ + 1) ^ 3 + 1) w
      (𝒮.valuationIdentity_5 c t ϑ z f) := by
  set H := (2 * g₀ + 1) ^ 3 with hH
  have hNNRealIdentity_4 : QuotOfSize (2 * g₀) w ϑ := quotOfSize (by omega) hValuePos_4
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), NatDegreeBoundedDegreeCondition g₀ h →
      QuotOfSize ((card γ + s) * (H + 2)) w
        (∑ k, z k * Arithmetic.V.evalDerivation c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))) := by
    intro h hh
    have := quotOfSizeCard_2 (g := 1 + H) Finset.univ _ fun k _ =>
      quotOfSize_4 (hz k) (quotOfSizeArithmetic c t φ hφ hNNRealIdentity_4 (sumGtPolynomial k hh))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    exact quotOfSize (le_of_eq (by ring)) this
  have hE : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), NatDegreeBoundedDegreeCondition g₀ h →
      QuotOfSize H w (Arithmetic.V.evalDerivation c t ϑ (Polynomial.derivative h)) := fun h hh =>
    quotOfSizeArithmetic c t φ hφ hNNRealIdentity_4 (polynomialDerivative hh)
  have key := quotOfSize_3 (hd f hf) (quotOfSize_2 (quotOfSize_4 (hE f hf) (hd _ hW)) (hE _ hW) hPolynomialGtAlgebraMap)
  exact quotOfSize (le_of_eq (by ring)) key

omit [Fintype σ] [DecidableEq σ] in
theorem quotOfSizeCard_10 {τ : Type} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ)
    (z : γ → ℚ) (l : σ ⊕ Fin r) (w : τ → ℚ) (g₀ : ℕ) (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t)
    (ζ : γ → τ) (hζ : w ∘ ζ = z) (i : τ) (hW : NatDegreeBoundedDegreeCondition g₀ 𝒮.W) (hB : NatDegreeBoundedDegreeCondition g₀ 𝒮.B)
    (hA : NatDegreeBoundedDegreeCondition g₀ (𝒮.A l)) (hValuePos_4 : QuotOfSize g₀ w ϑ) (hreg : 𝒮.RegularImpl c t ϑ) :
    QuotOfSize (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z 0) l) := by
  have hz : ∀ k, QuotOfSize 1 w (Sum.elim z (0 : Fin s → ℚ) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using quotOfSize_14 (w := w) (ζ k)
    · exact quotOfSize_5 1
  have hcoord := hreg.2.2 l
  unfold FieldCharZeroCharZeroData.coordImpl at hcoord
  have hA0Impl : Arithmetic.V.evalDerivation c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at hcoord; exact hcoord rfl
  have hB0 : Arithmetic.V.evalDerivation c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at hcoord; exact hcoord rfl
  have hEAImpl := quotOfSize (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quotOfSizeArithmetic c t φ hφ hValuePos_4 hA)
  have algebraMapInProof_155 := quotOfSize (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quotOfSizeArithmetic c t φ hφ hValuePos_4 hB)
  have hsA := quotOfSizeCard_11 𝒮 c t ϑ _ φ hφ hz hValuePos_4 hA hW hreg.2.1
  have hsB := quotOfSizeCard_11 𝒮 c t ϑ _ φ hφ hz hValuePos_4 hB hW hreg.2.1
  have key := quotOfSize_4 (quotOfSize_14 (w := w) i)
    (quotOfSize_3 (quotOfSize_2 hsA hEAImpl hA0Impl) (quotOfSize_2 hsB algebraMapInProof_155 hB0))
  refine quotOfSize ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.UniformlyEncardCondition_2
