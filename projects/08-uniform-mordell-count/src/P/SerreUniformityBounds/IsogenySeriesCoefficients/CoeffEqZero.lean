module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.Corollaries

@[expose] public section

namespace Corollaries

open PowerSeries

private def IntermediateFieldFiniteDimensional (p : (Polynomial ℚ)⟦X⟧) (e : ℤ) : Prop :=
  ∀ m i : ℕ, (m : ℤ) + e < i → (coeff m p).coeff i = 0

private lemma IntermediateFieldFiniteDimensional.mono {p : (Polynomial ℚ)⟦X⟧} {e f : ℤ} (hp : IntermediateFieldFiniteDimensional p e) (h : e ≤ f) :
    IntermediateFieldFiniteDimensional p f :=
  fun m i hi => hp m i (by omega)

private lemma IntermediateFieldFiniteDimensional.add {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : IntermediateFieldFiniteDimensional p e) (hq : IntermediateFieldFiniteDimensional q e) :
    IntermediateFieldFiniteDimensional (p + q) e := by
  intro m i hi
  rw [map_add, Polynomial.coeff_add, hp m i hi, hq m i hi, add_zero]

private lemma IntermediateFieldFiniteDimensional.intermediateFieldGt {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : IntermediateFieldFiniteDimensional p e) (hq : IntermediateFieldFiniteDimensional q e) :
    IntermediateFieldFiniteDimensional (p - q) e := by
  intro m i hi
  rw [map_sub, Polynomial.coeff_sub, hp m i hi, hq m i hi, sub_zero]

private lemma IntermediateFieldFiniteDimensional.mul {p q : (Polynomial ℚ)⟦X⟧} {e f g : ℤ} (hp : IntermediateFieldFiniteDimensional p e) (hq : IntermediateFieldFiniteDimensional q f)
    (h : e + f ≤ g) : IntermediateFieldFiniteDimensional (p * q) g := by
  intro m i hi
  rw [coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
  by_cases h1 : (x.1 : ℤ) + e < y.1
  · rw [hp _ _ h1, zero_mul]
  · rw [hq x.2 y.2 (by omega), mul_zero]

private lemma IntermediateFieldFiniteDimensional.ackMembership : IntermediateFieldFiniteDimensional 1 0 := by
  intro m i hi
  rw [coeff_one]
  split_ifs
  · exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma IntermediateFieldFiniteDimensional.pow {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : IntermediateFieldFiniteDimensional p e) (n : ℕ) {g : ℤ}
    (h : (n : ℤ) * e ≤ g) : IntermediateFieldFiniteDimensional (p ^ n) g := by
  induction n generalizing g with
  | zero => exact IntermediateFieldFiniteDimensional.ackMembership.mono (by simpa using h)
  | succ n ih =>
    rw [pow_succ]
    exact (ih le_rfl).mul hp (by push_cast at h ⊢; linarith)

private lemma IntermediateFieldFiniteDimensional.polynomialInProof_112 (q : ℚ) : IntermediateFieldFiniteDimensional (C (Polynomial.C q)) 0 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_C, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma IntermediateFieldFiniteDimensional.polynomialInProof_82 : IntermediateFieldFiniteDimensional (C (Polynomial.X : Polynomial ℚ)) 1 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_X, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma IntermediateFieldFiniteDimensional.X : IntermediateFieldFiniteDimensional (X : (Polynomial ℚ)⟦X⟧) (-1) := by
  intro m i hi
  rw [coeff_X]
  split_ifs with hm
  · subst hm
    exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma IntermediateFieldFiniteDimensional.derivPowerSeries {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : IntermediateFieldFiniteDimensional p e) :
    IntermediateFieldFiniteDimensional (d⁄dX p) (e + 1) := by
  intro m i hi
  rw [coeff_derivative]
  have hc : ((m : Polynomial ℚ) + 1) = Polynomial.C ((m : ℚ) + 1) := by simp
  rw [hc, Polynomial.coeff_mul_C, hp (m + 1) i (by push_cast; omega), zero_mul]

private lemma IntermediateFieldFiniteDimensional.ofNatGt (k : ℕ) [k.AtLeastTwo] :
    IntermediateFieldFiniteDimensional (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) 0 := by
  have h : (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) = C (Polynomial.C (OfNat.ofNat k : ℚ)) := by
    rw [map_ofNat Polynomial.C k, map_ofNat C k]
  rw [h]
  exact IntermediateFieldFiniteDimensional.polynomialInProof_112 _

theorem coeffEqZero_43 {s r₁ r₀ : ℚ} {ψ : (Polynomial ℚ)⟦X⟧}
    (hψ : ∀ m i, m ≤ i → (coeff m ψ).coeff i = 0) :
    ∀ m i, m ≤ i + 1 → (coeff m (corollariesInProof_134 (Polynomial.C s) (Polynomial.C r₁)
      (Polynomial.C r₀) Polynomial.X ψ)).coeff i = 0 := by
  have h0 : IntermediateFieldFiniteDimensional ψ (-1) := fun m i hi => hψ m i (by omega)
  have h1 := h0.derivPowerSeries
  have h2 := h1.derivPowerSeries
  have h3 := h2.derivPowerSeries
  have hXs : IntermediateFieldFiniteDimensional (X + C (Polynomial.C s)) 0 :=
    (IntermediateFieldFiniteDimensional.X.mono (by norm_num)).add (IntermediateFieldFiniteDimensional.polynomialInProof_112 s)
  have hB : IntermediateFieldFiniteDimensional (X ^ 2 * (X + C (Polynomial.C s)) ^ 2) (-2) :=
    (IntermediateFieldFiniteDimensional.X.pow 2 le_rfl).mul (hXs.pow 2 le_rfl) (by norm_num)
  have hu : IntermediateFieldFiniteDimensional (C Polynomial.X * ψ) 0 := IntermediateFieldFiniteDimensional.polynomialInProof_82.mul h0 (by norm_num)
  have hY : IntermediateFieldFiniteDimensional (ψ ^ 2 * (C Polynomial.X * ψ + C (Polynomial.C s)) ^ 2) (-2) :=
    (h0.pow 2 le_rfl).mul ((hu.add (IntermediateFieldFiniteDimensional.polynomialInProof_112 s)).pow 2 le_rfl) (by norm_num)
  have hA : IntermediateFieldFiniteDimensional (2 * d⁄dX ψ * d⁄dX (d⁄dX (d⁄dX ψ)) - 3 * d⁄dX (d⁄dX ψ) ^ 2) 2 :=
    ((((IntermediateFieldFiniteDimensional.ofNatGt 2).mul h1 (g := 0) (by norm_num)).mul h3 (by norm_num))).intermediateFieldGt
      ((IntermediateFieldFiniteDimensional.ofNatGt 3).mul (h2.pow 2 le_rfl) (by norm_num))
  have hR : IntermediateFieldFiniteDimensional ((C Polynomial.X * ψ) ^ 2 + C (Polynomial.C r₁) * (C Polynomial.X * ψ) +
      C (Polynomial.C r₀)) 0 :=
    ((hu.pow 2 (g := 0) (by norm_num)).add
      ((IntermediateFieldFiniteDimensional.polynomialInProof_112 r₁).mul hu (g := 0) (by norm_num))).add (IntermediateFieldFiniteDimensional.polynomialInProof_112 r₀)
  have hR' : IntermediateFieldFiniteDimensional (X ^ 2 + C (Polynomial.C r₁) * X + C (Polynomial.C r₀)) 0 :=
    (((IntermediateFieldFiniteDimensional.X.pow 2 (g := 0) (by norm_num)).add
      ((IntermediateFieldFiniteDimensional.polynomialInProof_112 r₁).mul IntermediateFieldFiniteDimensional.X (g := 0) (by norm_num))).add
      (IntermediateFieldFiniteDimensional.polynomialInProof_112 r₀))
  have hD : IntermediateFieldFiniteDimensional (corollariesInProof_134 (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X ψ) (-2) := by
    unfold corollariesInProof_134
    refine ((hA.mul hB (g := 0) (by norm_num)).mul hY (g := -2) (by norm_num)).add
      (((h1.pow 4 (g := 0) (by norm_num)).mul hR (g := 0) (by norm_num)).mul hB
        (by norm_num)) |>.intermediateFieldGt ?_
    exact ((h1.pow 2 (g := 0) (by norm_num)).mul hR' (g := 0) (by norm_num)).mul hY
      (by norm_num)
  intro m i hi
  exact hD m i (by omega)

end Corollaries
