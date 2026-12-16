module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.CorollariesCondition

@[expose] public section

namespace Corollaries

open PowerSeries

private def corollariesInProof_453 (N : ℕ) (e : ℤ) : ℤ :=
  if e ≤ 0 then 100 * e else if e ≤ (N : ℤ) - 2 then 100 * e - 50 else 100 * e - 100

private lemma unfoldLe_13 (N : ℕ) {a b : ℤ} (h : a ≤ b) :
    corollariesInProof_453 N a ≤ corollariesInProof_453 N b := by
  unfold corollariesInProof_453; split_ifs <;> omega

private lemma addBound_527 (N : ℕ) (a b : ℤ) :
    corollariesInProof_453 N a + corollariesInProof_453 N b ≤ corollariesInProof_453 N (a + b) := by
  unfold corollariesInProof_453; split_ifs <;> omega

private def CoeffCondition_27 (H N M : ℕ) (d c : ℤ) (A : (Polynomial ℚ)⟦X⟧) : Prop :=
  ∀ n ≤ M, PolynomialCastRingHomCondition H (corollariesInProof_453 N ((n : ℤ) - d) + c) (coeff n A)

private noncomputable def polynomialInProof_77 (k : ℤ) : (Polynomial ℚ)⟦X⟧ :=
  C (Polynomial.C (k : ℚ))

section IntermediateFieldCharZeroFgTopIff

variable {H N M : ℕ} (hW : PolynomialNatAbsCondition) (hH : 2 ≤ H)
include hW hH

private lemma CoeffCondition_27.mono {d d' c c' : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (h : CoeffCondition_27 H N M d c A) (hd : d' ≤ d) (hc : c ≤ c') :
    CoeffCondition_27 H N M d' c' A := by
  obtain ⟨hmono, -⟩ := hW H hH
  intro n hn
  refine hmono _ _ _ ?_ (h n hn)
  have := unfoldLe_13 N (show (n : ℤ) - d ≤ n - d' by omega)
  omega

private lemma CoeffCondition_27.mul (hM : M + 1 ≤ H) {d d' c c' : ℤ}
    {A B : (Polynomial ℚ)⟦X⟧} (hA : CoeffCondition_27 H N M d c A)
    (hB : CoeffCondition_27 H N M d' c' B) :
    CoeffCondition_27 H N M (d + d') (c + c' + 1) (A * B) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, matInProof_7, -⟩ := hW H hH
  intro k hk
  have := matInProof_7 A B (fun i => corollariesInProof_453 N ((i : ℤ) - d) + c)
    (fun j => corollariesInProof_453 N ((j : ℤ) - d') + c')
    (fun k => corollariesInProof_453 N ((k : ℤ) - (d + d')) + (c + c')) M hM hA hB
    (fun i j _ => by
      have e : (((i + j : ℕ) : ℤ) - (d + d')) = ((i : ℤ) - d) + ((j : ℤ) - d') := by
        push_cast; ring
      simp only [e]
      have := addBound_527 N ((i : ℤ) - d) ((j : ℤ) - d')
      omega) k hk
  simpa only [add_assoc] using this

private lemma CoeffCondition_27.add {dA dBImpl isAdicCompleteIdeal_2 cBImpl : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : CoeffCondition_27 H N M dA isAdicCompleteIdeal_2 A) (hB : CoeffCondition_27 H N M dBImpl cBImpl B)
    (hdA : d ≤ dA) (hdB : d ≤ dBImpl) (hCNotMemAdjoin : isAdicCompleteIdeal_2 ≤ c) (hCBound_2 : cBImpl ≤ c) :
    CoeffCondition_27 H N M d (c + 1) (A + B) := by
  have hA' := hA.mono hW hH hdA hCNotMemAdjoin
  have hB' := hB.mono hW hH hdB hCBound_2
  obtain ⟨-, -, -, -, -, haddImpl, -⟩ := hW H hH
  intro n hn
  rw [map_add, ← add_assoc]
  exact haddImpl _ _ _ (hA' n hn) (hB' n hn)

private lemma CoeffCondition_27.intermediateFieldGt {dA dBImpl isAdicCompleteIdeal_2 cBImpl : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : CoeffCondition_27 H N M dA isAdicCompleteIdeal_2 A) (hB : CoeffCondition_27 H N M dBImpl cBImpl B)
    (hdA : d ≤ dA) (hdB : d ≤ dBImpl) (hCNotMemAdjoin : isAdicCompleteIdeal_2 ≤ c) (hCBound_2 : cBImpl ≤ c) :
    CoeffCondition_27 H N M d (c + 1) (A - B) := by
  have hA' := hA.mono hW hH hdA hCNotMemAdjoin
  have hB' := hB.mono hW hH hdB hCBound_2
  obtain ⟨-, -, -, -, -, haddImpl, hneg, -⟩ := hW H hH
  intro n hn
  rw [map_sub, sub_eq_add_neg, ← add_assoc]
  exact haddImpl _ _ _ (hA' n hn) (hneg _ _ (hB' n hn))

private lemma CoeffCondition_27.polynomialInProof_77 {k : ℤ} (hk : k.natAbs ≤ H) :
    CoeffCondition_27 H N M 0 1 (polynomialInProof_77 k) := by
  obtain ⟨-, hzeroImpl, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [Corollaries.polynomialInProof_77, coeff_C]
  split_ifs with h
  · subst h
    simpa [corollariesInProof_453] using hconst k hk
  · exact hzeroImpl _

private lemma CoeffCondition_27.X : CoeffCondition_27 H N M 1 1 (X : (Polynomial ℚ)⟦X⟧) := by
  obtain ⟨-, hzeroImpl, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [coeff_X]
  split_ifs with h
  · subst h
    simpa [corollariesInProof_453] using hconst 1 (by omega)
  · exact hzeroImpl _

private lemma CoeffCondition_27.derivPowerSeries {d c : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (hA : CoeffCondition_27 H N M d c A) (hvImpl : ∀ n, N ≤ n → coeff n A = 0) (hNM : N ≤ M)
    (hNsubH : N ≤ H) :
    CoeffCondition_27 H N M (d - 1) (c + 1) (derivative A) := by
  obtain ⟨-, hzeroImpl, -, -, -, -, -, hMulLeMulOfNonnegLeftIdentity_15, -⟩ := hW H hH
  intro n hn
  rw [coeff_derivative]
  by_cases h : N ≤ n + 1
  · rw [hvImpl _ h, zero_mul]
    exact hzeroImpl _
  · have hb := hMulLeMulOfNonnegLeftIdentity_15 _ ((n + 1 : ℕ) : ℤ) _ (by rw [Int.natAbs_natCast]; omega)
      (hA (n + 1) (by omega))
    have e : (((n + 1 : ℕ) : ℤ) - d) = ((n : ℤ) - (d - 1)) := by push_cast; ring
    rw [e] at hb
    rw [← add_assoc]
    convert hb using 1
    rw [mul_comm]
    congr 1
    simp

end IntermediateFieldCharZeroFgTopIff

private lemma coeffEqZero_114 {N : ℕ} {A : (Polynomial ℚ)⟦X⟧}
    (hvImpl : ∀ n, N ≤ n → coeff n A = 0) : ∀ n, N ≤ n → coeff n (derivative A) = 0 := by
  intro n hn
  rw [coeff_derivative, hvImpl (n + 1) (by omega), zero_mul]

private lemma derivativeEqPolynomial_2 (j₀ a b g : ℤ)
    (hj : (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
      (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296)) (ψ : (Polynomial ℚ)⟦X⟧) :
    derivativeInProof_7 (j₀ : Polynomial ℚ) ψ =
      (polynomialInProof_77 2 * (derivative ψ * derivative (derivative (derivative ψ))) -
          polynomialInProof_77 3 * (derivative (derivative ψ) * derivative (derivative ψ))) *
          ((X * (polynomialInProof_77 a + X)) * (X * (polynomialInProof_77 a + X))) *
          ((ψ * (polynomialInProof_77 a + ψ)) * (ψ * (polynomialInProof_77 a + ψ))) +
        derivative ψ * derivative ψ * (derivative ψ * derivative ψ) *
          (polynomialInProof_77 1728 * polynomialInProof_77 g + polynomialInProof_77 b * ψ + ψ * ψ) *
          ((X * (polynomialInProof_77 a + X)) * (X * (polynomialInProof_77 a + X))) -
        derivative ψ * derivative ψ *
          (polynomialInProof_77 1728 * polynomialInProof_77 g + polynomialInProof_77 b * X + X * X) *
          ((ψ * (polynomialInProof_77 a + ψ)) * (ψ * (polynomialInProof_77 a + ψ))) := by
  rcases hj with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [derivativeInProof_7, polynomialInProof_77] <;> push_cast <;>
    simp only [map_ofNat, map_neg, map_zero, zero_add] <;> ring

theorem hNsubHHmono : CorollariesCondition_407 := by
  intro hW H N j₀ φ hj hN hH hNsubH h0 h1 hk
  have hH2 : 2 ≤ H := by omega
  obtain ⟨hmono, hzeroImpl, eqnsInProof_3, -⟩ := hW H hH2
  set ψ : (Polynomial ℚ)⟦X⟧ := (trunc N φ : (Polynomial ℚ)⟦X⟧) with hDerivativeEqPow
  have hvImpl : ∀ n, N ≤ n → coeff n ψ = 0 := by
    intro n hn
    rw [hDerivativeEqPow, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · omega
    · rfl
  have hψ : CoeffCondition_27 H N (N + 1) 1 0 ψ := by
    intro n hn
    rw [hDerivativeEqPow, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hnN
    · rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h2
      · rw [coeff_zero_eq_constantCoeff_apply, h0]
        exact hzeroImpl _
      · rw [h1]
        simpa [corollariesInProof_453] using eqnsInProof_3
      · have := hk n h2 hnN
        convert this using 2
        unfold corollariesInProof_453
        split_ifs <;> omega
    · exact hzeroImpl _
  have hM : N + 1 + 1 ≤ H := by omega
  have hNM : N ≤ N + 1 := by omega
  have hNH' : N ≤ H := by omega
  have lamInProof_83 := hψ.derivPowerSeries hW hH2 hvImpl hNM hNH'
  have hv1 := coeffEqZero_114 hvImpl
  have h2InProof_3 := lamInProof_83.derivPowerSeries hW hH2 hv1 hNM hNH'
  have lamInProof_82 := h2InProof_3.derivPowerSeries hW hH2 (coeffEqZero_114 hv1) hNM hNH'
  obtain ⟨a, b, g, hLtInProof_20⟩ : ∃ a b g : ℤ,
      (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
        (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296) := by
    rcases hj with rfl | rfl
    · exact ⟨_, _, _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  have ha : a.natAbs ≤ H := by
    rcases hLtInProof_20 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num <;> omega
  have hb : b.natAbs ≤ H := by
    rcases hLtInProof_20 with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> norm_num <;> omega
  have hg : g.natAbs ≤ H := by
    rcases hLtInProof_20 with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> norm_num <;> omega
  have hXs : CoeffCondition_27 H N (N + 1) 1 1 X := CoeffCondition_27.X hW hH2
  have hA : CoeffCondition_27 H N (N + 1) 0 1 (polynomialInProof_77 a) := CoeffCondition_27.polynomialInProof_77 hW hH2 ha
  have hB : CoeffCondition_27 H N (N + 1) 0 1 (polynomialInProof_77 b) := CoeffCondition_27.polynomialInProof_77 hW hH2 hb
  have hG : CoeffCondition_27 H N (N + 1) 0 1 (polynomialInProof_77 g) := CoeffCondition_27.polynomialInProof_77 hW hH2 hg
  have h1728 : CoeffCondition_27 H N (N + 1) 0 1 (polynomialInProof_77 1728) :=
    CoeffCondition_27.polynomialInProof_77 hW hH2 (by norm_num; omega)
  have h2 : CoeffCondition_27 H N (N + 1) 0 1 (polynomialInProof_77 2) :=
    CoeffCondition_27.polynomialInProof_77 hW hH2 (by norm_num; omega)
  have h3 : CoeffCondition_27 H N (N + 1) 0 1 (polynomialInProof_77 3) :=
    CoeffCondition_27.polynomialInProof_77 hW hH2 (by norm_num; omega)
  have hD := CoeffCondition_27.intermediateFieldGt hW hH2 (-2) 7
    (h2.mul hW hH2 hM (lamInProof_83.mul hW hH2 hM lamInProof_82))
    (h3.mul hW hH2 hM (h2InProof_3.mul hW hH2 hM h2InProof_3)) (by omega) (by omega) (by omega) (by omega)
  have hdimLe_2 := hXs.mul hW hH2 hM
    (CoeffCondition_27.add hW hH2 0 1 hA hXs (by omega) (by omega) (by omega) (by omega))
  have hPY := hψ.mul hW hH2 hM
    (CoeffCondition_27.add hW hH2 0 1 hA hψ (by omega) (by omega) (by omega) (by omega))
  have hHdimLeIdentity_3 := hdimLe_2.mul hW hH2 hM hdimLe_2
  have hDerivative := hPY.mul hW hH2 hM hPY
  have coefficientNormInProof := (hD.mul hW hH2 hM hHdimLeIdentity_3).mul hW hH2 hM hDerivative
  have hCoeffMemSubring := h1728.mul hW hH2 hM hG
  have complexInProof_11 := CoeffCondition_27.add hW hH2 0 4
    (CoeffCondition_27.add hW hH2 0 3 hCoeffMemSubring (hB.mul hW hH2 hM hψ)
      (by omega) (by omega) (by omega) (by omega))
    (hψ.mul hW hH2 hM hψ) (by omega) (by omega) (by omega) (by omega)
  have hQx := CoeffCondition_27.add hW hH2 0 4
    (CoeffCondition_27.add hW hH2 0 3 hCoeffMemSubring (hB.mul hW hH2 hM hXs)
      (by omega) (by omega) (by omega) (by omega))
    (hXs.mul hW hH2 hM hXs) (by omega) (by omega) (by omega) (by omega)
  have h11Impl := lamInProof_83.mul hW hH2 hM lamInProof_83
  have hT2Impl := ((h11Impl.mul hW hH2 hM h11Impl).mul hW hH2 hM complexInProof_11).mul hW hH2 hM hHdimLeIdentity_3
  have coefficientNormMvPolynomial := (h11Impl.mul hW hH2 hM hQx).mul hW hH2 hM hDerivative
  have hallImpl := CoeffCondition_27.intermediateFieldGt hW hH2 2 27
    (CoeffCondition_27.add hW hH2 2 26 coefficientNormInProof hT2Impl (by omega) (by omega) (by omega) (by omega))
    coefficientNormMvPolynomial (by omega) (by omega) (by omega) (by omega)
  rw [derivativeEqPolynomial_2 j₀ a b g hLtInProof_20 ψ]
  refine hmono _ _ _ ?_ (hallImpl (N + 1) le_rfl)
  unfold corollariesInProof_453
  split_ifs <;> omega

end Corollaries
