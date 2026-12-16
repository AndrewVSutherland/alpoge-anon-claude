import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

section PairFilterLogUpdateCommData
variable (F : Type) [Field F] [NumberField F]

private lemma discrBound : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma valueNonneg_11 : 0 ≤ cfInProof F :=
  div_nonneg (Real.log_nonneg (discrBound F)) (Nat.cast_nonneg _)

private lemma expEqFinrank :
    Real.exp (logInProof_4 F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * cfInProof F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold logInProof_4 finrankExp
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * cfInProof F = cfInProof F + cfInProof F by ring, Real.exp_add]
  ring

private lemma oneBound_57 : 1 ≤ logInProof_4 F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * cfInProof F) :=
    Real.one_le_exp (by linarith [valueNonneg_11 F])
  have h6Impl : (6 : ℝ) ≤ Real.exp (logInProof_4 F) := by
    rw [expEqFinrank]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma indicatorIdentityBound : 2 ≤ indicatorIdentity_2 F := by
  unfold indicatorIdentity_2; omega

private lemma houseEqZero_2 : house ((0 : 𝓞 F) : F) = 0 := by
  simp [house]

end PairFilterLogUpdateCommData

section Bounds

private lemma powBoundInProof_1633 {m n r g : ℕ} (hm : m + 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    30 * (m + 1) ^ 3 * (r + g) ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (m + 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm 3
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have hpos : 1 ≤ 100 * n * g := by nlinarith
  calc 30 * (m + 1) ^ 3 * (r + g) ≤ 30 * n ^ 3 * (10 * g) := by gcongr; omega
    _ = 300 * (n ^ 3 * g) := by ring
    _ ≤ 1000000 * (n ^ 3 * g ^ 3) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h5)
    _ = (100 * n * g) ^ 3 := by ring
    _ ≤ (100 * n * g) ^ (n + 3) := Nat.pow_le_pow_right hpos (by omega)

private lemma powBoundInProof_1848 {m n : ℕ} {g X : ℝ} (hm : m + 1 ≤ n) (hX : 0 ≤ X) :
    200 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * 10 ^ 6 * g ^ 2 * X) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 3).trans
      (pow_le_pow_right₀ hn' (by norm_num))
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hY
  have h3 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

private lemma mulLePow_144 {ℓ r : ℝ} {n : ℕ} {g X : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (h : ℓ * r ≤ 2 * 10 ^ 6 * g ^ 2 * X) :
    ℓ * (r * (4 * n)) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * n)
  have h3 := mul_le_mul_of_nonneg_right h1 hY
  have h4 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

end Bounds

section Lifts
variable {F : Type} [Field F] [NumberField F]

private lemma arithmeticAllDegreesForm_43 {r k k' : ℕ} {ℓ B B' : ℝ} {P : MvPolynomial (Fin r) ℤ} (hk : k ≤ k')
    (hB : B ≤ B') (h : DegreeOfCoeffCondition ℓ k P B) : DegreeOfCoeffCondition ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

private lemma houseInProof_6 {r m : ℕ} (ℓ : ℝ) (x : 𝓞 F) {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : DegreeCoeffCondition m η (MvPolynomial.C x)) : DegreeHouseCondition ℓ m η (house (x : F)) := by
  intro μ hμ
  rw [h μ hμ, MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0
    simp
  · rw [houseEqZero_2, zero_mul]
    exact house_nonneg _

private lemma surjectiveGtMvPolynomial (hN : NumberFieldHouseCondition) {r : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ}
    (hP : EqnMonicCondition s ℓ Λ) :
    Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => MvPolynomial.aeval s P) := by
  intro x
  obtain ⟨c, hc, -⟩ := hP.matrixCard.lift x
  obtain ⟨P, -, hPc⟩ := (hN F r 0 0 0 s ℓ (∑ J, |(c J : ℝ)| * Real.exp (ℓ * J.card)) 0
    hP.normLeHeight).2.2 c fun J =>
      Finset.single_le_sum (f := fun J => |(c J : ℝ)| * Real.exp (ℓ * J.card))
        (fun J _ => by positivity) (Finset.mem_univ J)
  exact ⟨P, hPc.trans hc⟩

end Lifts

theorem unfoldOneBound : ArithmeticAllDegreesFormCondition_20 := by
  unfold ArithmeticAllDegreesFormCondition_20 NumberFieldIndicatorIdentity
  intro hSpaceHchart_2 valuationCondition_92 argumentInProof_31 hComputable_3 F _ _ n K hn
  have h0 : house (((0 : 𝓞 F) : 𝓞 F) : F) ≤ Real.exp (3 * logInProof_4 F) := by
    rw [houseEqZero_2]
    exact (Real.exp_pos _).le
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, -, -, hoff, hP⟩ := hSpaceHchart_2 F K 0 h0
  have hg := indicatorIdentityBound F
  have hX : 0 ≤ logInProof_4 F + Real.log ((K : ℝ) + 1) := by
    have := oneBound_57 F
    have : 0 ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    linarith
  have hsurj := surjectiveGtMvPolynomial valuationCondition_92 hP
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.normLeHeight _, ?_,
    fun j u hu => hoff _ u hu, fun m hm => Classical.choice ?_⟩⟩
  · calc r * (4 * n) ≤ 9 * indicatorIdentity_2 F * (4 * n) := Nat.mul_le_mul_right _ hr
      _ ≤ 40 * n * indicatorIdentity_2 F := by nlinarith
  · refine ⟨hP.size.1, ?_⟩
    unfold indicatorIdentityLog
    push_cast
    exact mulLePow_144 hn hX hP.size.2.1
  · have hm' : m + 1 ≤ n := hm
    refine hComputable_3 F r (m + 1) (4 * n) s ℓ _ _ (Nat.succ_pos m) (by omega) fun x hx => ?_
    obtain ⟨P, hPx⟩ := hx r s hsurj
    have hJImpl : DegreeCoeffCondition (m + 1) (mvPolynomialInProof_25 s P) (MvPolynomial.C x) := hPx
    obtain ⟨P', hFoldrCoeffIdentity, hValuationEqBy_10⟩ :=
      argumentInProof_31 F r (m + 1) s ℓ _ (house (x : F)) hP (house_nonneg _) P (houseInProof_6 ℓ x hJImpl)
    refine ⟨P', fun μ hμ => (hFoldrCoeffIdentity μ hμ).trans (hJImpl μ hμ), arithmeticAllDegreesForm_43 (by omega) ?_ hValuationEqBy_10⟩
    have hT : 30 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((r : ℝ) + indicatorIdentity_2 F) ≤ indicatorIdentity_3 F n := by
      unfold indicatorIdentity_3
      exact_mod_cast powBoundInProof_1633 hm' hr hg
    have hH : 200 * ((m + 1 : ℕ) : ℝ) ^ 3 *
        (2 * 10 ^ 6 * (indicatorIdentity_2 F : ℝ) ^ 2 * (logInProof_4 F + Real.log ((K : ℝ) + 1))) ≤
          indicatorIdentityLog F n K := by
      unfold indicatorIdentityLog
      exact powBoundInProof_1848 hm' hX
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT) (house_nonneg _))
      (Real.exp_le_exp.mpr hH)

end Arithmetic.AllDegreesForm
