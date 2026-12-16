import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeSupportCondition
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Split
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

private def filterInProof_38 (α : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) : ProjectiveVarietiesCondition fun _ : Fin N => m + 1 :=
  α.filter fun v => ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)

private def finsuppEquivFunOnFinite_16 (α : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) : ProjectiveVarietiesCondition fun _ : Fin 2 => m + 1 :=
  Finsupp.equivFunOnFinite.symm fun w => α (elimInr_15 m j₁ j₂ w)

variable {m j₁ j₂}

private theorem elimInrIdentity_7 (α : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (w : elimInr fun _ : Fin 2 => m + 1) :
    finsuppEquivFunOnFinite_16 m j₁ j₂ α w = α (elimInr_15 m j₁ j₂ w) := rfl

private theorem addIdentity_531 (α β : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    finsuppEquivFunOnFinite_16 m j₁ j₂ (α + β) = finsuppEquivFunOnFinite_16 m j₁ j₂ α + finsuppEquivFunOnFinite_16 m j₁ j₂ β := by
  ext w
  simp only [elimInrIdentity_7, Finsupp.coe_add, Pi.add_apply]

private theorem addEqZero_15 : finsuppEquivFunOnFinite_16 m j₁ j₂ (0 : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) = 0 := by
  ext w
  simp only [elimInrIdentity_7, Finsupp.coe_zero, Pi.zero_apply]

private theorem filterIdentity_31 (α β : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    filterInProof_38 m j₁ j₂ (α + β) = filterInProof_38 m j₁ j₂ α + filterInProof_38 m j₁ j₂ β := by
  unfold filterInProof_38
  exact Finsupp.filter_add

private theorem filterEqZero_3 : filterInProof_38 m j₁ j₂ (0 : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) = 0 := by
  unfold filterInProof_38
  exact Finsupp.filter_zero _

private theorem elimInrEqV (v : elimInr fun _ : Fin N => m + 1) (h : v.1.1 = j₁) :
    elimInr_15 m j₁ j₂ ⟨(0, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [elimInr_15, h]) rfl)

private theorem elimInrEqV_3 (v : elimInr fun _ : Fin N => m + 1) (h : v.1.1 = j₂) :
    elimInr_15 m j₁ j₂ ⟨(1, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [elimInr_15, h]) rfl)

private theorem elimInrIdentity_12 (w : elimInr fun _ : Fin 2 => m + 1) :
    (elimInr_15 m j₁ j₂ w).1.1 = j₁ ∨ (elimInr_15 m j₁ j₂ w).1.1 = j₂ := by
  obtain ⟨⟨i, l⟩, hl⟩ := w
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · left; simp [elimInr_15]
  · right; simp [elimInr_15]

private theorem elimInrGtAdd (h12 : j₁ ≠ j₂) : Function.Injective (elimInr_15 m j₁
    j₂) := by
  rintro ⟨⟨i, l⟩, hl⟩ ⟨⟨i', l'⟩, hl'⟩ h
  have h1 : ![j₁, j₂] i = ![j₁, j₂] i' := congrArg (fun v => v.1.1) h
  have h2 : l = l' := congrArg (fun v => v.1.2) h
  subst h2
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i <;>
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i' <;>
  first
  | rfl
  | exact absurd (by simpa using h1) h12
  | exact absurd (by simpa using h1.symm) h12

private theorem finsuppIdentity_64 (h12 : j₁ ≠ j₂) (v : elimInr fun _ : Fin N => m + 1) (h : v.1.1
    = j₁) (k : ℕ) :
    finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(0, v.1.2), v.2⟩ k := by
  ext w
  rw [elimInrIdentity_7]
  by_cases hw : w = ⟨(0, v.1.2), v.2⟩
  · subst hw
    rw [elimInrEqV v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have hNeInProof : elimInr_15 m j₁ j₂ w ≠ v := fun e =>
      hw (elimInrGtAdd h12 (e.trans (elimInrEqV v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm hNeInProof)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem finsuppIdentity_59 (h12 : j₁ ≠ j₂) (v : elimInr fun _ : Fin N => m + 1) (h : v.1.1
    = j₂) (k : ℕ) :
    finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(1, v.1.2), v.2⟩ k := by
  ext w
  rw [elimInrIdentity_7]
  by_cases hw : w = ⟨(1, v.1.2), v.2⟩
  · subst hw
    rw [elimInrEqV_3 v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have hNeInProof : elimInr_15 m j₁ j₂ w ≠ v := fun e =>
      hw (elimInrGtAdd h12 (e.trans (elimInrEqV_3 v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm hNeInProof)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem finsuppEqZero_3 (v : elimInr fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k) = 0 := by
  ext w
  have hNeInProof : elimInr_15 m j₁ j₂ w ≠ v := fun e => h (by rw [← e]; exact elimInrIdentity_12 w)
  simp [elimInrIdentity_7, Finsupp.single_apply, hNeInProof, Ne.symm hNeInProof]

private theorem filterEqZero_5 (v : elimInr fun _ : Fin N => m + 1) (h : v.1.1 = j₁ ∨ v.1.1 =
    j₂) (k : ℕ) :
    filterInProof_38 m j₁ j₂ (Finsupp.single v k) = 0 := by
  unfold filterInProof_38
  exact Finsupp.filter_single_of_neg _ (not_not.mpr h)

private theorem filterEqFinsupp (v : elimInr fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    filterInProof_38 m j₁ j₂ (Finsupp.single v k) = Finsupp.single v k := by
  unfold filterInProof_38
  exact Finsupp.filter_single_of_pos _ h

private theorem elimInrDFunLikeEq (h12 : j₁ ≠ j₂) {α β : ProjectiveVarietiesCondition fun _ : Fin N => m +
    1}
    (hi : finsuppEquivFunOnFinite_16 m j₁ j₂ α = finsuppEquivFunOnFinite_16 m j₁ j₂ β) (ho : filterInProof_38 m j₁ j₂ α = filterInProof_38 m j₁ j₂
        β) :
    α = β := by
  ext v
  by_cases h1 : v.1.1 = j₁
  · have e : α (elimInr_15 m j₁ j₂ ⟨(0, v.1.2), v.2⟩) = β (elimInr_15 m j₁ j₂ ⟨(0, v.1.2),
      v.2⟩) :=
      DFunLike.congr_fun hi ⟨(0, v.1.2), v.2⟩
    rwa [elimInrEqV v h1] at e
  · by_cases h2 : v.1.1 = j₂
    · have e : α (elimInr_15 m j₁ j₂ ⟨(1, v.1.2), v.2⟩) = β (elimInr_15 m j₁ j₂ ⟨(1, v.1.2),
        v.2⟩) :=
        DFunLike.congr_fun hi ⟨(1, v.1.2), v.2⟩
      rwa [elimInrEqV_3 v h2] at e
    · have e := DFunLike.congr_fun ho v
      simpa [filterInProof_38, Finsupp.filter_apply, h1, h2] using e
end Split

private theorem monomialEqOne_2 {σ R : Type*} [CommSemiring R] : (monomial (0 : σ →₀ ℕ)
    (1 : R)) = 1 := by
  rw [← C_apply, C_1]

private theorem monomialIdentity_32 {σ R : Type*} [CommSemiring R] (s s' : σ →₀ ℕ) :
    (monomial (s + s') (1 : R)) = monomial s 1 * monomial s' 1 := by
  rw [monomial_mul, mul_one]

section MvPolynomialAlgebraicIndependent
variable {N m : ℕ} {j₁ j₂ : Fin N} {K : Type} [Field K]

private theorem aevalXEq (v : elimInr fun _ : Fin N => m + 1) :
    mvPolynomialElimInr_4 m j₁ j₂ K (X v) = if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
      else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v := by
  simp only [mvPolynomialElimInr_4, aeval_X]

private theorem monomialIdentity_11 (h12 : j₁ ≠ j₂) (v : elimInr fun _ : Fin N => m + 1) (k : ℕ) :
    mvPolynomialElimInr_4 m j₁ j₂ K (monomial (Finsupp.single v k) 1) =
      C (monomial (finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k)) 1) *
        monomial (filterInProof_38 m j₁ j₂ (Finsupp.single v k)) 1 := by
  rw [← X_pow_eq_monomial, map_pow, aevalXEq]
  by_cases h1 : v.1.1 = j₁
  · rw [if_pos h1, finsuppIdentity_64 h12 v h1, filterEqZero_5 v (Or.inl h1),
      monomialEqOne_2, mul_one, ← map_pow]
    exact congrArg C X_pow_eq_monomial
  · rw [if_neg h1]
    by_cases h2 : v.1.1 = j₂
    · rw [if_pos h2, finsuppIdentity_59 h12 v h2, filterEqZero_5 v (Or.inr h2),
        monomialEqOne_2, mul_one, ← map_pow]
      exact congrArg C X_pow_eq_monomial
    · rw [if_neg h2, finsuppEqZero_3 v (not_or.mpr ⟨h1, h2⟩), filterEqFinsupp v
        (not_or.mpr ⟨h1, h2⟩),
        monomialEqOne_2, map_one, one_mul, X_pow_eq_monomial]

private theorem monomialIdentity_22 (h12 : j₁ ≠ j₂) (α : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    mvPolynomialElimInr_4 m j₁ j₂ K (monomial α 1) =
      C (monomial (finsuppEquivFunOnFinite_16 m j₁ j₂ α) 1) * monomial (filterInProof_38 m j₁ j₂ α) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp only [addEqZero_15, filterEqZero_3, monomialEqOne_2, map_one, mul_one]
  | add α β hα hβ =>
    simp only [addIdentity_531, filterIdentity_31, monomialIdentity_32, map_mul, hα, hβ]
    ring
  | single v k => exact monomialIdentity_11 h12 v k

private theorem monomialIdentity_36 (h12 : j₁ ≠ j₂) (α : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (c : K) :
    mvPolynomialElimInr_4 m j₁ j₂ K (monomial α c) =
      C (monomial (finsuppEquivFunOnFinite_16 m j₁ j₂ α) c) * monomial (filterInProof_38 m j₁ j₂ α) 1 := by
  have e : (monomial α c : idealMvPowerSeries K fun _ : Fin N => m + 1) = C c * monomial α 1 := by
    rw [C_mul_monomial, mul_one]
  have hC : mvPolynomialElimInr_4 m j₁ j₂ K (C c) = C (C c) := by
    simp only [mvPolynomialElimInr_4, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [e, map_mul, hC, monomialIdentity_22 h12, ← mul_assoc, ← C_mul]
  congr 2
  rw [C_mul_monomial, mul_one]

private theorem coeffTwoEqSupport (h12 : j₁ ≠ j₂) (b : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (P : idealMvPowerSeries K fun _ :
    Fin N => m + 1) :
    coeffTwo m j₁ j₂ K b P = ∑ α ∈ P.support,
      if filterInProof_38 m j₁ j₂ α = b then monomial (finsuppEquivFunOnFinite_16 m j₁ j₂ α) (P.coeff α) else 0 := by
  unfold coeffTwo
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [monomialIdentity_36 h12, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp_all
end MvPolynomialAlgebraicIndependent

section Weights
variable {N m : ℕ} {j₁ j₂ : Fin N} {p : ℕ}

private theorem finsuppEqPow_9 (w : elimInr fun _ : Fin 2 => m + 1) (k : ℕ) :
    asIdealEqP p (1 : Fin 2 → ℝ) (Finsupp.single w k) = k * ((p : ℝ) ^ (w.1.2 + 1) / (p : ℝ) ^ (m +
            1)) := by
  simp [asIdealEqP, natDegreeBound, Finsupp.weight_single]

private theorem finsuppInductionLinearEq (h12 : j₁ ≠ j₂) (α : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    asIdealEqP p (1 : Fin N → ℝ) α = asIdealEqP p (1 : Fin 2 → ℝ) (finsuppEquivFunOnFinite_16 m j₁ j₂ α) +
      (heightOneSpectrumValuation_6 m j₁ j₂ p α : ℝ) * p / (p : ℝ) ^ (m + 1) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [asIdealEqP, heightOneSpectrumValuation_6, addEqZero_15]
  | add α β hα hβ =>
    simp only [asIdealEqP, heightOneSpectrumValuation_6, addIdentity_531, map_add, Nat.cast_add] at hα hβ ⊢
    rw [hα, hβ]
    ring
  | single v k =>
    by_cases h1 : v.1.1 = j₁
    · have hi : asIdealEqP p (1 : Fin 2 → ℝ) (finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k)) =
          k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
        rw [finsuppIdentity_64 h12 v h1]
        exact finsuppEqPow_9 _ k
      rw [hi]
      simp [asIdealEqP, heightOneSpectrumValuation_6, arithmeticRoth_39, natDegreeBound, Finsupp.weight_single, h1] <;> ring
    · by_cases h2 : v.1.1 = j₂
      · have hi : asIdealEqP p (1 : Fin 2 → ℝ) (finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k)) =
            k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
          rw [finsuppIdentity_59 h12 v h2]
          exact finsuppEqPow_9 _ k
        rw [hi]
        simp [asIdealEqP, heightOneSpectrumValuation_6, arithmeticRoth_39, natDegreeBound, Finsupp.weight_single, h2] <;> ring
      · rw [finsuppEqZero_3 v (not_or.mpr ⟨h1, h2⟩)]
        simp [asIdealEqP, heightOneSpectrumValuation_6, arithmeticRoth_39, natDegreeBound, Finsupp.weight_single, h1, h2] <;> ring

private theorem filterIdentity_24 (α : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    heightOneSpectrumValuation_6 m j₁ j₂ p (filterInProof_38 m j₁ j₂ α) = heightOneSpectrumValuation_6 m j₁ j₂ p α := by
  induction α using Finsupp.induction_linear with
  | zero => rw [filterEqZero_3]
  | add α β hα hβ =>
    simp only [heightOneSpectrumValuation_6, filterIdentity_31, map_add] at hα hβ ⊢
    rw [hα, hβ]
  | single v k =>
    by_cases h : v.1.1 = j₁ ∨ v.1.1 = j₂
    · rw [filterEqZero_5 v h]
      simp [heightOneSpectrumValuation_6, arithmeticRoth_39, Finsupp.weight_single, h]
    · rw [filterEqFinsupp v h]
end Weights

theorem sumMemUnfold_2 : PrimeSupportCondition_6 := by
  intro p _ K _ N m j₁ j₂ h12 P
  refine ⟨fun b γ _ hP => ?_, fun hP0 => ?_⟩
  · rw [coeffTwoEqSupport h12]
    refine sum_mem fun α hα => ?_
    split_ifs with hb
    · unfold submoduleDep_2
      rw [monomial_mem_restrictSupport]
      left
      have hdegImpl : asIdealEqP p (1 : Fin N → ℝ) α = γ := by
        unfold submoduleDep_2 at hP
        rw [mem_restrictSupport_iff] at hP
        exact hP hα
      rw [finsuppInductionLinearEq h12 α, ← filterIdentity_24, hb] at hdegImpl
      show asIdealEqP p (1 : Fin 2 → ℝ) (finsuppEquivFunOnFinite_16 m j₁ j₂ α) = _
      linarith
    · exact zero_mem _
  · obtain ⟨d, hd⟩ := ne_zero_iff.mp hP0
    obtain ⟨α₀, hα₀, hminImpl⟩ := P.support.exists_min_image (heightOneSpectrumValuation_6 m j₁ j₂ p) ⟨d,
        mem_support_iff.mpr hd⟩
    refine ⟨filterInProof_38 m j₁ j₂ α₀, fun v hvImpl => ?_, fun a ha => ?_, fun h0 => ?_⟩
    · unfold filterInProof_38 at hvImpl
      rw [Finsupp.support_filter, Finset.mem_filter] at hvImpl
      exact not_or.mp hvImpl.2
    · rw [filterIdentity_24]
      exact hminImpl a ha
    · have e := congrArg (fun q : idealMvPowerSeries K fun _ : Fin 2 => m + 1 => q.coeff (finsuppEquivFunOnFinite_16 m j₁ j₂ α₀)) h0
      rw [coeffTwoEqSupport h12, coeff_sum, Finset.sum_eq_single α₀, if_pos rfl, coeff_monomial,
          if_pos rfl] at e
      · exact mem_support_iff.mp hα₀ e
      · intro α _ hNeInProof
        split_ifs with hb
        · rw [coeff_monomial, if_neg]
          intro hi
          exact hNeInProof (elimInrDFunLikeEq h12 hi hb)
        · rfl
      · intro h
        exact absurd hα₀ h

end ExplicitBounds.SubspaceTheorem
