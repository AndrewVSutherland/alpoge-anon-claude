module
public import P.DiophantineApplications.BinaryPolynomialValues.MvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
namespace CSubSumFintypeTheory
open MvPolynomial

variable {K : Type*} [Field K]

def eeInProof (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem iIdentity_16 (i j : ℕ) : eeInProof i j 0 = i := by simp [eeInProof]

@[simp] theorem kIdentity_3 (i j : ℕ) : eeInProof i j 1 = j := by simp [eeInProof]

theorem mIdentity_54 (m : Fin 2 →₀ ℕ) : m = eeInProof (m 0) (m 1) := by
  ext i; fin_cases i <;> simp

theorem mvPolynomialEqMonomial_24 (r : K) (n : ℕ) :
    C r * (X 0 * X 1 : MvPolynomial (Fin 2) K) ^ n = monomial (eeInProof n n) r := by
  rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial,
    mul_one, mul_one]
  rfl

theorem mvPolynomialLeOne_18 (x y z : K) :
    (C x * X 0 + C y * X 1 + C z : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

theorem mvPolynomialLeTotalDegree_24 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    (mvPolynomialInProof_605 α α' b b' G).totalDegree ≤ G.totalDegree := by
  apply polynomialLeNatDegree
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have : (C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹ * α') * X 0 + C (-((α' - α)⁻¹ * α)) * X 1 +
          C ((α' - α)⁻¹ * (α' * b - α * b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_zero]
    rw [this]; exact mvPolynomialLeOne_18 _ _ _
  · have : (C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹) * X 0 + C (-(α' - α)⁻¹) * X 1 + C ((α' - α)⁻¹ * (b - b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [this]; exact mvPolynomialLeOne_18 _ _ _

theorem sMemEval [CharZero K] (τ : K →+* K) (α α' : K) (hαα' : α ≠ α') (hEqInProof_51 : τ α = α')
    (hdiagInProof : ∀ x, τ (τ x) = x) (hfix : ∀ x, τ x = x → x ∈ Set.range (algebraMap ℚ K))
    (f : BinaryPolynomial) (k : ℕ) (hk : 2 ≤ k) (c : ℚ) (hc : c ≠ 0) (R : MvPolynomial (Fin 2) K)
    (hR : R.totalDegree < 2 * k)
    (hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k + R) :
    ValFrameCondition f ∨ ∃ (F : MvPolynomial (Fin 2) K) (b : K),
      map (algebraMap ℚ K) f = mvPolynomialInProof_435 α α' b (τ b) F ∧
      (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
      (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1 := by
  set ι := algebraMap ℚ K with hι
  have hc' : ι c ≠ 0 := by simpa [hι] using hc
  have hk0Impl : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hHdiag_5 : τ α' = α := by rw [← hEqInProof_51, hdiagInProof]
  set intermediateFieldFrame := mvPolynomialInProof_605 α α' 0 0 R with rangePolynomialIdentity
  have hR0Impl : intermediateFieldFrame.totalDegree < 2 * k := (mvPolynomialLeTotalDegree_24 _ _ _ _ R).trans_lt hR
  set subfieldInProof_4 := monomial (eeInProof k k) (ι c) + intermediateFieldFrame with subfieldIntermediateField
  have hF0 : mvPolynomialInProof_435 α α' 0 0 subfieldInProof_4 = map ι f := by
    rw [subfieldIntermediateField, map_add, rangePolynomialIdentity, mvPolynomialEqG_3 hαα', hf, ← mvPolynomialEqMonomial_24]
    simp [mvPolynomialInProof_435]
  have hSubfieldEqBy_5 : subfieldInProof_4.totalDegree ≤ 2 * k := by
    refine (totalDegree_add _ _).trans (max_le ?_ hR0Impl.le)
    rw [totalDegree_monomial _ hc']
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, iIdentity_16, kIdentity_3]
    omega
  set ρ := intermediateFieldFrame.coeff (eeInProof (k - 1) k) with hρ
  set b : K := -ρ / (ι c * k) with hb
  set F := shift b (τ b) subfieldInProof_4 with hArgIdentity
  have hF : map ι f = mvPolynomialInProof_435 α α' b (τ b) F := by rw [hArgIdentity, mvPolynomialIdentity_307, hF0]
  have hEquivFinIdentity_3 : ∀ m : Fin 2 →₀ ℕ, 2 * k ≤ m 0 + m 1 →
      F.coeff m = if eeInProof k k = m then ι c else 0 := by
    intro m hm
    rw [hArgIdentity, shiftEqCoeff _ _ _ _ (hSubfieldEqBy_5.trans hm), subfieldIntermediateField,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      coeff_eq_zero_of_totalDegree_lt (hR0Impl.trans_le ?_), add_zero]
    change 2 * k ≤ m.degree
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have iteratedDerivInProof_2 : F.coeff (eeInProof (k - 1) k) = 0 := by
    rw [hArgIdentity, subfieldIntermediateField, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, shiftEqPow,
      shiftEqCoeff _ _ _ _ (by simp only [iIdentity_16, kIdentity_3]; omega)]
    simp only [iIdentity_16, kIdentity_3, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rw [show k - (k - 1) = 1 by omega, pow_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1), Nat.choose_one_right, ← hρ, hb]
    field_simp
    ring
  have hPolynomialIdentity_26 : map τ (map ι f) = map ι f := by
    have h : τ.comp ι = ι := RingHom.ext_rat _ _
    rw [map_map, h]
  have hsym : F = rename (Equiv.swap 0 1) (map τ F) := by
    apply (show Function.Injective (mvPolynomialInProof_435 α α' b (τ b)) from
      fun p q hpq => by
        simpa [mvPolynomialEqG_2 hαα'] using congrArg (mvPolynomialInProof_605 α α' b (τ b)) hpq)
    have h := mvPolynomialIdentity_136 τ α α' b (τ b) F
    rw [hEqInProof_51, hHdiag_5, hdiagInProof, ← hF, hPolynomialIdentity_26] at h
    rw [mvPolynomialIdentity_306, ← hF, h]
  have hswap : ∀ m : Fin 2 →₀ ℕ,
      F.coeff (Finsupp.mapDomain (Equiv.swap 0 1) m) = τ (F.coeff m) := by
    intro m
    conv_lhs => rw [hsym]
    rw [coeff_rename_mapDomain _ (Equiv.injective _), coeff_map]
  have hFinsuppIdentity_7 : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 0 = m 1 := by
    intro m
    simp
  have hFinsuppIdentity_8 : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 1 = m 0 := by
    intro m
    simp
  have hkkImpl : F.coeff (eeInProof k k) = ι c := by
    rw [hEquivFinIdentity_3 _ (by simp only [iIdentity_16, kIdentity_3]; omega)]
    simp
  by_cases hlt : ∃ m ∈ F.support, m 0 < m 1
  · refine Or.inr ⟨F, b, hF, fun m hm => ⟨?_, ?_⟩, ⟨eeInProof k k, ?_, by simp⟩, hlt⟩
    · by_contra hcon
      push Not at hcon
      have hNeInProof : eeInProof k k ≠ m := fun h => by
        have := hcon.2; rw [← h] at this; simp at this
      rw [mem_support_iff, hEquivFinIdentity_3 m hcon.1] at hm
      simp [hNeInProof] at hm
    · rintro ⟨h0, h1⟩
      rw [mem_support_iff, mIdentity_54 m, h1, show m 0 = k - 1 by omega, iteratedDerivInProof_2] at hm
      exact hm rfl
    · rw [mem_support_iff, hkkImpl]; exact hc'
  · left
    push Not at hlt
    have hdiag : ∀ m ∈ F.support, m 0 = m 1 := by
      intro m hm
      refine le_antisymm (not_lt.mp fun h => ?_) (hlt m hm)
      have hm' : Finsupp.mapDomain (Equiv.swap 0 1) m ∈ F.support := by
        rw [mem_support_iff, hswap]
        exact (map_ne_zero τ).mpr (mem_support_iff.mp hm)
      have := hlt _ hm'
      rw [hFinsuppIdentity_7, hFinsuppIdentity_8] at this
      omega
    have hCoeffIdentity_45 : ∀ m ∈ F.support, τ (F.coeff m) = F.coeff m := by
      intro m hm
      rw [← hswap]
      congr 1
      ext i
      fin_cases i
      · simp [hFinsuppIdentity_7, hdiag m hm]
      · simp [hFinsuppIdentity_8, hdiag m hm]
    set ConeCondition : Polynomial K := ∑ m ∈ F.support, Polynomial.monomial (m 0) (F.coeff m) with hPK
    have hPolynomialIdentity_57 : Polynomial.aeval (X 0 * X 1 : MvPolynomial (Fin 2) K) ConeCondition = F := by
      rw [hPK, map_sum]
      conv_rhs => rw [← F.support_sum_monomial_coeff]
      refine Finset.sum_congr rfl fun m hm => ?_
      have e : eeInProof (m 0) (m 0) = m := by
        ext i; fin_cases i <;> simp [hdiag m hm]
      rw [Polynomial.aeval_monomial, algebraMap_eq, mvPolynomialEqMonomial_24, e]
    have hConeConditionIdentity : ∀ n, τ (ConeCondition.coeff n) = ConeCondition.coeff n := by
      intro n
      rw [hPK, Polynomial.finsetSum_coeff, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.coeff_monomial]
      split_ifs <;> simp [hCoeffIdentity_45 m hm]
    obtain ⟨P, hP⟩ : ∃ P : Polynomial ℚ, P.map ι = ConeCondition := by
      rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
      exact fun n => hfix _ (hConeConditionIdentity n)
    have coneInProof_46 : ConeCondition.coeff k = ι c := by
      rw [hPK, Polynomial.finsetSum_coeff, Finset.sum_eq_single (eeInProof k k)]
      · simp [hkkImpl]
      · intro m hm hNeInProof
        rw [Polynomial.coeff_monomial]
        split_ifs with h
        · exact absurd (by ext i; fin_cases i <;> simp [← h, hdiag m hm]) hNeInProof
        · rfl
      · intro h
        exact absurd (mem_support_iff.mpr (by rw [hkkImpl]; exact hc')) h
    have hPdeg : 2 ≤ P.natDegree := by
      refine hk.trans (Polynomial.le_natDegree_of_ne_zero fun h0 => hc' ?_)
      rw [← coneInProof_46, ← hP, Polynomial.coeff_map, h0, map_zero]
    set st := mvPolynomialInProof_435 α α' b (τ b) (X 0 * X 1) with hst
    have hHdiag_3 : map τ st = st := by
      rw [hst, mvPolynomialIdentity_136, hEqInProof_51, hHdiag_5, hdiagInProof]
      simp only [mvPolynomialInProof_435, map_mul, map_X, aeval_X]
      simp [mul_comm]
    obtain ⟨Q, hQ⟩ : st ∈ Set.range (map ι) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro x hx
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hx
      exact hfix _ (by rw [← coeff_map, hHdiag_3])
    refine Or.inl ⟨P, Q, hPdeg, map_injective ι ι.injective ?_⟩
    rw [hF, ← hPolynomialIdentity_57, ← Polynomial.aeval_algHom_apply, ← hst, ← hQ, ← hP]
    exact (Polynomial.map_aeval_eq_aeval_map (RingHom.ext_rat _ _) P Q).symm

end CSubSumFintypeTheory
end Arithmetic.Deduction.BinaryValues
