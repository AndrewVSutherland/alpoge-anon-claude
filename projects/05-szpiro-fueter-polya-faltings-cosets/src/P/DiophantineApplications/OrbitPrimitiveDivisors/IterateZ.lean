module

public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open MvPolynomial FormMvPolynomialHomogeneousFormData AbcStatement Arithmetic.V.EffectiveForm

variable {F : Type} [Field F] [NumberField F]

private theorem mvPolynomialInProof_725 (g : ℕ) (e : Fin 2) :
    TotalDegreeCoeffCondition_2 (g + 1) (X e : MvPolynomial (Fin 2) F) := by
  refine ⟨by rw [totalDegree_X]; omega, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp only [singleIdentity_7, valueEqZero_19] <;> positivity

private theorem mvPolynomialSucc_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (hC : NumberFieldMvPolynomialCondition_49 G) {g d : ℕ}
    {f : FormMvPolynomialHomogeneousFormData F d} (hf : FormCondition_2 g f) (j : ℕ) (e : Fin 2) :
    TotalDegreeCoeffCondition_2 (G^[j] (g + 1)) (f.mvPolynomialInProof_90 j e) := by
  induction j generalizing e with
  | zero => exact mvPolynomialInProof_725 g e
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hC _ F _ _ ((hf.2 e).mono ((Nat.le_succ g).trans (hG.bLePow j _))) ih

private theorem totalDegreeSubMaxLe_2 {s g : ℕ} {A B : MvPolynomial (Fin 2) F} {β : F}
    (hA : TotalDegreeCoeffCondition_2 s A) (hB : TotalDegreeCoeffCondition_2 s B) (hβ : ht β ≤ g) :
    TotalDegreeCoeffCondition_2 (2 * s + g + 1) (A - C β * B) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (hA.1.trans (by omega)) ?_), fun m => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hB.1.trans (by omega)
  · rw [coeff_sub, coeff_C_mul]
    have h₁ := subLeLog (A.coeff m) (β * B.coeff m)
    have h₂ := mulLeAdd_2 β (B.coeff m)
    have h₃ := hA.2 m
    have h₄ := hB.2 m
    have h₅ : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    push_cast
    linarith

theorem iterateZ : CorollariesCondition_136 := by
  intro G G' hJImpl hD hC g F _ _ d f β i hf hβ hi
  have hG := hJImpl.1
  have lamTop : G^[99] (G^[i] (g + 1)) ≤ G' g := by
    refine (hG.powLeEffectiveForm (x := fun j => G^[j] (g + 1)) ?_ ?_ fun j _ => ?_).trans (hJImpl.2 g)
    · exact hi.trans (hG.bLePow 97 g)
    · have := hG.addLeMax 99 g
      simp only [Function.iterate_zero_apply]
      omega
    · simp only [Function.iterate_succ_apply']
      exact hG.powLeSize (i := 1) (j := 99) (by norm_num) le_rfl
  have hsize : 2 * G^[i] (g + 1) + g + 1 ≤ G' g := by
    have h₁ : G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[1] (G^[i] (g + 1)) :=
      hG.add_memInProof (i := 0) le_rfl le_rfl
    have h₂ : G^[i] (g + 1) + G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[2] (G^[i] (g + 1)) :=
      hG.add_memInProof h₁ (hG.bLePow 1 _)
    have h₃ := hG.bLePow i (g + 1)
    have h₄ := hG.powLeSize (i := 2) (j := 99) (b := G^[i] (g + 1)) (by norm_num) le_rfl
    omega
  have hA := mvPolynomialSucc_3 hG hC hf i
  refine ⟨(hD _ _ F _ (f.isHomogeneousInProof_16 β i)
    (totalDegreeSubMaxLe_2 (hA 0) (hA 1) hβ)).mono hsize,
    (hD _ _ F _ (mvPolynomialIsHomogeneous_8 f i 1) (hA 1)).mono ?_⟩
  have := hG.bLePow 99 (G^[i] (g + 1))
  omega

end Corollaries.EffectiveNumberFieldBounds
