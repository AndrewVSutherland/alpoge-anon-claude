module
public import P.DiophantineApplications.CrossRatioHeights.DepConditionLiouvilleCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

namespace ArithmeticCondition_556

variable {F : Type} [Field F] [CharZero F] (E : IntermediateField ℚ F)

def arithmeticCondition_160 (x : Fin 2 → E) : Fin 2 → F := fun i => (x i : F)

lemma arithmeticConditionNeZero {x : Fin 2 → E} (hx : x ≠ 0) : arithmeticCondition_160 E x ≠ 0 := by
  intro h0
  apply hx
  funext i
  have := congrFun h0 i
  simpa [arithmeticCondition_160] using this

lemma arithmeticConditionIdentity (a : E) (x : Fin 2 → E) : arithmeticCondition_160 E (a • x) = (a : F) • arithmeticCondition_160 E x := by
  funext i
  simp [arithmeticCondition_160]

def projectivizationInProof_2 (Q : Projectivization E (Fin 2 → E)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F (arithmeticCondition_160 E Q.rep) (arithmeticConditionNeZero E Q.rep_nonzero)

lemma projectivizationIdentity_3 (x : Fin 2 → E) (hx : x ≠ 0) :
    projectivizationInProof_2 E (Projectivization.mk E x hx) = Projectivization.mk F (arithmeticCondition_160 E x) (arithmeticConditionNeZero E hx) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
  unfold projectivizationInProof_2
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨((a : E) : F), by rw [← ha, Units.smul_def, arithmeticConditionIdentity]⟩

end ArithmeticCondition_556

open ArithmeticCondition_556 in
theorem keyLiftCondition : ArithmeticCondition_556 := by
  intro hRP hVarArithmeticIdentity F _ _ E δ f h c hc hf hE B hB
  have key : ∀ (x : Fin 2 → E) (hx : x ≠ 0), f.LiftCondition_2 (arithmeticCondition_160 E x) →
      Projectivization.mk F (arithmeticCondition_160 E x) (arithmeticConditionNeZero E hx) ∈
        projectivizationInProof_2 E '' {Q : Projectivization E (Fin 2 → E) | h.LiftCondition_2 Q.rep} := by
    intro x hx hfx
    refine ⟨Projectivization.mk E x hx, ?_, projectivizationIdentity_3 E x hx⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
    show h.LiftCondition_2 (Projectivization.mk E x hx).rep
    rw [← ha, Units.smul_def, hVarArithmeticIdentity _ _ h _ _ a.ne_zero, hRP F E δ f h c hc hf x]
    exact hfx
  have hsub : {P : Projectivization F (Fin 2 → F) | f.LiftCondition_2 P.rep} ⊆
      projectivizationInProof_2 E '' {Q : Projectivization E (Fin 2 → E) | h.LiftCondition_2 Q.rep} := by
    intro P hP
    have hP' : f.LiftCondition_2 P.rep := hP
    have hr := P.rep_nonzero
    by_cases h1 : P.rep 1 = 0
    · have h0 : P.rep 0 ≠ 0 := by
        intro h0
        apply hr
        funext i
        fin_cases i <;> simp [h0, h1]
      have hvImpl : P.rep = P.rep 0 • ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [h1]
      have hx : (![1, 0] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
      have hc' : arithmeticCondition_160 E ![1, 0] = ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [arithmeticCondition_160]
      have hfx : f.LiftCondition_2 (arithmeticCondition_160 E ![1, 0]) := by
        rw [hc', ← hVarArithmeticIdentity _ _ f _ _ h0, ← hvImpl]
        exact hP'
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 0, by rw [hc', ← hvImpl]⟩
    · set t := P.rep 0 / P.rep 1 with ht
      have hvImpl : P.rep = P.rep 1 • ![t, 1] := by
        funext i
        fin_cases i <;> simp [ht, mul_div_cancel₀ _ h1]
      have htp : f.LiftCondition_2 ![t, 1] := by
        rw [← hVarArithmeticIdentity _ _ f _ _ h1, ← hvImpl]
        exact hP'
      have hEMembership_3 := hE t htp
      have hx : (![⟨t, hEMembership_3⟩, 1] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 1)
      have hc' : arithmeticCondition_160 E ![⟨t, hEMembership_3⟩, 1] = ![t, 1] := by
        funext i
        fin_cases i <;> simp [arithmeticCondition_160]
      have hfx : f.LiftCondition_2 (arithmeticCondition_160 E ![⟨t, hEMembership_3⟩, 1]) := by
        rw [hc']
        exact htp
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 1, by rw [hc', ← hvImpl]⟩
  calc {P : Projectivization F (Fin 2 → F) | f.LiftCondition_2 P.rep}.encard
      ≤ (projectivizationInProof_2 E '' {Q : Projectivization E (Fin 2 → E) | h.LiftCondition_2 Q.rep}).encard :=
        Set.encard_le_encard hsub
    _ ≤ {Q : Projectivization E (Fin 2 → E) | h.LiftCondition_2 Q.rep}.encard := Set.encard_image_le _ _
    _ ≤ B := hB

end Arithmetic.PreperiodicPoints
