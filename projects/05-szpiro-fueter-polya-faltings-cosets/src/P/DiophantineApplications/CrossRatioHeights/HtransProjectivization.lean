module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticConditionCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

variable {F : Type} [Field F]

private theorem projectivizationIdentity_4 {x y : Fin 2 → F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : mLeLog x y = 0) : Projectivization.mk F x hx = Projectivization.mk F y hy := by
  unfold mLeLog at h
  rw [Projectivization.mk_eq_mk_iff']
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun h1 => hy (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨x 1 / y 1, funext fun i => ?_⟩
    fin_cases i
    · have : x 0 = 0 := by
        rw [h0, mul_zero, sub_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h1
      simp [h0, this]
    · simp [h1]
  · refine ⟨x 0 / y 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      field_simp
      linear_combination h

private theorem repNeZero_2 {P Q : Projectivization F (Fin 2 → F)} (hPQ : P ≠ Q) :
    mLeLog P.rep Q.rep ≠ 0 := fun h => hPQ <| by
  rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep Q]
  exact projectivizationIdentity_4 _ _ h

theorem htransProjectivization : ArithmeticConditionCondition_96 := by
  intro hHsizeIdentity hcountInProof_3 htrans F _ _ δ f hf
  have hlt : (2 : ℕ∞) < {P : Projectivization F (Fin 2 → F) | f.LiftCondition_2 P.rep}.encard :=
    lt_of_not_ge hf
  obtain ⟨t, htsImpl, ht⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  obtain ⟨P, Q, R, hPQ, hPR, hQR, rfl⟩ := Set.encard_eq_three.mp ht
  have hP : f.LiftCondition_2 P.rep := htsImpl (by simp)
  have hQ : f.LiftCondition_2 Q.rep := htsImpl (by simp)
  have hR : f.LiftCondition_2 R.rep := htsImpl (by simp)
  obtain ⟨g₀, M₀, hg₀, hRep_6⟩ := hcountInProof_3 F δ f P.rep Q.rep R.rep hP hQ hR
    (repNeZero_2 hPQ) (repNeZero_2 hPR) (repNeZero_2 hQR)
  set V : Set ℝ := {s | s ≤ g₀.size ∧ ∃ (g : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (M : GL (Fin 2) F), f.ClosedConditionDimCondition_2 g M ∧ g.TagMatrixIccData ∧ g.size = s}
  have hV : V.Finite := (hHsizeIdentity F δ g₀.size).subset fun s ⟨hs, g, _, _, _, hgs⟩ => ⟨hs, g, hgs⟩
  have hNeInProof : V.Nonempty := ⟨g₀.size, le_rfl, g₀, M₀, hg₀, hRep_6, rfl⟩
  obtain ⟨s, ⟨hs, g, M, hg, hgf, rfl⟩, hminImpl⟩ := Set.exists_min_image V id hV hNeInProof
  refine ⟨g, M, hg, hgf, fun g' N hN projectivizationInProof_3 => ?_⟩
  by_cases hle : g'.size ≤ g₀.size
  · exact hminImpl _ ⟨hle, g', N * M, htrans F δ f g g' M N hg hN, projectivizationInProof_3, rfl⟩
  · exact hs.trans (le_of_not_ge hle)

end Arithmetic.PreperiodicPoints
