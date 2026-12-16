import P.CurvesOverFunctionFields.SemistableReduction.Subring

noncomputable section

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

theorem subLtOne_34 (hb : ValuationCharCharZeroOffDiagData L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {c : Ω} (hc : b c ≤ 1) : b (γ c - c) < 1 := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  have h1 : γ c - c = γ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, hL]; ring
  rw [h1]
  exact b.map_sub_lt (by rwa [← hγ]) hl

theorem genIdentityIdentity_5 (hK : ValuationCoeffGenIdentityOffDiagData L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a)) (p : Polynomial Ω) :
    genIdentity b (p.map γ) = genIdentity b p := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hK.hitImpl (p.map γ)
    rw [hk, coeff_map, ← hγ]
    exact hK.coeff p k
  · obtain ⟨k, hk⟩ := hK.hitImpl p
    rw [hk, hγ, ← coeff_map]
    exact hK.coeff _ k

theorem genIdentityLtOne (hb : ValuationCharCharZeroOffDiagData L b) (hK : ValuationCoeffGenIdentityOffDiagData L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {p : Polynomial Ω} (hp : genIdentity b p ≤ 1) :
    genIdentity b (p.map γ - p) < 1 := by
  obtain ⟨k, hk⟩ := hK.hitImpl (p.map γ - p)
  rw [hk, coeff_sub, coeff_map]
  exact subLtOne_34 hb γ hγ hL ((hK.coeff p k).trans hp)

end Local

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem aevalIdentity_657 (C : MvPolynomialDenCondition L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (p : Polynomial Ω) :
    C.ρ γ (aeval C.X.x p) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a => simp [aeval_monomial, C.heightConjectureIffRoot, C.fix]

theorem algebraMapIdentity_490 (C : MvPolynomialDenCondition L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (l : L) :
    γ (algebraMap L Ω l) = algebraMap L Ω l := by
  have hy : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have hz : algebraMap L Ω l ∈ C.N.1 := C.N.1.algebraMap_mem (⟨algebraMap L Ω l, hy⟩ : L⟮t⟯)
  exact γ.commutes (⟨algebraMap L Ω l, hz⟩ : C.N.1)

theorem oneNeZeroSuccGt
    (eReal_13 : ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b) :
    ∀ (n : ℕ) (p : Fin n → FieldPointAbsoluteValueStrictData L t → Prop), (∀ j, CharZeroIsHomogeneousCondition (p j)) → CharZeroIsHomogeneousCondition fun b => ∀ j, p j b
  | 0, _, _ => ⟨1, one_ne_zero, fun _ _ j => j.elim0⟩
  | n + 1, p, h => by
    obtain ⟨a, ha, H⟩ := eReal_13 _ _ (h 0) (oneNeZeroSuccGt eReal_13 n (fun j => p j.succ) fun j => h j.succ)
    exact ⟨a, ha, fun b hb => Fin.forall_fin_succ.2 (H b hb)⟩


theorem subLtOne_38 {b : Valuation Ω ℝ≥0} (hb : ValuationCharCharZeroOffDiagData L b) (hK : ValuationCoeffGenIdentityOffDiagData L b) (C : MvPolynomialDenCondition L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (hγ : ∀ a, b a = b (γ a)) {w : Valuation F ℝ≥0}
    (hw : ∀ p, w (aeval C.X.x p) = genIdentity b p) {c : F} {p q : Polynomial Ω} (hq : genIdentity b q = 1) (hp : genIdentity b p ≤ 1)
    (hcqImpl : c * aeval C.X.x q = aeval C.X.x p) : w (C.ρ γ c - c) < 1 := by
  have hL : ∀ l : L, (γ : Ω →+* Ω) (algebraMap L Ω l) = algebraMap L Ω l := algebraMapIdentity_490 C γ
  have hγ' : ∀ a, b a = b ((γ : Ω →+* Ω) a) := hγ
  have hρ : C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω)) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
    rw [← aevalIdentity_657, ← aevalIdentity_657, ← map_mul, hcqImpl]
  have hq' : w (aeval C.X.x (q.map (γ : Ω →+* Ω))) = 1 := by
    rw [hw, genIdentityIdentity_5 hK _ hγ', hq]
  have continuousInProof_99 : w (C.ρ γ c) ≤ 1 := by
    have h1 := congrArg w hρ
    rw [map_mul, hq', mul_one, hw, genIdentityIdentity_5 hK _ hγ'] at h1
    rw [h1]
    exact hp
  have hidImpl : (C.ρ γ c - c) * aeval C.X.x q =
      aeval C.X.x (p.map (γ : Ω →+* Ω) - p) - C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω) - q) := by
    simp only [map_sub]
    linear_combination hρ - hcqImpl
  have hlt : w ((C.ρ γ c - c) * aeval C.X.x q) < 1 := by
    rw [hidImpl]
    apply w.map_sub_lt
    · rw [hw]
      exact genIdentityLtOne hb hK _ hγ' hL hp
    · rw [map_mul, hw]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) continuousInProof_99)
        (genIdentityLtOne hb hK _ hγ' hL hq.le)
  rwa [map_mul, hw, hq, mul_one] at hlt

theorem meanAlgebraMap : ValuationConditionCondition_31 := by
  intro hC hA hPL errInProof_16 logMax_19 hCIImpl hSV hDx hAI hAF L Ω F _ _ _ _ _ _ t ht C
  have hML := hA.mean L Ω t ht
  have hnc : ∀ c : Ω, C.X.x ≠ algebraMap Ω F c := by
    intro c h
    have h1 := C.X.hD
    rw [h, Derivation.map_algebraMap] at h1
    exact zero_ne_one h1
  have hfd : FiniteDimensional Ω⟮C.X.x⟯ F := (hC.sumMax Ω F C.X.x hnc).1
  have : CharZero Ω := IrreducibleSubmoduleCondition.charZeroInProof (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : CharZero Ω⟮C.X.x⟯ := inferInstance
  have htrImpl : Transcendental Ω C.X.x := transcendentalInProof_4 hnc
  let e := Module.finBasis Ω⟮C.X.x⟯ F
  let d := (Algebra.traceForm Ω⟮C.X.x⟯ F).dualBasis (traceForm_nondegenerate Ω⟮C.X.x⟯ F) e
  choose idealInProof_8 hNl using fun i => C.cont (d i)
  obtain ⟨a0, ha0, H⟩ := oneNeZeroSuccGt hML.both _
    (fun i b => (∀ γ : Ω ≃ₐ[C.N.1] Ω, b.MatrixAlgCondition γ b → ∀ a ∈ (idealInProof_8 i).1, γ a = a) ∧
      (∀ w, ContinuousOnPtsCondition b.1 w C.X.x → w (d i) ≤ 1) ∧ (∀ w, ContinuousOnPtsCondition b.1 w C.X.x → w (e i) ≤ 1))
    fun i => hML.both _ _ (hAF L Ω t ht C.N (idealInProof_8 i))
      (hML.both _ _ (hAI L Ω F t ht _ _ hnc) (hAI L Ω F t ht _ _ hnc))
  refine ⟨a0, ha0, fun b hb γ hγ f hf w hw => ?_⟩
  have H' := H b hb
  have hbV : ValuationCharCharZeroOffDiagData L b.1 := hSV L Ω t ht b
  have hK : ValuationCoeffGenIdentityOffDiagData L b.1 := hPL L Ω b.1 hbV
  obtain ⟨n, v, -, hvImpl⟩ := logMax_19 L Ω F b.1 hbV C.X.x htrImpl hfd
  obtain ⟨j, rfl⟩ := (hvImpl w).1 hw
  have hFInProof_4 : ∀ j', ContinuousOnPtsCondition b.1 (v j') C.X.x := fun j' => (hvImpl (v j')).2 ⟨j', rfl⟩
  have hc : ∀ i, v j (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) ≤ 1 := fun i =>
    (hCIImpl L Ω F b.1 hbV C.X.x (Fin (n + 1)) v hvImpl (f * e i)
      (fun j' => by rw [map_mul]; exact mul_le_one' (hf _ (hFInProof_4 j')) ((H' i).2.2 _ (hFInProof_4 j'))) j).1
  have hexpImpl : f = ∑ i, (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) * d i := by
    conv_lhs => rw [← d.sum_repr f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, Algebra.smul_def]
    rfl
  have hBoth := errInProof_16 L Ω F b.1 hbV (v j) C.X.x hw
  rw [hexpImpl, map_sum, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul, hNl i γ ((H' i).1 γ hγ), ← sub_mul, map_mul]
  obtain ⟨p, q, hq, hpq⟩ := hBoth.2.2 Unit fun _ => Algebra.trace Ω⟮C.X.x⟯ F (f * e i)
  have hp : genIdentity b.1 (p ()) ≤ 1 := (hpq ()).1 ▸ hc i
  exact (mul_le_of_le_one_right (by positivity) ((H' i).2.1 _ hw)).trans_lt
    (subLtOne_38 hbV hK C γ hγ hBoth.1 hq hp (hpq ()).2)

end Arithmetic.FunctionFieldCurves.NodalReduction
