module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal

public theorem finFix : FilterConditionFreeRingCondition_2 := by
  intro K hP hR _ hSubMemIdeal hE hC hT hM hW hS hG F _ _ G s g φ x ν m η t inv fin m₀ hν fix hη
  have chartImpl : ∀ {v : Valuation F ℝ≥0} {t}, ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t → ArithmeticAbelianHeightsCondition_42 s g v := fun h =>
    ((K.dualInProof_10 F s _ g).2 _ _ h).1.imp fun _ h => h.elim fun _ h => h.1
  have uniq : ∀ {v : Valuation F ℝ≥0} {t t'}, ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t → ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t' →
      t ≤ t' := fun h ⟨_, T, ψ, hT, e, e'⟩ => e' ▸ ((K.dualInProof_10 F s _ g).2 _ _ h).2 T ψ hT.mem e
  refine iSup₂_le fun v' t' => iSup_le fun h' => ENNReal.coe_le_coe.2 ?_
  obtain ⟨𝒞, N, c₁, c₂, norm, ⟨z, zeroLocusGt, max⟩, closed⟩ := hM F G s g φ x η v' inv fin (chartImpl hη) (chartImpl h')
  have symm : ∀ {Φ : Type} [Field Φ] [Algebra AlgebraicClosureCarrier Φ] {a b : F →ₐ[AlgebraicClosureCarrier] Φ}, IsCompositumAlgebraMapCondition_2 a b → IsCompositumAlgebraMapCondition_2 b a := fun h => by
    obtain ⟨d, e⟩ := ((hP F F).2 _ _ _).2.1.1 h
    exact ((hP F F).2 _ _ _).2.1.2 ⟨((hP F F).2 _ _ _).1 d, by rwa [Set.union_comm]⟩
  have conv : G.PointsCondition_8 fun _ _ _ a b c => ∀ w, ArithmeticCondition_4 s w → LeadInlCarrier s w a b → filterInProof_3 w a ∈ 𝒞 → filterInProof_3 w b ∈ 𝒞 →
      N (filterInProof_3 w a) ≤ N (filterInProof_3 w c) ∧ (LeadInlCarrier s w c b ↔ N (filterInProof_3 w c) = N (filterInProof_3 w a)) := by
    intro Φ _ _ a b c p e w hw f ha hb
    obtain ⟨τ, -, p', e'⟩ := hT F G s g x F Φ a b (AlgHom.id _ _) inv.1 p
    rw [G.injective _ c (e'.trans e.symm)] at p'
    obtain ⟨t₃, n₃, h₃⟩ := hC F Φ a b c s w g φ x _ _ p p' inv.1 inv.2.1 (inv.2.2 Φ a b c p e) hw f (norm _ ha) (norm _ hb)
    have n := norm _ (closed Φ a b c p e w hw f ha hb)
    rwa [le_antisymm (uniq n₃ n) (uniq n n₃)] at h₃
  have swap : G.PointsCondition_8 fun _ _ _ a b c => ∀ w, ArithmeticCondition_4 s w → LeadInlCarrier s w a b → filterInProof_3 w a ∈ 𝒞 → filterInProof_3 w b = z →
      N z ≤ N (filterInProof_3 w c) ∧ LeadInlCarrier s w c a := by
    intro Φ _ _ a b c p e w hw f ha hb
    have := conv Φ b a c (symm p) (e.trans (add_comm _ _)) w hw (‹FilterCondition_7› F F Φ a b s w ((hR Φ s w).1 hw) f).1
      (hb ▸ zeroLocusGt) ha
    rw [hb] at this
    exact ⟨this.1, this.2.2 (le_antisymm (max _ (closed Φ a b c p e w hw f ha (hb ▸ zeroLocusGt))) this.1)⟩
  obtain ⟨Φ, _, _, a, b, p⟩ := (hP F F).1 g x inv.1
  obtain ⟨c, e, -⟩ := G.add a b (((hP F F).2 _ _ _).2.1.1 p).1
  obtain ⟨w, weak, expInProof_15, wbImpl, f⟩ := hE F F Φ a b s g η z p (chartImpl hη) ((hR F s z).1 (norm z zeroLocusGt).1)
  have hw : ArithmeticCondition_4 s w := (hSubMemIdeal F F Φ a b s w weak g p (expInProof_15 ▸ chartImpl hη) f).2 (wbImpl ▸ (norm z zeroLocusGt).1)
  have cc := closed Φ a b c p e w hw f (expInProof_15 ▸ c₁) (wbImpl ▸ zeroLocusGt)
  have free : LeadInlCarrier s w c b := by
    by_contra no
    obtain ⟨Ω, _, _, w₀, l, l', hEvalIdentity_84, e₁, e₂, evalIdentity, isOpenMemTarget, y, hy⟩ :=
      hW F Φ a b c s w g p weak f (expInProof_15 ▸ chartImpl hη) (chartImpl (norm _ cc)) no
    have al : ∀ (k : Φ →ₐ[AlgebraicClosureCarrier] Ω) (d : F →ₐ[AlgebraicClosureCarrier] Φ), filterInProof_3 w₀ k = w → filterInProof_3 w₀ (k.comp d) = filterInProof_3 w d :=
      fun k d h => h ▸ rfl
    have small := hS F G s g Ω w₀ (l.comp c) (l'.comp c) z hEvalIdentity_84 ((al _ _ e₂).trans (al _ _ e₁).symm)
      (al _ c e₁ ▸ chartImpl (norm _ cc)) (chartImpl (norm z zeroLocusGt)) (fun y h => isOpenMemTarget y (e₁ ▸ h)) fun Ψ _ _ a' b' c' p' e' u hu f' ha hb =>
        have caImpl : filterInProof_3 u a' ∈ 𝒞 := by rwa [ha, al _ c e₁]
        ⟨(swap Ψ a' b' c' p' e' u hu f' caImpl hb).2, chartImpl (norm _ (closed Ψ a' b' c' p' e' u hu f' caImpl (hb ▸ zeroLocusGt)))⟩
    rw [← G.map_pt, ← G.map_pt, e, map_add, map_add, G.map_pt, G.map_pt, G.map_pt, G.map_pt, evalIdentity,
      add_sub_add_right_eq_sub] at small
    exact hG F G s g Ω w₀ (l.comp a) (l'.comp a) ν m η m₀ hν fix (chartImpl hη) ((al _ _ e₁).trans expInProof_15)
      ((al _ _ e₂).trans expInProof_15) small y hy
  have eq := (conv Φ a b c p e w hw f (expInProof_15 ▸ c₁) (wbImpl ▸ zeroLocusGt)).2.1 free
  rw [expInProof_15] at eq
  exact (uniq h' (norm _ c₂)).trans ((max _ c₂).trans (((swap Φ a b c p e w hw f (expInProof_15 ▸ c₁) wbImpl).1.trans eq.le).trans
    (uniq (norm _ c₁) hη)))

end Arithmetic.AbelianHeights.SmoothPlaces
