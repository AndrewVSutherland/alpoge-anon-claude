import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module
open scoped NNReal Classical

private theorem valueEqZero_2 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (cl : CardInjectiveSupportMonomialPrimes)
    (P : PlaceImpl k F) : P.val 0 = 0 := (P.iffAlgebraMap cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem aNeZero {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    {P : PlaceImpl k F} {a : F} (h : P.valuationIdentity a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuationEqWithZero

theorem ncardStrongInductionOn : ArithmeticCondition_201 := by
  intro cl hK L Ω F _ _ _ _ _ b hb _ X S M hM s
  have hV := hM.toValuationAlgebraMapInjRedData
  have K := hK L Ω F b S M.toValuationRedRedData hb hV
  induction hn : s.ncard using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  intro ⟨i₁, hi₁⟩ hclImpl
  by_contra hNeInProof
  obtain ⟨i₀, hi₀⟩ := (Set.ne_univ_iff_exists_notMem s).1 hNeInProof
  have side : ∀ x (β : S.endInProof), M.Over x β → ((M.sp x).1 ∈ s ↔ β.1 ∈ s) := fun x β h => by
    rcases h with h | h <;> rw [h]
    exact ⟨fun h => by simpa only [S.hTopIdentity] using hclImpl _ h, hclImpl β⟩
  obtain ⟨P₀⟩ := (cl.ratFunc_8 L (S.K i₀)).nonempty
  obtain ⟨P₁⟩ := (cl.ratFunc_8 L (S.K i₁)).nonempty
  obtain ⟨x₀, hx₀⟩ := hM.hitImpl ⟨i₀, P₀⟩
  obtain ⟨y, hy⟩ := hM.hitImpl ⟨i₁, P₁⟩
  have off : ∀ x (β : S.endInProof), β.1 ∈ s → M.Over x β → x ≠ x₀ := fun x β hβ h e =>
    hi₀ ((side _ _ hx₀).1 (e ▸ (side _ _ h).2 hβ))
  have hp := y.evalIdentity_6 cl.ratFunc_3
  obtain ⟨a₀, h1, h2⟩ := cl.placeCondition_3 Ω F {y} x₀ (fun _ => y.aevalIff_4) (fun _ => 2)
    (by simpa using (off y _ hi₁ hy).symm)
  replace h1 := h1 y (by simp)
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    rw [zero_sub, y.valuationIdentityIff (neg_ne_zero.2 (y.aevalIffNeZero cl.ratFunc_3)), y.valuationIdentityIdentity_6 cl.unfoldVAdd] at h1
    omega
  have h3 : y.oneLeFinrank 1 a₀ := by simpa using cl.addValuationWithTop _ _ y 1 _ _ (y.leTransInProof (by norm_num) h1) (Or.inr hp.ge)
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image s (fun i => M.v i a₀) s.toFinite ⟨i₁, hi₁⟩
  obtain ⟨c, hc⟩ := K.scale j a₀ ha₀
  have smImpl : ∀ (x : PlaceImpl Ω F) m, x.oneLeFinrank m a₀ → x.oneLeFinrank m (c • a₀) := fun x m h => by
    simpa [Algebra.smul_def] using x.algebraMapInProof_3 cl.unfoldVAdd (x.algebraMapInProof_4 cl.ratFunc c) h
  have int : ∀ i ∈ s, M.v i (c • a₀) ≤ 1 := fun i hi => by
    rw [← hc, K.smul, K.smul]
    exact mul_le_mul_right (hmax i hi) _
  have hO : ∀ β : S.endInProof, β.1 ∈ s → c • a₀ ∈ M.idealMvPowerSeries β := fun β hβ => ⟨fun x hx => smImpl x 0 (by
    by_cases h : x = y
    · exact h ▸ y.leTransInProof (by norm_num) h3
    · exact h2 x (by simpa using h) (off x β hβ hx)), int _ hβ, int _ (hclImpl β hβ)⟩
  have unit : ∀ β : S.endInProof, β.1 ∈ s → ∀ x, M.Over x β → (M.v β.1 (c • a₀) = 1 ↔ b (x.val (c • a₀)) = 1) := by
    intro β hβ x hx
    obtain ⟨l, hl⟩ := cl.ratFunc_15 L _ (M.red β.1 (c • a₀)) fun P => (hM.value ⟨β.1, P⟩ _ (hO _ hβ)).1
    rw [hb.iffMapAddEqOfLtRightAlgebraMap ((hM.value β _ (hO _ hβ)).2 x hx), hV.redIff (int _ hβ), hl,
      β.2.algebraMapEqC cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2]
    simp
  have hout : i₁ ∉ {i ∈ s | M.v i (c • a₀) = 1} := fun h => by
    have := (unit ⟨i₁, P₁⟩ hi₁ y hy).1 h.2
    rw [(y.iffAlgebraMap cl (y.leTransInProof (by norm_num) (smImpl y 1 h3))).2 (smImpl y 1 h3)] at this
    simp at this
  refine hout (Set.eq_univ_iff_forall.1 (ih _ (hn ▸ Set.ncard_lt_ncard ⟨Set.sep_subset _ _, fun h => hout (h hi₁)⟩
    s.toFinite) {i ∈ s | M.v i (c • a₀) = 1} rfl ⟨j, hj, hc⟩ fun β hβ => ⟨hclImpl β hβ.1, ?_⟩) i₁)
  obtain ⟨x, hx⟩ := hM.hitImpl β
  have hx' : M.Over x (S.topInProof β) := hx.symm.imp id fun h => by rw [S.hTopIdentity, h]
  exact (unit _ (hclImpl β hβ.1) x hx').2 ((unit β hβ.1 x hx).1 hβ.2)

end Arithmetic.FunctionFieldCurves.NodalReduction
