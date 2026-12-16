import P.ArithmeticMiyaokaYau.FunctionDegrees.PullRel
noncomputable section
namespace Arithmetic.EffectiveFormImpl.PullRelTheory
open FunctionFieldCurves

def totalDegreeEqElim (g n : ℕ) : ℕ := g + 1 + (n + 1) ^ 2

theorem iffPlaceAlgebraMap (L : CardInjectiveSupportMonomialPrimes) (fd : ArithmeticEffectiveFormCondition_4) (rep : InlCondition) {C : FieldAlgTopParData} {n g : ℕ} (hn : C.TotalDegreeTopCondition n)
    (hg : genusImpl ℂ C.K ≤ g) (u : C.K) :
    (∃ P : PlaceImpl ℂ C.K, ∀ Q, Q.oneLeFinrank 1 u ↔ Q = P) ↔ Z u u ∧ ∀ y, C.analyticAtIdentity (totalDegreeEqElim g n) y ≠ 0 →
      Z u (C.analyticAtIdentity (totalDegreeEqElim g n) y) → ¬Z u (C.analyticAtIdentity (totalDegreeEqElim g n) y)⁻¹ ∧
        ∀ a : ℂ, a ≠ 0 → ¬Z u (C.analyticAtIdentity (totalDegreeEqElim g n) y - algebraMap ℂ C.K a) := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨⟨P, (hP P).2 rfl, (hP P).2 rfl⟩, fun y hy ⟨Q, hAevalEqZero_3, hQf⟩ => ⟨?_, ?_⟩⟩
    · rintro ⟨Q', pullInProof_27, pullInProof_29⟩
      have e : Q' = Q := ((hP Q').1 pullInProof_27).trans ((hP Q).1 hAevalEqZero_3).symm
      rw [e] at pullInProof_29
      rw [valuationIff_3 Q hy] at hQf
      rw [valuationIff_3 Q (inv_ne_zero hy), orderIdentity L Q hy] at pullInProof_29
      omega
    · rintro a ha ⟨Q', pullInProof_27, pullInProof_29⟩
      have e : Q' = Q := ((hP Q').1 pullInProof_27).trans ((hP Q).1 hAevalEqZero_3).symm
      rw [e] at pullInProof_29
      have := subEqAddNeg L Q hQf pullInProof_29
      rw [sub_sub_cancel] at this
      exact notAlgebraMap L Q ha this
  · rintro ⟨⟨P, hAsIdealIff, -⟩, h⟩
    refine ⟨P, fun Q => ⟨fun hQ => ?_, fun e => e ▸ hAsIdealIff⟩⟩
    by_contra hNeInProof
    obtain ⟨f, hfd, hf⟩ := (fd ℂ C.K).single P
    obtain ⟨y, rfl⟩ := (rep C n hn).2 f (totalDegreeEqElim g n)
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right hg 1)) _)
    have rEqZero : C.analyticAtIdentity (totalDegreeEqElim g n) y ≠ 0 := fun h0 => hNeInProof ((hf Q).1 (Or.inl h0))
    obtain ⟨h1, h2⟩ := h y rEqZero ⟨P, hAsIdealIff, (hf P).2 rfl⟩
    have hQf : ¬Q.oneLeFinrank 1 (C.analyticAtIdentity (totalDegreeEqElim g n) y) := fun h' => hNeInProof ((hf Q).1 h')
    by_cases h0 : Q.oneLeFinrank 0 (C.analyticAtIdentity (totalDegreeEqElim g n) y)
    · have hvImpl := L.ratFunc_2 ℂ C.K Q _ h0
      by_cases ha : Q.val (C.analyticAtIdentity (totalDegreeEqElim g n) y) = 0
      · rw [ha, map_zero, sub_zero] at hvImpl
        exact hQf hvImpl
      · exact h2 _ ha ⟨Q, hQ, hvImpl⟩
    · refine h1 ⟨Q, hQ, Or.inr ?_⟩
      rw [orderIdentity L Q rEqZero]
      rw [valuationIff_3 Q rEqZero] at h0
      omega

theorem submoduleIff_45 (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (tendstoGtCoeff : GraphEtaleCoordinatesSubmoduleData) (fd : ArithmeticEffectiveFormCondition_4) (rep : InlCondition)
    (rel : CoprimeCoeffConditionCondition) (kl : ModelConditionSubmonoidEndLamParData) {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData} {u : ∀ π x, (C π x).K}
    (hc : submonoidEnd Γ C) (hu : LamToNatCondition Γ C u) :
    submoduleInProof_43 Γ fun π x => ∃ P : PlaceImpl ℂ (C π x).K, ∀ Q, Q.oneLeFinrank 1 (u π x) ↔ Q = P := by
  obtain ⟨n, matrixInProof_26, hn⟩ := hc.1
  obtain ⟨g, tg, hg⟩ := kl.modelCondition hc
  have explicitBounds_8 : lamInProof fun π => totalDegreeEqElim (g π) (n π) :=
    (tg.add (.const 1)).add ((matrixInProof_26.add (.const 1)).pow (.const 2))
  refine submoduleInProof_43.congr ?_ fun π x => iffPlaceAlgebraMap L fd rep (hn π x) (hg π x) (u π x)
  refine dl.and (submoduleGt_40 dl tendstoGtCoeff rel kl hc hu hu) (dl.encodeInProof_3 fun Γ' ρ a ha => ?_)
  have hc' := hc.pull ρ
  have hf := kl.el hc' (explicitBounds_8.comp ρ.powDvdIdeal) ha
  refine dl.imp (dl.not (kl.eq hc' hf (kl.zero hc'))) (dl.imp (submoduleGt_40 dl tendstoGtCoeff rel kl hc' (hu.pull ρ) hf)
    (dl.and (dl.not (submoduleGt_40 dl tendstoGtCoeff rel kl hc' (hu.pull ρ) (kl.inv hc' hf)))
      (dl.complexInProof fun Γ'' ρ' b hb => ?_)))
  have hcImpl := hc'.pull ρ'
  exact dl.imp (tendstoGtCoeff.ne hb tendstoGtCoeff.zero) (dl.not (submoduleGt_40 dl tendstoGtCoeff rel kl hcImpl ((hu.pull ρ).pull ρ')
    (kl.sub hcImpl (hf.pull ρ') (kl.const hcImpl hb))))

end Arithmetic.EffectiveFormImpl.PullRelTheory
