import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.SubringCongrCoeNegTheory

open Arithmetic.FunctionFieldCurves

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem bEqZero_5 (hL : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k' F'] (hg : 2 ≤ genusImpl k' F')
    (b : Derivation ℤ F' F') (hb : ∀ c, b (algebraMap k' F' c) = 0)
    (hreg : ∀ P : PlaceImpl k' F', P.oneLeFinrank 0 (b P.aevalIff_4)) : b = 0 := by
  obtain ⟨x, hx, -⟩ := (inferInstance : IrreducibleSubmoduleCondition k' F').heightOneSpectrumEqAsIdeal
  have hnc : ∀ c : k', x ≠ algebraMap k' F' c := by
    rintro c rfl
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.frameCondition k' F' x hnc
  let X : Frame k' F' := ⟨x, D, hD⟩
  let b' : Derivation k' F' F' :=
    { toFun := b
      map_add' := b.map_add
      map_smul' := fun c f => by
        show b (c • f) = c • b f
        rw [Algebra.smul_def, Algebra.smul_def, b.leibniz, hb, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := b.map_one_eq_zero
      leibniz' := b.leibniz }
  have hmul : ∀ f, b f = b x * D f := by
    intro f
    have h := congrArg (fun e : Derivation k' F' F' => e f) (hL.derivationCondition k' F' D b' x hD)
    simpa [b'] using h
  have hh : b x = 0 := by
    by_contra hNeInProof
    have hmem : b x ∈ pImpl k' (-X.K) := by
      rw [hL.placeCondition k' F']
      intro P
      have hz := P.evalIdentity_6 hL.ratFunc_3
      obtain ⟨hDz, hK⟩ := X.valuationIdentityDistinct hL.ratFunc hL.frameCondition hL.derivationCondition hL.ratFunc_9 P hz
      have hprodImpl : b x * D P.aevalIff_4 ≠ 0 := mul_ne_zero hNeInProof hDz
      have hr := hreg P
      rw [hmul] at hr
      have h0 := (P.valuationIdentityIff hprodImpl).mp hr
      rw [hL.unfoldVAdd k' F' P _ _ hNeInProof hDz] at h0
      refine Or.inr ?_
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, hK]
      change 0 ≤ P.valuationIdentity (b x) + P.valuationIdentity (X.D P.aevalIff_4) at h0
      omega
    have hdegImpl : (-X.K).asIdealEqP < 0 := by
      rw [EqnLocallyOpensToBaseData.mapNegEq, hL.ratFunc_7 k' F' X]
      omega
    rw [hL.arithmeticCondition_5 k' F' _ hdegImpl, Submodule.mem_bot] at hmem
    exact hNeInProof hmem
  ext f
  rw [hmul, hh, zero_mul, Derivation.zero_apply]

theorem derivationRestrictScalars : RedAlgebraMapMapAlgebraMapOnFunData (0 : Derivation ℤ k k) (0 : Derivation ℤ F F) := by
  intro c
  simp

theorem rangeInclusion_10 (hL : CardInjectiveSupportMonomialPrimes) (hE : ArithmeticSubringConditionCondition) [IrreducibleSubmoduleCondition k F] [IsAlgClosed k']
    (i₁ i₂ : k →+* k') (j₁ j₂ : F →+* F') (h₁ : AlgebraMapSubmoduleCondition i₁ j₁) (h₂ : AlgebraMapSubmoduleCondition i₂ j₂)
    (hi : ∀ c, ∃ c₀, i₂ c = i₁ c₀) (hg : 2 ≤ genusImpl k F) (f : F) : j₂ f ∈ Set.range j₁ := by
  obtain ⟨hA, -, hC, hD⟩ := hE
  obtain ⟨hPolynomialMembership, hgen, -, -, -, -, -, -⟩ := hA k F k' F' i₁ j₁ h₁
  have hSubringCongr := (hA k F k' F' i₂ j₂ h₂).2.2.2.2.2.2.2
  have := hPolynomialMembership
  apply hD k F k' F' i₁ j₁ h₁
  intro d' a' ha' hkill
  have hd₁ : ∀ c, d' (i₁ c) = 0 := by
    intro c
    have h := ha' (i₁ c)
    rw [← h₁.comm, hkill] at h
    exact (map_eq_zero_iff (algebraMap k' F') (algebraMap k' F').injective).mp h.symm
  have hd₂ : ∀ c, d' (i₂ c) = i₂ ((0 : Derivation ℤ k k) c) := by
    intro c
    obtain ⟨c₀, hc⟩ := hi c
    rw [hc, hd₁, Derivation.zero_apply, map_zero]
  obtain ⟨a₂, ha₂, hk₂⟩ := hSubringCongr 0 0 d' derivationRestrictScalars hd₂
  have hzeroImpl : ∀ P : PlaceImpl k F, P.oneLeFinrank 0 ((0 : Derivation ℤ F F) P.aevalIff_4) := fun P => by
    rw [Derivation.zero_apply]
    exact Or.inl rfl
  have hSequenceIdentity := (hC k F k' F' i₁ j₁ h₁ 0 0 d' a' derivationRestrictScalars ha'
    (fun f => by rw [hkill, Derivation.zero_apply, map_zero])).1.mp hzeroImpl
  have hSequenceIdentity_2 := (hC k F k' F' i₂ j₂ h₂ 0 0 d' a₂ derivationRestrictScalars ha₂ hk₂).1.mp hzeroImpl
  have hb : ∀ c, (a' - a₂) (algebraMap k' F' c) = 0 := by
    intro c
    rw [Derivation.sub_apply, ha' c, ha₂ c, sub_self]
  have hreg : ∀ P : PlaceImpl k' F', P.oneLeFinrank 0 ((a' - a₂) P.aevalIff_4) := fun P => by
    rw [Derivation.sub_apply]
    exact P.subEqAddNeg hL.unfoldVAdd hL.addValuationWithTop (hSequenceIdentity P) (hSequenceIdentity_2 P)
  have heq : a' = a₂ :=
    sub_eq_zero.mp (bEqZero_5 hL (hgen ▸ hg) _ hb hreg)
  rw [heq, hk₂, Derivation.zero_apply, map_zero]

end Arithmetic.FunctionFieldCurves.FieldOfModuli.SubringCongrCoeNegTheory

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

open SubringCongrCoeNegTheory

theorem hjRange : CoreConditionCondition_2 := by
  intro hL _ hE k F k' F' _ _ _ _ _ _ _ _ i j hj hg σ j' hj'
  have h₁ : ∀ f, j' f ∈ Set.range j :=
    rangeInclusion_10 hL hE i (i.comp σ.toRingHom) j j' hj hj' (fun c => ⟨σ c, rfl⟩) hg
  have h₂ : ∀ f, j f ∈ Set.range j' :=
    rangeInclusion_10 hL hE (i.comp σ.toRingHom) i j' j hj' hj (fun c => ⟨σ.symm c, by simp⟩) hg
  have hrange : j'.range = j.range := by
    ext y
    simp only [RingHom.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      exact h₁ f
    · rintro ⟨f, rfl⟩
      exact h₂ f
  let e : F ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => j.injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let e' : F ≃+* j'.range := RingEquiv.ofBijective j'.rangeRestrict
    ⟨fun a b h => j'.injective (congrArg Subtype.val h), j'.rangeRestrict_surjective⟩
  let J : F ≃+* F := (e'.trans (RingEquiv.subringCongr hrange)).trans e.symm
  have key : ∀ f, j (J f) = j' f := by
    intro f
    have h := congrArg Subtype.val (e.apply_symm_apply (RingEquiv.subringCongr hrange (e' f)))
    exact h
  refine ⟨J, fun c => j.injective ?_⟩
  rw [key, hj'.comm, hj.comm]
  rfl

end Arithmetic.FunctionFieldCurves.FieldOfModuli
