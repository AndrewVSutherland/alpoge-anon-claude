import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem locFill_2 : GenConditionCondition_2 := by
  intro T hb hI h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have fromBlocksIdentity := hb L Ω F t₀ hB X b S M hM
  have id := hI L Ω F t₀ hB X b S M hM
  have de := h1 L Ω F t₀ hB X b S M hM
  have e : ∀ a a' g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) + -(a' * g ^ 7) * (g * X.D (a * g ^ 7)) := fun a a' g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  refine ⟨fun φ hφ => ⟨(fromBlocksIdentity 15).2.2.1 (affinePointSubset ?_ hφ), fun β hβ => ?_⟩, fun a ha a' ha' β => ?_⟩
  · rintro _ ⟨a, ha, a', ha', rfl⟩
    refine aMembership_8 (((fromBlocksIdentity 15).1 _).mpr fun β => ?_)
    have m := ((fromBlocksIdentity 7).1 a).mp ha β
    have m' := ((fromBlocksIdentity 7).1 a').mp ha' β
    exact e .. ▸ (M.ring hC β).add_mem (mul_mem m (de β _ m').1) (mul_mem (neg_mem m') (de β _ m).1)
  · obtain ⟨-, j0Impl, j1Impl, j2Impl, -⟩ := id β
    refine submoduleIdentitySubmodule (fun φ => ParTopCondition M β (φ * M.gen X β ^ 15)) (by simpa) ?_ (fun a a' h h' => add_mul a a' _ ▸ j1Impl _ _ h h')
      (fun c a hc h => ?_) hφ
    · rintro _ ⟨a, ha, a', ha', rfl⟩
      have m := ((fromBlocksIdentity 7).1 a).mp ha β
      have m' := ((fromBlocksIdentity 7).1 a').mp ha' β
      exact e .. ▸ j1Impl _ _ (j2Impl _ m _ ((de β _ m').2 hβ)) (j2Impl _ ((M.ring hC β).neg_mem m') _ ((de β _ m).2 hβ))
    · rw [Algebra.smul_def, mul_assoc]
      exact j2Impl _ (M.algebraMapMembership_3 hC hM.toValuationAlgebraMapInjRedData β hc) _ h
  have m := ((fromBlocksIdentity 7).1 a).mp ha β
  have m' := ((fromBlocksIdentity 7).1 a').mp ha' β
  have n' := (M.ring hC β).neg_mem m'
  obtain ⟨r1, r2⟩ := h2 L Ω F t₀ hB X b S M hM β _ m'
  have g1 := (hm.value β _ m).1
  have g2 : β.2.oneLeFinrank (if β ∈ S.rangeBound then 1 else 0) (M.red β.1 (M.gen X β * X.D (a * M.gen X β ^ 7))) := by
    split_ifs with h
    · exact (PlaceImpl.iffAlgebraMap _ hC (hm.value β _ (de β _ m).1).1).mp ((id β).2.2.2.2.1 _ ((de β _ m).2 h)).2
    · exact (hm.value β _ (de β _ m).1).1
  simp only [idealIdentity_6]
  rw [e, hM.polynomialIdentityIdentity_2 _ _ _ (hM.mulLeOne m.2.1 (de β _ m').1.2.1) (hM.mulLeOne n'.2.1 (de β _ m).1.2.1),
    hM.polynomialIdentityIdentity _ _ _ m.2.1 (de β _ m').1.2.1, hM.polynomialIdentityIdentity _ _ _ n'.2.1 (de β _ m).1.2.1, hM.redIdentity_7 m'.2.1]
  refine ⟨fun k1Impl k2Impl => ?_, fun hn k => hC.addValuationWithTop _ _ _ _ _ _ (by simpa using β.2.algebraMapInProof_3 hC.unfoldVAdd g1 (r2 hn k))
    (by simpa using β.2.algebraMapInProof_3 hC.unfoldVAdd (β.2.unfoldMapNeg hC.unfoldVAdd k) (hm.value β _ (de β _ m).1).1)⟩
  obtain ⟨s0, s1⟩ := r1 k2Impl
  have a0 : M.red β.1 (a * M.gen X β ^ 7) ≠ 0 := fun h => k1Impl ((PlaceImpl.iffAlgebraMap _ hC g1).mpr (.inl h))
  have oneMemPow := hC.unfoldVAdd _ _ β.2 _ _ a0 s0
  rw [(PlaceImpl.valuationIdentityIff_2 _ hC a0 g1).mp k1Impl, s1, zero_add] at oneMemPow
  rcases β.2.algebraMapInProof_3 hC.unfoldVAdd (β.2.unfoldMapNeg hC.unfoldVAdd (.inr k2Impl.ge)) g2 with h | h
  · rw [h, add_zero]
    exact ⟨mul_ne_zero a0 s0, oneMemPow⟩
  · refine ⟨fun h' => ?_, (β.2.valuationIdentityIdentity_9 hC (mul_ne_zero a0 s0) (by omega)).trans oneMemPow⟩
    rw [eq_neg_of_add_eq_zero_left h', β.2.valuationIdentityIdentity_6 hC.unfoldVAdd] at oneMemPow
    omega

end Arithmetic.Parshin.Loc
