module
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeightsCondition2

@[expose] public section

namespace Arithmetic.AbelianHeights.SubringCarrier

private lemma bBound_43 {a b : WithBot ℕ∞} {d : ℕ} (ha : a + 1 = d)
    (hb : b + 2 ≤ d) : ¬ a ≤ b := by
  intro hab
  have h : (d : WithBot ℕ∞) ≤ b + 1 := by
    rw [← ha]
    gcongr
  induction b using WithBot.recBotCoe with
  | bot => simp at h
  | coe b =>
    induction b using ENat.recTopCoe with
    | top => norm_cast at hb
    | coe n =>
      rw [← WithBot.coe_ofNat, ← WithBot.coe_add] at hb
      have hb' : ((n + 2 : ℕ) : WithBot ℕ∞) ≤ d := by exact_mod_cast hb
      norm_cast at h hb'
      omega

theorem ringKrullDimSubmodule : ArithmeticAbelianHeightsCondition_194 := by
  intro hA hK k S R _ _ _ _ _ _ _ _ I hinj hI hdim Q hQ hle
  obtain ⟨d, hdR, hCoeffEqBy_4⟩ := hA k R
  have hdSImpl : ringKrullDim S = d := (hK S R hinj inferInstance).symm.trans hdR
  by_contra hlt
  have hQNeBot : Q ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro hAevalGtElim
    apply hx0
    apply hinj
    rw [map_zero, ← Ideal.mem_bot, ← hAevalGtElim]
    exact hle (Ideal.mem_map_of_mem _ hxI)
  have hQ1Impl : Q.height = 1 := by
    have h0 : Q.height ≠ 0 := fun h => hQNeBot (Ideal.height_eq_zero_iff_eq_bot.mp h)
    have h2 : Q.height < 2 := not_le.mp hlt
    generalize Q.height = h at h0 h2 ⊢
    induction h using ENat.recTopCoe with
    | top => simp at h2
    | coe n =>
      norm_cast at h0 h2 ⊢
      omega
  have extInProof_16 := hCoeffEqBy_4 Q hQ hQ1Impl
  set q := Q.comap (algebraMap S R)
  have hIq : I ≤ q := Ideal.map_le_iff_le_comap.mp hle
  have hSqImpl : ringKrullDim (S ⧸ q) = ringKrullDim (R ⧸ Q) :=
    (hK (S ⧸ q) (R ⧸ Q) Ideal.algebraMap_quotient_injective inferInstance).symm
  have hRingKrullDimIdentity : ringKrullDim (S ⧸ q) ≤ ringKrullDim (S ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIq) (Ideal.Quotient.factor_surjective hIq)
  exact bBound_43 extInProof_16 (hdSImpl ▸ hdim) (hSqImpl ▸ hRingKrullDimIdentity)

end Arithmetic.AbelianHeights.SubringCarrier
