module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.ArithmeticLogDiscrCondition
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PowerSavingExponent
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CastRingHomSeparableCondition
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NatDegreeCastRingHomCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial NumberField

theorem leftNeZeroOfMulKey (hH : MatrixZModIsHomogeneousCondition) (hS : NatDegreeCastRingHomCondition_2) (hC : LogMaxCondition_3) (hE : ArithmeticRangeCoeffCondition)
    (hT : MvPolynomialIsCoprimeCondition) (hR : IsCoprimeAbcStatementCondition) (hQ : ArithmeticLogDiscrCondition) {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n)
    (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (n + 1) δ A) : NatDegreeCastRingHomCondition n δ A := by
  intro g hg hsep B hB a b hab hNeInProof intermediateFieldAdjoin_53
  have hb : b ≠ 0 := left_ne_zero_of_mul hNeInProof
  have key := hF ℚ (Module.finrank_self ℚ) (matrixZMod_5 g) (hg ▸ hH g) (hS g (hg ▸ hn) hsep) B (hC g B hB)
    (a : 𝓞 ℚ) (b : 𝓞 ℚ) (hQ.2 b hb) (by rw [hE]; exact hQ.2 _ hNeInProof)
    (by rw [hQ.1, hR a b hab hb]; exact intermediateFieldAdjoin_53)
  rw [hR a b hab hb] at key
  have hc := hT (n + 1) (matrixZMod_5 g) a b _ hab hNeInProof (hE g a b)
  push_cast at key
  linarith

theorem natDegreeBound_39 (hS : CastRingHomSeparableCondition_16) (h3 : CastRingHomSeparableCondition_18) (hW : IccCardCondition) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hL : NatDegreeCastRingHomCondition (3 * f.natDegree) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (heightOneSpectrumValuation_4 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - powerSavingExponent f.natDegree A) := by
  obtain ⟨l₀, hl⟩ := hS f hsep
  obtain ⟨M, hM⟩ := h3 f A l₀ hsep hr hL hl
  have hη : 0 < powerSavingExponent f.natDegree A := by unfold powerSavingExponent; positivity
  have hLe_52 : powerSavingExponent f.natDegree A ≤ 1 / 2 := (hArithmeticEqBy hr).trans (by norm_num)
  obtain ⟨C, hC⟩ := hW (EvalPrimeCondition f) _ l₀ M hη hLe_52 hM
  exact ⟨C, fun X => hC X⟩
where
  hArithmeticEqBy {r : ℕ} {A : ℝ} (hr : 1 ≤ r) : powerSavingExponent r A ≤ 1 / 8 := by
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h8Impl : (8 : ℝ) ≤ 8 * r * (|A| + 1) := by nlinarith [abs_nonneg A]
    unfold powerSavingExponent
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem natDegreeBound_32 (hH : MatrixZModIsHomogeneousCondition) (hS : NatDegreeCastRingHomCondition_2) (hC : LogMaxCondition_3) (hE : ArithmeticRangeCoeffCondition)
    (hT : MvPolynomialIsCoprimeCondition) (hR : IsCoprimeAbcStatementCondition) (hQ : ArithmeticLogDiscrCondition) (extInProof_4 : CastRingHomSeparableCondition_16) (h3 : CastRingHomSeparableCondition_18) (hW : IccCardCondition)
    {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (heightOneSpectrumValuation_4 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - powerSavingExponent f.natDegree A) :=
  natDegreeBound_39 extInProof_4 h3 hW hsep hr (leftNeZeroOfMulKey hH hS hC hE hT hR hQ (by omega) hF)

theorem mulLeNatDegree (hH : MatrixZModIsHomogeneousCondition) (hS : NatDegreeCastRingHomCondition_2) (hC : LogMaxCondition_3) (hE : ArithmeticRangeCoeffCondition)
    (hT : MvPolynomialIsCoprimeCondition) (hR : IsCoprimeAbcStatementCondition) (hQ : ArithmeticLogDiscrCondition) (extInProof_4 : CastRingHomSeparableCondition_16) (h3 : CastRingHomSeparableCondition_18) (hW : IccCardCondition)
    (hM : CastRingHomSeparableCondition_17) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {k : ℕ}
    (hk : 2 ≤ k) {A : ℝ} (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(powerFreeCount f k X : ℝ) - powerFreeDensity f k * X| ≤ C * (X : ℝ) ^ (1 - powerSavingExponent f.natDegree A / 2) :=
  hM f k _ hsep hr hk (by unfold powerSavingExponent; positivity) (natDegreeBound_39.hArithmeticEqBy hr)
    (natDegreeBound_32 hH hS hC hE hT hR hQ extInProof_4 h3 hW hsep hr hF)

theorem primeSquarefree (hH : MatrixZModIsHomogeneousCondition) (hS : NatDegreeCastRingHomCondition_2) (hC : LogMaxCondition_3)
    (hE : ArithmeticRangeCoeffCondition) (hT : MvPolynomialIsCoprimeCondition) (hR : IsCoprimeAbcStatementCondition) (hQ : ArithmeticLogDiscrCondition) (extInProof_4 : CastRingHomSeparableCondition_16) (h3 : CastRingHomSeparableCondition_18)
    (hW : IccCardCondition) (hP : CastRingHomSeparableCondition_19) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : LocallySquarefreeOnUnits f) {A : ℝ}
    (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  hP f _ hsep hr hl (by unfold powerSavingExponent; positivity) (natDegreeBound_39.hArithmeticEqBy hr)
    (natDegreeBound_32 hH hS hC hE hT hR hQ extInProof_4 h3 hW hsep hr hF)

theorem leTransLogNonneg_3 (hH : NumberFieldMvPolynomialCondition_100) (hS : NumberFieldNatDegreeCondition_7) (hC : NumberFieldArithmeticCondition_2)
    (hE : NumberFieldArithmeticCondition_3) (hT : NumberFieldAevalCondition_2) (hB : NumberFieldArithmeticCondition) {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1)
    (hA : 0 ≤ A) (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 d (n + 1) δ A) : NumberFieldFinrankCondition_209 d n δ A := by
  intro F _ _ hd g hg hsep B hBd x hx
  obtain ⟨hz, hD, hrep⟩ := hB F
  obtain ⟨a, b, hb, rfl⟩ := hrep x
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hBd 0)
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 - δ := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_cases intermediateFieldAdjoin_53 : A * (Arithmetic.modularFormCard.logDiscr F + B) ≤ AbcStatement.ht ((a : F) / b)
  · have hvalImpl : Arithmetic.BinaryForms.rangeCoeff (mvPolynomialInProof_186 g) a b ≠ 0 := by
      intro h0
      have h1 := hE F g a b hb
      rw [h0] at h1
      have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
      have h2 : (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g ≠ 0 := mul_ne_zero (pow_ne_zero _ hb') hx
      exact h2 (by rw [← h1]; rfl)
    have key := hF F hd (mvPolynomialInProof_186 g) (hg ▸ hH F g) (hS F g (by omega) hsep) B (hC F g B hBd) a b hb hvalImpl intermediateFieldAdjoin_53
    have ht := hT F g a b hb hx
    rw [hg] at ht
    push_cast at key
    have : 0 ≤ ((n : ℝ) - 1 - δ) * A * (Arithmetic.modularFormCard.logDiscr F + B) := by positivity
    linarith
  · have h2 : ((n : ℝ) - 1 - δ) * AbcStatement.ht ((a : F) / b) ≤ ((n : ℝ) - 1 - δ) * (A * (Arithmetic.modularFormCard.logDiscr F + B)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp intermediateFieldAdjoin_53)) hn'
    have := hz g ((a : F) / b)
    linarith

theorem filterPos (hH : MatrixZModIsHomogeneousCondition) (hS : NatDegreeCastRingHomCondition_2) (hC : LogMaxCondition_3)
    (hE : ArithmeticRangeCoeffCondition) (hT : MvPolynomialIsCoprimeCondition) (hR : IsCoprimeAbcStatementCondition) (hQ : ArithmeticLogDiscrCondition) (extInProof_4 : CastRingHomSeparableCondition_16) (h3 : CastRingHomSeparableCondition_18)
    (hW : IccCardCondition) (hD : CastRingHomSeparableCondition_31) (hA : CastRingHomSeparableCondition_28) (separableInProof_21 : CoprimeFilterCondition) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (LocallySquarefreeOnUnits f → 0 < c) ∧ Filter.Tendsto (cardTotient f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (rangePrime f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) := by
  obtain ⟨c, h1, h2⟩ := hD separableInProof_21 f _ hsep hr (by unfold powerSavingExponent; positivity) (natDegreeBound_39.hArithmeticEqBy hr)
    (natDegreeBound_32 hH hS hC hE hT hR hQ extInProof_4 h3 hW hsep hr hF)
  refine ⟨c, fun hl => ?_, h1, h2⟩
  obtain ⟨c₀, hc₀, hle⟩ := hA f hsep hr hl
  have hpos : ∀ z, 0 < ((primorialInProof z).totient : ℝ) := fun z => by
    have : 0 < primorialInProof z := pow_pos (primorial_pos z) 2
    exact_mod_cast Nat.totient_pos.mpr this
  have hgeImpl : ∀ z, c₀ ≤ cardTotient f z := fun z => by
    unfold cardTotient
    rw [le_div_iff₀ (hpos z)]
    exact hle z
  exact lt_of_lt_of_le hc₀ (ge_of_tendsto' h1 hgeImpl)

end Arithmetic.PolynomialAbcCorollaries
