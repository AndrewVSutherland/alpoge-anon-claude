module
public import P.DiophantineApplications.FunctionSizeBounds.ValueAlgebraMapMem
public import P.DiophantineApplications.FunctionSizeBounds.MatrixIdentity

@[expose] public section

noncomputable section
namespace Corollaries.Curves.TranscendentalCardAntidiagonalTheory
open Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma addLePow_216 (hG : ValuationCondition G) (g : ℕ) :
    (1 + g + 2 * g * g) * (2 * g) ≤ G^[6] g := by
  have h1 : (1 + g + 2 * g * g) * (2 * g) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.lt_or_ge g 2 with hg | hg
    · interval_cases g <;> norm_num
    · calc (1 + g + 2 * g * g) * (2 * g) = 4 * g ^ 3 + 2 * g ^ 2 + 2 * g := by ring
        _ ≤ g ^ 4 + 8 * g ^ 3 + 24 * g ^ 2 + 32 * g + 16 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
        _ = (g + 2) ^ 4 := by ring
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G g ≤ G^[6] g := by
    simpa using (iterateSuccPos G hG).2.2.2.1 1 6 g g (by norm_num) le_rfl
  exact h1.trans ((hG.2 g).trans h2)

omit [NumberField F] in
lemma degreeLeDerivative {P : F[X][X]} {g : ℕ} (hP : DegreeLe P g) :
    DegreeLe (derivative P) g := by
  refine ⟨(natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hP.1), fun i => ?_⟩
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((i : F[X]) + 1).natDegree = 0 := by
    rw [← Nat.cast_succ]; exact natDegree_natCast _
  rw [this, add_zero]
  exact hP.2 _

lemma pointsLePow_3 (hV : DerivationValuationCondition) (hG : ValuationCondition G) {P : F[X][X]} {t y : K} {g : ℕ}
    (hM : IsModel P t y) (hP : DegreeLe P g) {D : Derivation F K K} (hD : D t = 1) :
    {O : pointsImpl F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨hfin, hrank⟩ := IdealMvPolynomialCutMoveData.adjoinIntegralClosure hM
  have htrImpl := hM.transcendental
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have hLeadingCoeffNeLeadingCoeffNeZero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hLeadingCoeffIdentity_9 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  obtain ⟨V, R, hR0Impl, hDegreeLeMul, hDetIdentity⟩ :=
    rNeNatDegree hM hP (degreeLeDerivative hP) (mvPolynomialNeZero_19 hM)
  have pairInProof_27 : mvPolynomialInProof_21 t y (V * derivative P) = mvPolynomialInProof_21 t y (C R) := by
    simpa [mvPolynomialInProof_21, eval₂_mul, eval₂_C] using hDetIdentity
  have hsub : {O : pointsImpl F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ⊆
      ({O : pointsImpl F K | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (valueImpl O t) = 0}) ∪
        {O | R.eval (valueImpl O t) = 0} := by
    intro O hO
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hO ⊢
    by_cases hOMembership_3 : t ∈ O.1
    swap
    · exact Or.inl (Or.inl hOMembership_3)
    by_cases hl : P.leadingCoeff.eval (valueImpl O t) = 0
    · exact Or.inl (Or.inr hl)
    have hyO : y ∈ O.1 := yMembership_11 hV hM hOMembership_3 hl
    refine Or.inr ?_
    by_contra hValueEqZero_16
    apply hO
    refine ⟨hOMembership_3, hyO, valueAlgebraMapMem hV hM hD hOMembership_3 hyO fun hs => hValueEqZero_16 ?_⟩
    have e1 := (mvPolynomialEqEvalEval hV hOMembership_3 hyO (V * derivative P)).2
    have e2 := (mvPolynomialEqEvalEval hV hOMembership_3 hyO (C R)).2
    have e3Impl := (mvPolynomialEqEvalEval hV hOMembership_3 hyO (derivative P)).2
    calc R.eval (valueImpl O t) = (C R).evalEval (valueImpl O t) (valueImpl O y) := by rw [evalEval_C]
      _ = valueImpl O (mvPolynomialInProof_21 t y (C R)) := e2.symm
      _ = valueImpl O (mvPolynomialInProof_21 t y (V * derivative P)) := by rw [pairInProof_27]
      _ = (V * derivative P).evalEval (valueImpl O t) (valueImpl O y) := e1
      _ = V.evalEval (valueImpl O t) (valueImpl O y) *
          (derivative P).evalEval (valueImpl O t) (valueImpl O y) := evalEval_mul _   _ _ _
      _ = 0 := by rw [← e3Impl, hs, mul_zero]
  have hn : finrank F⟮t⟯ K ≤ g := by rw [hrank]; exact hP.1
  have hcountImpl : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
      R.natDegree * (2 * finrank F⟮t⟯ K) ≤ G^[6] g := by
    refine le_trans ?_ (addLePow_216 hG g)
    have e : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
        R.natDegree * (2 * finrank F⟮t⟯ K) =
        (1 + P.leadingCoeff.natDegree + R.natDegree) * (2 * finrank F⟮t⟯ K) := by ring
    rw [e]
    exact Nat.mul_le_mul (add_le_add (add_le_add le_rfl hLeadingCoeffIdentity_9) hDegreeLeMul) (Nat.mul_le_mul_left 2 hn)
  have h1 := pointsLeFinrank hV htrImpl hfin
  have h2 := pointsLeNatDegree hV htrImpl hfin hLeadingCoeffNeLeadingCoeffNeZero
  have h3 := pointsLeNatDegree hV htrImpl hfin hR0Impl
  refine (Set.encard_le_encard hsub).trans ?_
  refine (Set.encard_union_le _ _).trans ?_
  refine (add_le_add (Set.encard_union_le _ _) h3).trans ?_
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans ?_
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact ENat.natCast_le_natCast.mpr hcountImpl

lemma valueIdentity_56 (hV : DerivationValuationCondition) {O : pointsImpl F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : valueImpl O (x * z) = valueImpl O x * valueImpl O z := by
  obtain ⟨φ, hφ, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  simpa using h

lemma powBoundInProof_1766 (hG : ValuationCondition G) (g : ℕ) : 8 * (g + 1) ^ 3 ≤ G^[6] g := by
  have hmono : G^[2] g ≤ G^[6] g := (iterateSuccPos G hG).2.2.2.1 2 6 g g (by norm_num) le_rfl
  have h2 : G^[2] g = G (G g) := rfl
  have liftInProof_38 := hG.2 (G g)
  have hFInProof := hG.2 g
  have hself : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
  have h4 : g + 4 ≤ G g + 2 := by omega
  have e1 : (g + 4) ^ 4 ≤ (g + 4) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (g + 4) ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h4 _
  have e3Impl : 8 * (g + 1) ^ 3 ≤ (g + 4) ^ 4 := by nlinarith [sq_nonneg (g + 1), sq_nonneg (g + 4)]
  omega

lemma pointsLePow (hV : DerivationValuationCondition) (hG : ValuationCondition G) {P : F[X][X]} {t y : K} {g : ℕ}
    {H : ℝ} (hM : IsModel P t y) (hP : DegreeLe P g) (coeffInProof_61 : height P ≤ H) {a : K}
    (ha : InlCondition F t y g H a) (ha0 : a ≠ 0) :
    {O : pointsImpl F K | valueImpl O a = 0 ∨
      G^[6] g * (1 + H + ht (valueImpl O t) + ht (valueImpl O y)) < ht (valueImpl O a)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨A, B, hB0, gam_3, hBd, coeffInProof_56, coeffInProof_57, hrep⟩ := ha
  have hH : 0 ≤ H := (heightNonneg_3 P 0 0).1.trans coeffInProof_61
  obtain ⟨hfin, hrank⟩ := IdealMvPolynomialCutMoveData.adjoinIntegralClosure hM
  have hng : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have htrImpl := hM.transcendental
  have hBt : aeval t B ≠ 0 := fun h => htrImpl ⟨B, hB0, h⟩
  have hCB : mvPolynomialInProof_21 t y (C B) = aeval t B := by simp [mvPolynomialInProof_21]
  have hFibreIdentity : aeval t B * a = mvPolynomialInProof_21 t y A := hrep
  have hA0Impl : mvPolynomialInProof_21 t y A ≠ 0 := by rw [← hFibreIdentity]; exact mul_ne_zero hBt ha0
  obtain ⟨V, R, hR0Impl, hInsertNotMem, hDetIdentity⟩ := rNeNatDegree hM hP gam_3 hA0Impl
  have subfieldInvFun : mvPolynomialInProof_21 t y (C R) = aeval t R := by simp [mvPolynomialInProof_21]
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have hLeadingCoeffNeLeadingCoeffNeZero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hLeadingCoeffIdentity_10 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have hA : SizePolyCentreClassesData A g H := ⟨gam_3, coeffInProof_56⟩
  have hBs : SizePolyCentreClassesData (C B) g H := natDegreeCZeroLe hBd coeffInProof_57 hH
  have hPowEqOne_4 := powBoundInProof_1766 hG g
  have hsub : {O : pointsImpl F K | valueImpl O a = 0 ∨
      G^[6] g * (1 + H + ht (valueImpl O t) + ht (valueImpl O y)) < ht (valueImpl O a)} ⊆
      ({O | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (valueImpl O t) = 0}) ∪
      ({O | B.eval (valueImpl O t) = 0} ∪ {O | R.eval (valueImpl O t) = 0}) := by
    intro O hO
    by_cases hOMembership_3 : t ∈ O.1
    swap
    · exact Or.inl (Or.inl hOMembership_3)
    by_cases hlc : P.leadingCoeff.eval (valueImpl O t) = 0
    · exact Or.inl (Or.inr hlc)
    by_cases hOneBound_30 : B.eval (valueImpl O t) = 0
    · exact Or.inr (Or.inl hOneBound_30)
    by_cases hValueEqZero_16 : R.eval (valueImpl O t) = 0
    · exact Or.inr (Or.inr hValueEqZero_16)
    exfalso
    have hyO := yMembership_11 hV hM hOMembership_3 hlc
    obtain ⟨hAO, hAv⟩ := mvPolynomialEqEvalEval hV hOMembership_3 hyO A
    obtain ⟨hBSubsetO, hPowIdentity_378⟩ := mvPolynomialEqEvalEval hV hOMembership_3 hyO (C B)
    obtain ⟨hVdisj, -⟩ := mvPolynomialEqEvalEval hV hOMembership_3 hyO V
    obtain ⟨-, hPowIdentity_62⟩ := mvPolynomialEqEvalEval hV hOMembership_3 hyO (C R)
    rw [hCB, evalEval_C] at hPowIdentity_378
    rw [hCB] at hBSubsetO
    rw [subfieldInvFun, evalEval_C] at hPowIdentity_62
    have hEvalEvalDistinct_2 : A.evalEval (valueImpl O t) (valueImpl O y) ≠ 0 := by
      intro h0
      apply hValueEqZero_16
      rw [← hPowIdentity_62, ← hDetIdentity, valueIdentity_56 hV hVdisj hAO, hAv, h0, mul_zero]
    obtain ⟨hEncardUnionLe_4, hIndepIdentity_50⟩ := valueValuationMem hV hBSubsetO (by rw [hPowIdentity_378]; exact hOneBound_30)
    have hAEqAeval : a = (aeval t B)⁻¹ * mvPolynomialInProof_21 t y A := by
      rw [← hFibreIdentity, ← mul_assoc, inv_mul_cancel₀ hBt, one_mul]
    have hva : valueImpl O a = (B.eval (valueImpl O t))⁻¹ * A.evalEval (valueImpl O t) (valueImpl O y) := by
      rw [hAEqAeval, valueIdentity_56 hV hEncardUnionLe_4 hAO, hIndepIdentity_50, hPowIdentity_378, hAv]
    rcases hO with h0 | hhi
    · rw [hva] at h0
      exact mul_ne_zero (inv_ne_zero hOneBound_30) hEvalEvalDistinct_2 h0
    · rw [hva] at hhi
      have hx := valueNonneg_18 (valueImpl O t)
      have hz := valueNonneg_18 (valueImpl O y)
      have e1 := mulLeAdd_5 (B.eval (valueImpl O t))⁻¹ (A.evalEval (valueImpl O t) (valueImpl O y))
      rw [abcStatementIdentity_2] at e1
      have e2 := evalEvalLeLog hBs (valueImpl O t) (valueImpl O y)
      rw [evalEval_C] at e2
      have e3Impl := evalEvalLeLog hA (valueImpl O t) (valueImpl O y)
      have differentiableOnEqExp : Real.log (g + 1) ≤ g := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity)
        linarith
      set c : ℝ := ((G^[6] g : ℕ) : ℝ) with hc
      have hPowIdentity_707 : (8 * (g + 1) ^ 3 : ℝ) ≤ c := by rw [hc]; exact_mod_cast hPowEqOne_4
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      have k1Impl : (4 * g : ℝ) ≤ c := by nlinarith
      have k2Impl : (2 * (g + 1) ^ 2 : ℝ) ≤ c := by nlinarith
      have k3 : (2 * (g + 1) ^ 2 * g : ℝ) ≤ c := by nlinarith
      have prodEqMul := mul_le_mul_of_nonneg_right k2Impl hH
      have maxLeMaxRightMap := mul_le_mul_of_nonneg_right k3 hx
      have modelInProof := mul_le_mul_of_nonneg_right k3 hz
      nlinarith
  have h1 := pointsLeFinrank hV htrImpl hfin
  have h2 := pointsLeNatDegree hV htrImpl hfin hLeadingCoeffNeLeadingCoeffNeZero
  have h3 := pointsLeNatDegree hV htrImpl hfin hB0
  have h4 := pointsLeNatDegree hV htrImpl hfin hR0Impl
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans
    ((add_le_add ((Set.encard_union_le _ _).trans (add_le_add h1 h2))
      ((Set.encard_union_le _ _).trans (add_le_add h3 h4))).trans ?_))
  norm_cast
  set n := finrank F⟮t⟯ K
  have f2 : P.leadingCoeff.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul hLeadingCoeffIdentity_10 (by omega)
  have f3Impl : B.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul hBd (by omega)
  have f4 : R.natDegree * (2 * n) ≤ 2 * g * g * (2 * g) := Nat.mul_le_mul hInsertNotMem (by omega)
  have f5 : 2 * g + g * (2 * g) + (g * (2 * g) + 2 * g * g * (2 * g)) ≤ 8 * (g + 1) ^ 3 := by
    nlinarith [sq_nonneg g]
  omega

end Corollaries.Curves.TranscendentalCardAntidiagonalTheory
