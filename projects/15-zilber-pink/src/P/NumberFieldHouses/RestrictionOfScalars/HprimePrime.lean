import P.NumberFieldHouses.RestrictionOfScalars.ANePadicValInt
import P.NumberFieldHouses.RestrictionOfScalars.MatrixFinrankIdentity
import P.NumberFieldHouses.RestrictionOfScalars.DiagonalSub

open scoped Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module Matrix PairSubCondition

namespace SmulEqSmulLeTheory

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem matrixIdentity_643 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝓞 𝔽) :
    intMatrixCast K (funcGtCardIdentity ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ matrixFinrank_5 ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardIdentity, intMatrixCast, matrixFinrank_5, Matrix.one_apply]
  · simp [funcGtCardIdentity, intMatrixCast, matrixFinrank_5, Matrix.one_apply, h]

theorem matrixOfApplyEq {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : funcGtCardIdentity b (mvPolynomialFractionRing t) = intMatrixCast ℚ (funcGtCardIdentity ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [funcGtCardIdentity, mvPolynomialFractionRing, intMatrixCast, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

theorem reprIdentity_18 {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

theorem matrixFinrank_7 {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P] (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : matrixFinrank_6 P ω τ f * matrixFinrank_5 (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * matrixFinrank_6 P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [matrixFinrank_6, matrixFinrank_5, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, reprIdentity_18 ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]

end SmulEqSmulLeTheory

open SmulEqSmulLeTheory in
theorem hprimePrime : ArithmeticAllDegreesFormCondition_42 := by
  intro hprime hscImpl A 𝔽 _ _ ω E isIntegralInProof_184 π ι _ S
  classical
  obtain ⟨P, hSmulLe⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* AlgebraicClosureZMod P := Pair.finrankBound ⟨P, hSmulLe⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 hSmulLe
  obtain ⟨f, rEqZero, hf⟩ := cardEqPow_4 (P : ℕ) τ
  obtain ⟨a, b, ha0, hb0Impl, valuationInProof_89, hva, hvb, hbker⟩ := aNePadicValInt (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := matrixFinrankIdentity_2 (P : ℕ) ω τ hf hbker
  set V := matrixFinrank_6 (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (mvPolynomialFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : mvPolynomialFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [mvPolynomialFractionRing, h]
    rw [e, actIdentity, arithmeticActionEqEval]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (mvPolynomialFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : mvPolynomialFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [mvPolynomialFractionRing, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, actIdentity, arithmeticActionEqEval, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have valuationIdentity_58 : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map (intMatrixCast ℚ (funcGtCardIdentity ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (mvPolynomialFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, matrixOfApplyEq ω E.b_eq]
  have hstab : ∀ c, DerivationIntermediateFieldCondition X (matrixFinrank_5 ω c) := by
    intro c
    rw [DerivationIntermediateFieldCondition, ← matrixIdentity_643]
    refine (A.map_red_le_and_rel_le P _ _).1.trans ?_
    rw [valuationIdentity_58]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have hMatrixBound_15 : ∀ c : 𝓞 𝔽, c ≠ 0 → FiniteMassSubmoduleSystem.rank X - FiniteMassSubmoduleSystem.rank (X.map ((1 : Matrix ι ι (AlgebraicClosureZMod P)) ⊗ₖ matrixFinrank_5 ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteMassSubmoduleSystem.rank S := by
    intro c hc
    have h2 := (A.map_red_le_and_rel_le P (funcGtCardIdentity ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [valuationIdentity_58, smul_eq c hc, matrixIdentity_643] at h2
    have hidx := hscImpl A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (AlgebraicClosureZMod P)) ⊗ₖ matrixFinrank_5 ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteMassSubmoduleSystem.rank S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X) (B := X.map ((1 : Matrix ι ι (AlgebraicClosureZMod P)) ⊗ₖ matrixFinrank_5 ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : FiniteMassSubmoduleSystem.rank X = ((A.res P).M.rel X (X.map ((1 : Matrix ι ι (AlgebraicClosureZMod P)) ⊗ₖ matrixFinrank_5 ω c))).toReal +
        FiniteMassSubmoduleSystem.rank (X.map ((1 : Matrix ι ι (AlgebraicClosureZMod P)) ⊗ₖ matrixFinrank_5 ω c)) := by
      rw [FiniteMassSubmoduleSystem.rank, hsplit, ENNReal.toReal_add (FiniteMassSubmoduleSystem.relDistinct _ _) (FiniteMassSubmoduleSystem.relDistinct _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteMassSubmoduleSystem.rank S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have hFinrankIdentity_31 : FiniteMassSubmoduleSystem.rank X = (finrank ℚ 𝔽 : ℝ) * FiniteMassSubmoduleSystem.rank S := by
    rw [hX, A.rank_red, E.st.logLeNatAbs, Fintype.card_fin]
  have hLogEqMulZero : 0 ≤ FiniteMassSubmoduleSystem.rank S := ENNReal.toReal_nonneg
  have mulLeAdd : ∀ i : ℕ, FiniteMassSubmoduleSystem.rank (X.map (matrixInProof_108 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      FiniteMassSubmoduleSystem.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [matrixInProof_108, matrixFinrank, hτ]
    | succ i ih =>
      rw [← ih, ← isIntegralInProof_184 P (matrixInProof_108 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [matrixInProof_108, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := FiniteMassSubmoduleSystem.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (powDistinct_2 (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (powDistinct_2 (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := matrixIdentity_309 (matrixFinrank_5 (K := AlgebraicClosureZMod P) ω) V (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (matrixFinrank_7 ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, FiniteMassSubmoduleSystem.rank (X.map (matrixInProof_108 ι (V i))) = L := fun i => mulLeAdd i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hVa : V * matrixFinrank_5 (K := AlgebraicClosureZMod P) ω a = 0 := by
    rw [hV, matrixFinrank_7, valuationInProof_89]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have hupImpl := matrixBound_74 V X hVa (hstab a)
  have hca := hMatrixBound_15 a ha0
  have hlowImpl := matrixBound_64 X C V hC
  have hcb := hMatrixBound_15 b hb0Impl
  have hPadicValIntIdentity_2 : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have hPadicValIntIdentity_3 : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast rEqZero
  show FiniteMassSubmoduleSystem.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) = FiniteMassSubmoduleSystem.rank S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * FiniteMassSubmoduleSystem.rank S := by nlinarith
  have h2 : (f : ℝ) * FiniteMassSubmoduleSystem.rank S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')

end Arithmetic.AllDegreesForm
