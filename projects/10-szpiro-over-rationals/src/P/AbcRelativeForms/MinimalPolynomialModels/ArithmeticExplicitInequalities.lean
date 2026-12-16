module
public import P.AbcRelativeForms.MinimalPolynomialModels.EmptyConj

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core MvPolynomial IntermediateField

namespace SelfMemRangeSuccConsValTwoTheory

def rangeInProof_107 (G : ℕ → ℕ) (b : ℕ) : ℕ := ∑ i ∈ Finset.range (b + 1), G i

theorem monotoneRange_2 (G : ℕ → ℕ) : Monotone (rangeInProof_107 G) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

theorem rangeBound_69 (G : ℕ → ℕ) (b : ℕ) : G b ≤ rangeInProof_107 G b :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)

def arithmeticExplicitInequalities_17 (F V : ℕ → ℕ) (b : ℕ) : ℕ :=
  F (F (V b + 2 * b + 2) + (V b + 2 * b + 2)) + (F (V b + 2 * b + 2) + (V b + 2 * b + 2))

theorem supportCoeffLeNatAbs_4 {σ : Type} (c : ℤ) : supportCoeff (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold supportCoeff
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem mvPolynomialInProof_423 {X : ℕ} {σ : Type} : MatrixDerivationCondition X 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, supportCoeffLeNatAbs_4]
  simp

theorem mvPolynomialInProof_78 {X : ℕ} (hX : 2 ≤ X) {σ : Type} (i : σ) : MatrixDerivationCondition X 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X], ?_⟩
  unfold supportCoeff
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using (by omega : 1 ≤ X)

theorem mvPolynomialInProof_284 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : MatrixDerivationCondition X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [supportCoeffLeNatAbs_4]; exact h⟩

theorem sizeInProof_2 (hSC : MvPolynomialMaxCondition) {X a b : ℕ} (hX : 2 ≤ X) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : MatrixDerivationCondition X a P) (hab : a ≤ b) : MatrixDerivationCondition X b P :=
  (hSC σ X a b P P hX).1 h hab

theorem mvPolynomialInProof_951 (hSC : MvPolynomialMaxCondition) {X : ℕ} (hX : 2 ≤ X) {σ : Type} :
    ∀ (n : ℕ) (f : Fin n → σ), MatrixDerivationCondition X n (∏ i, (MvPolynomial.X (f i) : MvPolynomial σ ℤ))
  | 0, f => by simpa using mvPolynomialInProof_423 (σ := σ) (X := X)
  | n + 1, f => by
    rw [Fin.prod_univ_succ]
    have h := (hSC σ X 1 n _ _ hX).2.2.2.1 (mvPolynomialInProof_78 hX (f 0)) (mvPolynomialInProof_951 hSC hX n fun i => f i.succ)
    rwa [Nat.add_comm 1 n] at h

theorem numberFieldEqOne_2 {X s : ℕ} (hX : 2 ≤ X) (n : ℕ) : DerivationMvPolynomialCondition X n (1 : integralClosureIntermediateField s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem ncardLeNcardToFiniteMap (scaleInProof_6 : MaxDerivationCondition) {X a n s : ℕ} {K : intermediateFieldInProof_17 s} {f : K} (hX : 2 ≤ X) (h : ArithmeticSubmoduleMatrixCondition X a f)
    (han : a ≤ n) : ArithmeticSubmoduleMatrixCondition X n f := by
  obtain ⟨y, z, hy, hz, subIsSymm, sz, hz0Impl, e⟩ := h
  exact ⟨y, z, hy, hz, (scaleInProof_6 s X a n y y hX).1 subIsSymm han, (scaleInProof_6 s X a n z z hX).1 sz han, hz0Impl, e⟩

theorem oneMemOneNeZero {X n s : ℕ} {K : intermediateFieldInProof_17 s} (hX : 2 ≤ X) : ArithmeticSubmoduleMatrixCondition X n (1 : K) :=
  ⟨1, 1, by simpa using one_mem K, by simpa using one_mem K, numberFieldEqOne_2 hX n, numberFieldEqOne_2 hX n, one_ne_zero,
    by simp⟩

theorem valueNeZero_357 {K : Type} [Field K] (a : K) : intermediateFieldElim a ≠ 0 := by
  unfold intermediateFieldElim
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem unfoldInProof_10 {X n s : ℕ} {K : intermediateFieldInProof_17 s} (hX : 2 ≤ X) {a : K} (h : ArithmeticSubmoduleMatrixCondition X n a) : ArithmeticSubmoduleMatrixCondition X n (intermediateFieldElim a) := by
  unfold intermediateFieldElim
  split_ifs
  · exact oneMemOneNeZero hX
  · exact h

theorem derivationMvPolynomialNe (scaleInProof_6 : MaxDerivationCondition) {X s : ℕ} (hX : 2 ≤ X) (K : intermediateFieldInProof_17 s) (i : Fin s) :
    algebraMapMvPolynomial K i ≠ 0 ∧ ArithmeticSubmoduleMatrixCondition X 1 (algebraMapMvPolynomial K i) := by
  have hcoe : ((derivationInProof_4 (MvPolynomial.X i) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
      algebraMap (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s) (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨(map_ne_zero_iff _ (algebraMap (fractionRingAlgebraicClosure s) K).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s))).mpr (X_ne_zero i)),
    derivationInProof_4 (MvPolynomial.X i), 1, ?_, by simpa using one_mem K,
    (scaleInProof_6 s X 1 1 0 0 hX).2.2.2.2.1 _ (mvPolynomialInProof_78 hX i), numberFieldEqOne_2 hX 1, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

theorem isIntegralInProof_169 {s : ℕ} (Θ : integralClosureIntermediateField s) : IsIntegral (fractionRingAlgebraicClosure s) (Θ : algebraicClosureIntegralClosure s) :=
  IsIntegral.tower_top (A := fractionRingAlgebraicClosure s) (Θ.2 : IsIntegral (mvPolynomialFractionRing_2 s) (Θ : algebraicClosureIntegralClosure s))

theorem finiteDimensionalInProof_32 {s : ℕ} (Θ : integralClosureIntermediateField s) : FiniteDimensional (fractionRingAlgebraicClosure s) (intermediateFieldInProof_38 Θ) :=
  IntermediateField.adjoin.finiteDimensional (isIntegralInProof_169 Θ)

theorem finrankLeMinpoly_3 {s : ℕ} (Θ : integralClosureIntermediateField s) :
    Module.finrank (fractionRingAlgebraicClosure s) (intermediateFieldInProof_38 Θ) ≤ (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree := by
  have hΘ : IsIntegral (mvPolynomialFractionRing_2 s) Θ := integralClosure.isIntegral Θ
  have hm := minpoly.monic hΘ
  rw [IntermediateField.adjoin.finrank (isIntegralInProof_169 Θ)]
  have h0 : Polynomial.aeval (Θ : algebraicClosureIntegralClosure s) ((minpoly (mvPolynomialFractionRing_2 s) Θ).map (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s))) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have h := Polynomial.aeval_algHom_apply (integralClosureIntermediateField s).val Θ (minpoly (mvPolynomialFractionRing_2 s) Θ)
    rw [minpoly.aeval, map_zero] at h
    exact h
  calc (minpoly (fractionRingAlgebraicClosure s) (Θ : algebraicClosureIntegralClosure s)).natDegree
      ≤ ((minpoly (mvPolynomialFractionRing_2 s) Θ).map (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s))).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h0) (hm.map _).ne_zero
    _ = (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree := hm.natDegree_map _

theorem finsuppMembershipDistinct (hSC : MvPolynomialMaxCondition) (scaleInProof_6 : MaxDerivationCondition) {F V : ℕ → ℕ}
    (hF : IntermediateFieldFiniteDimensional_6 F) (hV : ConjCondition V) (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ)
    (𝔽 : MinpolyNatDegreeDerivationMinpoly X b₀ s d t c) (𝒟 : IntermediateFieldDerivationCoordData (intermediateFieldInProof_38 𝔽.Θ)) (S : Finset (Frame d s))
    (𝒯 : RootParPosEmptyData 𝒟 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) X b₁ S) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hb₁ : b₁ ≤ b)
    (hs : s ≤ b) (hd : d ≤ b) (hc : ∀ i, c i ≠ 0 ∧ c i ≠ 1) (φ : ArithmeticSubmoduleMatrixCarrier_2 d s S) :
    𝒯.finsuppMembership φ ≠ 0 ∧ ArithmeticSubmoduleMatrixCondition X (arithmeticExplicitInequalities_17 F V b) (𝒯.finsuppMembership φ) := by
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = V b + 2 * b + 2 := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = F B₀ + B₀ := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = F B₁ + B₁ := ⟨_, rfl⟩
  have hfi : arithmeticExplicitInequalities_17 F V b = B₂ := by rw [arithmeticExplicitInequalities_17, ← hB₀, ← hB₁, ← hB₂]
  rw [hfi]
  haveI : FiniteDimensional (fractionRingAlgebraicClosure s) (intermediateFieldInProof_38 𝔽.Θ) := finiteDimensionalInProof_32 𝔽.Θ
  have hrank : ∀ n, b ≤ n → Module.finrank (fractionRingAlgebraicClosure s) (intermediateFieldInProof_38 𝔽.Θ) ≤ n := fun n hn =>
    (finrankLeMinpoly_3 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans hn))
  have hclosureImpl := fun n (hn : b ≤ n) => hF X n s (intermediateFieldInProof_38 𝔽.Θ) 𝒟 hX (hs.trans hn) (hrank n hn)
  have hConj_15 : b ≤ B₀ := by omega
  have hConj_16 : b ≤ B₁ := by omega
  have hConj_10 : b ≤ B₂ := by omega
  have hConj_8 : F B₀ ≤ B₁ := by omega
  have hConj_11 : F B₁ ≤ B₂ := by omega
  have hMapIntCastIdentity_2 : 𝔽.χ (𝔽.g₀ : integralClosureIntermediateField s) = (𝔽.g₀ : ℂ) := map_intCast 𝔽.χ 𝔽.g₀
  have hg0 : (𝔽.g₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr 𝔽.hg.1
  have hgIImpl : (𝔽.g₀ : integralClosureIntermediateField s) ≠ 0 := fun h => hg0 (by rw [← hMapIntCastIdentity_2, h, map_zero])
  have hMaxEqAdd : ((𝔽.g₀ : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) = (𝔽.g₀ : algebraicClosureIntegralClosure s) := map_intCast (integralClosureIntermediateField s).val 𝔽.g₀
  have hConj_12 : (𝔽.g₀ : algebraicClosureIntegralClosure s) ≠ 0 := by
    intro h
    apply hgIImpl
    apply Subtype.ext
    rw [hMaxEqAdd, h]
    rfl
  have hConjIdentity_7 : ∀ i, ((𝔽.conj i : intermediateFieldInProof_38 𝔽.Θ) : algebraicClosureIntegralClosure s) = (𝔽.y i : algebraicClosureIntegralClosure s) / (𝔽.g₀ : algebraicClosureIntegralClosure s) := by
    intro i
    show (intermediateFieldInProof_38 𝔽.Θ).val (⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : intermediateFieldInProof_38 𝔽.Θ)) = _
    rw [map_div₀, map_intCast]
    rfl
  have hx0 : ∀ i, 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : algebraicClosureIntegralClosure s) / 𝔽.g₀ = 0 := by
      rw [← hConjIdentity_7]
      exact congrArg Subtype.val h
    rcases div_eq_zero_iff.mp h1 with h1 | h1
    · have h3 : 𝔽.y i = 0 := Subtype.ext h1
      have h2 := (𝔽.hy i).2.2
      rw [h3, map_zero] at h2
      exact (hc i).1 ((mul_eq_zero.mp h2.symm).resolve_left hg0)
    · exact hConj_12 h1
  have hx1 : ∀ i, 1 - 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : algebraicClosureIntegralClosure s) / 𝔽.g₀ = 1 := by
      rw [← hConjIdentity_7]
      exact congrArg Subtype.val (sub_eq_zero.mp h).symm
    rw [div_eq_one_iff_eq hConj_12] at h1
    have h3 : 𝔽.y i = (𝔽.g₀ : integralClosureIntermediateField s) := Subtype.ext (h1.trans hMaxEqAdd.symm)
    have h2 := (𝔽.hy i).2.2
    rw [h3, hMapIntCastIdentity_2] at h2
    exact (hc i).2 (mul_left_cancel₀ hg0 (h2.symm.trans (mul_one _).symm))
  have hByIdentity_577 : DerivationMvPolynomialCondition X b₀ (𝔽.g₀ : integralClosureIntermediateField s) := by
    have h := (scaleInProof_6 s X b₀ b₀ 0 0 hX).2.2.2.2.1 (C 𝔽.g₀) (mvPolynomialInProof_284 𝔽.hg.2)
    rwa [eq_intCast C, map_intCast] at h
  have hConjIdentity_5 : ∀ i, ArithmeticSubmoduleMatrixCondition X B₀ (𝔽.conj i) := fun i => ncardLeNcardToFiniteMap scaleInProof_6 hX
    ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [hMaxEqAdd]; exact intCast_mem _ _, (𝔽.hy i).2.1, hByIdentity_577, hgIImpl,
      by rw [hConjIdentity_7, hMaxEqAdd, div_mul_cancel₀ _ hConj_12]⟩ (by omega)
  have cardInProof_140 : DerivationMvPolynomialCondition X 0 𝔽.ζ := by
    intro χ' r _ _
    have hpowImpl : ‖χ' 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    rw [pow_zero]
    exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).mp hpowImpl)
  have hFMembership : ArithmeticSubmoduleMatrixCondition X 0 𝔽.castZeroMapZeroEq :=
    ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simpa using one_mem (intermediateFieldInProof_38 𝔽.Θ), cardInProof_140, numberFieldEqOne_2 hX 0, one_ne_zero, by
      rw [OneMemClass.coe_one, mul_one]
      rfl⟩
  have hValueNonneg_2 : 𝔽.castZeroMapZeroEq ≠ 0 := by
    intro h
    have h1 : (𝔽.ζ : algebraicClosureIntegralClosure s) = 0 := congrArg Subtype.val h
    have h2 : 𝔽.ζ = 0 := Subtype.ext h1
    have h3 := 𝔽.hζ.2.1
    rw [h2, zero_pow (Nat.factorial_ne_zero d)] at h3
    exact zero_ne_one h3
  have hcoord : ∀ j, algebraMapMvPolynomial (intermediateFieldInProof_38 𝔽.Θ) j ≠ 0 ∧ ArithmeticSubmoduleMatrixCondition X B₀ (algebraMapMvPolynomial (intermediateFieldInProof_38 𝔽.Θ) j) := fun j =>
    ⟨(derivationMvPolynomialNe scaleInProof_6 hX _ j).1, ncardLeNcardToFiniteMap scaleInProof_6 hX (derivationMvPolynomialNe scaleInProof_6 hX _ j).2 (by omega)⟩
  have hvalImpl : ∀ a : PermEquivPermData d, equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj a ≠ 0 ∧ ArithmeticSubmoduleMatrixCondition X B₀ (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj a) :=
    fun a => ⟨valueNeZero_357 _, ncardLeNcardToFiniteMap scaleInProof_6 hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).1 (by omega)⟩
  have hbase : ∀ a : PermEquivPermData d, intermediateFieldElim (a.algebraMapIdentity 𝔽.castZeroMapZeroEq 𝔽.conj) ≠ 0 ∧ ArithmeticSubmoduleMatrixCondition X B₀ (intermediateFieldElim (a.algebraMapIdentity 𝔽.castZeroMapZeroEq 𝔽.conj)) :=
    fun a => ⟨valueNeZero_357 _, ncardLeNcardToFiniteMap scaleInProof_6 hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).2 (by omega)⟩
  have hframe : ∀ (β : Fin s → Option (PermEquivPermData d)) (i : Fin s),
      elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β i ≠ 0 ∧ ArithmeticSubmoduleMatrixCondition X B₀ (elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β i) := by
    intro β i
    unfold elimInProof_37
    cases β i with
    | none => exact hcoord i
    | some a => exact hvalImpl a
  have edgeInProof_7 : ∀ (β : Fin s → Option (PermEquivPermData d)) (j : Fin s) (o : Option (Fin s)),
      ArithmeticSubmoduleMatrixCondition X B₀ (elimRoot (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β j o) := by
    intro β j o
    cases o with
    | none => exact (hcoord j).2
    | some i => exact (hframe β i).2
  have hPderivIdentity_8 : ∀ (β : S) (o : Option (Fin s)), MatrixDerivationCondition X B₀ (pderiv o (𝒯.P β)) := fun β o =>
    sizeInProof_2 hSC hX ((hSC _ X b₁ b₁ (𝒯.P β) (𝒯.P β) hX).2.2.2.2.1 o (𝒯.matrixNeZero_3 β).2) (by omega)
  have hpd : ∀ (β : S) (o : Option (Fin s)), ArithmeticSubmoduleMatrixCondition X B₂
      (intermediateFieldElim (aeval (elimRoot (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) (β : Fin s → Option (PermEquivPermData d)) (𝒯.pos β))
        (pderiv o (𝒯.P β)))⁻¹) := by
    intro β o
    have hE := (hclosureImpl B₀ hConj_15).2.2 (Option (Fin s)) (elimRoot (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β (𝒯.pos β))
      (pderiv o (𝒯.P β)) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (edgeInProof_7 β (𝒯.pos β))
      (hPderivIdentity_8 β o)
    exact ncardLeNcardToFiniteMap scaleInProof_6 hX (unfoldInProof_10 hX ((hclosureImpl B₁ hConj_16).1 _ (ncardLeNcardToFiniteMap scaleInProof_6 hX hE hConj_8)).1) (by omega)
  have hderiv : ∀ i j, ArithmeticSubmoduleMatrixCondition X B₂ (intermediateFieldElim (𝒟.D j (𝔽.conj i))) := fun i j =>
    ncardLeNcardToFiniteMap scaleInProof_6 hX (unfoldInProof_10 hX (((hclosureImpl B₀ hConj_15).1 _ (hConjIdentity_5 i)).2 j)) (by omega)
  have hsub : ∀ i, ArithmeticSubmoduleMatrixCondition X B₂ (1 - 𝔽.conj i) := by
    intro i
    have hP : MatrixDerivationCondition X B₀ (1 + -MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) :=
      sizeInProof_2 hSC hX ((hSC (Fin 1) X 0 1 1 (-MvPolynomial.X 0) hX).2.2.1 mvPolynomialInProof_423
        ((hSC (Fin 1) X 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0) hX).2.1 (mvPolynomialInProof_78 hX 0))) (by omega)
    have h := (hclosureImpl B₀ hConj_15).2.2 (Fin 1) (fun _ => 𝔽.conj i) _ (by rw [Fintype.card_fin]; omega)
      (fun _ => hConjIdentity_5 i) hP
    rw [map_add, map_one, map_neg, aeval_X, ← sub_eq_add_neg] at h
    exact ncardLeNcardToFiniteMap scaleInProof_6 hX h (by omega)
  have hMvPolynomialGt : ∀ β : S,
      (∏ i, elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β i) / 𝒟.det (elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β) ≠ 0 ∧
      ArithmeticSubmoduleMatrixCondition X B₂ ((∏ i, elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β i) /
        𝒟.det (elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β)) := by
    intro β
    have hP : (∏ i, elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β i) =
        aeval (elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β) (∏ i : Fin s, (MvPolynomial.X i : MvPolynomial (Fin s) ℤ)) := by
      rw [map_prod]
      simp only [aeval_X]
    have hprodImpl : ArithmeticSubmoduleMatrixCondition X (F B₀) (∏ i, elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β i) := by
      rw [hP]
      exact (hclosureImpl B₀ hConj_15).2.2 (Fin s) _ _ (by rw [Fintype.card_fin]; omega) (fun i => (hframe β i).2)
        (sizeInProof_2 hSC hX (mvPolynomialInProof_951 hSC hX s id) (by omega))
    have hdetImpl : ArithmeticSubmoduleMatrixCondition X (F B₀) (𝒟.det (elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β)) :=
      (hclosureImpl B₀ hConj_15).2.1 _ (fun a => (hframe β a).2)
    have hinv : ArithmeticSubmoduleMatrixCondition X B₁ (𝒟.det (elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β))⁻¹ :=
      ((hclosureImpl B₁ hConj_16).1 _ (ncardLeNcardToFiniteMap scaleInProof_6 hX hdetImpl hConj_8)).1
    have hMvPolynomialIdentity_96 : MatrixDerivationCondition X B₁ (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) :=
      sizeInProof_2 hSC hX ((hSC (Fin 2) X 1 1 _ _ hX).2.2.2.1 (mvPolynomialInProof_78 hX 0) (mvPolynomialInProof_78 hX 1)) (by omega)
    have hq : (∏ i, elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β i) / 𝒟.det (elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β) =
        aeval ![∏ i, elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β i, (𝒟.det (elimInProof_37 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) β))⁻¹]
          (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) := by
      simp [div_eq_mul_inv]
    refine ⟨div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hframe β i).1) (𝒯.matrixNeZero_3 β).1, ?_⟩
    rw [hq]
    refine ncardLeNcardToFiniteMap scaleInProof_6 hX ((hclosureImpl B₁ hConj_16).2.2 (Fin 2) _ _ (by rw [Fintype.card_fin]; omega) ?_ hMvPolynomialIdentity_96) hConj_11
    intro i
    fin_cases i
    · exact ncardLeNcardToFiniteMap scaleInProof_6 hX hprodImpl hConj_8
    · exact hinv
  have hmainImpl : ∀ ψ, 𝒯.finsuppMembership (false, ψ) ≠ 0 ∧ ArithmeticSubmoduleMatrixCondition X B₂ (𝒯.finsuppMembership (false, ψ)) := by
    rintro (j | a | a | ⟨i, _ | _⟩ | ⟨i, j⟩ | ⟨⟩ | ⟨β, k⟩)
    · exact ⟨(hcoord j).1, ncardLeNcardToFiniteMap scaleInProof_6 hX (hcoord j).2 (by omega)⟩
    · exact ⟨(hvalImpl a).1, ncardLeNcardToFiniteMap scaleInProof_6 hX (hvalImpl a).2 (by omega)⟩
    · exact ⟨(hbase a).1, ncardLeNcardToFiniteMap scaleInProof_6 hX (hbase a).2 (by omega)⟩
    · exact ⟨hx0 i, ncardLeNcardToFiniteMap scaleInProof_6 hX (hConjIdentity_5 i) (by omega)⟩
    · exact ⟨hx1 i, hsub i⟩
    · exact ⟨valueNeZero_357 _, hderiv i j⟩
    · exact ⟨hValueNonneg_2, ncardLeNcardToFiniteMap scaleInProof_6 hX hFMembership (Nat.zero_le _)⟩
    · simp only [RootParPosEmptyData.finsuppMembership, Bool.false_eq_true, ↓reduceIte, Sum.elim_inr]
      fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      · exact ⟨valueNeZero_357 _, hpd β none⟩
      · exact ⟨valueNeZero_357 _, hpd β (some (𝒯.pos β))⟩
      · exact hMvPolynomialGt β
  obtain ⟨e, ψ⟩ := φ
  cases e
  · exact hmainImpl ψ
  · have h : 𝒯.finsuppMembership (true, ψ) = (𝒯.finsuppMembership (false, ψ))⁻¹ := rfl
    rw [h]
    exact ⟨inv_ne_zero (hmainImpl ψ).1, ((hclosureImpl B₂ hConj_10).1 _ (hmainImpl ψ).2).1⟩

end SelfMemRangeSuccConsValTwoTheory

open SelfMemRangeSuccConsValTwoTheory in
theorem rangeMonotoneRange : MonotoneConditionConjCondition := by
  rintro hSC scaleInProof_6 ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩
  refine ⟨arithmeticExplicitInequalities_17 (rangeInProof_107 G₁) (rangeInProof_107 G₂), fun G _ hle => ?_⟩
  have hF := hG₁ _ (monotoneRange_2 G₁) (rangeBound_69 G₁)
  have hV := hG₂ _ (monotoneRange_2 G₂) (rangeBound_69 G₂)
  intro X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h0, hfr⟩ := finsuppMembershipDistinct hSC scaleInProof_6 hF hV X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h0, ncardLeNcardToFiniteMap scaleInProof_6 hX hfr (hle b)⟩

end Arithmetic.WittVectorMethod.NumberFieldSide
