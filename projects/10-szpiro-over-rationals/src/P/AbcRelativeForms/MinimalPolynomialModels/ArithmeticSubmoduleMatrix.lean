module
public import P.AbcRelativeForms.MinimalPolynomialModels.FinSumFinEquivFinCongr
public import P.AbcRelativeForms.MinimalPolynomialModels.SupportFilter

@[expose] public section

namespace Arithmetic.WittVectorMethod.NumberFieldSide.PrimeCharPCondition
open MvPolynomial IntermediateField

def arithmeticSubmoduleMatrix_23 (b : ℕ) : ℕ := b + b * (b + 1)

def arithmeticSubmoduleMatrix_20 (b : ℕ) : ℕ := arithmeticSubmoduleMatrix_23 b + b * arithmeticSubmoduleMatrix_23 b + 1

def arithmeticSubmoduleMatrix_21 (b : ℕ) : ℕ := (b * b + 1) * arithmeticSubmoduleMatrix_20 b + (b * b + 1) + 1

def arithmeticSubmoduleMatrix_19 (b : ℕ) : ℕ := arithmeticSubmoduleMatrix_23 b * b + b + arithmeticSubmoduleMatrix_20 b

def arithmeticSubmoduleMatrix_3 (b : ℕ) : ℕ :=
  b * (b * b * (arithmeticSubmoduleMatrix_19 b + arithmeticSubmoduleMatrix_21 b) + b * b) + 3 * b + (arithmeticSubmoduleMatrix_23 b * b + b)

theorem leAddRightLeSuccLe (b : ℕ) : arithmeticSubmoduleMatrix_23 b ≤ arithmeticSubmoduleMatrix_20 b :=
  (Nat.le_add_right (arithmeticSubmoduleMatrix_23 b) (b * arithmeticSubmoduleMatrix_23 b)).trans (Nat.le_succ _)

theorem addLePow_166 {X : ℕ} (hX : 2 ≤ X) : ∀ b : ℕ, b + 1 ≤ X ^ b
  | 0 => by simp
  | b + 1 => by
    have := addLePow_166 hX b
    rw [pow_succ]; nlinarith

theorem natAbsLePow_11 {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 := Nat.mul_le_mul_right (X ^ b) (addLePow_166 hX b)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

theorem natAbsLePow_10 {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ} (hX : 2 ≤ X) (hs : s ≤ b)
    (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b) (hy : ∀ i, (y i).natAbs ≤ X ^ b) :
    (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hy' : ∀ i, |y i| ≤ (X : ℤ) ^ b := fun i => by have := hy i; zify at this; exact this
  have hx' : |x| ≤ (X : ℤ) ^ b := by zify at hx; exact hx
  have hP : (b : ℤ) + 1 ≤ (X : ℤ) ^ b := by exact_mod_cast addLePow_166 hX b
  have hs' : (s : ℤ) ≤ b := by exact_mod_cast hs
  have hP0 : (0 : ℤ) ≤ (X : ℤ) ^ b := by positivity
  have hsum : |∑ i, (e i : ℤ) * y i| ≤ s * (b * (X : ℤ) ^ b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.univ, |(e i : ℤ) * y i| ≤ b * (X : ℤ) ^ b := fun i _ => by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast he i) (hy' i) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp
  zify
  have h3 : (X : ℤ) ^ (3 * b) = (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := by
    rw [show 3 * b = b + b + b by ring, pow_add, pow_add]
  rw [h3]
  have hsq : 1 + (b : ℤ) * b ≤ (X : ℤ) ^ b * (X : ℤ) ^ b := by nlinarith
  have hsbImpl : (s : ℤ) * (b * (X : ℤ) ^ b) ≤ b * (b * (X : ℤ) ^ b) :=
    mul_le_mul_of_nonneg_right hs' (by positivity)
  calc |x + ∑ i, (e i : ℤ) * y i| ≤ |x| + |∑ i, (e i : ℤ) * y i| := abs_add_le _ _
    _ ≤ (X : ℤ) ^ b + b * (b * (X : ℤ) ^ b) := add_le_add hx' (hsum.trans hsbImpl)
    _ = (1 + (b : ℤ) * b) * (X : ℤ) ^ b := by ring
    _ ≤ (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := mul_le_mul_of_nonneg_right hsq hP0

theorem natAbsLePow_2 {X B m b' : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b') (hm : m ≤ b') : (h ^ m * c).natAbs ≤ X ^ (B * b' + b') := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans ?_) hc
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hm)

theorem polynomialLeNatDegree_3 {R : Type} [CommRing R] (p : Polynomial R) :
    (Polynomial.integralNormalization p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [Polynomial.integralNormalization_coeff, ite_eq_right, Polynomial.coeff_eq_zero_of_natDegree_lt hN, zero_mul]
  intro h
  have := Polynomial.natDegree_eq_of_degree_eq_some h
  omega

theorem polynomialIdentity_17 {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h1 : j = n <;> by_cases h2 : j < n <;> first | omega | simp [h1, h2, Finset.mem_range]

theorem minpolyEqZero_2 {s : ℕ} (χ : integralClosureIntermediateField s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp derivationInProof_4 = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : integralClosureIntermediateField s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (mvPolynomialFractionRing_2 s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem leAddLeftLeAddRight (hSC : MvPolynomialMaxCondition) (scaleInProof_6 : MaxDerivationCondition) (scaleInProof_5 : DerivationMvPolynomialCondition_3) (computableInProof_142 : PolynomialMonicCondition_3)
    (injectiveAlgebraMap_25 : PolynomialMonicCondition_2) (housePhase : IntermediateFieldFiniteDimensional_5) {G : ℕ → ℕ} (hG : ∀ b, arithmeticSubmoduleMatrix_3 b ≤ G b) {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : MvPolynomialSmallAevalIsLeftData X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : MvPolynomialAevalCondition_2 X b S.imLmEqReLm) : Nonempty (MvPolynomialSmallAevalIsLeftData X (G b) s (r + 1) a) := by
  obtain ⟨H, hH0, hHs, hHt⟩ := hrel
  have hb : 1 ≤ b := by omega
  have hsbImpl : s + 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have hBaseMembership := hG b
  have h3bImpl : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans hBaseMembership
  have hAddEqLeAddLeft : arithmeticSubmoduleMatrix_23 b * b + b ≤ G b := (Nat.le_add_left _ _).trans hBaseMembership
  have hbound : ∀ β, β ≤ arithmeticSubmoduleMatrix_19 b + arithmeticSubmoduleMatrix_21 b → (s + 1) * (b * b * β + b * b) ≤ G b := fun β hβ =>
    (Nat.mul_le_mul hsbImpl (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hBaseMembership)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := totalDegreeNeLeadingCoeff H hH0
  have heImpl : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨hHe_6, hIndep⟩ := natDegreeLeB hSC e H hX heImpl hHs
  have hScale_2 := evalEqAeval_7 e H S.imLmEqReLm
  rw [hHt] at hScale_2
  set t' : Fin s → ℚ := fun i => S.imLmEqReLm i.succ - e i * S.imLmEqReLm 0 with ht'
  have hNatAbsEqBy_2 : h₀.natAbs ≤ X ^ arithmeticSubmoduleMatrix_23 b := by
    have h := hHe_6.2 (mvPolynomialDvdAeval e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact natAbsLePow h
  have hD : 1 ≤ (mvPolynomialDvdAeval e H).natDegree := by
    by_contra h0
    have h0Impl : (mvPolynomialDvdAeval e H).natDegree = 0 := by omega
    have hc0 : (mvPolynomialDvdAeval e H).coeff 0 = C h₀ := by rw [← h0Impl, Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0Impl, hc0, Polynomial.eval₂_C] at hScale_2
    simp at hScale_2
    exact hh₀ hScale_2
  obtain ⟨χ, hAlgebraMap_5⟩ := scaleInProof_5 s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp derivationInProof_4 = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp derivationInProof_4).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [hAlgebraMap_5]
  have hDerivationEqAlgebraMap_2 : ∀ P : mvPolynomialFractionRing_2 s, χ (derivationInProof_4 P) = algebraMap ℚ ℂ (aeval t' P) := fun P => RingHom.congr_fun hχ P
  have hDerivationEqAlgebraMap : ∀ c : ℤ, χ (derivationInProof_4 (C c)) = (c : ℂ) := fun c => by rw [hDerivationEqAlgebraMap_2]; simp
  have hAddNonneg : mvPolynomialDvdAeval e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (mvPolynomialDvdAeval e H)).map derivationInProof_4).Monic :=
    (Polynomial.monic_integralNormalization hAddNonneg).map _
  have hDerivationEqRingHom : (χ.comp derivationInProof_4) (mvPolynomialDvdAeval e H).leadingCoeff = (h₀ : ℂ) := by rw [hlc, RingHom.comp_apply, hDerivationEqAlgebraMap]
  have oneLeExpExp : (((Polynomial.integralNormalization (mvPolynomialDvdAeval e H)).map derivationInProof_4).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.imLmEqReLm 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← hDerivationEqRingHom,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂, hScale_2, map_zero,
      mul_zero]
  obtain ⟨τ, hEvalIdentity_24, hScale_6⟩ := injectiveAlgebraMap_25 s _ χ _ hqm oneLeExpExp
  have hArithmeticActionIff : DerivationMvPolynomialCondition X (arithmeticSubmoduleMatrix_20 b) τ := by
    refine computableInProof_142 X (arithmeticSubmoduleMatrix_23 b + b * arithmeticSubmoduleMatrix_23 b) s _ τ hX hqm (fun j => ?_) hEvalIdentity_24
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]; exact lmulInProof scaleInProof_6 hX (numberFieldEqOne_2 scaleInProof_6 hX) (Nat.zero_le _)
    · rw [hlc, map_mul, map_pow]
      refine lmulInProof scaleInProof_6 hX (lmulInProof_2 scaleInProof_6 hX (derivationInProof_56 scaleInProof_6 hX (hHe_6.2 j))
        (powSuccSuccMul scaleInProof_6 hX (derivationInProof_56 scaleInProof_6 hX (mvPolynomialInProof_284 (σ := Fin s) hNatAbsEqBy_2)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hPolynomialIntegral : (((Polynomial.integralNormalization (mvPolynomialDvdAeval e H)).map derivationInProof_4).map (integralClosureIntermediateField s).val.toRingHom).natDegree
      ≤ b := le_trans (by apply Polynomial.natDegree_map_le) (le_trans (by apply Polynomial.natDegree_map_le)
        ((polynomialLeNatDegree_3 _).trans hIndep))
  have hvalImpl : ∀ y : integralClosureIntermediateField s, (integralClosureIntermediateField s).val.toRingHom y = (y : algebraicClosureIntegralClosure s) := fun _ => rfl
  obtain ⟨hIntermediateField_4, -, hCardLeG_2, hIntermediateField_5, hPeriodicIdentity⟩ := kLeFiniteDimensional (⊥ : IntermediateField (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s)) b
    (τ : algebraicClosureIntegralClosure s) _ (hqm.map _) hPolynomialIntegral
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, hvalImpl, derivationEqAlgebraMap_3]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map hEvalIdentity_24)
  rw [IntermediateField.finrank_bot, one_mul] at hPeriodicIdentity
  have hDerivationIdentity_4 : DerivationMvPolynomialCondition X (arithmeticSubmoduleMatrix_19 b) (derivationInProof_4 (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    lmulInProof_2 scaleInProof_6 hX (derivationInProof_56 scaleInProof_6 hX (mvPolynomialInProof_284 (natAbsLePow_2 hX hNatAbsEqBy_2 S.hScaleDistinct.2 (by omega)))) hArithmeticActionIff
  have hDerivationEqBy_2 : ((derivationInProof_4 (C (h₀ ^ (b - 1) * S.scale)) * τ : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ hIntermediateField_4 := by
    have hc : ((derivationInProof_4 (C (h₀ ^ (b - 1) * S.scale)) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ hIntermediateField_4 := by
      rw [derivationEqAlgebraMap_3]; exact IntermediateField.algebraMap_mem _ _
    rw [MulMemClass.coe_mul]; exact mul_mem hc hCardLeG_2
  have hpowImpl : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have hDerivationIdentity_9 : χ (derivationInProof_4 (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.imLmEqReLm 0) := by
    rw [map_mul, hDerivationEqAlgebraMap, hScale_6, map_mul, map_mul, map_pow, map_intCast, map_intCast, hpowImpl]
    push_cast; ring
  have hform : ∀ j : Fin r, ∃ y : integralClosureIntermediateField s, DerivationMvPolynomialCondition X (arithmeticSubmoduleMatrix_21 b) y ∧
      (∃ E : IntermediateField (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s), (y : algebraicClosureIntegralClosure s) ∈ E ∧ FiniteDimensional (fractionRingAlgebraicClosure s) E ∧
        Module.finrank (fractionRingAlgebraicClosure s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨monicInProof_38, hMs, hMatrixDistinct⟩ := S.eqnMonic j
    generalize S.eqn j = M at monicInProof_38 hMs hMatrixDistinct
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at hMatrixDistinct ⊢
    have hEvalIdentity_33 : M.eval₂ (aeval S.imLmEqReLm).toRingHom (S.scale * u) = 0 := hMatrixDistinct
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, monicInProof_38.coeff_natDegree, map_one, one_mul] at hEvalIdentity_33
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hEvalIdentity_33
    have hz : ∀ k : ℕ, ∃ z : integralClosureIntermediateField s,
        DerivationMvPolynomialCondition X ((b * (M.natDegree - k) + 1) * arithmeticSubmoduleMatrix_20 b + (b * (M.natDegree - k) + 1)) z ∧
        (z : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ ∧
        ∀ (χ' : integralClosureIntermediateField s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (mvPolynomialDvdAeval e (M.coeff k)).eval₂ (χ'.comp derivationInProof_4) c := by
      intro k
      obtain ⟨hqS, coeffCondition_101⟩ := natDegreeLeB hSC e (M.coeff k) hX heImpl (hMs.2 k)
      refine evalIdentity_105 scaleInProof_6 hX _ (hqS.mono hX1 le_rfl (leAddRightLeSuccLe b)) ?_ h₀
        (hNatAbsEqBy_2.trans (Nat.pow_le_pow_right hX1 (leAddRightLeSuccLe b))) τ hArithmeticActionIff
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact coeffCondition_101.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', monicInProof_38.coeff_natDegree]; simp [mvPolynomialDvdAeval]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']; simp [mvPolynomialDvdAeval]
    choose z hHsizeIdentity_2 hAdjoinMembership_2 scaleInProof_7 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at hEvalIdentity_33 hHsizeIdentity_2 scaleInProof_7 hnb
    have hAlgebraMapIdentity_135 : ∀ k, χ (z k) = algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.imLmEqReLm (M.coeff k)) := by
      intro k
      rw [scaleInProof_7 k χ _ hScale_6, hχ, ← Polynomial.hom_eval₂, ht', evalEqAeval_7, map_mul, map_pow, map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.imLmEqReLm (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.imLmEqReLm (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k = (h₀ : ℚ) ^ (b * n) * (aeval S.imLmEqReLm (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        have hk' : k ≤ n := (Finset.mem_range.mp hk).le
        have : (h₀ : ℚ) ^ (b * n) = (h₀ : ℚ) ^ (b * (n - k)) * (h₀ : ℚ) ^ (b * k) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel hk']
        rw [this]; ring
      have h2 : ((h₀ : ℚ) ^ b * S.scale * u) ^ n = (h₀ : ℚ) ^ (b * n) * (S.scale * u) ^ n := by ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, h2, ← mul_add, add_comm, hEvalIdentity_33, mul_zero]
    set Q : Polynomial (integralClosureIntermediateField s) := Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k
      with hQ
    have hQc : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 := polynomialIdentity_17 n z
    have hDegreeEqWithBot : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [hQc, ite_eq_right (by omega), ite_eq_right (by omega)]
    have isMaximalInProof_12 : Q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hDegreeEqWithBot (by rw [hQc, ite_eq_left rfl])
    have hIsRootEqBy : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, hAlgebraMapIdentity_135]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, hMinpolyEqBy_2, hScale_3⟩ := injectiveAlgebraMap_25 s Q χ _ isMaximalInProof_12 hIsRootEqBy
    refine ⟨y, ?_, ?_, hScale_3⟩
    · refine computableInProof_142 X ((b * b + 1) * arithmeticSubmoduleMatrix_20 b + (b * b + 1)) s Q y hX isMaximalInProof_12 (fun k => ?_) hMinpolyEqBy_2
      rw [hQc]
      split_ifs with h1 h2
      · exact lmulInProof scaleInProof_6 hX (numberFieldEqOne_2 scaleInProof_6 hX) (Nat.zero_le _)
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact lmulInProof scaleInProof_6 hX (hHsizeIdentity_2 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact numberFieldEqZero_2 scaleInProof_6 hX _
    · have hle : (fractionRingAlgebraicClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ ≤ hIntermediateField_4 := IntermediateField.adjoin_simple_le_iff.mpr hCardLeG_2
      obtain ⟨E, -, isAlgebraicInProof_148, hToRingHom_2, hE⟩ := kLeFiniteDimensional hIntermediateField_4 n (y : algebraicClosureIntegralClosure s) (Q.map (integralClosureIntermediateField s).val.toRingHom)
        (isMaximalInProof_12.map _) (le_trans (by apply Polynomial.natDegree_map_le) hDegreeEqWithBot)
        (fun k => by
          rw [Polynomial.coeff_map, hQc]
          split_ifs
          · rw [map_one]; exact one_mem _
          · rw [hvalImpl]; exact hle (hAdjoinMembership_2 k)
          · rw [map_zero]; exact zero_mem _)
        (Polynomial.IsRoot.map hMinpolyEqBy_2)
      exact ⟨E, isAlgebraicInProof_148, hToRingHom_2, hE.trans (Nat.mul_le_mul hPeriodicIdentity hnb)⟩
  choose depGtSubring hform_5 hform_4 hform_3 using hform
  have hcoords : (fun j : Fin s => ∑ l, (((matrixInProof_83 (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [matrixInProof_373, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    rfl
  have hMatrixIdentity_20 : ∑ l, (((matrixInProof_83 (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l = S.imLmEqReLm 0 := by
    simp only [matrixInProof_364, Fin.cons_zero]; rfl
  have hMatrixIdentity_98 : ∀ j : Fin r, ∑ l, (((matrixInProof_83 (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
      ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by simp only [matrixInProof_364, Fin.cons_succ]
  refine ⟨{
    left := matrixInProof_83 (r := r) e * S.left
    right := S.right * matrixInProof_414 (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    hScaleDistinct := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.hScaleDistinct.1,
      (natAbsLePow_2 hX hNatAbsEqBy_2 S.hScaleDistinct.2 le_rfl).trans (Nat.pow_le_pow_right hX1 hAddEqLeAddLeft)⟩
    eqn := Fin.cons (minpoly (mvPolynomialFractionRing_2 s) (derivationInProof_4 (C (h₀ ^ (b - 1) * S.scale)) * τ)) fun j => minpoly (mvPolynomialFractionRing_2 s) (depGtSubring j)
    eqnMonic := fun i => ?_ }⟩
  · show matrixInProof_83 (r := r) e * S.left * (S.right * matrixInProof_414 (r := r) e) = 1
    calc matrixInProof_83 (r := r) e * S.left * (S.right * matrixInProof_414 (r := r) e) = matrixInProof_83 (r := r) e * (S.left * S.right) * matrixInProof_414 (r := r) e := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [S.inv.1, Matrix.mul_one, matrixInProof_356]
  · show S.right * matrixInProof_414 (r := r) e * (matrixInProof_83 (r := r) e * S.left) = 1
    calc S.right * matrixInProof_414 (r := r) e * (matrixInProof_83 (r := r) e * S.left) = S.right * (matrixInProof_414 (r := r) e * matrixInProof_83 (r := r) e) * S.left := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [matrixInProof_357, Matrix.mul_one, S.inv.2.1]
  · intro x l
    rcases x with i | j
    · rw [matrixInProof_373]
      exact (natAbsLePow_11 hX (heImpl i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [matrixInProof_364]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · intro l x
    rcases x with i | j
    · rw [matrixInProof_365]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [matrixInProof_366]
        exact (natAbsLePow_10 hX (by omega) heImpl (S.inv.2.2.2 _ _) (fun _ => S.inv.2.2.2 _ _)).trans
          (Nat.pow_le_pow_right hX1 h3bImpl)
      · rw [matrixInProof_378]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · exact (@housePhase X (arithmeticSubmoduleMatrix_19 b) (b * b) s hIntermediateField_4 hIntermediateField_5 _ hDerivationEqBy_2 hX (hPeriodicIdentity.trans (Nat.le_mul_of_pos_left b hb))
          hDerivationIdentity_4).1.mono hX1 le_rfl (hbound _ (Nat.le_add_right _ _))
      · simp only [Fin.cons_zero]
        rw [hcoords, hMatrixIdentity_20, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.imLmEqReLm 0 =
          (h₀ : ℚ) ^ b * S.scale * S.imLmEqReLm 0 by push_cast; ring]
        exact minpolyEqZero_2 χ t' hχ _ _ hDerivationIdentity_9
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · obtain ⟨E, isAlgebraicInProof_148, hToRingHom_2, hE⟩ := hform_4 j
        exact (@housePhase X (arithmeticSubmoduleMatrix_21 b) (b * b) s E hToRingHom_2 _ isAlgebraicInProof_148 hX hE (hform_5 j)).1.mono hX1 le_rfl
          (hbound _ (Nat.le_add_left _ _))
      · simp only [Fin.cons_succ]
        rw [hcoords, hMatrixIdentity_98, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
          (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
        exact minpolyEqZero_2 χ t' hχ _ _ (hform_3 j)

end Arithmetic.WittVectorMethod.NumberFieldSide.PrimeCharPCondition

namespace Arithmetic.WittVectorMethod.NumberFieldSide
open PrimeCharPCondition

theorem arithmeticSubmoduleMatrix_48 : MonotoneConditionCondition_6 := by
  intro hSC scaleInProof_6 scaleInProof_5 computableInProof_142 _ injectiveAlgebraMap_25 _ housePhase
  exact ⟨arithmeticSubmoduleMatrix_3, fun G _ hG X b s r d a S hd hX hdb hrel =>
    leAddLeftLeAddRight hSC scaleInProof_6 scaleInProof_5 computableInProof_142 injectiveAlgebraMap_25 housePhase hG S hd hX hdb hrel⟩

end Arithmetic.WittVectorMethod.NumberFieldSide
