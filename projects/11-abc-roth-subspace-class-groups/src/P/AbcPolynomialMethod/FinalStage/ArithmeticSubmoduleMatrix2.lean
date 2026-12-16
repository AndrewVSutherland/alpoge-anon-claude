import P.AbcPolynomialMethod.FinalStage.UnitsEqOneOr
import P.AbcPolynomialMethod.FinalStage.FinSumFinEquivFinCongr
import P.AbcPolynomialMethod.FinalStage.SupportFilter
import P.AbcPolynomialMethod.FinalStage.ArithmeticSubmoduleMatrixCondition
section

namespace ExplicitBounds.SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2
open MvPolynomial IntermediateField IntermediateFieldFiniteDimensional_6

def arithmeticSubmoduleMatrix_23 (b : ℕ) : ℕ := b + b * (b + 1)

def arithmeticSubmoduleMatrix_20 (b : ℕ) : ℕ := arithmeticSubmoduleMatrix_23 b + b * arithmeticSubmoduleMatrix_23 b + 1

def arithmeticSubmoduleMatrix_21 (b : ℕ) : ℕ := (b * b + 1) * arithmeticSubmoduleMatrix_20 b + (b * b + 1) + 1

def arithmeticSubmoduleMatrix_19 (b : ℕ) : ℕ := arithmeticSubmoduleMatrix_23 b * b + b + arithmeticSubmoduleMatrix_20 b

def arithmeticSubmoduleMatrix_3 (b : ℕ) : ℕ :=
  b * (b * b * (arithmeticSubmoduleMatrix_19 b + arithmeticSubmoduleMatrix_21 b) + b * b) + 3 * b + (arithmeticSubmoduleMatrix_23 b * b + b)

private theorem leAddRightLeSuccLe (b : ℕ) : arithmeticSubmoduleMatrix_23 b ≤ arithmeticSubmoduleMatrix_20 b := by
  unfold arithmeticSubmoduleMatrix_20
  omega

private theorem natAbsLePow_11 {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b)
    (hx : x.natAbs ≤ X ^ b) (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 : b + 1 ≤ X ^ b := Nat.lt_pow_self (by omega)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

private theorem natAbsLePow_10 {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ}
    (hX : 2 ≤ X) (hs : s ≤ b) (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : ∀ i, (y i).natAbs ≤ X ^ b) : (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hsum : (∑ i, (e i : ℤ) * y i).natAbs ≤ s * (b * X ^ b) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    simpa [Int.natAbs_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Nat.mul_le_mul (he i) (hy i)
  have hb : b + 1 ≤ X ^ b := Nat.lt_pow_self (by omega)
  have hsbImpl := Nat.mul_le_mul_right (b * X ^ b) hs
  calc (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ b + s * (b * X ^ b) :=
        (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hsum)
    _ ≤ (b + 1) * (b + 1) * X ^ b := by nlinarith
    _ ≤ X ^ b * X ^ b * X ^ b := by gcongr
    _ = X ^ (3 * b) := by ring

private theorem natAbsLePow_2 {X B m b : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b) (hm : m ≤ b) : (h ^ m * c).natAbs ≤ X ^ (B * b + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add, pow_mul]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans (Nat.pow_le_pow_right (by positivity) hm))
    hc

private theorem minpolyEqZero_2 {s : ℕ} (χ : integralClosureIntermediateField s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp derivationInProof_4 = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : integralClosureIntermediateField s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (mvPolynomialFractionRing_2 s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem polynomialIdentity_17 {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs <;> first | omega | simp

theorem leAddLeftLeAddRight (hSC : MvPolynomialMaxCondition) (scaleInProof_6 : MaxDerivationCondition) (scaleInProof_5 : DerivationMvPolynomialCondition_3)
    (computableInProof_142 : PolynomialMonicCondition_3)
    (injectiveAlgebraMap_25 : PolynomialMonicCondition_2) (housePhase : IntermediateFieldFiniteDimensional_5) {G : ℕ → ℕ} (hG : ∀ b, arithmeticSubmoduleMatrix_3 b ≤ G b)
    {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : MvPolynomialSmallAevalIsLeftData X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : MvPolynomialAevalCondition_2 X b S.imLmEqReLm) : Nonempty (MvPolynomialSmallAevalIsLeftData X (G b) s (r + 1) a) := by
  obtain ⟨H, hH0, hHs, hHt⟩ := hrel
  have hb : 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have hBaseMembership := hG b
  have h3bImpl : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans hBaseMembership
  have hAddEqLeAddLeft : arithmeticSubmoduleMatrix_23 b * b + b ≤ G b := (Nat.le_add_left _ _).trans hBaseMembership
  have hbound : ∀ β, β ≤ arithmeticSubmoduleMatrix_19 b + arithmeticSubmoduleMatrix_21 b → (s + 1) * (b * b * β + b * b) ≤ G b :=
    fun β hβ =>
      (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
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
    exact hh₀ (by simpa using hScale_2)
  obtain ⟨χ, hAlgebraMap_5⟩ := scaleInProof_5 s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp derivationInProof_4 = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp derivationInProof_4).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [hAlgebraMap_5]
  have hDerivationEqAlgebraMap : ∀ c : ℤ, χ (derivationInProof_4 (C c)) = (c : ℂ) := fun c => by
    rw [← RingHom.comp_apply, hχ]
    simp
  have hAddNonneg : mvPolynomialDvdAeval e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (mvPolynomialDvdAeval e H)).map derivationInProof_4).Monic :=
    (Polynomial.monic_integralNormalization hAddNonneg).map _
  have hDerivationEqRingHom : (χ.comp derivationInProof_4) (mvPolynomialDvdAeval e H).leadingCoeff = (h₀ : ℂ) := by
    rw [hlc, RingHom.comp_apply, hDerivationEqAlgebraMap]
  have oneLeExpExp : (((Polynomial.integralNormalization (mvPolynomialDvdAeval e H)).map derivationInProof_4).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.imLmEqReLm 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← hDerivationEqRingHom,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂,
      hScale_2, map_zero, mul_zero]
  obtain ⟨τ, hEvalIdentity_24, hScale_6⟩ := injectiveAlgebraMap_25 s _ χ _ hqm oneLeExpExp
  have hArithmeticActionIff : DerivationMvPolynomialCondition X (arithmeticSubmoduleMatrix_20 b) τ := by
    refine computableInProof_142 X (arithmeticSubmoduleMatrix_23 b + b * arithmeticSubmoduleMatrix_23 b) s _ τ hX hqm (fun j => ?_) hEvalIdentity_24
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]
      exact numberFieldEqOne_2 hX _
    · rw [hlc, map_mul, map_pow]
      refine lmulInProof scaleInProof_6 hX (lmulInProof_2 scaleInProof_6 hX (derivationInProof_31 scaleInProof_6 hX (hHe_6.2 j))
        (powSuccSuccMul scaleInProof_6 hX (derivationInProof_31 scaleInProof_6 hX (mvPolynomialInProof_284 (σ := Fin s) hNatAbsEqBy_2)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hPolynomialIntegral : (((Polynomial.integralNormalization (mvPolynomialDvdAeval e H)).map derivationInProof_4).map
      (integralClosureIntermediateField s).val.toRingHom).natDegree ≤ b :=
    (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le).trans
      (Polynomial.natDegree_integralNormalization.trans_le hIndep)
  have hvalImpl : ∀ y : integralClosureIntermediateField s, (integralClosureIntermediateField s).val.toRingHom y = (y : algebraicClosureIntegralClosure s) := fun _ => rfl
  obtain ⟨hIntermediateField_4, -, hCardLeG_2, hIntermediateField_5, hPeriodicIdentity⟩ := kLeFiniteDimensional
    (⊥ : IntermediateField (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s)) b (τ : algebraicClosureIntegralClosure s) _ (hqm.map _) hPolynomialIntegral
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, hvalImpl, derivationEqAlgebraMap_3]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map hEvalIdentity_24)
  rw [IntermediateField.finrank_bot, one_mul] at hPeriodicIdentity
  have hDerivationIdentity_4 : DerivationMvPolynomialCondition X (arithmeticSubmoduleMatrix_19 b) (derivationInProof_4 (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    lmulInProof_2 scaleInProof_6 hX (derivationInProof_31 scaleInProof_6 hX
      (mvPolynomialInProof_284 (natAbsLePow_2 hX hNatAbsEqBy_2 S.hScaleDistinct.2 (by omega)))) hArithmeticActionIff
  have hDerivationEqBy_2 : ((derivationInProof_4 (C (h₀ ^ (b - 1) * S.scale)) * τ : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ hIntermediateField_4 := by
    rw [MulMemClass.coe_mul, derivationEqAlgebraMap_3]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) hCardLeG_2
  have hDerivationIdentity_9 : χ (derivationInProof_4 (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.imLmEqReLm 0) := by
    have hpowImpl : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    rw [map_mul, hDerivationEqAlgebraMap, hScale_6, map_mul, map_mul, map_pow, map_intCast, map_intCast, hpowImpl]
    push_cast
    ring
  have hform : ∀ j : Fin r, ∃ y : integralClosureIntermediateField s, DerivationMvPolynomialCondition X (arithmeticSubmoduleMatrix_21 b) y ∧
      (∃ E : IntermediateField (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s), (y : algebraicClosureIntegralClosure s) ∈ E ∧
        FiniteDimensional (fractionRingAlgebraicClosure s) E ∧ Module.finrank (fractionRingAlgebraicClosure s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨monicInProof_38, hMs, hMatrixDistinct⟩ := S.eqnMonic j
    generalize S.eqn j = M at monicInProof_38 hMs hMatrixDistinct
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at hMatrixDistinct ⊢
    have hEvalIdentity_33 : M.eval₂ (aeval S.imLmEqReLm).toRingHom (S.scale * u) = 0 := hMatrixDistinct
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, monicInProof_38.coeff_natDegree, map_one,
      one_mul] at hEvalIdentity_33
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
        · rw [← hk', monicInProof_38.coeff_natDegree]
          simp [mvPolynomialDvdAeval]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']
          simp [mvPolynomialDvdAeval]
    choose z hHsizeIdentity_2 hAdjoinMembership_2 scaleInProof_7 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at hEvalIdentity_33 hHsizeIdentity_2 scaleInProof_7 hnb
    have hAlgebraMapIdentity_135 : ∀ k, χ (z k) =
        algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.imLmEqReLm (M.coeff k)) := by
      intro k
      rw [scaleInProof_7 k χ _ hScale_6, hχ, ← Polynomial.hom_eval₂, ht', evalEqAeval_7, map_mul, map_pow,
        map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.imLmEqReLm (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k
        = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.imLmEqReLm (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k =
            (h₀ : ℚ) ^ (b * n) * (aeval S.imLmEqReLm (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hk)
        rw [show k + m + 1 - k = m + 1 by omega]
        ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, mul_pow, mul_pow, ← pow_mul, mul_comm b n,
        mul_assoc, ← mul_add, add_comm, ← mul_pow, hEvalIdentity_33, mul_zero]
    set Q : Polynomial (integralClosureIntermediateField s) :=
      Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k with hQ
    have hQc : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 :=
      polynomialIdentity_17 n z
    have hDegreeEqWithBot : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [hQc, ite_eq_right (by omega), ite_eq_right (by omega)]
    have isMaximalInProof_12 : Q.Monic :=
      Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hDegreeEqWithBot (by rw [hQc, ite_eq_left rfl])
    have hIsRootEqBy : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, hAlgebraMapIdentity_135]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, hMinpolyEqBy_2, hScale_3⟩ := injectiveAlgebraMap_25 s Q χ _ isMaximalInProof_12 hIsRootEqBy
    refine ⟨y, ?_, ?_, hScale_3⟩
    · refine computableInProof_142 X ((b * b + 1) * arithmeticSubmoduleMatrix_20 b + (b * b + 1)) s Q y hX isMaximalInProof_12 (fun k => ?_) hMinpolyEqBy_2
      rw [hQc]
      split_ifs
      · exact numberFieldEqOne_2 hX _
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact lmulInProof scaleInProof_6 hX (hHsizeIdentity_2 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact numberFieldEqZero_2 hX _
    · have hle : (fractionRingAlgebraicClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ ≤ hIntermediateField_4 := IntermediateField.adjoin_simple_le_iff.mpr hCardLeG_2
      obtain ⟨E, -, isAlgebraicInProof_148, hToRingHom_2, hE⟩ := kLeFiniteDimensional hIntermediateField_4 n (y : algebraicClosureIntegralClosure s)
        (Q.map (integralClosureIntermediateField s).val.toRingHom) (isMaximalInProof_12.map _) (Polynomial.natDegree_map_le.trans hDegreeEqWithBot)
        (fun k => by
          rw [Polynomial.coeff_map, hQc]
          split_ifs
          · rw [map_one]
            exact one_mem _
          · rw [hvalImpl]
            exact hle (hAdjoinMembership_2 k)
          · rw [map_zero]
            exact zero_mem _)
        (Polynomial.IsRoot.map hMinpolyEqBy_2)
      exact ⟨E, isAlgebraicInProof_148, hToRingHom_2, hE.trans (Nat.mul_le_mul hPeriodicIdentity hnb)⟩
  choose depGtSubring hform_5 hform_4 hform_3 using hform
  have hcoords : (fun j : Fin s =>
      ∑ l, (((matrixInProof_83 (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [matrixInProof_373, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rfl
  have hMatrixIdentity_20 : ∑ l, (((matrixInProof_83 (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l =
      S.imLmEqReLm 0 := by
    simp only [matrixInProof_364, Fin.cons_zero]
    rfl
  have hMatrixIdentity_98 : ∀ j : Fin r,
      ∑ l, (((matrixInProof_83 (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
        ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by
    simp only [matrixInProof_364, Fin.cons_succ]
  refine ⟨{
    left := matrixInProof_83 (r := r) e * S.left
    right := S.right * matrixInProof_414 (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    hScaleDistinct := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.hScaleDistinct.1,
      (natAbsLePow_2 hX hNatAbsEqBy_2 S.hScaleDistinct.2 le_rfl).trans (Nat.pow_le_pow_right hX1 hAddEqLeAddLeft)⟩
    eqn := Fin.cons (minpoly (mvPolynomialFractionRing_2 s) (derivationInProof_4 (C (h₀ ^ (b - 1) * S.scale)) * τ))
      fun j => minpoly (mvPolynomialFractionRing_2 s) (depGtSubring j)
    eqnMonic := fun i => ?_ }⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.left, S.inv.1, Matrix.one_mul,
      matrixInProof_356]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (matrixInProof_414 e), matrixInProof_357,
      Matrix.one_mul, S.inv.2.1]
  · rintro (i | j) l
    · rw [matrixInProof_373]
      exact (natAbsLePow_11 hX (heImpl i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [matrixInProof_364]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · rintro l (i | j)
    · rw [matrixInProof_365]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [matrixInProof_366]
        exact (natAbsLePow_10 hX (by omega) heImpl (S.inv.2.2.2 _ _)
          (fun _ => S.inv.2.2.2 _ _)).trans (Nat.pow_le_pow_right hX1 h3bImpl)
      · rw [matrixInProof_378]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      (fun j => ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩) i
    · exact (@housePhase X (arithmeticSubmoduleMatrix_19 b) (b * b) s hIntermediateField_4 hIntermediateField_5 _ hDerivationEqBy_2 hX
        (hPeriodicIdentity.trans (Nat.le_mul_of_pos_left b hb)) hDerivationIdentity_4).1.mono hX1 le_rfl
        (hbound _ (Nat.le_add_right _ _))
    · rw [Fin.cons_zero, hcoords, hMatrixIdentity_20, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.imLmEqReLm 0 =
        (h₀ : ℚ) ^ b * S.scale * S.imLmEqReLm 0 by push_cast; ring]
      exact minpolyEqZero_2 χ t' hχ _ _ hDerivationIdentity_9
    · obtain ⟨E, isAlgebraicInProof_148, hToRingHom_2, hE⟩ := hform_4 j
      exact (@housePhase X (arithmeticSubmoduleMatrix_21 b) (b * b) s E hToRingHom_2 _ isAlgebraicInProof_148 hX hE (hform_5 j)).1.mono hX1 le_rfl
        (hbound _ (Nat.le_add_left _ _))
    · rw [Fin.cons_succ, hcoords, hMatrixIdentity_98, show ((h₀ ^ b * S.scale : ℤ) : ℚ) *
          ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
        (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
      exact minpolyEqZero_2 χ t' hχ _ _ (hform_3 j)

end ExplicitBounds.SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2

namespace ExplicitBounds.SharpInequalityReduction
open ArithmeticSubmoduleMatrixCondition_2

theorem arithmeticSubmoduleMatrix_48 : MonotoneConditionCondition_6 :=
  fun hSC scaleInProof_6 scaleInProof_5 computableInProof_142 _ injectiveAlgebraMap_25 _ housePhase => ⟨arithmeticSubmoduleMatrix_3, fun _ _ hG _ _ _ _ _ _ S hd hX hdb hrel =>
    leAddLeftLeAddRight hSC scaleInProof_6 scaleInProof_5 computableInProof_142 injectiveAlgebraMap_25 housePhase hG S hd hX hdb hrel⟩

end ExplicitBounds.SharpInequalityReduction
