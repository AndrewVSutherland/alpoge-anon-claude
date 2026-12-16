import P.SiegelThetaBounds.ThetaNullValues.RedOneLeTwo
import P.SiegelThetaBounds.ThetaNullValues.ContainsSpecialLinearCharZero
import P.SiegelThetaBounds.IntegralClosureBounds.SemiconjByMatrix
import P.SiegelThetaBounds.IntegralClosureBounds.BNNatCast
set_option autoImplicit false
noncomputable section
section
namespace SiegelModularVarieties.IntegralClosureBounds.hMap_9
open MvPolynomial
theorem addLePow_201 {m C C' a e : ℕ} (he : e ≤ 64) (ha : a ≤ 2 * C + 5) (h : C' ≤ (512 * 64 ^ m * (e * C + 1)) ^ m) :
    a * C' * e + 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ (m + 1) := by
  have p : 1 ≤ 64 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 512 * 64 ^ m * (e * C + 1) ≤ 512 * 64 ^ (m + 1) * (C + 1) := by
    rw [pow_succ, mul_assoc, mul_assoc, mul_assoc]
    gcongr
    nlinarith
  have h2 := h.trans (Nat.pow_le_pow_left h1 m)
  have h3 : 320 * (C + 1) + 1 ≤ 512 * 64 ^ (m + 1) * (C + 1) := by rw [pow_succ]; nlinarith
  have h4 : 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ m := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ (512 * 64 ^ (m + 1) * (C + 1))]
  generalize (512 * 64 ^ (m + 1) * (C + 1)) ^ m = V at h2 h4
  have h5 : a * C' * e ≤ 5 * (C + 1) * V * 64 := by gcongr; omega
  nlinarith [Nat.mul_le_mul_left V h3]
theorem existsCharZeroIsAlgClosed_4 (h1 : colIdentityMemValuationSubring) (hS : MvPolynomialTotalDegreeCondition_17) (h0 : submoduleField) (h4 : CharZeroIsAlgClosedCondition_2) : ∃ e : ℕ, e ≤ 64 ∧ ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → matrixInProof_9 f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (finiteIndexInProof : Fin m → L)
      (ev : subringInProof_12 T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → ModelInProof S' X Z T finiteIndexInProof ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), ModelInProof S (X ^ e) Z T ξ ev N' := by
  have p2 := SiegelOptimalBounds.addSubgroupInProof_6.idImpl.add SiegelOptimalBounds.addSubgroupInProof_6.idImpl
  have pr : SiegelOptimalBounds.addSubgroupInProof_6 _ fun X => rtImpl (X + X) := ((((((SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul p2).mul p2).add p2).add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).add
    (p2.mul ((p2.mul p2).add p2))).add p2
  obtain ⟨e, e₁, he⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| (pr.add (p2.mul p2)).add ((SiegelOptimalBounds.addSubgroupInProof_6.const 8).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl)
  refine ⟨e, by rw [e₁]; decide, fun m F _ _ _ S f Y pairIdentity hf hS0 => ?_⟩
  clear e₁ pr
  obtain ⟨c, N₁, Q, inlInr_2, hc, nd, detLaw, lc, hQ, hInlInrDetLaw⟩ := mvPolynomialDvdAeval h1 hS pairIdentity hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T finiteIndexInProof ev N X Z logLeSubmodule hValuationIdentityIdentity_4 M => ?_⟩
  have he : rtImpl (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X logLeSubmodule
  refine ⟨by omega, ?_⟩
  have mvPolynomialBound_4 : ∀ i, c i ≤ 2 ^ X := fun i => boundedDegree_13 (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have hValueNonneg_32 : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, finsuppStrictBound, w1Impl⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = finiteIndexInProof j :=
    ⟨Fin.cons 0 fun j => finiteIndexInProof j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have hValuePos_28 : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := spanLeCard_2 M.le (mvPolynomialBound_4 0)
  have hw : ∀ i, PowLePowRightOneLeTwoCondition T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [finsuppStrictBound, mul_zero]; exact zeroLeSubringClass) fun j => by
    rw [Nat.cast_mul, mul_assoc, w1Impl]; exact monoLeRfl (M.hs j) (Nat.le_add_right _ _)
  have mvPolynomialEqEval_3 : ∀ i, w i ∈ subringInProof_12 T := fun i => aMembership_10 hValuePos_28 (hw i).aMembership
  have valuationLePow_2 : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [finsuppStrictBound, valueEqZero_2]; field_simp; simp) fun j => by
    have := M.optionEquivLeftEqAeval j
    rw [← w1Impl, algebraMapInProof_2 ev (natCast_mem _ _) (mvPolynomialEqEval_3 _), padicValNatIdentity] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, valuationLtOne_3⟩ := monicIffEval w (s := 0) nd lc inlInr_2 (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, logBound_4, ht, wittVector_6⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (aevalMemAdjoin _ mvPolynomialEqEval_3 _) (subringMembership_4 T _)) (by
      have a := hInlInrDetLaw F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [valuationLePow_2] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, algebraMapInProof_2 ev (aevalMemAdjoin _ mvPolynomialEqEval_3 _) (subringMembership_4 T _), mvPolynomialIdentity_3 ev mvPolynomialEqEval_3, valuationEqOne_61, Polynomial.coeff_map, aevalIdentity_32]
      ring)
  have hQ' : ∀ k, matrixInProof_9 (Q.coeff k) (X + X) := fun k => matrixInProof_46 (hQ k) (by omega)
  have hr := natAbsInProof_3 h1 h4 M.basis nd (by omega) lc inlInr_2 hQ' hValuePos_28 hν hw zeroLeSubringClass (by simp) ((valuationLtOne_3 t).1 ht)
  have hA := powBoundInProof_824 hν (natAbsLePow_3 (lc ▸ hQ' _))
  have A0Impl : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos hValuePos_28 _) (Int.natAbs_pos.2 inlInr_2)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA A0Impl
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos hValuePos_28 A0Impl, boundedDegree_13 (spanLeCard_2 hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (finrankBound_2 _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact monoLeRfl (monoLeSucc_2 (Y := rtImpl (X + X) + (X + X) * (X + X) + 4 * X) (monoLeRfl (monoLeRfl_2 (natCastMono hA) (hw i)) (by omega))
      (monoLeRfl (monoLeRfl_2 (natCastMono (spanLeCard_2 hν (mvPolynomialBound_4 i))) hr) (by omega))) (by omega)
  · rw [addNePadicValRat ev (mvPolynomialEqEval_3 i) (mul_mem (natCast_mem _ _) logBound_4), algebraMapInProof_2 ev (natCast_mem _ _) logBound_4, padicValNatIdentity, wittVector_6, valuationLePow_2]
  · obtain ⟨G, hG, hDLeG⟩ := M.poly j
    have x2Impl : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, matrixInProof_46 (matrixAeval_6 hG fun i => matrixEqAeval_3 (mvPolynomialBound_4 0) (mvPolynomialBound_4 i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← hDLeG]
    congr 2
    funext i
    simp [finsuppStrictBound, ← w1Impl]
    ring
  · have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := M.basis.isAlgebraic_field
    have := finiteDimensionalIntermediateField_2 (K := submoduleMatrix_5 T) finiteIndexInProof
    have heightOneSpectrum_37 : ∀ i, w i ∈ IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range finiteIndexInProof) :=
      Fin.cases (finsuppStrictBound ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (w1Impl j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := finiteDimensionalLePow (K := IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range finiteIndexInProof)) pm.ne_zero (fun k => by
      rw [rangeIdentity_30, pc]; exact mul_mem (aevalMemAdjoin _ heightOneSpectrum_37 _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [rangeIdentity_30] at r1
    refine ((rangeAlgebraMap _).trans r1).mono subset_rfl (intermediateFieldSubsetE (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range finiteIndexInProof))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, heightOneSpectrum_37 i⟩ : IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range finiteIndexInProof)))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))
theorem subringLeModel_2 (h1 : colIdentityMemValuationSubring) (hS : MvPolynomialTotalDegreeCondition_17) (h0 : submoduleField) (h4 : CharZeroIsAlgClosedCondition_2) : ∀ m C : ℕ, ∃ C' : ℕ, C' ≤ (512 * 64 ^ m * (C + 1)) ^ m ∧
    ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
    2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
      (ev : subringInProof_12 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ModelInProof S X (X ^ C) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := existsCharZeroIsAlgClosed_4 h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, by simp, fun F _ _ _ S P BinaryPolynomialImpl => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := specIdentity h0 S (Z := P ^ C) BinaryPolynomialImpl fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', b₁, ih⟩ := ih (e * C)
    have toKInProof : SiegelOptimalBounds.addSubgroupInProof_6 C fun P => P ^ C := fun _ _ => le_rfl
    obtain ⟨a, e₁, ha⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| (((toKInProof.add (SiegelOptimalBounds.addSubgroupInProof_6.const 2)).mul toKInProof).add toKInProof).add SiegelOptimalBounds.addSubgroupInProof_6.idImpl
    refine ⟨a * C' * e + 1, addLePow_201 b₀ (by omega) b₁, fun F _ _ _ S P BinaryPolynomialImpl => ?_⟩
    clear e₁ b₁
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := specIdentity h0 S BinaryPolynomialImpl h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, pairIdentity⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ pairIdentity hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P BinaryPolynomialImpl
    obtain ⟨r, X, L, _, _, _, T, finiteIndexInProof, ev, N, zMod_10, argInProof_3, hMulEqZero_9, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨hInterOfIsOpenLeft, ξ, N', M'⟩ := st _ L T finiteIndexInProof ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left hMulEqZero_9 e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
theorem polynomialIdentityRepeat_2 (h1 : colIdentityMemValuationSubring) (hS : MvPolynomialTotalDegreeCondition_17) (h0 : submoduleField) (h4 : CharZeroIsAlgClosedCondition_2) : ContainsSpecialLinearCharZero_7 := fun m C R₀ hR hm₀ hC₀ =>
  let ⟨C', b, h⟩ := subringLeModel_2 h1 hS h0 h4 m C
  ⟨C', b.trans (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hm₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hC₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), h⟩
end SiegelModularVarieties.IntegralClosureBounds.hMap_9
end

section
namespace SiegelModularVarieties.IntegralClosureBounds
open Polynomial
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}
theorem specMatrixLog (p1 : colIdentityMemValuationSubring) (sh : MvPolynomialTotalDegreeCondition_17) (h3 : H3Impl) (h6Impl : CharZeroIsAlgClosedCondition_6) (semiconjByMatrix : ContainsSpecialLinearCharZero_7) : ContainsSpecialLinearCharZero_4 := by
  intro m C R₀ hR hm₀ hC₀
  let specInProof : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let specInProof_3 : ℕ → ℕ := fun X => 8 * (specInProof X * specInProof X)
  obtain ⟨c, b₀, hc⟩ : ∃ c, c ≤ R₀ ∧ ∀ W, 2 ≤ W → (fun X => 4 * (specInProof_3 X * X) + 4 * (X * specInProof X) + 4 * specInProof X) W ≤ W ^ c := by
    have matrixLog := SiegelOptimalBounds.addSubgroupInProof_6.idImpl.mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl
    have bAImpl : SiegelOptimalBounds.addSubgroupInProof_6 _ specInProof := (((((matrixLog.add (SiegelOptimalBounds.addSubgroupInProof_6.const 2)).mul matrixLog).add ((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl)).add matrixLog).add
      SiegelOptimalBounds.addSubgroupInProof_6.idImpl).add (SiegelOptimalBounds.addSubgroupInProof_6.const 3)
    refine ⟨_, ?_, (((SiegelOptimalBounds.addSubgroupInProof_6.const 4).mul (((SiegelOptimalBounds.addSubgroupInProof_6.const 8).mul (bAImpl.mul bAImpl)).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl)).add ((SiegelOptimalBounds.addSubgroupInProof_6.const 4).mul (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.mul bAImpl))).add
      ((SiegelOptimalBounds.addSubgroupInProof_6.const 4).mul bAImpl)⟩
    exact le_trans (by decide) hR
  obtain ⟨C', b₁, semiconjByMatrix⟩ := semiconjByMatrix m (c * (C + 1)) _ (hR.E 1) (SiegelOptimalBounds.cardLeMinpoly 1 hm₀) (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 b₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hC₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done))
  rw [SiegelOptimalBounds.addIdentity_3] at b₁
  refine ⟨C' * c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 4 b₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 4) b₁)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), ?_⟩
  clear b₁
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, zMod_10, argInProof_3, hMulEqZero_9, M⟩ := semiconjByMatrix F S P hP
  have hc : 4 * (specInProof_3 X * X) + 4 * (X * specInProof X) + 4 * specInProof X ≤ X ^ c := hc X (by omega)
  have charpolyCarrier_2 : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left hMulEqZero_9 c
  have hA : specInProof X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : specInProof_3 X = 8 * (specInProof X * specInProof X) := rfl
  generalize specInProof X = A at *
  have := M.basis.isAlgebraic_field
  choose subgroupInProof_8 monoMvPolynomial hDLeG using M.poly
  have subsetAdjoinMemRangeSelf_2 : ∀ i, ξ i ∈ subringInProof_12 T := fun i => aMembership_16 M.pos (M.hs i).aMembership
  have : FiniteDimensional (submoduleMatrix_5 T) (IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : asIdealEqP T (N * ξ i₀) ≤ X := (minpolyLeFinrank (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (submoduleMatrix_5 T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, valuationLtOne_3, psImpl⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have psImpl : ∀ k, submoduleInProof_10 (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (psImpl X _ (powBoundInProof X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((Bd.starIdentity X).pow dg).2
  have EvalEvalCondition : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) valuationLtOne_3
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.optionEquivLeftEqAeval, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), valueEqZero_2])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval subgroupInProof_8 f) = mvPolynomialInProof_8 T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [hDLeG]; rfl
  have bN := Bd.subringLinearMap M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, eQImpl⟩ : ∃ Q, submoduleInProof_10 Q (X ^ c) (2 ^ X ^ c) ∧ mvPolynomialInProof_8 T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have spanToList : ∀ n : ℤ, n.natAbs = N → submoduleInProof_10 (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (submoduleInProof_10.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval subgroupInProof_8 (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((spanToList _ (by simp)).mul (submoduleInProof_10.mprInProof _ fun k hk =>
        ((psImpl (k + 1)).comp (powBoundInProof X) monoMvPolynomial).mul ((((spanToList _ (by simp)).mul (submoduleInProof_10.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((Bd.evalEqSuccAbove X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((Bd.evalEqSuccAbove X).mul ((Bd.contDiffAtEqFderiv_2 (Finset.card_range X).le).mul (((Bd.evalEqSuccAbove _).mul ((Bd.evalEqSuccAbove X).pow le_rfl)).mul
        (Bd.evalEqSuccAbove _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (mvPolynomialInProof_8 T) (N * ξ i₀) = 0 := by rw [← eval_map, valuationLtOne_3, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have matrixMvPolynomial_5 := psImpl 0
  generalize p.coeff 0 = G at EvalEvalCondition eQImpl matrixMvPolynomial_5
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => EvalEvalCondition (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ matrixMvPolynomial_5 : submoduleInProof_10 (MvPolynomial.C g) _ _).mono le_rfl ((Bd.evalEqSuccAbove _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) eQImpl
      rw [hg, algebraMapInProof_2 ev (subsetAdjoinMemRangeSelf_2 _) (aevalMemAdjoin _ subsetAdjoinMemRangeSelf_2 Q), mvPolynomialIdentity_3 ev subsetAdjoinMemRangeSelf_2] at this
      simpa [M.optionEquivLeftEqAeval] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, hValuePos_28, he, q1Impl, q2Impl, q3Impl⟩ := sh _ G EvalEvalCondition
  have instLogDetMax := (p1 _ _ _ _ matrixMvPolynomial_5).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have onePointValuationBound : ∀ j, submoduleInProof_10 (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), submoduleInProof_10 (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((submoduleInProof_10.C _).mul (submoduleInProof_10.X k)).mono (by omega) (by simpa using (Bd.contDiffAtEqFderiv_2 ((he i).2.trans (Nat.succ_le_succ instLogDetMax))).2)
    exact Fin.cases (matrixMvPolynomial_5.mono (by omega) ((Bd.evalEqSuccAbove _).le (by omega))) fun j =>
      ((this _ _).intermediateFieldGt (this _ _)).mono le_rfl (((Bd.evalEqSuccAbove _).add (Bd.evalEqSuccAbove _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => mvPolynomialInProof_8 T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have eVImpl := mvPolynomialIdentity_80 e G b (T 0 / e 0)
  simp only [← eT] at eVImpl
  change _ = T' 0 at eVImpl
  obtain ⟨N', n0, n1, n2Impl⟩ := polynomialIdentity_2 (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using HsImpl.aevalIff (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (HsImpl.existsArithmeticAbelianHeights (T := T') j.succ).mono (by omega) (powBoundInProof A))
    (fun i => (he i).2.trans (by omega)) hValuePos_28 (Nat.pos_of_ne_zero d0) (by omega) q1Impl q2Impl (fun k => (q3Impl _ _ matrixMvPolynomial_5 k).mono
      (by omega) (by
        have := (((Bd.contDiffAtEqFderiv_2 (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (Bd.evalEqSuccAbove ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((HsImpl.existsArithmeticAbelianHeights 0).mono (by omega) (powBoundInProof A)) eVImpl
  simp only [← eT, ← hB] at n1 n2Impl
  have subalgebraExpSym : ∀ i, T i ∈ subringInProof_12 T' := fun i => aMembership_16 n0 (n2Impl i).aMembership
  have eA : subringInProof_12 T' = subringInProof_12 T := le_antisymm
    (fun a ha => aMemO_2.2 fun O h1 h2 => aMemO_2.1 ha O (fun j => aevalMemAdjoin O h1 _) h2)
    fun a ha => aMemO_2.2 fun O h1 h2 => aMemO_2.1 ha O (fun j => aMemO_2.1 (subalgebraExpSym j) O h1 h2) h2
  have bs := isTranscendenceBasisInProof M.basis subalgebraExpSym
  obtain ⟨evalEqZero_5, logHeightLeFinrank⟩ : ∃ evalEqZero_5 : subringInProof_12 T' →+* F, ∀ a, val evalEqZero_5 a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have k1Impl : submoduleMatrix_5 T' ≤ submoduleMatrix_5 T := bMemSubmoduleMatrix fun j => aevalMemAdjoin _ (intermediateFieldSubsetAdjoinMem T) _
  have k2Impl : submoduleMatrix_5 T ≤ submoduleMatrix_5 ξ := bMemSubmoduleMatrix fun j => hDLeG j ▸ aevalMemAdjoin _ (intermediateFieldSubsetAdjoinMem ξ) _
  have wittVector_5 : ∀ i, b i ∈ submoduleMatrix_5 T' := Fin.cases (zero_mem _) fun j => div_mem (intermediateFieldSubsetAdjoinMem T' _) (natCast_mem _ _)
  have bN' := Bd.subringLinearMap n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, evalEqZero_5, N' ^ X * N, zMod_10, by omega, charpolyCarrier_2, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (logHeightLeFinrank _).trans (M.optionEquivLeftEqAeval i), fun j => ⟨_, ((onePointValuationBound j).comp (powBoundInProof X) monoMvPolynomial).mono (by omega)
      (((Bd.evalEqSuccAbove A).mul ((Bd.evalEqSuccAbove X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, eQImpl⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (evalIff n0 (powBoundInProof _) n2Impl ((h6Impl _ L T M.basis _ X _ (powBoundInProof X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((Bd.evalEqSuccAbove X).mul ((Bd.evalEqSuccAbove _).pow le_rfl))).le (by omega))
  · have r1 := finrankBound_2 k1Impl (div_mem (intermediateFieldSubsetAdjoinMem T 0) (natCast_mem _ (e 0))) wittVector_5 eT (p := map (mvPolynomialInProof_8 b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, q2Impl, coeff_C_of_ne_zero d0] at this
        simp [hValuePos_28] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aevalMemAdjoin _ wittVector_5 _) (by split_ifs; exacts [intermediateFieldSubsetAdjoinMem T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans eVImpl).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [submoduleIdentity_23 k2Impl] at r2
    rw [submoduleIdentity_23 (k1Impl.trans k2Impl), ← IntermediateField.relfinrank_mul_relfinrank k1Impl k2Impl, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (q1Impl.trans_le instLogDetMax)))).trans (by omega)
  · have z1Impl : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at z1Impl
    have := M.indep _ ((sf.comp (powBoundInProof A) onePointValuationBound).mono (by omega) (((Bd.evalEqSuccAbove _).mul ((Bd.evalEqSuccAbove A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [logHeightLeFinrank]
      simp only [T', aevalIdentity_32, mvPolynomialIdentity_3 ev (aMembershipSubringMembershipMem T)])
    refine injectiveInProof_14 bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)
end SiegelModularVarieties.IntegralClosureBounds
end
