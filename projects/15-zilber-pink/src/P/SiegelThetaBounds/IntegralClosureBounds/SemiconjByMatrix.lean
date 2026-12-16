import P.SiegelThetaBounds.IntegralClosureBounds.NatDegreeIntegralNormalizationNatCastMem
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.IntegralClosureBounds.hMap_9
open MvPolynomial

theorem mvPolynomialDvdAeval (h1 : colIdentityMemValuationSubring) (hS : MvPolynomialTotalDegreeCondition_17) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {Y : ℕ} (pairIdentity : f ≠ 0) (hf : matrixInProof_9 f Y) :
    ∃ (c : τ → ℕ) (N : ℤ) (Q : Polynomial (MvPolynomial τ ℤ)), N ≠ 0 ∧ (∀ i, 0 < c i ∧ c i ≤ 2 ^ Y) ∧
      Q.natDegree = f.totalDegree ∧ f.totalDegree ≤ Y ∧ Q.coeff f.totalDegree = C N ∧
      (∀ k, matrixInProof_9 (Q.coeff k) ((Y + 2) * Y + Y)) ∧ ∀ (L : Type) [Field L] (w : τ → L) (t : L),
        (Q.map (mvPolynomialInProof_8 w)).eval t = aeval (fun i => w i + c i * t) f := by
  obtain ⟨c, N, inlInr_2, hc, a, b, d⟩ := hS τ f pairIdentity
  have hd := (h1 τ f _ _ hf).1
  refine ⟨c, N, _, inlInr_2, fun i => ⟨(hc i).1, ((hc i).2.trans (Nat.succ_le_succ hd)).trans Nat.lt_two_pow_self⟩, a, hd, b,
    fun k => (d _ _ hf k).mono (Nat.le_add_left _ _) ?_, fun L _ w t => aevalIdentity_341 w c t f⟩
  have : (Y : ℝ) + 2 ≤ 2 ^ (Y + 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := Y + 2)).le
  rw [pow_add _ _ Y, pow_mul]
  gcongr

theorem monicIffEval {L τ : Type} [Field L] [CharZero L] {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d : ℕ} (w : τ → L)
    {s : L} (hd : q.natDegree = d) (lc : q.coeff d = C N) (inlInr_2 : N ≠ 0) (s0 : (Polynomial.C s).coeff d = 0) :
    ∃ p : Polynomial L, p.Monic ∧ p.natDegree = d ∧
      (∀ k, p.coeff k = (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L)) ∧
      ∀ t, p.eval t = 0 ↔ (q.map (mvPolynomialInProof_8 w)).eval t = s := by
  have n0 : (N : L) ≠ 0 := Int.cast_ne_zero.2 inlInr_2
  have co : ∀ k, ((q.map (mvPolynomialInProof_8 w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).coeff k =
      (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L) := fun k => by
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_map, aevalIdentity_32, Rat.cast_inv, Rat.cast_intCast]
  have le : ((q.map (mvPolynomialInProof_8 w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).natDegree ≤ d := by
    refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le
  have c1 := co d
  rw [s0, lc] at c1
  replace c1 := c1.trans (show _ = (1 : L) by simp [n0])
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one d le c1,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero le (c1 ▸ one_ne_zero), co, fun t => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (inv_ne_zero n0)

theorem valuationEqOne_61 {σ L F : Type} [Field L] [CharZero L] [Field F] [CharZero F] {T : σ → L} (φ : subringInProof_12 T →+* F) (q : ℚ) :
    val φ (q : L) = q := by
  have d0 : (q.den : F) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have e : (q : L) * q.den = q.num := by rw [Rat.cast_def]; field_simp
  have := algebraMapInProof_2 φ (subringMembership_4 T q) (natCast_mem _ q.den)
  rw [e, padicValIntIdentity, padicValNatIdentity] at this
  rw [Rat.cast_def (K := F), this]; field_simp

theorem nMembership_2 (R : Type) [Field R] (m : ℕ) : ∃ (L : Type) (_ : Field L) (_ : Algebra R L) (_ : IsAlgClosed L)
    (T : Fin m → L), IsTranscendenceBasis R T := by
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin m) R)) (nonZeroDivisors (MvPolynomial (Fin m) R))
  exact ⟨_, _, _, inferInstance, _, ((IsTranscendenceBasis.mvPolynomial (Fin m) R).algebraMap_comp
    (A := FractionRing (MvPolynomial (Fin m) R))).algebraMap_comp
    (A := AlgebraicClosure (FractionRing (MvPolynomial (Fin m) R)))⟩

theorem specIdentity (h0 : submoduleField) {m : ℕ} {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) {X Z : ℕ}
    (hX : 2 ≤ X) (h : Indep S Z) : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L)
      (ev : subringInProof_12 T →+* F), ModelInProof S X Z T T ev 1 := by
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := nMembership_2 ℚ m
    exact ⟨L, _, algebraRat.charZero L, i, T, by convert h; exact Subsingleton.elim _ _⟩
  obtain ⟨ev, logHeightLeFinrank⟩ := (h0 _ L T hT F).1 S
  refine ⟨L, _, _, inferInstance, T, ev, hT, one_pos, Nat.one_le_two_pow, fun i => ?_, logHeightLeFinrank,
    fun j => ⟨MvPolynomial.X j, matrixInProof_46 (matrixMvPolynomial_2 j) (by omega), by simp⟩, (finrankBound_2 _ ?_).2, by simpa only [logHeightLeFinrank] using h⟩
  · simpa using (HsImpl.existsArithmeticAbelianHeights (T := T) i).mono (by omega : 1 ≤ X) (powBoundInProof_73 X)
  · refine ⟨Unit, inferInstance, fun _ => 1, by simp; omega, fun x hx => ⟨fun _ => x, fun _ => ?_, by simp⟩⟩
    rw [rangeIdentity_30]
    exact intermediateFieldSubsetE (E := (submoduleMatrix_5 T).toSubfield) (fun a => a.2) (Set.range_subset_iff.2 (intermediateFieldSubsetAdjoinMem T)) hx

theorem constGt_3 {f : ℕ → ℕ} (h : PbImpl f) : PbImpl fun X => rtImpl (f X) :=
  ((((((PbImpl.const 2).mul h).mul h).add h).add (PbImpl.const 1)).add (h.mul ((h.mul h).add h))).add h

theorem powBoundInProof_824 {ν n Y : ℕ} (h : ν ≤ 2 ^ Y) (h' : n ≤ 2 ^ Y) : ν ^ Y * n ≤ 2 ^ (Y * Y + Y) := by
  rw [pow_add, pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left h Y) h'
theorem spanLeCard_2 {a b Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : b ≤ 2 ^ Y') : a * b ≤ 2 ^ (Y + Y') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
theorem boundedDegree_13 {a Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : Y ≤ Y') : a ≤ 2 ^ Y' := h.trans (Nat.pow_le_pow_right two_pos h')

theorem polynomialIdentity_2 (h1 : colIdentityMemValuationSubring) (hS : MvPolynomialTotalDegreeCondition_17) (h0 : submoduleField) (h4 : CharZeroIsAlgClosedCondition_2) : ∃ e : ℕ, ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → matrixInProof_9 f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (finiteIndexInProof : Fin m → L)
      (ev : subringInProof_12 T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → ModelInProof S' X Z T finiteIndexInProof ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), ModelInProof S (X ^ e) Z T ξ ev N' := by
  have p2 := PbImpl.idImpl.add PbImpl.idImpl
  obtain ⟨e, he⟩ := ((constGt_3 p2).add (p2.mul p2)).add ((PbImpl.const 8).mul PbImpl.idImpl)
  refine ⟨e, fun m F _ _ _ S f Y pairIdentity hf hS0 => ?_⟩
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

theorem semiconjByMatrix (h1 : colIdentityMemValuationSubring) (hS : MvPolynomialTotalDegreeCondition_17) (h0 : submoduleField) (h4 : CharZeroIsAlgClosedCondition_2) : CharZeroIsAlgClosedCondition_55 := by
  obtain ⟨e, st⟩ := polynomialIdentity_2 h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, fun F _ _ _ S P BinaryPolynomialImpl => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := specIdentity h0 S (Z := P ^ C) BinaryPolynomialImpl fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', ih⟩ := ih (e * C)
    have toKInProof : PbImpl fun P => P ^ C := ⟨C, fun _ _ => le_rfl⟩
    obtain ⟨a, ha⟩ := (((toKInProof.add (PbImpl.const 2)).mul toKInProof).add toKInProof).add PbImpl.idImpl
    refine ⟨a * C' * e + 1, fun F _ _ _ S P BinaryPolynomialImpl => ?_⟩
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
end SiegelModularVarieties.IntegralClosureBounds.hMap_9
