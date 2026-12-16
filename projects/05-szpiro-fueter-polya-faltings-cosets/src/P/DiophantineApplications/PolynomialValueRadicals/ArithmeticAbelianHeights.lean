module
public import P.DiophantineApplications.PolynomialValueRadicals.MemIntegerIffAlgebraCompatibleSmul
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def arithmeticAbelianHeights_7 (e H : ℕ) : ℕ := (2 * e + 1) ^ (2 * e + 1) * (H + 1) ^ (2 * e)

theorem unfoldMulLeMulLe {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') : arithmeticAbelianHeights_7 e H ≤ arithmeticAbelianHeights_7 e' H' := by
  unfold arithmeticAbelianHeights_7
  refine Nat.mul_le_mul ?_ ?_
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem primrecInProof_10 : Primrec₂ arithmeticAbelianHeights_7 := by
  have hpowImpl : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h2InProof_5 : Primrec fun p : ℕ × ℕ => 2 * p.1 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst
  have hPrimrecIdentity_2 : Primrec fun p : ℕ × ℕ => 2 * p.1 + 1 := Primrec.nat_add.comp h2InProof_5 (Primrec.const 1)
  exact Primrec.nat_mul.comp (hpowImpl.comp hPrimrecIdentity_2 hPrimrecIdentity_2)
    (hpowImpl.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) h2InProof_5)

private lemma NatDegreeCoeffCondition_2.exists_liftImpl {p : ℚ[X]} {e H : ℕ} (h : NatDegreeCoeffCondition_2 p e H) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = p ∧ ∀ i, |P.coeff i| ≤ (H : ℤ) := by
  have hl : p ∈ lifts (Int.castRingHom ℚ) := (lifts_iff_coeff_lifts p).mpr fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨P, hP⟩ := mem_lifts p |>.mp hl
  refine ⟨P, hP, fun i => ?_⟩
  obtain ⟨z, hz, hzi⟩ := h.2 i
  have hc : ((P.coeff i : ℤ) : ℚ) = z := by
    rw [hzi, ← hP, coeff_map, eq_intCast]
  rw [show P.coeff i = z by exact_mod_cast hc]
  exact hz

private lemma resultantNeZero_11 {p q : ℚ[X]} (hpq : IsCoprime p q) {N : ℕ}
    (hNdImpl : max p.natDegree q.natDegree = N) (hN : 1 ≤ N) : p.resultant q N N ≠ 0 := by
  rcases le_total q.natDegree p.natDegree with h | h
  · have hNLeP : p.natDegree = N := by omega
    have hp0 : p ≠ 0 := by rintro rfl;    simp at hNLeP; omega
    have key := resultant_add_right_deg   (f := p) (g := q) (m := N) (n := q.natDegree)
      (k := N - q.natDegree) le_rfl
    rw [Nat.add_sub_cancel' (by omega)]   at key
    rw [key, ← hNLeP, coeff_natDegree]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp0)) (resultant_ne_zero p q hpq)
  · have hLogBound_45 : q.natDegree = N := by omega
    have hq0Impl : q ≠ 0 := by rintro rfl; simp at hLogBound_45; omega
    have key := resultant_add_left_deg    (f := p) (g := q) (m := p.natDegree) (n := N)
      (k := N - p.natDegree) le_rfl
    rw [Nat.add_sub_cancel' (by omega)]   at key
    rw [key, ← hLogBound_45, coeff_natDegree]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq0Impl)))
      (resultant_ne_zero p q hpq)

private lemma castRingHomInProof_6 {Y : ℤ[X]} {R : ℤ} (hR : R ≠ 0) {e B : ℕ} (hd : Y.natDegree ≤ e)
    (hAlgebraMapMemO : |R| ≤ (B : ℤ)) (hSubmoduleDepMembership : ∀ i, |Y.coeff i| ≤ (B : ℤ)) :
    PolynomialCondition_2 (C ((R : ℚ)⁻¹) * Y.map (Int.castRingHom ℚ)) e B := by
  have hAevalIdentity_18 : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  refine ⟨R.natAbs, Int.natAbs_pos.mpr hR, ?_, ?_, fun i => ?_⟩
  · have : (R.natAbs : ℤ) ≤ B := by rw [Int.natCast_natAbs]; exact hAlgebraMapMemO
    exact_mod_cast this
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    refine natDegree_C_mul_le _ _ |>.trans ?_
    exact (natDegree_map_le).trans hd
  · have hm : ((R.natAbs : ℕ) : ℚ) = |(R : ℚ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rcases lt_or_gt_of_ne hR with h | h
    · refine ⟨-Y.coeff i, by rw [abs_neg]; exact hSubmoduleDepMembership i, ?_⟩
      have hDegreeLT : (R : ℚ) < 0 := by exact_mod_cast h
      rw [coeff_C_mul, coeff_C_mul, coeff_map, eq_intCast, hm, abs_of_neg hDegreeLT]
      field_simp
      push_cast
      ring
    · refine ⟨Y.coeff i, hSubmoduleDepMembership i, ?_⟩
      have hIdealEqPosOfNeZero : (0 : ℚ) < R := by exact_mod_cast h
      rw [coeff_C_mul, coeff_C_mul, coeff_map, eq_intCast, hm, abs_of_pos hIdealEqPosOfNeZero]
      field_simp

theorem natDegreeEqAdd {p q f : ℚ[X]} {e H H' : ℕ} (hpq : IsCoprime p q) (hp : NatDegreeCoeffCondition_2 p e H)
    (hq : NatDegreeCoeffCondition_2 q e H) (hN : 1 ≤ max p.natDegree q.natDegree)
    (hf : NatDegreeCoeffCondition_2 f (2 * max p.natDegree q.natDegree - 1) H') :
    ∃ c d : ℚ[X], c.natDegree ≤ max p.natDegree q.natDegree - 1 ∧
      d.natDegree ≤ max p.natDegree q.natDegree - 1 ∧ c * p + d * q = f ∧
      PolynomialCondition_2 c e (arithmeticAbelianHeights_7 e H * (H' + 1)) ∧ PolynomialCondition_2 d e (arithmeticAbelianHeights_7 e H * (H' + 1)) := by
  have hNe : max p.natDegree q.natDegree ≤ e := max_le hp.1 hq.1
  have coprimeCard : p.natDegree ≤ max p.natDegree q.natDegree := le_max_left _ _
  have hNatDegreeBound : q.natDegree ≤ max p.natDegree q.natDegree := le_max_right _ _
  have hres := resultantNeZero_11 hpq rfl hN
  generalize max p.natDegree q.natDegree = N at hN hf hNe coprimeCard hNatDegreeBound hres ⊢
  obtain ⟨P, hPp, coeffInProof_61⟩ := hp.exists_liftImpl
  obtain ⟨Q, hQq, diteEqLeftOfEqTrue⟩ := hq.exists_liftImpl
  obtain ⟨F, hFf, hFH⟩ := hf.exists_liftImpl
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hNatDegreeLeN : P.natDegree ≤ N := by rw [← natDegree_map_eq_of_injective hinj, hPp]; exact coprimeCard
  have hNatDegreeLeN_2 : Q.natDegree ≤ N := by rw [← natDegree_map_eq_of_injective hinj, hQq]; exact hNatDegreeBound
  have finiteDimensionalInProof_43 : F ∈ degreeLT ℤ (N + N) := by
    have h1 : F.natDegree ≤ 2 * N - 1 := by rw [← natDegree_map_eq_of_injective hinj, hFf]; exact hf.1
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show F.natDegree < N + N by omega))
  have hR : P.resultant Q N N ≠ 0 := by
    intro h0
    rw [← hPp, ← hQq, resultant_map_map, h0, map_zero] at hres
    exact hres rfl
  obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y, Y = adjSylvester (m := N) (n := N) P Q ⟨F, finiteDimensionalInProof_43⟩ := ⟨_, rfl⟩
  have hY : P * (Y.2 : ℤ[X]) + Q * (Y.1 : ℤ[X]) = C (P.resultant Q N N) * F := by
    have := congr(($(sylveserMap_comp_adjSylvester P Q hNatDegreeLeN hNatDegreeLeN_2) ⟨F, finiteDimensionalInProof_43⟩).1)
    rw [LinearMap.comp_apply, ← hAlgebraMapEqAeval] at this
    simpa [Algebra.smul_def] using this
  have hCoeffInProof_8 : ∀ k l, |P.sylvester Q N N k l| ≤ (H : ℤ) := by
    intro k l
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) l <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split_ifs <;> simp [coeffInProof_61, diteEqLeftOfEqTrue]
  set A := (N + N).factorial * (H + 1) ^ (N + N) with hAEqAdd
  have hadj : ∀ i j, |(P.sylvester Q N N).adjugate i j| ≤ (A : ℤ) := by
    intro i j
    rw [Matrix.adjugate_apply]
    have h := Matrix.det_le (A := (P.sylvester Q N N).updateRow j (Pi.single i 1))
      (abv := AbsoluteValue.abs) (x := ((H + 1 : ℕ) : ℤ)) ?_
    · simpa [hAEqAdd, Fintype.card_fin, nsmul_eq_mul] using h
    · intro k l
      simp only [AbsoluteValue.abs_apply, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · simp
        · simp only [abs_zero]; positivity
      · exact (hCoeffInProof_8 k l).trans (by push_cast; omega)
  have hRA : |P.resultant Q N N| ≤ (A : ℤ) := by
    have h := Matrix.det_le (A := P.sylvester Q N N) (abv := AbsoluteValue.abs) (x := ((H + 1 : ℕ) : ℤ))
      fun k l => (hCoeffInProof_8 k l).trans (by push_cast; omega)
    simpa [resultant, hAEqAdd, Fintype.card_fin, nsmul_eq_mul] using h
  have hcoefImpl : ∀ j, (((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv).repr Y j =
      ∑ l, (P.sylvester Q N N).adjugate j l * F.coeff l := by
    intro j
    rw [hAlgebraMapEqAeval, adjSylvester, ← LinearMap.toMatrix_mulVec_repr (degreeLT.basis ℤ (N + N))
      (((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv), LinearMap.toMatrix_toLin]
    simp [Matrix.mulVec, dotProduct]
  have hSubmoduleDepMembership : ∀ j, |(((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv).repr Y j| ≤
      (((N + N) * A * H' : ℕ) : ℤ) := by
    intro j
    rw [hcoefImpl]
    calc |∑ l, (P.sylvester Q N N).adjugate j l * F.coeff l|
        ≤ ∑ l, |(P.sylvester Q N N).adjugate j l * F.coeff l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin (N + N), (A : ℤ) * H' := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul (hadj j l) (hFH l) (abs_nonneg _) (by positivity)
      _ = (((N + N) * A * H' : ℕ) : ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hzeroImpl : ∀ (Z : degreeLT ℤ N) k, N ≤ k → (Z : ℤ[X]).coeff k = 0 := fun Z k hk =>
    coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp Z.2).trans_le (by exact_mod_cast hk))
  have hdegImpl : ∀ Z : degreeLT ℤ N, (Z : ℤ[X]).natDegree ≤ N - 1 := fun Z =>
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hzeroImpl Z k (by omega)
  have hK : (N + N) * A ≤ arithmeticAbelianHeights_7 e H := by
    unfold arithmeticAbelianHeights_7
    rw [hAEqAdd, ← mul_assoc]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) (by omega))
    calc (N + N) * (N + N).factorial ≤ (N + N) * (N + N) ^ (N + N) :=
          Nat.mul_le_mul le_rfl (Nat.factorial_le_pow _)
      _ = (N + N) ^ (N + N + 1) := by ring
      _ ≤ (2 * e + 1) ^ (N + N + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * e + 1) ^ (2 * e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : ∀ z : ℤ, |z| ≤ (((N + N) * A * H' : ℕ) : ℤ) → |z| ≤ ((arithmeticAbelianHeights_7 e H * (H' + 1) : ℕ) : ℤ) := by
    intro z hz
    refine hz.trans ?_
    have : (N + N) * A * H' ≤ arithmeticAbelianHeights_7 e H * (H' + 1) :=
      (Nat.mul_le_mul hK le_rfl).trans (Nat.mul_le_mul le_rfl (Nat.le_succ _))
    exact_mod_cast this
  have hAlgebraMapMemO : |P.resultant Q N N| ≤ ((arithmeticAbelianHeights_7 e H * (H' + 1) : ℕ) : ℤ) := by
    refine hRA.trans ?_
    have : A ≤ arithmeticAbelianHeights_7 e H * (H' + 1) :=
      (Nat.le_mul_of_pos_left A (by omega)).trans (hK.trans (Nat.le_mul_of_pos_right _ (by omega)))
    exact_mod_cast this
  have hOneIdentity_12 : ∀ k, |(Y.2 : ℤ[X]).coeff k| ≤ ((arithmeticAbelianHeights_7 e H * (H' + 1) : ℕ) : ℤ) := by
    intro k
    by_cases hk : k < N
    · refine hB _ ?_
      have h := hSubmoduleDepMembership (finSumFinEquiv (Sum.inr ⟨k, hk⟩))
      rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr,
        degreeLT.basis_repr] at h
    · rw [hzeroImpl Y.2 k (by omega), abs_zero]; positivity
  have hHahnSeriesIdentity : ∀ k, |(Y.1 : ℤ[X]).coeff k| ≤ ((arithmeticAbelianHeights_7 e H * (H' + 1) : ℕ) : ℤ) := by
    intro k
    by_cases hk : k < N
    · refine hB _ ?_
      have h := hSubmoduleDepMembership (finSumFinEquiv (Sum.inl ⟨k, hk⟩))
      rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl,
        degreeLT.basis_repr] at h
    · rw [hzeroImpl Y.1 k (by omega), abs_zero]; positivity
  have hAevalIdentity_18 : ((P.resultant Q N N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hR
  refine ⟨C ((P.resultant Q N N : ℚ)⁻¹) * (Y.2 : ℤ[X]).map (Int.castRingHom ℚ),
    C ((P.resultant Q N N : ℚ)⁻¹) * (Y.1 : ℤ[X]).map (Int.castRingHom ℚ),
    natDegree_C_mul_le _ _ |>.trans (natDegree_map_le.trans (hdegImpl Y.2)),
    natDegree_C_mul_le _ _ |>.trans (natDegree_map_le.trans (hdegImpl Y.1)), ?_,
    castRingHomInProof_6 hR ((hdegImpl Y.2).trans (by omega)) hAlgebraMapMemO hOneIdentity_12,
    castRingHomInProof_6 hR ((hdegImpl Y.1).trans (by omega)) hAlgebraMapMemO hHahnSeriesIdentity⟩
  have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hY
  simp only [Polynomial.map_add, Polynomial.map_mul, hPp, hQq, hFf, eq_intCast, Polynomial.map_intCast] at h
  calc C ((P.resultant Q N N : ℚ)⁻¹) * (Y.2 : ℤ[X]).map (Int.castRingHom ℚ) * p +
        C ((P.resultant Q N N : ℚ)⁻¹) * (Y.1 : ℤ[X]).map (Int.castRingHom ℚ) * q =
        C ((P.resultant Q N N : ℚ)⁻¹) * (p * (Y.2 : ℤ[X]).map (Int.castRingHom ℚ) +
          q * (Y.1 : ℤ[X]).map (Int.castRingHom ℚ)) := by ring
    _ = f := by rw [h, ← C_eq_intCast, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hAevalIdentity_18, C_1, one_mul]

end Corollaries
