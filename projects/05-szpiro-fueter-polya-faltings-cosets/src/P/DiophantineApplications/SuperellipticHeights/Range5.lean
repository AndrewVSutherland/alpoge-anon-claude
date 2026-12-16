module
public import P.DiophantineApplications.SuperellipticHeights.MaxCondition
public import P.DiophantineApplications.SuperellipticHeights.AdjoinSimple

@[expose] public section

namespace NatMulToCompTheory

open NumberField Module AbcStatement Corollaries Polynomial

def rangeInProof_39 (A : ℕ → ℕ → ℕ) (d n N : ℕ) : ℕ :=
  2 * (24 * adjoinSimple_2 d n + 6) +
    (∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N) * (1 + adjoinSimple_2 d n) +
    15 * adjoinSimple_2 d n + 5

theorem rangeBound_67 {A A' : ℕ → ℕ → ℕ} (h : ∀ d n, A d n ≤ A' d n) (d n N : ℕ) :
    rangeInProof_39 A d n N ≤ rangeInProof_39 A' d n N := by
  unfold rangeInProof_39
  gcongr with k
  exact h k N

theorem computableGtRange_10 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable (fun p : ℕ × ℕ × ℕ => rangeInProof_39 A p.1 p.2.1 p.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hd : Computable (fun p : ℕ × ℕ × ℕ => p.1) := Computable.fst
  have hn : Computable (fun p : ℕ × ℕ × ℕ => p.2.1) := Computable.fst.comp Computable.snd
  have hN : Computable (fun p : ℕ × ℕ × ℕ => p.2.2) := Computable.snd.comp Computable.snd
  have hpowImpl : ∀ k : ℕ, Computable (fun p : ℕ × ℕ × ℕ => p.2.1 ^ k) := by
    intro k
    induction k with
    | zero => simpa using Computable.const 1
    | succ k ih => simpa [pow_succ] using mul.comp ih hn
  have hC : Computable (fun p : ℕ × ℕ × ℕ => adjoinSimple_2 p.1 p.2.1) := by
    have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
    unfold adjoinSimple_2
    exact add.comp (add.comp (hpowImpl 3) (mul.comp (add.comp (add.comp (hpowImpl 2) hn) (c 1))
      (mul.comp (mul.comp (mul.comp (c 2) hd) (hpowImpl 4)) (add.comp (mul.comp (add.comp
        (mul.comp hd (hpowImpl 3)) (c 1)) (add.comp hn (c 2))) (c 1))))) (add.comp hn (c 2))
  have hS : Computable (fun p : ℕ × ℕ × ℕ =>
      ∑ k ∈ Finset.range (p.1 * p.2.1 ^ 3 + 1), A k p.2.2) := by
    refine (Computable.nat_rec (add.comp (mul.comp hd (hpowImpl 3)) (Computable.const 1))
      (Computable.const 0) (h := fun p q => q.2 + A q.1 p.2.2) ?_).of_eq fun p => ?_
    · exact (add.comp (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.fst.comp Computable.snd) (hN.comp Computable.fst))).to₂
    · induction p.1 * p.2.1 ^ 3 + 1 with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]
  have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
  unfold rangeInProof_39
  exact add.comp (add.comp (add.comp (mul.comp (c 2) (add.comp (mul.comp (c 24) hC) (c 6)))
    (mul.comp hS (add.comp (c 1) hC))) (mul.comp (c 15) hC)) (c 5)

private theorem logNonneg_15 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem rangeInProof_60 {A : ℕ → ℕ → ℕ} (hA : NumberFieldFinrankCondition_22 A) :
    MaxCondition_17 (rangeInProof_39 A) := by
  intro d n N ε hn hε F _ _ hHcoordEachIdentity f hfnImpl hroots hcoefImpl S μ w x z hμ hw hz hx hCoeffMemS hF
  obtain ⟨L, _, _, _, p, q, hCastRingHomEqBy, hComputable_27, hFinrankIdentity, hComputable_30, hptImpl⟩ :=
    mulNeAlgebraMap d n F hHcoordEachIdentity f hfnImpl hroots hcoefImpl
  set ε' : ℝ := 1 / ((N : ℝ) + 1) with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hSubMemPow_2 : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  set C : ℝ := (adjoinSimple_2 d n : ℝ) with hCdef
  have hC0Impl : 0 ≤ C := Nat.cast_nonneg _
  set A' : ℝ := ((∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N : ℕ) : ℝ) with hA'
  have hMatrixNeHA_2 : 0 ≤ A' := Nat.cast_nonneg _
  have hAle : ∀ k ≤ d * n ^ 3, (A k N : ℝ) ≤ A' := fun k hk => by
    rw [hA']
    exact_mod_cast Finset.single_le_sum (f := fun k => A k N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hDL := logNonneg_15 L
  have hCoeffMemL : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε') * logarithmicRadical y + A' * (1 + Real.log |(discr L : ℝ)|) := fun y hy0 hy1 =>
    (hA _ N L rfl y hy0 hy1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hAle _ hCastRingHomEqBy) (by linarith)))
  have hg : (f.map (algebraMap F L)).natDegree ≤ n := natDegree_map_le.trans hfnImpl
  have hPointSubmoduleEqBy : ∀ i, IsIntegral ℤ ((f.map (algebraMap F L)).coeff i) := fun i => by
    rw [coeff_map]
    exact (hcoefImpl i).map (IsScalarTower.toAlgHom ℤ F L)
  have hpt' : ∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
      (p i = 1 ∧ q i = 0 ∧ (f.map (algebraMap F L)).natDegree < n) := fun i =>
    (hptImpl i).imp id fun h => ⟨h.1, h.2.1, natDegree_map_le.trans_lt h.2.2⟩
  have hF' : rangeCoeff n (f.map (algebraMap F L)) (algebraMap F L x) (algebraMap F L z) =
      algebraMap F L μ * algebraMap F L w := by
    rw [rangeCoeffIdentity_7, hF, map_mul]
  have key := logIdealBound_9 hCoeffMemL hε'0 hg hPointSubmoduleEqBy p q hComputable_30 hpt' (heightOneSpectrum_11 L S)
    (algebraMap F L μ) (algebraMap F L w) (algebraMap F L x) (algebraMap F L z)
    ((_root_.map_ne_zero _).2 hμ) hw.valuationConditionAlgebraMap_2 ((_root_.map_ne_zero _).2 hz) hx.valuationConditionAlgebraMap_2
    hCoeffMemS.valuationConditionAlgebraMap_2 hF'
  rw [← map_div₀, algebraMapIdentity_10, algebraMapIdentity_10] at key
  have hSLImpl := logIdealBound_2 (L := L) S
  have hComputable_14 := logIdealNonneg (heightOneSpectrum_11 L S)
  have hμ0 := valueNonneg_2 μ
  have hSumNonnegIdentity_15 : 0 ≤ rangeNatDegree_4 f := Finset.sum_nonneg fun i _ => valueNonneg_2 _
  have hValueNonneg_108 := logNonneg_15 F
  set X := 1 + rangeNatDegree_4 f + Real.log |(discr F : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have hH : ∑ i, (ht (p i) + ht (q i)) ≤ 3 * C * X := by
    have h : ∀ i, ht (p i) + ht (q i) ≤ C * X := fun i =>
      (hFinrankIdentity i).trans (mul_le_mul_of_nonneg_left (by linarith) hC0Impl)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at this
    linarith
  have hH0 : 0 ≤ ∑ i, (ht (p i) + ht (q i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (valueNonneg_2 _) (valueNonneg_2 _)
  have e1 : (1 + ε') * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) ≤ 2 * ((24 * C + 6) * X) :=
    mul_le_mul (by linarith) (by nlinarith) (by linarith) (by norm_num)
  have e2 : A' * (1 + Real.log |(discr L : ℝ)|) ≤ A' * ((1 + C) * X) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hMatrixNeHA_2
  have e3Impl : (1 + ε') * (logIdeal_2 (heightOneSpectrum_11 L S) + ht μ) ≤ (1 + ε) * (logIdeal_2 S + ht μ) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have e4 : ((rangeInProof_39 A d n N : ℕ) : ℝ) * X =
      2 * ((24 * C + 6) * X) + A' * ((1 + C) * X) + 15 * C * X + 5 * X := by
    simp only [rangeInProof_39, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hA',
      hCdef]
    ring
  rw [e4]
  nlinarith

end NatMulToCompTheory
