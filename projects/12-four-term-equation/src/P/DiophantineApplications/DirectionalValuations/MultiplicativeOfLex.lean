import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace notForallNotLt

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem mulEqAdd_5 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem multiplicativeEqR (x : ℝ) (k : ℤ) : logLeNatAbs (mk x k) = x := by
  simp [logLeNatAbs, mk]

theorem primrecSuccIdentity_3 (x : ℝ) (k : ℤ) : primrecSucc (mk x k) = -k := by
  simp [primrecSucc, mk]

theorem submoduleEqY (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem lieEqFinrank (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem ackMembershipEqExp : (1 : Γ) = mk 0 0 := rfl

theorem valueEqZero_604 : logLeNatAbs (1 : Γ) = 0 := by rw [ackMembershipEqExp, multiplicativeEqR]

theorem mulBoundInProof_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  obtain ⟨y, j, rfl⟩ := submoduleEqY b hb
  rw [mulEqAdd_5]; simp only [multiplicativeEqR]

theorem subEqCard_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_604]
  | succ n ih => rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem logBound_227 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  obtain ⟨y, j, rfl⟩ := submoduleEqY b hb
  rw [lieEqFinrank] at h; simp only [multiplicativeEqR]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem primrecSuccBound {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : logLeNatAbs a = logLeNatAbs b) :
    primrecSucc b ≤ primrecSucc a := by
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  obtain ⟨y, j, rfl⟩ := submoduleEqY b hb
  rw [lieEqFinrank] at h; simp only [multiplicativeEqR, primrecSuccIdentity_3] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem xLtY {a b : Γ} (hb : b ≠ 0) (h : logLeNatAbs a < logLeNatAbs b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  obtain ⟨y, j, rfl⟩ := submoduleEqY b hb
  simp only [multiplicativeEqR] at h
  refine not_le.mp fun h' => ?_
  rw [lieEqFinrank] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem valueNeg {a : Γ} (ha : a ≠ 0) (h : a < 1) (subgroupZMod_3 : primrecSucc a = 0) : logLeNatAbs a < 0 := by
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  simp only [multiplicativeEqR]; simp only [primrecSuccIdentity_3] at subgroupZMod_3
  have hk : k = 0 := by omega
  subst hk
  rw [ackMembershipEqExp] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [lieEqFinrank] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem equivSumComp {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem algebraMapMapOfNatLt {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) : S.finsuppStrictBound 2 < 1 ∧ logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNeInProof : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, valueNeg ((Valuation.ne_zero_iff _).mpr hNeInProof) h0 (S.hPrimrecSuccEqZero 2)⟩

theorem oneStrictBound_13 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply xLtY one_ne_zero
  rw [S.size, valueEqZero_604]; exact (algebraMapMapOfNatLt S).2

end notForallNotLt

theorem notForallNotLt : LocPointCondition_3 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 finiteDimensionalInProof_43 finrankLog_3
  obtain ⟨_, liftCondition_216, symplecticGroupInProof_19, hNeZeroIffExists_12, hNeZeroIffExists_13, _⟩ := hL
  simp only [SubmoduleCondition, not_forall, not_lt, exists_prop] at finrankLog_3
  obtain ⟨hValueNonneg_29, E, hE, hRE⟩ := finrankLog_3
  have hvImpl : SubMatrixRelEqCases D (u ∘ hValueNonneg_29) := notForallNotLt.equivSumComp hu hValueNonneg_29
  obtain ⟨h0, hl2Impl⟩ := notForallNotLt.algebraMapMapOfNatLt S
  have factInProof_2 := liftCondition_216 K F D u hu S.finsuppStrictBound S.δ0 q0 h0 S.subgroupEquivIdentity hF0
  have aevalInProof_81 := ((hNeZeroIffExists_12 K F D (u ∘ hValueNonneg_29) hvImpl S.finsuppStrictBound S.δ0 q0 h0 S.subgroupEquivIdentity hF0).2 E hE).1
  have hValueEqZero_16 : dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ hValueNonneg_29) = dEqAdd D S.finsuppStrictBound S.δ0 u := factInProof_2.2.1 hValueNonneg_29
  have hEqImpl : isUnitIffEval S.finsuppStrictBound (u ∘ hValueNonneg_29) E = dEqAdd D S.finsuppStrictBound S.δ0 u := le_antisymm (hValueEqZero_16 ▸ aevalInProof_81) hRE
  have hR0Impl : dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := factInProof_2.1
  have hy0 : S.finsuppStrictBound ((∏ i, (u ∘ hValueNonneg_29) i) ^ 2 * E ^ 7 / (u ∘ hValueNonneg_29) 0) ^ 7 = dEqAdd D S.finsuppStrictBound S.δ0 u := hEqImpl
  have hy : (∏ i, (u ∘ hValueNonneg_29) i) ^ 2 * E ^ 7 / (u ∘ hValueNonneg_29) 0 ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hy0; exact hR0Impl hy0.symm
  have hE0 : E ≠ 0 := by rintro rfl; simp at hy
  unfold Sub
  refine ⟨fun d => primrecSucc (S.w d (((∏ i, (u ∘ hValueNonneg_29) i) ^ 2 * E ^ 7 / (u ∘ hValueNonneg_29) 0) ^ 7)),
    S.fin _, fun d => ?_, (S.sum _).le⟩
  unfold valuationIdentity_5
  have hd := notForallNotLt.oneStrictBound_13 S d
  have hSd := liftCondition_216 K F D u hu (S.w d) (S.δ d) (q d) hd (S.ap d) (finiteDimensionalInProof_43 d)
  obtain ⟨σ', E', hσ', hEImpl⟩ :=
    (hNeZeroIffExists_12 K F D (u ∘ hValueNonneg_29) hvImpl (S.w d) (S.δ d) (q d) hd (S.ap d) (finiteDimensionalInProof_43 d)).1 0
  have hN' := ((hNeZeroIffExists_12 K F D ((u ∘ hValueNonneg_29) ∘ σ') (notForallNotLt.equivSumComp hvImpl σ') (S.w d) (S.δ d)
    (q d) hd (S.ap d) (finiteDimensionalInProof_43 d)).2 E' hEImpl).1
  have hInsertNotMem : dEqAdd D (S.w d) (S.δ d) ((u ∘ hValueNonneg_29) ∘ σ') = dEqAdd D (S.w d) (S.δ d) u := by
    have := hSd.2.1 (hValueNonneg_29 * σ')
    rwa [Equiv.Perm.coe_mul, ← Function.comp_assoc] at this
  have hFactorialBound := hNeZeroIffExists_13 K F D (u ∘ hValueNonneg_29) hvImpl S q0 q hB hF0 finiteDimensionalInProof_43 d σ' E E' hσ' hE hEImpl
  rw [hValueEqZero_16, ← hEqImpl] at hFactorialBound
  simp only [isUnitIffEval, mul_div_right_comm _ (_ ^ 7), map_mul, map_pow] at hFactorialBound
  have hwE : S.w d E' = S.w d E := by
    rcases eq_or_ne (E - E') 0 with h | h
    · rw [sub_eq_zero.mp h]
    have hc : S.finsuppStrictBound ((∏ i, (u ∘ hValueNonneg_29) i) ^ 2 / (u ∘ hValueNonneg_29) 0) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact div_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hvImpl.ne i))
        (hvImpl.ne 0)
    set c := S.finsuppStrictBound ((∏ i, (u ∘ hValueNonneg_29) i) ^ 2 / (u ∘ hValueNonneg_29) 0) with submoduleInProof_696
    have ha : S.finsuppStrictBound E ≠ 0 := (Valuation.ne_zero_iff _).mpr hE0
    have hb : S.finsuppStrictBound (E - E') ≠ 0 := (Valuation.ne_zero_iff _).mpr h
    have ht : S.finsuppStrictBound 2 ≠ 0 := fun h2 => by rw [h2] at hl2Impl; simp [logLeNatAbs] at hl2Impl
    have key := notForallNotLt.logBound_227 (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ hb)))
      (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha)))) hFactorialBound
    rw [notForallNotLt.subEqCard_2 (mul_ne_zero hc (pow_ne_zero _ hb)),
      notForallNotLt.mulBoundInProof_5 hc (pow_ne_zero _ hb), notForallNotLt.subEqCard_2 hb,
      notForallNotLt.mulBoundInProof_5 (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha))),
      notForallNotLt.subEqCard_2 ht, notForallNotLt.subEqCard_2 (mul_ne_zero hc (pow_ne_zero _ ha)),
      notForallNotLt.mulBoundInProof_5 hc (pow_ne_zero _ ha), notForallNotLt.subEqCard_2 ha] at key
    push_cast at key
    have hlt : S.w d (E' - E) < S.w d E := by
      apply notForallNotLt.xLtY ((Valuation.ne_zero_iff _).mpr hE0)
      rw [S.size, S.size, Valuation.map_sub_swap]; linarith
    have haddImpl := Valuation.map_add_eq_of_lt_left (S.w d) hlt
    have he : E + (E' - E) = E' := by ring
    rwa [he] at haddImpl
  have hp : ∏ i, ((u ∘ hValueNonneg_29) ∘ σ') i = ∏ i, (u ∘ hValueNonneg_29) i := Equiv.prod_comp σ' (u ∘ hValueNonneg_29)
  have h0Impl : ((u ∘ hValueNonneg_29) ∘ σ') 0 = (u ∘ hValueNonneg_29) 0 := by simp [hσ']
  have distInProof_13 : S.w d ((∏ i, (u ∘ hValueNonneg_29) i) ^ 2 * E ^ 7 / (u ∘ hValueNonneg_29) 0) =
      S.w d ((∏ i, ((u ∘ hValueNonneg_29) ∘ σ') i) ^ 2 * E' ^ 7 / ((u ∘ hValueNonneg_29) ∘ σ') 0) := by
    rw [hp, h0Impl]; simp only [map_mul, map_div₀, map_pow, hwE]
  have hle : S.w d (((∏ i, (u ∘ hValueNonneg_29) i) ^ 2 * E ^ 7 / (u ∘ hValueNonneg_29) 0) ^ 7) ≤
      dEqAdd D (S.w d) (S.δ d) u := by
    rw [map_pow, distInProof_13, ← hInsertNotMem]; exact hN'
  have hlg : logLeNatAbs (S.w d (((∏ i, (u ∘ hValueNonneg_29) i) ^ 2 * E ^ 7 / (u ∘ hValueNonneg_29) 0) ^ 7)) =
      logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) := by
    rw [S.size, map_pow, hy0]; exact (symplecticGroupInProof_19 K F D u hu S q0 q hB hF0 finiteDimensionalInProof_43 d).symm
  exact notForallNotLt.primrecSuccBound ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy)) hSd.1 hle hlg

end Arithmetic.LevelSeven
