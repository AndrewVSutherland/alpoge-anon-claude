import P.SiegelThetaBounds.ThetaCharacteristics.AlgAnalyticAt

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
open Matrix Complex SiegelModularVarieties.colIdentityMemValuationSubring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas SiegelModularVarieties.hPowIdentity_8

theorem powEqOne_9 {κ : Type} [Fintype κ] [DecidableEq κ] {l : ℕ} (lp : l.Prime) (hc : Fintype.card κ ≤ l)
    {H : Matrix κ κ (ZMod l)} (hH : IsUnit H) : ∃ m : ℕ, ¬ l ∣ m ∧ H ^ (m * l) = 1 := by
  have := Fact.mk lp
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨1, lp.not_dvd_one, Subsingleton.elim _ _⟩
  obtain ⟨H, rfl⟩ := hH
  obtain ⟨r, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos H).ne' l lp.ne_one
  have e1 : ((H : Matrix κ κ (ZMod l)) ^ m - 1) ^ l ^ r = 0 := by
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, ← pow_mul, mul_comm, ← e,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self]
  have e2 := Matrix.aeval_self_charpoly ((H : Matrix κ κ (ZMod l)) ^ m - 1)
  rw [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨_, e1⟩).eq_zero, map_pow,
    Polynomial.aeval_X] at e2
  have e3Impl := pow_eq_zero_of_le hc e2
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← pow_mul, sub_eq_zero] at e3Impl
  exact ⟨m, hm, e3Impl⟩

def IsSymmSubCondition (K : ℕ) (h : matrixSymplecticGroup g ℤ) : Prop := CoreCondition K (hᵀ * J (Fin g) ℤ * h) (J (Fin g) ℤ)
def subgroupEquiv_3 (K : ℕ) (v : DerivationConstLinOrdCases g ℤ) (h : matrixSymplecticGroup g ℤ) : Prop :=
  ∀ A B, CoreCondition K (h * A) (B * h) → CoreCondition K (h * eNNRealIdentity v A) (eNNRealIdentity v B * h)

theorem mulIdentity_535 {K : ℕ} {h : matrixSymplecticGroup g ℤ} (s : IsSymmSubCondition K h) : ∃ h', fractionRingAlgebraMap K h' * fractionRingAlgebraMap K h = 1 ∧ fractionRingAlgebraMap K h * fractionRingAlgebraMap K h' = 1 := by
  have : fractionRingAlgebraMap K (-(J (Fin g) ℤ * hᵀ * J (Fin g) ℤ)) * fractionRingAlgebraMap K h = 1 := by
    rw [← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul, ← mul_assoc hᵀ, colIdentityMemValuationSubring.matrixIff.1 s, ← map_mul,
      J_squared, map_neg, neg_neg, map_one]
  exact ⟨_, this, mul_eq_one_comm.1 this⟩
theorem succPowSucc_8 {K : ℕ} {h : matrixSymplecticGroup g ℤ} (s : IsSymmSubCondition K h) (n : ℕ) : IsSymmSubCondition K (h ^ n) := by
  induction n with
  | zero => simpa [IsSymmSubCondition] using coreCondition_2 K _
  | succ n ih =>
    have := coreCondition_3 (matrixIffMulAssoc (matrixIffMulAssoc (coreCondition_2 K hᵀ) ih) (coreCondition_2 K h)) s
    rw [IsSymmSubCondition, pow_succ, transpose_mul]
    simpa only [mul_assoc] using this
theorem subgroupEquiv_18 {K : ℕ} {v : DerivationConstLinOrdCases g ℤ} {h h' : matrixSymplecticGroup g ℤ} (c : CoreCondition K h h') (m : subgroupEquiv_3 K v h) : subgroupEquiv_3 K v h' := by
  simp only [subgroupEquiv_3, colIdentityMemValuationSubring.matrixIff, map_mul] at *
  rwa [← c]
theorem subgroupEquiv_22 {K : ℕ} {v : DerivationConstLinOrdCases g ℤ} {h : matrixSymplecticGroup g ℤ} (s : IsSymmSubCondition K h) (m : subgroupEquiv_3 K v h) (n : ℕ) : subgroupEquiv_3 K v (h ^ n) := by
  obtain ⟨h', i1Impl, i2Impl⟩ := mulIdentity_535 s
  induction n with
  | zero => intro A B c; simp only [pow_zero, one_mul, mul_one] at *; exact coreCondition_43 v c
  | succ n ih =>
    intro A B c
    have a := m A (h * A * h')
    have b := ih (h * A * h') B
    simp only [colIdentityMemValuationSubring.matrixIff, map_mul, pow_succ] at a b c ⊢
    rw [mul_assoc, a (by rw [mul_assoc _ (fractionRingAlgebraMap K h'), i1Impl, mul_one]), ← mul_assoc, b, mul_assoc]
    rw [← mul_assoc, ← mul_assoc, c, mul_assoc, mul_assoc, i2Impl, mul_one]
theorem addIdentity_51 (v : DerivationConstLinOrdCases g ℤ) (A B : matrixSymplecticGroup g ℤ) (e : ℤ) : eNNRealIdentity v (A + e • B) = eNNRealIdentity v A + e • eNNRealIdentity v B := by
  ext i j
  simp only [eNNRealIdentity, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem mulIdentity_125 (x A : matrixSymplecticGroup g ℤ) : eNNRealIdentity (kroneckerMapCast x) A = x * A - A * x := by
  have k : ∀ a b : matrixSymplecticGroup g ℤ, eNNRealIdentity (kroneckerMap (· * ·) a bᵀ) A = a * A * b := fun a b => by
    ext i j
    simp only [eNNRealIdentity, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have k1Impl := k x 1
  have k2Impl := k 1 x
  rw [transpose_one, mul_one] at k1Impl
  rw [one_mul] at k2Impl
  rw [← k1Impl, ← k2Impl]
  ext i j
  simp only [eNNRealIdentity, kroneckerMapCast, of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem natDegreeNeEval {l : ℕ} (analyticAtInProof : 0 < l) {P Q X Y : matrixSymplecticGroup g ℤ} (c : CoreCondition (2 * l * l) P Q)
    (e : P - Q = (2 * l : ℤ) • X + (2 * l : ℤ) • (2 * l : ℤ) • Y) : Dv l X := fun i j => by
  have := c i j
  rw [e, ← smul_add, Matrix.smul_apply, smul_eq_mul] at this
  push_cast at this
  have := Int.dvd_of_mul_dvd_mul_left (by positivity) this
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact (dvd_add_left ⟨2 * Y i j, by ring⟩).1 this
theorem idealInProof_41 {l : ℕ} (analyticAtInProof : 0 < l) {v : DerivationConstLinOrdCases g ℤ} {N : matrixSymplecticGroup g ℤ} (s : IsSymmSubCondition (2 * l * l) (1 + (2 * l : ℤ) • N))
    (m : subgroupEquiv_3 (2 * l * l) v (1 + (2 * l : ℤ) • N)) : idealInProof_8 l v N := by
  refine ⟨natDegreeNeEval analyticAtInProof s (Y := Nᵀ * J (Fin g) ℤ * N) ?_, singleMatrix fun A => ?_⟩
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add]
    module
  · have := m A (A + (2 * l : ℤ) • (N * A - A * N)) fun i j => by
      rw [show (1 + (2 * l : ℤ) • N) * A - (A + (2 * l : ℤ) • (N * A - A * N)) * (1 + (2 * l : ℤ) • N) =
        (2 * l : ℤ) • (2 * l : ℤ) • -((N * A - A * N) * N) by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg]
          module]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact ⟨2 * (-((N * A - A * N) * N)) i j, by push_cast; ring⟩
    rw [mulMemP, mulMemP, mulIdentity_125, mulIdentity_125]
    refine natDegreeNeEval analyticAtInProof this (Y := -(eNNRealIdentity v (N * A - A * N) * N)) ?_
    rw [addIdentity_51]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg,
      smul_sub]
    module

theorem isAlgebraicLtOne {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsAlgebraicValuationCondition O σ) {b : ℂ} (a : IsAlgebraic ℚ b) (m : b ∈ O)
    (n : ℕ) : IsAlgebraic ℚ (σ^[n] b) ∧ O.valuation (σ^[n] b - b) < 1 := by
  induction n with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.algHom σ.toRingHom.toRatAlgHom, ?_⟩
    have := O.valuation.map_add_lt (h _ ih.1 (by
      simpa using add_mem ((O.valuation_le_one_iff _).1 ih.2.le) m)) ih.2
    rwa [sub_add_sub_cancel] at this
theorem powIdentity_331 {σ : ℂ ≃+* ℂ} {μ r : ℂ} (h : σ μ = μ) (e : σ r = μ * r) (n : ℕ) : σ^[n] r = μ ^ n * r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, h, e]; ring

theorem powDvdIdeal {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsAlgebraicValuationCondition O σ) {l : ℕ} (lp : l.Prime)
    (polynomialMvPolynomial_3 : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D c : ℕ} {q : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (isAlgebraicInProof_150 : IsAlgebraic ℚ U) (hω : ω ^ l = 1) (hi : ω ^ i ≠ 1) (ht : σ t = ω ^ i * t) (hU : σ^[n] U = ω ^ q * U)
    (D0Impl : 0 < D) (hvImpl : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd D0Impl.ne' l lp.ne_one
  have valuationLtOne_3 : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t valuationLtOne_3
  have tendstoGtAtTop : r ≠ 0 := by rintro rfl; exact t0 (zero_pow valuationLtOne_3.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ r = μ * r := ⟨σ r / r, (div_mul_cancel₀ _ tendstoGtAtTop).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have prodEqMul : μ ^ l ^ (e + 1) = 1 := by rw [pow_succ, pow_mul, m1, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have valueNeZero_2 : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at prodEqMul
  have matrixInProof_91 : O.valuation ((l ^ (e + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, polynomialMvPolynomial_3, one_pow]
  have v1 : O.valuation (U ^ s / r ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq (by simp [tendstoGtAtTop]), ← pow_left_inj₀ zero_le' zero_le' valuationLtOne_3.ne', map_pow, map_pow,
      ← pow_mul, mul_comm, hvImpl, map_pow, ← pow_mul, ← pow_mul, mul_comm]
  have i1Impl := (isAlgebraicLtOne h ((isAlgebraicInProof_150.pow s).mul ((ta.of_pow valuationLtOne_3).pow c).inv)
    ((O.valuation_le_one_iff _).1 (div_eq_mul_inv (U ^ s) _ ▸ v1.le)) n).2
  have hm : σ^[n] (U ^ s * (r ^ c)⁻¹) = σ^[n] U ^ s * (σ^[n] r ^ c)⁻¹ := by
    clear hU i1Impl
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul, map_inv₀, map_pow]
  rw [hm, hU, powIdentity_331 (zIdentity_26 h matrixInProof_91 prodEqMul) hμ, show (ω ^ q * U) ^ s * ((μ ^ n * r) ^ c)⁻¹ - U ^ s * (r ^ c)⁻¹ =
    ((ω ^ q) ^ s / (μ ^ n) ^ c - 1) * (U ^ s / r ^ c) by rw [mul_pow, mul_pow]; field_simp, map_mul, v1,
    mul_one] at i1Impl
  have i2Impl := oneIdentity_17 O.valuation matrixInProof_91 (by
    rw [div_pow, pow_right_comm (μ ^ n), pow_right_comm μ, prodEqMul, pow_right_comm (ω ^ q), ← zpow_natCast (ω ^ q),
      ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, pow_succ' l, pow_mul, hω]
    simp) i1Impl
  rw [div_eq_one_iff_eq (by simp [valueNeZero_2])] at i2Impl
  have pr : IsPrimitiveRoot μ (l ^ (e + 1)) := orderOf_eq_prime_pow (m1 ▸ hi) prodEqMul ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ valueNeZero_2, div_eq_one_iff_eq (zpow_ne_zero _ valueNeZero_2), Nat.cast_mul, mul_assoc ((l ^ e : ℕ) : ℤ),
      _root_.zpow_mul _ ((l ^ e : ℕ) : ℤ), zpow_natCast, m1, mul_assoc, mul_comm, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast,
      zpow_natCast, zpow_natCast, ← i2Impl]
    simp only [← zpow_natCast, ← _root_.zpow_mul]
    congr 1; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

end SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
