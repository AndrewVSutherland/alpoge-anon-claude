import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.PointedCurveNormalForms.AdjoinIdentity

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.CoeffNsmulSingleZeroMulEqSmulTheory

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def arithmeticGenus_2 (C : MvPolynomialPolynomialConstBallData R g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g + 1) + ∑ j, ((t j : ℕ) : R) • C.f j

def addMembership_3 (C : MvPolynomialPolynomialConstBallData R g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g) + ∑ j, ((u j : ℕ) : R) • C.f j

private theorem fMembership_4 (C : MvPolynomialPolynomialConstBallData R g) (j : ℕ) : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩

theorem addMemFMembershipMem {C : MvPolynomialPolynomialConstBallData R g} {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : arithmeticGenus_2 C t ∈ C.ring :=
  C.ring.add_mem (fMembership_4 C _) (C.ring.sum_mem fun _ _ => aMembership_4 _ _ (fMembership_4 C _))

theorem addMembershipMembership {C : MvPolynomialPolynomialConstBallData R g} {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : addMembership_3 C u ∈ C.ring :=
  C.ring.add_mem (fMembership_4 C _) (C.ring.sum_mem fun _ _ => aMembership_4 _ _ (fMembership_4 C _))

private theorem coeffConditionNotMem {k : ℕ} {ι : Type} (s : Finset ι) (c : ι → R) (h : ι → R⸨X⸩) {x : R⸨X⸩}
    (hx : CoeffCondition_2 k x) (hh : ∀ i ∈ s, ∀ n ≤ -(k : ℤ), (h i).coeff n = 0) :
    CoeffCondition_2 k (x + ∑ i ∈ s, c i • h i) := by
  have key : ∀ n ≤ -(k : ℤ), (∑ i ∈ s, c i • h i).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [HahnSeries.coeff_smul, hh i hi n hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hx.1, key _ le_rfl, add_zero]
  · rw [HahnSeries.coeff_add, hx.2 n hn, key _ hn.le, add_zero]

private theorem coeffEqZero_14 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [FinsumInductionImageSubsetRangeTheory.coeffIdentity_42 hC (FinsumInductionImageSubsetRangeTheory.jNotMem hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem coeffCondition_18 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    CoeffCondition_2 (4 * g + 1) (arithmeticGenus_2 C t) :=
  coeffConditionNotMem _ _ (fun j : Fin (4 * g + 1) => C.f j) (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC (by omega))
    fun j _ => coeffEqZero_14 hC (by omega) j.2

theorem coeffConditionAddMembership {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    CoeffCondition_2 (4 * g) (addMembership_3 C u) :=
  coeffConditionNotMem _ _ (fun j : Fin (4 * g) => C.f j) (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC (by omega))
    fun j _ => coeffEqZero_14 hC (by omega) j.2

theorem baseChangeMapAddEq {R' : Type} [CommRing R'] (ρ : R →+* R') (C : MvPolynomialPolynomialConstBallData R g) {N : ℕ}
    (t : Fin (4 * g + 1) → Fin (N + 1)) : (arithmeticGenus_2 C t).map ρ = arithmeticGenus_2 (C.map ρ) t := by
  rw [← BaseChange.arithmeticGenusEq, arithmeticGenus_2, arithmeticGenus_2, map_add, map_sum]
  simp only [BaseChange.arithmeticGenusEq, BaseChange.submoduleSystemIdentity_3, map_natCast]
  rfl

theorem addMembershipIdentity {R' : Type} [CommRing R'] (ρ : R →+* R') (C : MvPolynomialPolynomialConstBallData R g) {N : ℕ}
    (u : Fin (4 * g) → Fin (N + 1)) : (addMembership_3 C u).map ρ = addMembership_3 (C.map ρ) u := by
  rw [← BaseChange.arithmeticGenusEq, addMembership_3, addMembership_3, map_add, map_sum]
  simp only [BaseChange.arithmeticGenusEq, BaseChange.submoduleSystemIdentity_3, map_natCast]
  rfl

theorem mvPolynomialIdentity_107 {R' : Type} [CommRing R'] (ρ : R →+* R') (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩) :
    (MvPolynomial.aeval ![y, z] P).map ρ = MvPolynomial.aeval ![y.map ρ, z.map ρ] (MvPolynomial.map ρ P) := by
  have h : (BaseChange.toFunAlgebraMap ρ).comp (MvPolynomial.aeval ![y, z]).toRingHom =
      (MvPolynomial.aeval ![y.map ρ, z.map ρ]).toRingHom.comp (MvPolynomial.map ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [BaseChange.arithmeticGenusEq, algebraMapEqHahnSeries, BaseChange.singleIdentity_28]
    · intro i
      fin_cases i <;> simp [BaseChange.arithmeticGenusEq]
  exact RingHom.congr_fun h P

theorem mvPolynomialInProof_220 {R' : Type} [CommRing R'] (ρ : R →+* R') {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hF : MvPolynomialAevalCondition_4 a b y z F) :
    MvPolynomialAevalCondition_4 a b (y.map ρ) (z.map ρ) (MvPolynomial.map ρ F) := by
  refine ⟨?_, fun m hm => hF.2 m ?_⟩
  · rw [← mvPolynomialIdentity_107, hF.1]
    ext n
    simp
  · have : MvPolynomial.map ρ F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b =
        MvPolynomial.map ρ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b) := by simp
    rw [this] at hm
    exact MvPolynomial.support_map_subset _ _ hm


private theorem coeffCondition_6 {a : ℕ} {y : R⸨X⸩} (hy : CoeffCondition_2 a y) (p : ℕ) : CoeffCondition_2 (p * a) (y ^ p) := by
  induction p with
  | zero =>
    refine ⟨by simp [HahnSeries.coeff_one], fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | rfl | omega
  | succ p ih =>
    rw [pow_succ, show (p + 1) * a = p * a + a by ring]
    exact FinsumInductionImageSubsetRangeTheory.coeffCondition_2 ih hy

private theorem mvPolynomialEqZero_44 {a b W : ℕ} {y z : R⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z)
    (Q : MvPolynomial (Fin 2) R) (hQ : ∀ m ∈ Q.support, m 0 * a + m 1 * b < W) :
    ∀ n ≤ -(W : ℤ), (MvPolynomial.aeval ![y, z] Q).coeff n = 0 := by
  intro n hn
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hw := hQ m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [algebraMapEqHahnSeries, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
    (FinsumInductionImageSubsetRangeTheory.coeffCondition_2 (coeffCondition_6 hy (m 0)) (coeffCondition_6 hz (m 1))).2 n (by push_cast; omega),
    smul_zero]

theorem coeffConditionUnit {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hu : IsUnit (a : R)) (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z) (hF : MvPolynomialAevalCondition_4 a b y z F) :
    CoeffCondition_2 ((a - 1) * b) ((↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F)) := by
  classical
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hG
  have hFG : F = G + MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b := by rw [hG]; ring
  have hDLeCard : ∀ n ≤ -(((a - 1) * b : ℕ) : ℤ),
      (MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G)).coeff n = 0 := by
    intro n hn
    conv_lhs => rw [G.as_sum, map_sum, map_sum]
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hw := hF.2 m hm
    rw [MvPolynomial.pderiv_monomial]
    by_cases h1 : m 1 = 0
    · simp [h1]
    refine mvPolynomialEqZero_44 hy hz _ (fun m' hm' => ?_) n hn
    rw [MvPolynomial.support_monomial] at hm'
    split_ifs at hm'
    · simp at hm'
    rw [Finset.mem_singleton] at hm'
    subst hm'
    have h0 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 := by simp
    have h1Impl : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = m 1 - 1 := by simp
    rw [h0, h1Impl]
    have e1 : (m 1 - 1) * b + b = m 1 * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]
    have e2 : (a - 1) * b + b = a * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
    have := hw
    generalize (m 1 - 1) * b = P at e1 ⊢
    generalize (a - 1) * b = Q at e2 ⊢
    generalize m 1 * b = P' at e1 this
    generalize a * b = Q' at e2 this
    omega
  have hpd : MvPolynomial.pderiv 1 F = MvPolynomial.pderiv 1 G + a • MvPolynomial.X 1 ^ (a - 1) := by
    rw [hFG, map_sub, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have hza := coeffCondition_6 hz (a - 1)
  have logHeightLeFinrank : MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) =
      MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G) + a • z ^ (a - 1) := by
    rw [hpd, map_add, map_nsmul, map_pow, MvPolynomial.aeval_X]
    simp
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, logHeightLeFinrank, HahnSeries.coeff_add, hDLeCard _ le_rfl, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.1,
      zero_add, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact hu.val_inv_mul
  · rw [HahnSeries.coeff_smul, logHeightLeFinrank, HahnSeries.coeff_add, hDLeCard _ hn.le, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.2 n hn]
    simp

end Arithmetic.MilnorWood.GenusImpl.CoeffNsmulSingleZeroMulEqSmulTheory
