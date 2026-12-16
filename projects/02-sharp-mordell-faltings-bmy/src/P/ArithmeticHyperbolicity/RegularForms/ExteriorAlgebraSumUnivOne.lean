import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace localInProof_3

open Arithmetic.V.SchemeSetting

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def matrixIdentity_10 (x : K) : Ω[K⁄L] := x⁻¹ • KaehlerDifferential.D L K x

lemma matrixIdentityEqZero_3 : matrixIdentity_10 L (1 : K) = 0 := by
  simp [matrixIdentity_10]

lemma matrixIdentityEqZero_9 : matrixIdentity_10 L (0 : K) = 0 := by
  simp [matrixIdentity_10]

lemma matrixIdentityEqAeval {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : matrixIdentity_10 L (a * b) = matrixIdentity_10 L a + matrixIdentity_10 L b := by
  simp only [matrixIdentity_10, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  rw [show a⁻¹ * b⁻¹ * a = b⁻¹ by rw [mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one],
    show a⁻¹ * b⁻¹ * b = a⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one], add_comm]

lemma matrixIdentityIdentity_14 {a : K} (ha : a ≠ 0) : matrixIdentity_10 L a⁻¹ = -matrixIdentity_10 L a := by
  have h := matrixIdentityEqAeval (L := L) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, matrixIdentityEqZero_3] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma matrixIdentityIdentity_27 {a : K} (ha : a ≠ 0) (n : ℕ) : matrixIdentity_10 L (a ^ n) = (n : K) • matrixIdentity_10 L a := by
  induction n with
  | zero => simp [matrixIdentityEqZero_3]
  | succ n ih =>
    rw [pow_succ, matrixIdentityEqAeval (pow_ne_zero n ha) ha, ih, Nat.cast_succ, add_smul, one_smul]

lemma matrixIdentityIdentity_25 {a : K} (ha : a ≠ 0) (j : ℤ) : matrixIdentity_10 L (a ^ j) = (j : K) • matrixIdentity_10 L a := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact matrixIdentityIdentity_27 ha n
  · rw [zpow_negSucc, matrixIdentityIdentity_14 (pow_ne_zero _ ha), matrixIdentityIdentity_27 ha, Int.cast_negSucc, neg_smul]

lemma valuationEqMatrixIdentity_3 {O : ValuationSubring K} {π y : K} (h : ValuationConditionValuationCondition O π) (hy : y ≠ 0) :
    ∃ (j : ℤ) (w : K), O.valuation w = 1 ∧ matrixIdentity_10 L y = (j : K) • matrixIdentity_10 L π + matrixIdentity_10 L w := by
  obtain ⟨hu, hd⟩ := h
  have hπ : π ≠ 0 := hu.1
  obtain ⟨j, hj⟩ := hd y hy
  have hValuationEqZeroLtIff_4 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ
  have hSection : π ^ j ≠ 0 := zpow_ne_zero j hπ
  refine ⟨j, y * (π ^ j)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀, map_zpow₀, hj, mul_inv_cancel₀ (zpow_ne_zero j hValuationEqZeroLtIff_4)]
  · have hw : y * (π ^ j)⁻¹ ≠ 0 := mul_ne_zero hy (inv_ne_zero hSection)
    have hyw : y = π ^ j * (y * (π ^ j)⁻¹) := by
      rw [mul_left_comm, mul_inv_cancel₀ hSection, mul_one]
    conv_lhs => rw [hyw]
    rw [matrixIdentityEqAeval hSection hw, matrixIdentityIdentity_25 hπ]

variable (L) in
def lam (n : ℕ) (v : Fin n → K) : ExteriorAlgebra K Ω[K⁄L] :=
  ExteriorAlgebra.ιMulti K n fun i => matrixIdentity_10 L (v i)

lemma lamEqExteriorAlgebra (n : ℕ) (v : Fin (n + 1) → K) :
    lam L (n + 1) v = ExteriorAlgebra.ι K (matrixIdentity_10 L (v 0)) * lam L n (fun i => v i.succ) := by
  rw [lam, ExteriorAlgebra.ιMulti_succ_apply]
  rfl

lemma wedgeDEqLam (n : ℕ) (c : K) (y : Fin n → K) :
    (((c / ∏ i, y i) • wedgeD L n y : ⋀[K]^n Ω[K⁄L]) : ExteriorAlgebra K Ω[K⁄L]) =
      c • lam L n y := by
  rw [Submodule.coe_smul, wedgeD, exteriorPower.ιMulti_apply_coe, lam, div_eq_mul_inv,
    ← Finset.prod_inv_distrib, mul_smul]
  congr 1
  simp only [matrixIdentity_10]
  rw [AlternatingMap.map_smul_univ]

variable (L) in
def submoduleInProof_7 (O O' : ValuationSubring K) (π : K) (n : ℕ) (x : ExteriorAlgebra K Ω[K⁄L]) : Prop :=
  ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin n → K) (g' : Fin t' → K)
    (u' : Fin t' → Fin (n + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
    (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧
    x = ∑ a, g a • (ExteriorAlgebra.ι K (matrixIdentity_10 L π) * lam L n (u a)) + ∑ a, g' a • lam L (n + 1) (u' a)

variable {O O' : ValuationSubring K} {π : K} {n : ℕ}

lemma lBound : submoduleInProof_7 L O O' π n 0 :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩

lemma addBound_27 {x y : ExteriorAlgebra K Ω[K⁄L]} (hx : submoduleInProof_7 L O O' π n x) (hy : submoduleInProof_7 L O O' π n y) :
    submoduleInProof_7 L O O' π n (x + y) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  obtain ⟨s, s', f, v, f', v', k1Impl, k2Impl, rfl⟩ := hy
  refine ⟨t + s, t' + s', Fin.append g f, Fin.append u v, Fin.append g' f', Fin.append u' v',
    ?_, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h1 a
    · simpa using k1Impl a
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h2 a
    · simpa using k2Impl a
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

lemma submoduleInProof_577 {c : K} (hc : c ∈ O') {x : ExteriorAlgebra K Ω[K⁄L]} (hx : submoduleInProof_7 L O O' π n x) :
    submoduleInProof_7 L O O' π n (c • x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  refine ⟨t, t', fun a => c * g a, u, fun a => c * g' a, u',
    fun a => ⟨mul_mem hc (h1 a).1, (h1 a).2⟩, fun a => ⟨mul_mem hc (h2 a).1, (h2 a).2⟩, ?_⟩
  simp only [smul_add, Finset.smul_sum, smul_smul]

lemma submoduleMembership_151 {ι : Type} (s : Finset ι) (x : ι → ExteriorAlgebra K Ω[K⁄L])
    (hx : ∀ a ∈ s, submoduleInProof_7 L O O' π n (x a)) : submoduleInProof_7 L O O' π n (∑ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lBound
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact addBound_27 (hx a (Finset.mem_insert_self a s))
      (ih fun b hb => hx b (Finset.mem_insert_of_mem hb))

lemma submoduleExteriorAlgebra (h : ValuationConditionValuationCondition O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    submoduleInProof_7 L O O' π m (ExteriorAlgebra.ι K (matrixIdentity_10 L y) * lam L m u) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [matrixIdentityEqZero_9] using (lBound : submoduleInProof_7 L O O' π m 0)
  obtain ⟨j, w, hw, hdl⟩ := valuationEqMatrixIdentity_3 (L := L) h hy
  refine ⟨1, 1, ![(j : K)], ![u], ![1], ![Fin.cons w u], ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    exact ⟨intCast_mem O' j, hu⟩
  · intro a
    fin_cases a
    refine ⟨one_mem O', fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, lamEqExteriorAlgebra]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, one_smul, hdl, map_add,
      map_smul, add_mul, smul_mul_assoc]

lemma submoduleExteriorAlgebra_2 (h : ValuationConditionValuationCondition O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    submoduleInProof_7 L O O' π (m + 1)
      (ExteriorAlgebra.ι K (matrixIdentity_10 L y) * (ExteriorAlgebra.ι K (matrixIdentity_10 L π) * lam L m u)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [matrixIdentityEqZero_9] using (lBound : submoduleInProof_7 L O O' π (m + 1) 0)
  obtain ⟨j, w, hw, hdl⟩ := valuationEqMatrixIdentity_3 (L := L) h hy
  refine ⟨1, 0, ![-1], ![Fin.cons w u], Fin.elim0, Fin.elim0, ?_, fun a => a.elim0, ?_⟩
  · intro a
    fin_cases a
    refine ⟨neg_mem (one_mem O'), fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, lamEqExteriorAlgebra]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul, hdl,
      map_add, map_smul, add_mul, smul_mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
      smul_zero, zero_add]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := K) (matrixIdentity_10 L w) (matrixIdentity_10 L π)),
      neg_mul]

lemma stepEqFramePre (h : ValuationConditionValuationCondition O π) (y : K) {x : ExteriorAlgebra K Ω[K⁄L]}
    (hx : submoduleInProof_7 L O O' π n x) : submoduleInProof_7 L O O' π (n + 1) (ExteriorAlgebra.ι K (matrixIdentity_10 L y) * x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine addBound_27 (submoduleMembership_151 _ _ fun a _ => ?_) (submoduleMembership_151 _ _ fun a _ => ?_)
  · rw [mul_smul_comm]
    exact submoduleInProof_577 (h1 a).1 (submoduleExteriorAlgebra_2 h y n (u a) (h1 a).2)
  · rw [mul_smul_comm]
    exact submoduleInProof_577 (h2 a).1 (submoduleExteriorAlgebra h y (n + 1) (u' a) (h2 a).2)

lemma submoduleLam_3 (h : ValuationConditionValuationCondition O π) : ∀ (p : ℕ) (y : Fin (p + 1) → K), submoduleInProof_7 L O O' π p (lam L (p + 1) y)
  | 0, y => by
    rw [lamEqExteriorAlgebra]
    exact submoduleExteriorAlgebra h (y 0) 0 _ (fun i => i.elim0)
  | p + 1, y => by
    rw [lamEqExteriorAlgebra]
    exact stepEqFramePre h (y 0) (submoduleLam_3 h p _)

end localInProof_3

theorem localInProof_3 : ArithmeticCondition := by
  intro L K _ _ _ p O O' π ω h differentiableOnEqExp
  obtain ⟨t, c, y, hc, rfl⟩ := differentiableOnEqExp
  have hsh : localInProof_3.submoduleInProof_7 L O O' π p
      ((natDegreeIdentity L (fun a => c a / ∏ i, y a i) y : ⋀[K]^(p + 1) Ω[K⁄L]) :
        ExteriorAlgebra K Ω[K⁄L]) := by
    simp only [natDegreeIdentity, Submodule.coe_sum, localInProof_3.wedgeDEqLam]
    exact localInProof_3.submoduleMembership_151 _ _ fun a _ =>
      localInProof_3.submoduleInProof_577 (hc a) (localInProof_3.submoduleLam_3 h p (y a))
  obtain ⟨t, t', g, u, g', u', h1, h2, he⟩ := hsh
  refine ⟨t, t', g, u, g', u', h1, h2, ?_⟩
  apply Subtype.ext
  rw [he]
  simp only [natDegreeIdentity, Submodule.coe_add, Submodule.coe_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [show π * ∏ i, u a i = ∏ i, (Fin.cons π (u a) : Fin (p + 1) → K) i by
      rw [Fin.prod_cons], localInProof_3.wedgeDEqLam, localInProof_3.lamEqExteriorAlgebra]
    simp only [Fin.cons_zero, Fin.cons_succ]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [localInProof_3.wedgeDEqLam]

end Arithmetic.RegularForms
