import P.AbcPolynomialMethod.BinaryFormAbc.Bottom
import P.AbcPolynomialMethod.BinaryFormAbc.ResidualByPow

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submoduleInProof_78 submoduleMaxBeta submoduleInProof_99 submoduleInProof_77 submoduleMaxBeta_2 totalDegreeNatDegree cardInProof submoduleMaxBeta_4 submoduleMaxBeta_3
  submoduleInProof_85 InjectiveMvPolynomialCondition_2)
open Arithmetic.BinaryForms.WittVectorWeights (PrimeCharPCondition_14 PrimeDepCondition PrimeDepCondition_3 PrimeDepCondition_9 depInProof_2 cardInProof_10
  supportFilter residualByPow
  depSubmodule depAsSum)
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)

namespace PrimeCharPCondition_37
open RootSubPowCharPowTheory PrimeCharPCondition_22

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def subringWittVector (u : elimInr (arithmeticInProof_2 r m)) : Subring (WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) :=
  (WittVector.map (supported K {v : elimInr (arithmeticInProof_2 r m) | v ≠ u}).val.toRingHom).range

theorem coeffIff_15 {u : elimInr (arithmeticInProof_2 r m)} {x : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} :
    x ∈ subringWittVector p K r m u ↔ ∀ j, x.coeff j ∈ supported K {v : elimInr (arithmeticInProof_2 r m) | v ≠ u} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem uNotMemCoeff {u : elimInr (arithmeticInProof_2 r m)} {x : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))}
    (hx : x ∈ subringWittVector p K r m u) (j : ℕ) : u ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (coeffIff_15.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem wittVectorMembership_3 (u : elimInr (arithmeticInProof_2 r m)) (c : WittVector p K) :
    WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m)) c ∈ subringWittVector p K r m u :=
  coeffIff_15.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem aevalIdentityMembership_11 {u : elimInr (arithmeticInProof_2 r m)} {l : IhCases r} (hl : l ≠ u.1.1) :
    aevalIdentity p (arithmeticInProof_2 r m) K l ∈ subringWittVector p K r m u :=
  coeffIff_15.2 fun j => by
    simp only [aevalIdentity, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (by rw [← he])
    · exact zero_mem _

theorem wittVectorMembership_4 {u : elimInr (arithmeticInProof_2 r m)} {c : idealMvPowerSeries K (arithmeticInProof_2 r m)}
    (hc : c ∈ supported K {v : elimInr (arithmeticInProof_2 r m) | v ≠ u}) :
        WittVector.teichmuller p c ∈ subringWittVector p K r m u :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

theorem wMembership_11 [CharP K p] (hInv : PrimeCharPCondition_14) (y : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) :
    ∃ w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ lam : ℝ, 0 ≤ lam → CoeffSubmoduleDepCondition p K r m 1 lam y → CoeffSubmoduleDepCondition p K r m 1 (m * lam) w) ∧
      ∀ u, y ∈ subringWittVector p K r m u → w ∈ subringWittVector p K r m u := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (arithmeticInProof_2 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro lam hlam hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 1 lam hlam (fun _ => zero_le_one) hy j hj
  · intro u hy
    refine coeffIff_15.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hvImpl => ?_
      intro he
      exact h3 u (fun i _ => uNotMemCoeff hy i) j hj (he ▸ hvImpl)
    · exact zero_mem _

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem depMemSubmoduleDep_3 (c : K) : (C c : idealMvPowerSeries K (arithmeticInProof_2 r m)) ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 0 := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : elimInr (arithmeticInProof_2 r m) =>
        (1 : IhCases r → ℝ) v.1.1 * natDegreeBound p v)).le
  · exact absurd rfl ha

theorem wittVectorIdentity_67 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    aevalAevalIdentity p K r m (mvPolynomialWittVector_4 p K r K' g₀ θ s₀ n₀ M) 1 =
      WittVector.map C n₀ * wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        (∏ j, aevalIdentity p (arithmeticInProof_2 r m) K (IhCases.zMemRange j) ^ ex r j) * aevalIdentity p
            (arithmeticInProof_2 r m) K IhCases.sumMemSubmodule_2 := by
  rw [prodEqWittVector]
  simp [aevalAevalIdentity, mvPolynomialWittVector_4, mvPolynomialInProof_33, eval₂_prod]

omit [Fact p.Prime] in
theorem grpOverIdentity_21 (G : ℕ) :
    grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ^ G = ∏ j,
            grpOver_2 p K r m (IhCases.zMemRange j) ^ ((ex r j - 1) * G) := by
  rw [mvPolynomialInProof_93, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, ← pow_mul]
  rfl

theorem grpOverIdentity_19 [CharP K p] {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    grpOver p (arithmeticInProof_2 r m) K (map (residualByPow p K m) (mvPolynomialWittVector_4 p K r K' g₀ θ s₀ n₀ M 4)) =
      grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 +
        grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring - C (residualByPow p K m M) := by
  simp [mvPolynomialWittVector_4, mvPolynomialInProof_33, grpOver_2, MvPolynomial.algebraMap_eq]

theorem grpOverMemSubmoduleDep_13 {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) ∈ submoduleDep p
            (arithmeticInProof_2 r m) K 1 n := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine depBound (mulMemDep (powMemDep (powOneMemSingletonMem 1 IhCases.polynomialMvPolynomial_4) (d 0))
    (powMemDep (powOneMemSingletonMem 1 IhCases.valuationEqSubring) (d 1))) ?_
  rw [← hw]
  simp

theorem rMemSubmoduleDep_2 {n : ℕ} (y : Fin n → IhCases r) (N : Fin n → ℕ) (S : Finset (Fin n))
    {γ : ℝ} :
    ∀ {Q R : idealMvPowerSeries K (arithmeticInProof_2 r m)}, Q ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 γ →
      Q = (∏ j ∈ S, grpOver_2 p K r m (y j) ^ N j) * R → R ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q R hQ h
    rw [Finset.prod_empty, one_mul] at h
    rwa [← h]
  | insert a S ha ih =>
    intro Q R hQ h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h' := primeCondition_2 p K r m (y a) (N a) Q _ 1 γ h hQ
    refine ih (depBound h' ?_) rfl
    simp only [Pi.one_apply, mul_one]
    linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]

end Algebra

theorem submoduleLePow_10 {s l m e : ℕ} (he : 2 ≤ e) (hl : 5 * s + 2 ≤ l) :
    (((e - 1) * submoduleInProof_77 s l m : ℕ) : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e) - (e + m + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  unfold submoduleInProof_77 submoduleInProof_26
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * s + 1 ≤ l), show e + 2 - 1 =
      e + 1 by omega]
  push_cast
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg (mul_nonneg hs he0) (sq_nonneg ((m : ℝ) + 1)),
      mul_nonneg he0 (sq_nonneg (m : ℝ)),
    mul_nonneg he0 hm, sq_nonneg (m : ℝ)]

theorem powBoundInProof_218 {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * submoduleMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submoduleMaxBeta_4 s l m ≤
        cardInProof_10 q r s l m κ := by
  unfold cardInProof_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold cardInProof
  have expInProof_148 : 16 ≤ r ^ 4 := by
    have := Nat.pow_le_pow_left hr 4
    simpa using this
  have hr2Impl : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq4 : q * 16 ≤ q * r ^ 4 := Nat.mul_le_mul_left q expInProof_148
  have hr4 : r ^ 4 ≤ q * r ^ 4 := Nat.le_mul_of_pos_left _ hq
  have hA : 32 ≤ 100 * q * r ^ 4 := by nlinarith
  have hB : 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) ≤ 100 * q * r ^ 4 := by nlinarith
  have hle : submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m ≤
      submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ (1 + 1) := by omega
  calc (2 * submoduleMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submoduleMaxBeta_4 s l m) * 16
      = 32 * submoduleMaxBeta q s l m + 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submoduleMaxBeta_4 s l m := by ring
    _ ≤ 100 * q * r ^ 4 * submoduleMaxBeta q s l m + 100 * q * r ^ 4 * submoduleMaxBeta_4 s l m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = 100 * q * r ^ 4 * (submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m) := by ring
    _ ≤ 100 * q * r ^ 4 * (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ
        (1 + 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = 100 * 1 * q * r ^ 4 * (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ
        (1 + 1)) := by
        ring

def hcoeffHnorm (q r m : ℕ) : ℝ := (m + 1) * q + q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1 + m * q

end PrimeCharPCondition_37

open PrimeCharPCondition_37 PrimeCharPCondition_22 RootSubPowCharPowTheory in
theorem hRootZeroLeOne : PrimeCharPCondition_37 := by
  intro hInv hW hRoot finrankLog_3 clsInProof_10 overInProof_24 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · simp [hP0]
  have hω : ∀ l : IhCases r, (0 : ℝ) ≤ (1 : IhCases r → ℝ) l := fun _ => zero_le_one
  have hU : ∀ l : IhCases r, CoeffSubmoduleDepCondition p K r m 1 1 (aevalIdentity p (arithmeticInProof_2 r m) K l) :=
      fun l => CoeffSubmoduleDepCondition.aevalIdentity hW hω l
  have hPdeg : P ∈ submoduleDep p _ K 1 ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
      unfold totalDegreeNatDegree submoduleInProof_26
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v (e : ℕ), 1 ≤ e → e ≤ r ^ 2 →
      P ∈ submoduleInProof_85 p K m (θ v) e (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e)) := by
    intro v e h1 h2
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v e h1 h2
  have hN : N₀ ≤ p ^ m * totalDegreeNatDegree s l m := (powBoundInProof_138 hhom).2 _ hP0 hPdeg
  have hKBoundIdentity := kBound hq hr hk
  have hValueEqZero_19 : (totalDegreeNatDegree s l m : ℝ) ≤ k := by exact_mod_cast hKBoundIdentity
  have hD1 : 1 ≤ totalDegreeNatDegree s l m := by
    unfold totalDegreeNatDegree submoduleInProof_26
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  have hk1Impl : 1 ≤ k := hD1.trans hKBoundIdentity
  have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ totalDegreeNatDegree s l m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ ((r : ℝ) ^ 2 + 1) * r ^ 2 := by positivity
  have hValueNonneg_23 : 0 ≤ hcoeffHnorm q r m := by unfold hcoeffHnorm; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * n₀ = 1 := ⟨↑hn₀.unit⁻¹, IsUnit.val_inv_mul hn₀⟩
  obtain ⟨PpImpl, hPp⟩ : ∃ PpImpl : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)),
      PpImpl = ∏ j, aevalIdentity p (arithmeticInProof_2 r m) K (IhCases.zMemRange j) ^ ex r j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)),
      Y = WittVector.map C c' * PpImpl * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.sumMemSubmodule_2 := ⟨_, rfl⟩
  have hsplit : wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * aevalAevalIdentity p K r m
          (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 + Y := by
    have h1 : WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m)) c' * WittVector.map C n₀ = 1 := by
      rw [← map_mul, hc', map_one]
    rw [wittVectorIdentity_67, hY, hPp]
    linear_combination (-wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  have hlinImpl : ∀ t : WittVector p K, CoeffSubmoduleDepCondition p K r m 1 1
      (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring - WittVector.map C t * aevalIdentity p
          (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) := fun t => by
    have h := (hU IhCases.valuationEqSubring).intermediateFieldGt hW hω zero_le_one (by norm_num)
      ((CoeffSubmoduleDepCondition.const hW hω t).mul hW hω le_rfl zero_le_one (hU IhCases.polynomialMvPolynomial_4))
    exact h.mono (by norm_num)
  have hy : ∀ v, CoeffSubmoduleDepCondition p K r m 1 q (wittVector_14 p K r m g₀ θ v) := fun v => by
    have h := (CoeffSubmoduleDepCondition.const (r := r) (m := m) hW hω g₀).mul hW hω le_rfl
      (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffSubmoduleDepCondition.inlMemInr hW hω zero_le_one (Finset.univ.erase v)
          (fun w => aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ w) * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) fun w _ => hlinImpl (θ w))
    unfold wittVector_14
    refine h.mono ?_
    rw [zero_add, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin]
    exact_mod_cast Nat.sub_le q 1
  have hfW : CoeffSubmoduleDepCondition p K r m 1 q (wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
    rw [prodEqWittVector]
    refine ((CoeffSubmoduleDepCondition.const hW hω g₀).mul hW hω le_rfl (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffSubmoduleDepCondition.inlMemInr hW hω zero_le_one Finset.univ (fun u => aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ u) * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) fun u _ =>
            hlinImpl (θ u))).mono (le_of_eq ?_)
    simp
  have hPowEqBy_118 : CoeffSubmoduleDepCondition p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2) PpImpl := by
    rw [hPp]
    have h := CoeffSubmoduleDepCondition.inlMemInr (p := p) (K := K) (r := r) (m := m) hW hω
        (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
      Finset.univ (fun j => aevalIdentity p (arithmeticInProof_2 r m) K (IhCases.zMemRange j) ^ ex r j) fun j _ =>
        ((hU _).pow hW hω zero_le_one (ex r j)).mono (by
          rw [mul_one]
          exact_mod_cast (mulMemBall (by omega) j).2)
    refine h.mono (le_of_eq ?_)
    simp
  have hLocGt : CoeffSubmoduleDepCondition p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) Y := by
    rw [hY]
    refine (((CoeffSubmoduleDepCondition.const hW hω c').mul hW hω le_rfl hS0 hPowEqBy_118).mul hW hω
        (by positivity) zero_le_one
      (hU IhCases.sumMemSubmodule_2)).mono (le_of_eq ?_)
    ring
  have hrel : CoeffSubmoduleDepCondition p K r m 1 (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1)
      (aevalAevalIdentity p K r m (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1) := by
    rw [wittVectorIdentity_67, ← hPp]
    refine (((CoeffSubmoduleDepCondition.const hW hω n₀).mul hW hω le_rfl hq0Impl hfW).intermediateFieldGt hW hω (by positivity)
        (by positivity)
      (hPowEqBy_118.mul hW hω hS0 zero_le_one (hU IhCases.sumMemSubmodule_2))).mono ?_
    exact max_le (by linarith) (by linarith)
  choose w hw1 hw2Impl hPowIdentity_11 using fun v => wMembership_11 (r := r) (m := m) hInv
      (wittVector_14 p K r m g₀ θ v)
  have hWittVectorIdentity_5 : ∀ v j, wittVector_14 p K r m g₀ θ v ∈ subringWittVector p K r m
      (PrimeCondition_4.bottomImpl r m (IhCases.zMemRange j)) :=
    fun v j => Subring.mul_mem _ (wittVectorMembership_3 _ g₀)
        (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (aevalIdentityMembership_11 (by intro h; cases h))
          (Subring.mul_mem _ (wittVectorMembership_3 _ _) (aevalIdentityMembership_11 (by intro h; cases h))))
  have oneLeExpExp : ∀ v, ∃ R, R ∈ submoduleDep p (arithmeticInProof_2 r m) K 1
      ((((m : ℝ) + 1) * q + hcoeffHnorm q r m) * totalDegreeNatDegree s l m) ∧
      (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) * ev K _
          (aevalIdentity_29 p K r m) P -
          grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ^ submoduleInProof_77 s l m * R ∈
        submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          submoduleDep p (arithmeticInProof_2 r m) K 1 ((hcoeffHnorm q r m + m * q + (m + 1) * q) * totalDegreeNatDegree s l m) := by
    intro v
    have hLamNonneg_2 : (0 : ℝ) ≤ ((m : ℝ) + 1) * q := by positivity
    have hc : (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        submoduleDep p (arithmeticInProof_2 r m) K 1 (((m : ℝ) + 1) * q / p ^ m) := by
      have := powMemDep (hy v).hahnSeriesEqPowerSeries (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have hL := ((CoeffSubmoduleDepCondition.lamWittVector hW hω hLamNonneg_2 hc).mul hW hω hLamNonneg_2 zero_le_one (hU IhCases.polynomialMvPolynomial_4)).mono
      (show ((m : ℝ) + 1) * q + 1 ≤ hcoeffHnorm q r m by unfold hcoeffHnorm; nlinarith)
    have hwc : CoeffSubmoduleDepCondition p K r m 1 (m * q) (w v) := hw2Impl v q hq0Impl (hy v)
    have hMulEqAevalIdentity := hLocGt.mul hW hω (by positivity) (by positivity) hwc
    have hX2 := (((CoeffSubmoduleDepCondition.const hW hω (θ v)).mul hW hω le_rfl hValueNonneg_23 hL).add hW hω (by linarith)
        (by positivity)
      hMulEqAevalIdentity).mono (max_le (by linarith) (by unfold hcoeffHnorm; nlinarith))
    have hE2Impl := (((CoeffSubmoduleDepCondition.const hW hω c').mul hW hω le_rfl (by positivity) hrel).mul hW hω
        (by positivity)
      (by positivity) hwc).mono (show 0 + (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) + m * q ≤
          hcoeffHnorm q r m by
        unfold hcoeffHnorm; nlinarith)
    have h1 := hRoot p K r m k q g₀ θ v (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 c' Y
        (w v) P N₀
      (totalDegreeNatDegree s l m) (hcoeffHnorm q r m) (m * q) (hw1 v) hsplit hhom hN hValueEqZero_19 hValueNonneg_23
          (by positivity) hL hX2 hwc
    have hcF : ∀ j, (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : elimInr (arithmeticInProof_2 r m) | x ≠ PrimeCondition_4.bottomImpl r m (IhCases.zMemRange j)} := fun j =>
      Subalgebra.pow_mem _ (coeffIff_15.1 (hWittVectorIdentity_5 v j) 0) _
    have hLF : ∀ j, WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4 ∈ subringWittVector p K r m
                (PrimeCondition_4.bottomImpl r m (IhCases.zMemRange j)) := fun j =>
      Subring.mul_mem _ (wittVectorMembership_4 (hcF j)) (aevalIdentityMembership_11 (by intro h; cases h))
    generalize WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
      aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4 = L at h1 hL hX2 hLF
    generalize WittVector.map C c' * aevalAevalIdentity p K r m
        (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 *
      w v = E at h1 hE2Impl
    have hlowImpl := depSubmodule p K (arithmeticInProof_2 r m) m 1 P
        ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E]
      (hcoeffHnorm q r m) (totalDegreeNatDegree s l m) hValueNonneg_23 hω (fun i j hj => by
        fin_cases i
        · exact ⟨hL j hj, by simp⟩
        · exact ⟨hX2 j hj, hE2Impl j hj⟩) hPdeg
    have hdivImpl : ∀ j, ∃ R, supportFilter p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] =
        grpOver_2 p K r m (IhCases.zMemRange j) ^ ((ex r j - 1) * submoduleInProof_77 s l m) * R := by
      intro j
      by_cases he : ex r j ≤ 1
      · exact ⟨_, by rw [Nat.sub_eq_zero_of_le he, zero_mul, pow_zero, one_mul]⟩
      replace he : 2 ≤ ex r j := by omega
      have hMulEqAevalIdentity_2 : Y * w v = aevalIdentity p (arithmeticInProof_2 r m) K (IhCases.zMemRange j) ^ ex r j *
          (WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
              aevalIdentity p (arithmeticInProof_2 r m) K (IhCases.zMemRange j') ^ ex r j') *
            aevalIdentity p (arithmeticInProof_2 r m) K IhCases.sumMemSubmodule_2 * w v) := by
        rw [hY, hPp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        ring
      rw [hMulEqAevalIdentity_2]
      have independentInProof_3 : WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
          aevalIdentity p (arithmeticInProof_2 r m) K (IhCases.zMemRange j') ^ ex r j') *
          aevalIdentity p (arithmeticInProof_2 r m) K IhCases.sumMemSubmodule_2 * w v ∈ subringWittVector p K r m
                  (PrimeCondition_4.bottomImpl r m (IhCases.zMemRange j)) :=
        Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (wittVectorMembership_3 _ c')
        (Subring.prod_mem _ fun j' hj' => Subring.pow_mem _ (aevalIdentityMembership_11 (by
          intro h
          exact Finset.ne_of_mem_erase hj' (Sum.inr_injective h))) _))
        (aevalIdentityMembership_11 (by intro h; cases h))) (hPowIdentity_11 v _ (hWittVectorIdentity_5 v j))
      exact finrankLog_3 p K r m (θ v) (ex r j) _ P (IhCases.zMemRange j) _ _ _ _
        (hframe v (ex r j) (mulMemBall (by omega) j).1 (mulMemBall (by omega) j).2) (submoduleLePow_10 he hl)
        fun i _ => ⟨uNotMemCoeff (hLF j) i, uNotMemCoeff independentInProof_3 i⟩
    generalize supportFilter p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] = Q at h1 hlowImpl hdivImpl
    obtain ⟨R', hR'⟩ := clsInProof_10 p K r m (r ^ 2 + 1) (fun j => IhCases.zMemRange j)
        (fun j => (ex r j - 1) * submoduleInProof_77 s l m)
      Q (fun a b h => Sum.inr_injective h) hdivImpl
    have hUnivIdentity_3 := rMemSubmoduleDep_2 _ _ Finset.univ hlowImpl hR'
    refine ⟨((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R',
      depBound (mulMemDep (powMemDep hc _) hUnivIdentity_3) ?_, ?_⟩
    · have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      have hE : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * totalDegreeNatDegree s l m := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) * (((m : ℝ) + 1) * q / p ^ m) ≤
          ((m : ℝ) + 1) * q * totalDegreeNatDegree s l m :=
        calc _ ≤ ((p : ℝ) ^ m * totalDegreeNatDegree s l m) * (((m : ℝ) + 1) * q / p ^ m) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = ((m : ℝ) + 1) * q * totalDegreeNatDegree s l m := by field_simp
      nlinarith
    · rw [show grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ^ submoduleInProof_77 s l m *
          (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R') =
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * Q by
        rw [hR', grpOverIdentity_21]
        ring]
      exact h1
  choose R hDegreeLeMul hNsmulMemIdentity using oneLeExpExp
  have hg' : residualByPow p K m g₀ ≠ 0 := (hg₀.map (residualByPow p K m)).ne_zero
  have hIcoMembership : Function.Injective fun v => residualByPow p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  have hLinearIndependent : 2 * (submoduleMaxBeta q s l m : ℝ) + 2 * (hcoeffHnorm q r m + (m + 1) * q) * totalDegreeNatDegree s l m ≤
      cardInProof_10 q r s l m κ := by
    have h : ((2 * submoduleMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submoduleMaxBeta_4 s l m : ℕ) : ℝ) ≤
        cardInProof_10 q r s l m κ := by exact_mod_cast powBoundInProof_218 (s := s) (l := l) (m := m) (κ := κ) hq hr
    have hC : (submoduleMaxBeta_4 s l m : ℝ) = (m + 1) * totalDegreeNatDegree s l m := by
      unfold submoduleMaxBeta_4
      push_cast
      ring
    push_cast at h
    rw [hC] at h
    unfold hcoeffHnorm
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg (mul_nonneg hq0Impl (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hD0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 4 + 2 * r ^ 2 + 2) hm0) hD0]
  have realInProof_47 : 1 ≤ hcoeffHnorm q r m := by
    unfold hcoeffHnorm
    nlinarith [mul_nonneg hm0 hq0Impl]
  have hK0 : (0 : ℝ) ≤ submoduleMaxBeta q s l m := Nat.cast_nonneg _
  set Z := (Submodule.span K {grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ^ submoduleInProof_77 s l m} ⊔
    submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
      submoduleDep p (arithmeticInProof_2 r m) K 1 (cardInProof_10 q r s l m κ : ℝ) with hZImpl
  have hIZ : ∀ {x : idealMvPowerSeries K (arithmeticInProof_2 r m)} {γ : ℝ}, γ ≤ cardInProof_10 q r s l m κ →
      x ∈ submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) * submoduleDep p
          (arithmeticInProof_2 r m) K 1 γ →
        x ∈ Z := fun hγ hx =>
    SetLike.le_def.1 (mul_le_mul' le_sup_right fun y hy => depBound hy hγ) hx
  have hXMemSubmoduleDep_2 : ∀ {x : idealMvPowerSeries K (arithmeticInProof_2 r m)} {γ : ℝ}, γ ≤ cardInProof_10 q r s l m κ →
      x ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 γ →
      grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ^ submoduleInProof_77 s l m * x ∈ Z := fun hγ hx =>
    Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (depBound hx hγ)
  have hSphereMembership_4 : ev K _ (aevalIdentity_29 p K r m) P ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (totalDegreeNatDegree s l m) := by
    have h := depAsSum p K (arithmeticInProof_2 r m) m 1 2 (aevalIdentity_29 p K r m) 1
        (totalDegreeNatDegree s l m) P zero_le_one hω
      (fun i j hj => by
        fin_cases i
        · simpa [aevalIdentity_29] using hU IhCases.polynomialMvPolynomial_4 j hj
        · simpa [aevalIdentity_29] using hU IhCases.valuationEqSubring j hj) hPdeg
    rwa [one_mul] at h
  have hmono : ∀ i ≤ submoduleMaxBeta q s l m, (grpOver_2 p K r m IhCases.inlInr_9 ^ i *
      grpOver_2 p K r m IhCases.inlInr_12 ^ (submoduleMaxBeta q s l m - i)) *
        (grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submoduleMaxBeta q s l m - i)) *
          ev K _ (aevalIdentity_29 p K r m) P ∈ Z := by
    intro i hi
    obtain ⟨hh, permInProof_12, hsum⟩ := overInProof_24 K q (submoduleMaxBeta_4 s l m) (submoduleMaxBeta q s l m) (residualByPow p K m g₀)
      (fun v => residualByPow p K m (θ v)) hq hg' hIcoMembership (mulBoundInProof_58 hl)
          (X 0 ^ i * X 1 ^ (submoduleMaxBeta q s l m - i)) (by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
            (isHomogeneous_X_pow (1 : Fin 2) (submoduleMaxBeta q s l m - i))
        rwa [Nat.add_sub_cancel' hi] at this)
    have hEqInProof_34 : grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submoduleMaxBeta q s l m - i) =
        ∑ v, grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (hh v)) *
          (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) := by
      have h := congrArg (fun f => grpOver p (arithmeticInProof_2 r m) K
          (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] f)) hsum
      simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          grpOverEqWittVector] at h
      rw [grpOver_2, grpOver_2, h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← pow_mul, submoduleMaxBeta_4]
    have hμ : grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
        IhCases.inlInr_12 ^ (submoduleMaxBeta q s l m - i) ∈
        submoduleDep p (arithmeticInProof_2 r m) K 1 (submoduleMaxBeta q s l m) := by
      refine depBound (mulMemDep (powMemDep (powOneMemSingletonMem 1 IhCases.inlInr_9) i)
        (powMemDep (powOneMemSingletonMem 1 IhCases.inlInr_12) _)) (le_of_eq ?_)
      simp [Nat.cast_sub hi]
    rw [hEqInProof_34, Finset.mul_sum, Finset.sum_mul]
    refine Z.sum_mem fun v _ => ?_
    have hhv := grpOverMemSubmoduleDep_13 (p := p) (r := r) (m := m) (permInProof_12 v)
    have hGrpOverMembership : grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (hh v)) ∈
        submoduleDep p (arithmeticInProof_2 r m) K 1 (submoduleMaxBeta q s l m) :=
      depBound hhv (by exact_mod_cast Nat.sub_le _ _)
    rw [show (grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
        IhCases.inlInr_12 ^ (submoduleMaxBeta q s l m - i)) *
        (grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (hh v)) *
          (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m))) *
            ev K _ (aevalIdentity_29 p K r m) P =
        grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ^ submoduleInProof_77 s l m *
          ((grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
              IhCases.inlInr_12 ^ (submoduleMaxBeta q s l m - i)) *
            grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (hh v)) * R v) +
        (grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (hh v)) *
          (grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
              IhCases.inlInr_12 ^ (submoduleMaxBeta q s l m - i))) *
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
              ev K _ (aevalIdentity_29 p K r m) P -
            grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ^ submoduleInProof_77 s l m * R v) by ring]
    refine Z.add_mem (hXMemSubmoduleDep_2 ?_ (mulMemDep (mulMemDep hμ hGrpOverMembership) (hDegreeLeMul v)))
        (hIZ ?_ (mulMemAdd_5 (hNsmulMemIdentity v) (mulMemDep hGrpOverMembership hμ)))
    · nlinarith [mul_nonneg (add_nonneg hValueNonneg_23 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0]
    · nlinarith [mul_nonneg (add_nonneg hValueNonneg_23 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0,
        mul_nonneg (by unfold hcoeffHnorm; nlinarith : (0 : ℝ) ≤
                         hcoeffHnorm q r m + q - m * q + (m + 1) * q) hD0]
  obtain ⟨FrameCondition, hLbImpl⟩ : ∃ FrameCondition : idealMvPowerSeries K (arithmeticInProof_2 r m), FrameCondition =
      grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 +
      grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring := ⟨_, rfl⟩
  have hLK : FrameCondition ^ submoduleMaxBeta q s l m * ev K _ (aevalIdentity_29 p K r m) P ∈ Z := by
    rw [hLbImpl, add_pow, Finset.sum_mul]
    refine Z.sum_mem fun i hi => ?_
    have hi' : i ≤ submoduleMaxBeta q s l m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPolynomial_4) ^ i *
        (grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring) ^ (submoduleMaxBeta q s l m - i) *
          ((submoduleMaxBeta q s l m).choose i : idealMvPowerSeries K (arithmeticInProof_2 r m)) * ev K _ (aevalIdentity_29 p K r m) P =
        (submoduleMaxBeta q s l m).choose i • ((grpOver_2 p K r m IhCases.inlInr_9 ^ i *
          grpOver_2 p K r m IhCases.inlInr_12 ^ (submoduleMaxBeta q s l m - i)) *
            (grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submoduleMaxBeta q s l m - i)) *
              ev K _ (aevalIdentity_29 p K r m) P) by rw [nsmul_eq_mul]; ring]
    exact nsmul_mem (hmono i hi') _
  have h4 : FrameCondition - C (residualByPow p K m M) ∈ submoduleInProof_76 p K r m k
      (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) := by
    rw [hLbImpl, ← grpOverIdentity_19]
    exact haveICharP p K r m k _ 4 hk1Impl
  have hSubmoduleDepEqBy_7 : FrameCondition ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 2 := by
    rw [hLbImpl]
    refine add_mem (depBound (mulMemDep (powOneMemSingletonMem 1 _) (powOneMemSingletonMem 1 _)) ?_)
      (depBound (mulMemDep (powOneMemSingletonMem 1 _) (powOneMemSingletonMem 1 _)) ?_) <;> norm_num
  have hgeom : (∑ i ∈ Finset.range (submoduleMaxBeta q s l m),
      FrameCondition ^ i * C (residualByPow p K m M) ^ (submoduleMaxBeta q s l m - 1 - i)) ∈
      submoduleDep p (arithmeticInProof_2 r m) K 1 (2 * submoduleMaxBeta q s l m) := by
    refine Submodule.sum_mem _ fun i hi =>
        depBound (mulMemDep (powMemDep hSubmoduleDepEqBy_7 i) (powMemDep (depMemSubmoduleDep_3 _) _)) ?_
    have : (i : ℝ) ≤ submoduleMaxBeta q s l m := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [mul_zero, add_zero]
    linarith
  have hCt : C (residualByPow p K m M) ^ submoduleMaxBeta q s l m * ev K _ (aevalIdentity_29 p K r m) P ∈ Z := by
    rw [show C (residualByPow p K m M) ^ submoduleMaxBeta q s l m * ev K _ (aevalIdentity_29 p K r m) P =
        FrameCondition ^ submoduleMaxBeta q s l m * ev K _ (aevalIdentity_29 p K r m) P - (FrameCondition - C (residualByPow p K m M)) *
          ((∑ i ∈ Finset.range (submoduleMaxBeta q s l m),
              FrameCondition ^ i * C (residualByPow p K m M) ^ (submoduleMaxBeta q s l m - 1 - i)) *
            ev K _ (aevalIdentity_29 p K r m) P) by
      linear_combination (ev K _ (aevalIdentity_29 p K r m) P) *
          (geom_sum₂_mul FrameCondition (C (residualByPow p K m M)) (submoduleMaxBeta q s l m))]
    refine Z.sub_mem hLK (hIZ ?_ (Submodule.mul_mem_mul h4 (mulMemDep hgeom hSphereMembership_4)))
    nlinarith [mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ 2 * (hcoeffHnorm q r m + (m + 1) * q) by nlinarith) hD0]
  have htMImpl : residualByPow p K m M ^ submoduleMaxBeta q s l m ≠ 0 := pow_ne_zero _ (hM.map (residualByPow p K m)).ne_zero
  rw [show ev K _ (aevalIdentity_29 p K r m) P = (residualByPow p K m M ^ submoduleMaxBeta q s l m)⁻¹ •
      (C (residualByPow p K m M) ^ submoduleMaxBeta q s l m * ev K _ (aevalIdentity_29 p K r m) P) by
    rw [← C_pow, C_mul', inv_smul_smul₀ htMImpl]]
  exact Z.smul_mem _ hCt

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
