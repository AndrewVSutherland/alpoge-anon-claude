module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.NcardConditionCardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary.IntermediateFieldAlgebraicCondition_2
open MvPolynomial WittVectorDegrees Arithmetic.WittVectorMethod.CharPAuxiliary

theorem aMembership_50 {S : Type} [CommRing S] (Ψ : MulCompatibleAddSubgroups S) {a : S} {x y : ℤ} (h : a ∈ Ψ.F x) (hxy : x = y) :
    a ∈ Ψ.F y := hxy ▸ h

theorem powMemMul_2 {S : Type} [CommRing S] (Ψ : MulCompatibleAddSubgroups S) {a : S} {w : ℤ} (h : a ∈ Ψ.F w) (n : ℕ) :
    a ^ n ∈ Ψ.F (n * w) := by
  induction n with
  | zero => simpa using Ψ.one
  | succ n ih =>
    rw [pow_succ]
    exact aMembership_50 Ψ (Ψ.mul ih h) (by push_cast; ring)

theorem prodMemSum {S ι : Type} [CommRing S] (Ψ : MulCompatibleAddSubgroups S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Ψ.F (w i)) : ∏ i ∈ t, a i ∈ Ψ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Ψ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Ψ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem powMemSpace {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalDegreeTopCondition K R s H) {a : R}
    {g : ℕ} (h : a ∈ Φ.F g) (n : ℕ) : a ^ n ∈ Φ.F (n * g) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact Φ.mul ih h

theorem powIdentity_289 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalDegreeTopCondition K R s H)
    {M M' : R} {g : ℕ} (hMulEqOne_2 : M * M' = 1) (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g) (N d B : ℕ)
    (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) : ∃ U ∈ Φ.F (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · refine ⟨M' ^ (N - d), Φ.mono ?_ (powMemSpace Φ hM' (N - d)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · rw [← pow_add, Nat.sub_add_cancel h]
  · refine ⟨M ^ (d - N), Φ.mono ?_ (powMemSpace Φ hM (d - N)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · have e : M' ^ d = M' ^ (d - N) * M' ^ N := by rw [← pow_add, Nat.sub_add_cancel h]
      rw [e, ← mul_assoc, ← mul_pow, hMulEqOne_2, one_pow, one_mul]

theorem finsuppEqProd_3 {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  have h : ∀ v, (C (a ^ w v) : MvPolynomial τ R) ^ b v = C (a ^ (b v * w v)) := fun v => by
    rw [← map_pow, ← pow_mul, Nat.mul_comm]
  rw [Finsupp.prod, Finset.prod_congr rfl fun v _ => h v, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

theorem finsuppIdentity_2 {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

variable (p : ℕ)

theorem sumEqPow_11 {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (mvPolynomialWittVector_3 p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [mvPolynomialWittVector_3, mul_ite]

theorem supportEqFinsupp_4 {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (analyticAtMatrix p) b : ℤ) - ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) := by
  simp only [finsuppIdentity_2, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * ((b v : ℤ) * (mvPolynomialWittVector_3 p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (mvPolynomialWittVector_3 p i v : ℤ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    sumEqPow_11 p (fun i => (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ)) v]
  simp only [analyticAtMatrix]
  push_cast
  ring

variable (K : Type) [Field K]

theorem inlBound_9 (hCF : MonotoneCondition_3 p K) {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : TotalDegreeTopCondition K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m → mvPolynomialWittVector_2 R s m) (Q : mvPolynomialWittVector_2 R s m) (hMulEqOne_2 : M * M' = 1)
    (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, FinsuppWeightCoeffCondition p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (hsh : ∀ b ∈ Q.support, FinsuppWeightCondition p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.F D) (α : ℕ) (hα : α ≥ 8 * g) :
    FinsuppWeightCoeffCondition p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m)) (inlBound_2 i₀ η M' (l * p ^ m) Q) := by
  obtain ⟨Ψ, hmono, hiff, hMeasurableConditionIdentity, hXv⟩ := hCF s H m g α R Φ i₀
  refine (hiff _ _).mp ?_
  have hvar : ∀ v : Fin s × Fin m,
      C (M' ^ mvPolynomialWittVector_3 p i₀ v) * (if v.1 = i₀ then η v.2 else X v) ∈
        Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
    intro v
    by_cases hvImpl : v.1 = i₀
    · have e1 : mvPolynomialWittVector_3 p i₀ v = p ^ ((v.2 : ℕ) + 1) := by simp [mvPolynomialWittVector_3, hvImpl]
      have e2 : arithmeticSubmoduleMatrix_9 g i₀ v.1 = 4 * g := by simp         [arithmeticSubmoduleMatrix_9, hvImpl]
      have e3Impl : (if v.1 = i₀ then η v.2 else X v) = η v.2 := by simp [hvImpl]
      rw [e1, e2, e3Impl]
      have h := (hiff _ _).mpr (hη α hα v.2)
      exact_mod_cast h
    · have e1 : mvPolynomialWittVector_3 p i₀ v = 0 := by simp [mvPolynomialWittVector_3, hvImpl]
      have e3Impl : (if v.1 = i₀ then η v.2 else X v) = X v := by simp [hvImpl]
      rw [e1, e3Impl, pow_zero, map_one, one_mul]
      exact hXv v
  unfold inlBound_2
  rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨hAevalIdentity_42, hwt, -⟩ := hsh b hb
  obtain ⟨U, hU, hUeqImpl⟩ := powIdentity_289 Φ hMulEqOne_2 hM hM' (l * p ^ m) (Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) (c * p ^ m)
    (by zify; linarith [(abs_le.mp (hAevalIdentity_42 i₀)).1]) (by zify; linarith [(abs_le.mp (hAevalIdentity_42 i₀)).2])
  have hw := finsuppEqProd_3 (τ := Fin s × Fin m) (mvPolynomialWittVector_3 p i₀) M' b
  have heq : C (M' ^ (l * p ^ m)) *
      aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U *
        b.prod (fun v e => (C (M' ^ mvPolynomialWittVector_3 p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ e) := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul, ← hw, hUeqImpl, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) *
      ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [supportEqFinsupp_4 p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (analyticAtMatrix p) b : ℤ) ≤ α * w₀ :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hwt) (by positivity)
    have h2 : ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hAevalIdentity_42 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact hmono hle (Ψ.mul (Ψ.mul (hMeasurableConditionIdentity D _ (hD b)) (hMeasurableConditionIdentity _ U hU))
    (prodMemSum Ψ b.support
      (fun v => (C (M' ^ mvPolynomialWittVector_3 p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ b v)
      (fun v => (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
      fun v _ => powMemMul_2 Ψ (hvar v) (b v)))

end Arithmetic.WittVectorMethod.CharPAuxiliary.IntermediateFieldAlgebraicCondition_2

open MvPolynomial WittVectorDegrees Arithmetic.WittVectorMethod.CharPAuxiliary in
theorem Arithmetic.WittVectorMethod.CharPAuxiliary.primeCharP_13 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.WittVectorMethod.CharPAuxiliary.MonotoneConditionCondition_12 p K := by
  intro p _ K _ _ hCF s H m g l c w₀ D R _ _ Φ i₀ M M' η Q hMulEqOne_2 hM hM' hη hsh hD
  have key := Arithmetic.WittVectorMethod.CharPAuxiliary.IntermediateFieldAlgebraicCondition_2.inlBound_9 p K hCF Φ i₀ η Q hMulEqOne_2 hM hM' hη hsh hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨Z, hZImpl⟩ : ∃ Z : ℤ, Z = (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) := ⟨_, rfl⟩
    have hα : 8 * g + Z.toNat + 1 ≥ 8 * g := by omega
    refine (MvPolynomial.mem_support_iff.mp hb) ((key _ hα b).1 ?_)
    have hZLePow : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (analyticAtMatrix p) b : ℤ) := by omega
    have hprodImpl : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (analyticAtMatrix p) b : ℤ) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    simp only [finsuppWeight_6]
    push_cast at hprodImpl ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨hAevalIdentity_42, -, hw2Impl⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have hP : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    have hg : (0 : ℤ) ≤ g := by positivity
    have hy0 : (0 : ℤ) ≤ y := by positivity
    have hcyImpl : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) ≤
        ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) = s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
        simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr0 : (0 : ℤ) ≤ arithmeticSubmoduleMatrix_9 g i₀ i := by positivity
      have hr : (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) ≤ 8 * g := by
        unfold arithmeticSubmoduleMatrix_9; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (hAevalIdentity_42 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) - ((l : ℤ) - c) * (p : ℤ) ^ m ≤
        (y + c) * (p : ℤ) ^ m by linarith) hr0
      have h2 := mul_le_mul_of_nonneg_right hr (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (analyticAtMatrix p) b + y * (p : ℤ) ^ m := by exact_mod_cast hw2Impl
    have e1 := mul_le_mul_of_nonneg_left (show (w₀ : ℤ) - Finsupp.weight (analyticAtMatrix p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcyImpl hP) hg
    have e3Impl : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤ s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by
      gcongr
    have e4 : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [finsuppWeight_6]
    push_cast at hsum ⊢
    linarith
