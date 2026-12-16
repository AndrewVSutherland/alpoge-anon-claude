import P.AbcPolynomialMethod.WittTaylorShifts.PrimeCharP4
import P.AbcPolynomialMethod.WittTaylorShifts.FinsuppWeightCondition
import P.AbcPolynomialMethod.WittTaylorShifts.MvPolynomial

noncomputable section

namespace ExplicitBounds.PrimeCharPCondition_6

open MvPolynomial WittVectorDegrees

def inlBound_2 {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → SharpInequalityReduction.mvPolynomialInProof_51 R s
    m) (M' : R)
    (N : ℕ) (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m) : SharpInequalityReduction.mvPolynomialInProof_51 R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem powIdentity_289 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s H) {M M' : R} {g : ℕ} (hMulEqOne_2 : M * M' = 1) (hM : M ∈ Φ.space
        g)
    (hM' : M' ∈ Φ.space g) (N d B : ℕ) (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) :
    ∃ U ∈ Φ.space (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨M' ^ k, Φ.mono (by gcongr; omega) (powMemSpace Φ hM' k), by rw [pow_add, mul_comm]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨M ^ k, Φ.mono (by gcongr; omega) (powMemSpace Φ hM k), ?_⟩
    rw [pow_add, mul_left_comm, ← mul_pow, hMulEqOne_2, one_pow, mul_one]

private theorem finsuppEqProd_3 {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, smul_eq_mul, ← map_pow,
    ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

private theorem finsuppIdentity_2 {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem sumEqPow_11 (p : ℕ) {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (SharpInequalityReduction.natCastNonneg p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [SharpInequalityReduction.natCastNonneg, mul_ite]

private theorem supportEqFinsupp_4 (p : ℕ) {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) *
        ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b : ℤ) -
        ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b : ℤ) := by
  simp only [finsuppIdentity_2, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * ((b v : ℤ) * (SharpInequalityReduction.natCastNonneg p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (SharpInequalityReduction.natCastNonneg p i v : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, sumEqPow_11 p (fun i => (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ)) v]
  simp only [SharpInequalityReduction.elimInProof_12]
  push_cast
  ring

private theorem inlBound_9 {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        SharpInequalityReduction.mvPolynomialInProof_51 R s m) (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m)
    (hMulEqOne_2 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, FinsuppWeightCoeffCondition p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (hsh : ∀ b ∈ Q.support, FinsuppWeightCondition p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) (α : ℕ)
    (hα : α ≥ 8 * g) :
    FinsuppWeightCoeffCondition p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m))
      (inlBound_2 i₀ η M' (l * p ^ m) Q) := by
  set Ψ := primeCharP_12 p K Φ m g α i₀
  let φ : Fin s × Fin m → SharpInequalityReduction.mvPolynomialInProof_51 R s m := fun v => if v.1 = i₀ then η v.2 else X v
  let dimInProof : Fin s × Fin m → ℤ := fun v =>
    (α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
  have hvar : ∀ v, C (M' ^ SharpInequalityReduction.natCastNonneg p i₀ v) * φ v ∈ Ψ.F (dimInProof v) := by
    intro v
    by_cases hvImpl : v.1 = i₀
    · have h := (iffIff_3 Φ m g α i₀ _ _).mpr (hη α hα v.2)
      simp only [φ, dimInProof, SharpInequalityReduction.natCastNonneg, arithmeticSubmoduleMatrix_9, hvImpl]
      exact_mod_cast h
    · simpa [φ, dimInProof, SharpInequalityReduction.natCastNonneg, hvImpl] using powMembership_22 Φ m g α i₀ v
  rw [← iffIff_3 Φ m, inlBound_2, Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨hAevalIdentity_42, hwt, -⟩ := hsh b hb
  obtain ⟨U, hU, hUeqImpl⟩ := powIdentity_289 Φ hMulEqOne_2 hM hM' (l * p ^ m)
    (Finsupp.weight (SharpInequalityReduction.natCastNonneg p i₀) b) (c * p ^ m)
        (by zify; linarith [(abs_le.mp (hAevalIdentity_42 i₀)).1])
    (by zify; linarith [(abs_le.mp (hAevalIdentity_42 i₀)).2])
  have heq : C (M' ^ (l * p ^ m)) * aeval φ (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U * b.prod
          fun v e => (C (M' ^ SharpInequalityReduction.natCastNonneg p i₀ v) * φ v) ^ e := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul,
      ← finsuppEqProd_3 (τ := Fin s × Fin m) (SharpInequalityReduction.natCastNonneg p i₀) M' b, hUeqImpl, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) * dimInProof v ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [supportEqFinsupp_4 p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b : ℤ) ≤ α * w₀ := by gcongr
    have h2 : ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hAevalIdentity_42 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact monotoneInProof_27 Φ m g α i₀ hle <| Ψ.mul (Ψ.mul
    (coeffCAbsurdMem Φ m g α i₀ D _ (hD b)) (coeffCAbsurdMem Φ m g α i₀ _ U hU))
    (prodMemSum Ψ b.support _ _ fun v _ => powMemMul_2 Ψ (hvar v) (b v))

theorem polynomialConditionGeInlBound {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        SharpInequalityReduction.mvPolynomialInProof_51 R s m) (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m)
    (hMulEqOne_2 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, FinsuppWeightCoeffCondition p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (hsh : ∀ b ∈ Q.support, FinsuppWeightCondition p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    PolynomialCondition (SharpInequalityReduction.elimInProof_12 p) w₀ (inlBound_2 i₀ η M' (l * p ^ m) Q) ∧
      ∀ y ≥ c, ∀ b, FinsuppWeightCondition p l y w₀ b →
        (inlBound_2 i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.space (D + 25 * g * s * y * p ^ m) := by
  have key := inlBound_9 Φ i₀ η Q hMulEqOne_2 hM hM' hη hsh hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    set Z : ℤ := (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b : ℤ)
    refine (MvPolynomial.mem_support_iff.mp hb) ((key (8 * g + Z.toNat + 1) (by omega) b).1 ?_)
    have hZImpl : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b : ℤ) := by omega
    have hprodImpl : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b : ℤ) :=
            by gcongr
    simp only [finsuppWeight_6]
    push_cast at hprodImpl ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨hAevalIdentity_42, -, hw2Impl⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have hcyImpl : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b : ℤ) ≤
        ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) =
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr : (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) ≤ 8 * g := by
        unfold arithmeticSubmoduleMatrix_9; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (hAevalIdentity_42 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b : ℤ)
          -
        ((l : ℤ) - c) * (p : ℤ) ^ m ≤ (y + c) * (p : ℤ) ^ m by linarith)
        (show (0 : ℤ) ≤ arithmeticSubmoduleMatrix_9 g i₀ i by positivity)
      have h2 := mul_le_mul_of_nonneg_right hr
        (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b + y * (p : ℤ) ^ m :=
        by exact_mod_cast hw2Impl
    have e1 := mul_le_mul_of_nonneg_left
      (show (w₀ : ℤ) - Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) := by gcongr
    have e3Impl : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤
        s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by gcongr
    have e4 : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [finsuppWeight_6]
    push_cast at hsum ⊢
    linarith

end ExplicitBounds.PrimeCharPCondition_6
