module
public import P.ArithmeticVariants.GrowthSteps.Regular
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.DetMulRowPadicNormTheory
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.V.UltrafilterLogDerivatives (elimPadicNorm)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityEqSum_3 {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → S, ∀ z, 𝒮.valuationIdentity_5 c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => evalDerivation c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    evalDerivation c t ϑ (Polynomial.derivative f) * evalDerivation c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      evalDerivation c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [FieldCharZeroCharZeroData.valuationIdentity_5, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityEqSum {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → S, ∀ z, 𝒮.valuationIdentity_9 c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := valuationIdentityEqSum_3 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := valuationIdentityEqSum_3 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / evalDerivation c t ϑ (𝒮.A l) - D' k / evalDerivation c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem elimEqInl_5 {S : Type} [CommRing S] (L : γ ⊕ Fin s → S) (u : γ → S) (y : Fin s → S) :
    ∑ k, Sum.elim u y k * L k = ∑ k, u k * L (.inl k) + ∑ j, y j * L (.inr j) := by
  rw [Fintype.sum_sum_type]; rfl

theorem valuePos_44 (w : Option Nat.Primes) {q : ℚ} (hq : q ≠ 0) : 0 < elimPadicNorm w q := by
  rcases w with _ | p
  · simpa [elimPadicNorm] using hq
  · have : Fact p.1.Prime := ⟨p.2⟩
    simp only [elimPadicNorm, Option.elim]
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg q) (padicNorm.nonzero hq).symm

theorem valueEqZero_364 (w : Option Nat.Primes) : elimPadicNorm w 0 = 0 := by
  rcases w with _ | p <;> simp [elimPadicNorm]

theorem valuationIdentityGt_4 (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (isIntegralInProof_181 : 𝓛.EtalePointTangentFrames x V A) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (hρ : ∀ i, 𝓛.ρ i = rename .inr (ρ i)) (𝒮 : FieldCharZeroCharZeroData γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ)
    (hcoord : 𝒮.coordImpl c (fun i => x (.inl (𝓛.e i))) ϑ = x)
    (hA : ∀ j l, 𝒮.valuationIdentity_9 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l)
    (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ) (h0 : 0 < m₀) (h1 : 0 < m₁) (Λ : ℝ) (hΛ : Real.log (m₀ * m₁) ≤ Λ)
    (hspanImpl : 𝒮.ValuationIdentityElimCondition c (fun i => x (.inl (𝓛.e i))) ϑ fun b k => (z' b k : ℚ))
    (hdir : ∀ b, 𝒮.AevalCoordCondition ρ c (fun i => x (.inl (𝓛.e i))) ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.adjugateEqPerm c (fun i => x (.inl (𝓛.e i))) ϑ I ≠ 0 →
        (∀ I', elimPadicNorm w (𝒮.adjugateEqPerm c (fun i => x (.inl (𝓛.e i))) ϑ I') ≤
          elimPadicNorm w (𝒮.adjugateEqPerm c (fun i => x (.inl (𝓛.e i))) ϑ I)) →
        (∀ j, 𝒮.valuationIdentity_9 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          elimPadicNorm w (m₀ * 𝒮.valuationIdentity_9 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) l) ≤
            w.elim (m₀ * m₁ : ℝ) fun _ => 1) :
    𝓛.SubMatrixLowRelEqCases x A (fun b l => x l * 𝒮.valuationIdentity_9 c (fun i => x (.inl (𝓛.e i))) ϑ
      (Sum.elim (fun k => (z' b k : ℚ)) 0) l) Λ := by
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with ht
  choose L hL using fun l => valuationIdentityEqSum 𝒮 c t ϑ l
  have hx := isIntegralInProof_181.ne_zero
  have hCoeffMemL : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, elimEqInl_5] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → ℚ) l,
      x l * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, elimEqInl_5, hCoeffMemL, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hMatrixGt : ∀ I, 𝒮.adjugateEqPerm c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [FieldCharZeroCharZeroData.adjugateEqPerm]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.adjugateEqPerm c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have honeImpl : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, isIntegralInProof_181.existsSubmoduleSpan]
    rw [hMatrixGt, honeImpl, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  refine ⟨fun b i => ?_, fun toSubmoduleInProof => ?_, m₀, m₁, h0, h1, hΛ, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [hcoord] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [Arithmetic.V.derivationInProof_2, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', hyyImpl⟩ := hspanImpl fun i => toSubmoduleInProof i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := hyyImpl i
    rw [hL, elimEqInl_5, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, elimEqInl_5, hCoeffMemL, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, -, hIsMaximalEqIdeal_2⟩ := Finset.exists_max_image Finset.univ (fun I => elimPadicNorm w (𝒮.adjugateEqPerm c t ϑ I))
      ⟨_, Finset.mem_univ (fun i => Sum.inl (𝓛.e i))⟩
    have hI : 𝒮.adjugateEqPerm c t ϑ I ≠ 0 := by
      intro hzeroImpl
      have h := hIsMaximalEqIdeal_2 _ (Finset.mem_univ (fun i => .inl (𝓛.e i)))
      simp only [hzeroImpl, valueEqZero_364] at h
      exact absurd h (not_le.2 (valuePos_44 w hI₀))
    refine ⟨I, fun hdetImpl => hI (by rw [hMatrixGt, hdetImpl, mul_zero]), fun b y hzeroImpl l => ?_⟩
    have key := (hdir b).2 w I y hI (fun I' => hIsMaximalEqIdeal_2 I' (Finset.mem_univ _)) (fun j => ?_) l
    · simp only [Pi.add_apply] at key ⊢
      rwa [hsplit, mul_div_cancel_left₀ _ (hx l)]
    · have h := hzeroImpl j
      simp only [Pi.add_apply] at h
      rw [hsplit] at h
      exact (mul_eq_zero.1 h).resolve_left (hx _)

end Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.DetMulRowPadicNormTheory
