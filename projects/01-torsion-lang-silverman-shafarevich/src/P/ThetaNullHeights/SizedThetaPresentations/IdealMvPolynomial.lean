module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aevalIdentity_195 (P : GenRootAlgebraMapWeightedData g M) (F : MvPolynomial P.CardCarrier ℤ) :
    aeval P.cardCarrier (mvPolynomialInProof_39 ℚ F) = aeval P.cardCarrier F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_39]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

private theorem mvPolynomialIdentity_161 {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem qMemIdeal_3 (P : GenRootAlgebraMapWeightedData g M) {m : ℕ}
    (f : Fin m → MvPolynomial P.CardCarrier ℤ)
    (hspanImpl : ∀ F ∈ P.idealIdentity_3, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    {Q : MvPolynomial P.CardCarrier ℚ} (hQ : aeval P.cardCarrier Q = 0) :
    Q ∈ Ideal.span (Set.range fun j => mvPolynomialInProof_39 ℚ (f j)) := by
  obtain ⟨N, hN, z, hz⟩ := mvPolynomialIdentity_161 Q
  have hzI : z ∈ P.idealIdentity_3 := by
    refine RingHom.mem_ker.mpr ?_
    rw [← aevalIdentity_195, hz, map_mul, hQ, mul_zero]
  obtain ⟨n, hn, hnz⟩ := hspanImpl z hzI
  have hmem : mvPolynomialInProof_39 ℚ (n • z) ∈ Ideal.span (Set.range fun j => mvPolynomialInProof_39 ℚ (f j)) := by
    have h := Ideal.mem_map_of_mem (mvPolynomialInProof_39 ℚ) hnz
    rw [Ideal.map_span, ← Set.range_comp] at h
    exact h
  have hvalImpl : mvPolynomialInProof_39 ℚ (n • z) = C ((n : ℚ) * N) * Q := by
    rw [nsmul_eq_mul, map_mul, map_natCast, hz]
    simp only [map_mul, map_natCast]
    ring
  have hNeInProof : (n : ℚ) * N ≠ 0 := by positivity
  have hQ' : Q = C (((n : ℚ) * N)⁻¹) * mvPolynomialInProof_39 ℚ (n • z) := by
    rw [hvalImpl, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hNeInProof, C_1, one_mul]
  rw [hQ']
  exact Ideal.mul_mem_left _ _ hmem
def idealMvPolynomial_21 (P : GenRootAlgebraMapWeightedData g M) {m : ℕ} (f : Fin m → MvPolynomial P.CardCarrier ℤ)
    (σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) : Ideal (MvPolynomial P.CardCarrier ℚ) :=
  Ideal.span (Set.range fun o : Option (Fin m) =>
    o.elim (mvPolynomialInProof_39 ℚ (mvPolynomialInProof_216 (η := P.η) σ₀)) fun j => mvPolynomialInProof_39 ℚ (f j))

theorem iffMvPolynomialCardCarrier {P : GenRootAlgebraMapWeightedData g M} {m : ℕ} (f : Fin m → MvPolynomial P.CardCarrier ℤ)
    (hf : ∀ j, f j ∈ P.idealIdentity_3) (hspanImpl : ∀ F ∈ P.idealIdentity_3, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) (n₂ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ) :
    ExpAlgebraMapCondition P σ₀ n₂ ↔ ArithmeticAbelianHeightsCondition_9 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
      (expInProof_16 M σ₀).1 ≠ 0 ∧ subalgebraOpens_6 M n₂ ≠ 0 ∧
        ∀ x, mvPolynomialInProof_39 ℚ (mvPolynomialInProof_234 (η := P.η) n₂) * x ∈ idealMvPolynomial_21 P f σ₀ → x ∈ idealMvPolynomial_21 P f σ₀ := by
  have hFinrankEqMemRange : ∀ Q : MvPolynomial P.CardCarrier ℚ, aeval P.cardCarrier Q ∈ P.ring := fun Q => by
    rw [GenRootAlgebraMapWeightedData.ring, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨Q, rfl⟩
  set ψ : MvPolynomial P.CardCarrier ℚ →+* P.ring :=
    (aeval P.cardCarrier : MvPolynomial P.CardCarrier ℚ →ₐ[ℚ] FractionRingSubalgebraOpensCarrier g).toRingHom.codRestrict P.ring hFinrankEqMemRange with hDerivativeEqPow
  have incInProof_2 : ∀ Q, (ψ Q : FractionRingSubalgebraOpensCarrier g) = aeval P.cardCarrier Q := fun Q => rfl
  have hψs : Function.Surjective ψ := by
    intro y
    have hy : (y : FractionRingSubalgebraOpensCarrier g) ∈ (aeval P.cardCarrier : MvPolynomial P.CardCarrier ℚ →ₐ[ℚ] FractionRingSubalgebraOpensCarrier g).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact y.2
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨Q, Subtype.ext hQ⟩
  have ht : (ψ (mvPolynomialInProof_39 ℚ (mvPolynomialInProof_216 (η := P.η) σ₀)) : FractionRingSubalgebraOpensCarrier g) =
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ₀).1 := by
    rw [incInProof_2, aevalIdentity_195, P.aevalCardCarrier_3]
  have hc : (ψ (mvPolynomialInProof_39 ℚ (mvPolynomialInProof_234 (η := P.η) n₂)) : FractionRingSubalgebraOpensCarrier g) =
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂) := by
    rw [incInProof_2, aevalIdentity_195, P.aevalCardCarrier]
  set t := mvPolynomialInProof_39 ℚ (mvPolynomialInProof_216 (η := P.η) σ₀) with htdef
  set c := mvPolynomialInProof_39 ℚ (mvPolynomialInProof_234 (η := P.η) n₂) with hCEqAdd
  set I := idealMvPolynomial_21 P f σ₀ with hIdef
  set J : Ideal P.ring := Ideal.span {ψ t} with hJdef
  have indicatorInProof_20 : t ∈ I := Ideal.subset_span ⟨none, rfl⟩
  have hKI : Ideal.span (Set.range fun j => mvPolynomialInProof_39 ℚ (f j)) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨some j, rfl⟩)
  set π : MvPolynomial P.CardCarrier ℚ →+* P.ring ⧸ J := (Ideal.Quotient.mk J).comp ψ with mvPolynomialSubalgebraOpens
  have hSurjectiveEqIdeal : Function.Surjective π := Ideal.Quotient.mk_surjective.comp hψs
  have hπ : ∀ x, π x = 0 ↔ x ∈ I := by
    intro x
    rw [mvPolynomialSubalgebraOpens, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hJdef, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hψs y
      have h : aeval P.cardCarrier z * aeval P.cardCarrier t = aeval P.cardCarrier x := congrArg Subtype.val hy
      have hkerImpl : x - z * t ∈ Ideal.span (Set.range fun j => mvPolynomialInProof_39 ℚ (f j)) := by
        refine qMemIdeal_3 P f hspanImpl ?_
        rw [map_sub, map_mul, h, sub_self]
      have hsum := I.add_mem (hKI hkerImpl) (I.mul_mem_left z indicatorInProof_20)
      rwa [sub_add_cancel] at hsum
    · intro hx
      have hle : I ≤ J.comap ψ := Ideal.span_le.mpr (by
        rintro _ ⟨o, rfl⟩
        cases o with
        | none => exact Ideal.subset_span (Set.mem_singleton _)
        | some j =>
          have h0 : ψ (mvPolynomialInProof_39 ℚ (f j)) = 0 :=
            Subtype.ext (by rw [incInProof_2, aevalIdentity_195]; exact RingHom.mem_ker.mp (hf j))
          show ψ (mvPolynomialInProof_39 ℚ (f j)) ∈ J
          rw [h0]
          exact J.zero_mem)
      exact Ideal.mem_span_singleton'.mp (hle hx)
  have hreg : IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) ↔ ∀ x, c * x ∈ I → x ∈ I := by
    have hContinuousEqContinuousOnUniv : Ideal.Quotient.mk J (ψ c) = π c := rfl
    rw [hContinuousEqContinuousOnUniv]
    constructor
    · intro h x hx
      rw [← hπ] at hx ⊢
      refine h (?_ : π c • π x = π c • 0)
      simp only [smul_eq_mul, mul_zero]
      rw [← map_mul, hx]
    · intro h
      refine fun a b hab => ?_
      obtain ⟨x, rfl⟩ := hSurjectiveEqIdeal a
      obtain ⟨y, rfl⟩ := hSurjectiveEqIdeal b
      simp only [smul_eq_mul] at hab
      rw [← map_mul, ← map_mul] at hab
      rw [← sub_eq_zero, ← map_sub, hπ]
      apply h
      rw [← hπ, mul_sub, map_sub, hab, sub_self]
  have hallImpl : (∀ x₁ x₂ : P.ring,
      (x₁ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ₀).1 →
      (x₂ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) ↔
        IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) := by
    constructor
    · intro h
      exact h _ _ ht hc
    · intro h x₁ x₂ h₁ h₂
      obtain rfl : x₁ = ψ t := Subtype.ext (h₁.trans ht.symm)
      obtain rfl : x₂ = ψ c := Subtype.ext (h₂.trans hc.symm)
      exact h
  unfold ExpAlgebraMapCondition
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hallImpl.trans hreg))))

end Arithmetic.AbelianHeights.SizedThetaPresentations
