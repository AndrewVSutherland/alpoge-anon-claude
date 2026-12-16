module
public import P.ThetaIntegralModels.GenericSmoothness.ANeAlgebraMap2
public import P.ThetaIntegralModels.GenericSmoothness.RingHomEqQ
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

open TensorProduct

namespace AwayLocalizationTheory

universe w

private theorem countableInProof_22 (A B : Type*) [CommRing A] [Countable A] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] : Countable B := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A B)
  have : Countable (MvPolynomial (Fin n) A) :=
    (AddMonoidAlgebra.coeff_injective (R := A) (M := Fin n →₀ ℕ)).countable
  exact hf.countable

private theorem isDomainInProof_23 {B R k : Type*} [CommRing B] [CommRing R]
    [Algebra B R] [CommRing k] [Algebra B k] (q : Ideal B) [Algebra (B ⧸ q) k]
    [IsScalarTower B (B ⧸ q) k] [IsDomain (k ⊗[B ⧸ q] ((B ⧸ q) ⊗[B] R))] :
    IsDomain (k ⊗[B] R) :=
  MulEquiv.isDomain _ (Algebra.TensorProduct.cancelBaseChange B (B ⧸ q) k k R).symm.toMulEquiv

private theorem isDomainInProof_20 {B R k : Type*} [CommRing B] [CommRing R]
    [Algebra B R] [CommRing k] [Algebra B k] (q : Ideal B) [Algebra (B ⧸ q) k]
    [IsScalarTower B (B ⧸ q) k] [IsDomain (k ⊗[B] R)] :
    IsDomain (k ⊗[B ⧸ q] ((B ⧸ q) ⊗[B] R)) :=
  MulEquiv.isDomain _ (Algebra.TensorProduct.cancelBaseChange B (B ⧸ q) k k R).toMulEquiv

theorem existsAlgebraMapIsDomain (A B R Ω : Type*) [CommRing A] [CharZero A] [Countable A]
    [IsNoetherianRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B] [CommRing R]
    [Algebra B R] [Algebra.FiniteType B R] [Field Ω] [IsAlgClosed Ω] [Uncountable Ω] [Algebra A Ω]
    [FaithfulSMul A Ω]
    (h : ∀ [Algebra B Ω] [IsScalarTower A B Ω], IsDomain (Ω ⊗[B] R)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra B k],
      algebraMap B k (algebraMap A B a) ≠ 0 → IsDomain (k ⊗[B] R) := by
  have : IsDomain A :=
    (FaithfulSMul.algebraMap_injective A Ω).isDomain (algebraMap A Ω)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : Countable B := countableInProof_22 A B
  obtain ⟨a, ha0, ha⟩ := existsIdealIsPrime_4 (A := A) (B := B)
    (fun q ↦ ∀ (k : Type w) [Field k] [Algebra B k], RingHom.ker (algebraMap B k) = q →
      IsDomain (k ⊗[B] R)) (by
    intro q hq hq0Impl
    have := hq
    obtain ⟨φ, hφ⟩ := ringHomEqQ Ω q hq0Impl
    have hAevalIdentity_17 : ∀ x ∈ q, φ.toRingHom x = 0 := fun x hx ↦ by
      rw [← RingHom.mem_ker]
      exact hφ.ge hx
    let : Algebra B Ω := φ.toRingHom.toAlgebra
    have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
    have : IsDomain (Ω ⊗[B] R) := h
    let : Algebra (B ⧸ q) Ω := (Ideal.Quotient.lift q φ.toRingHom hAevalIdentity_17).toAlgebra
    have : IsScalarTower B (B ⧸ q) Ω :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (Ideal.Quotient.lift_mk q φ.toRingHom hAevalIdentity_17).symm
    have : FaithfulSMul (B ⧸ q) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2
      (RingHom.lift_injective_of_ker_le_ideal q hAevalIdentity_17 hφ.le)
    have : CharZero (B ⧸ q) := charZero_of_injective_algebraMap (R := A) (by
      refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
      rw [IsScalarTower.algebraMap_apply A B (B ⧸ q), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hq0Impl] at hx
      exact hx)
    have := isDomainInProof_20 (R := R) (k := Ω) q
    have key : ∃ c : B ⧸ q, c ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra (B ⧸ q) k],
        algebraMap (B ⧸ q) k c ≠ 0 → IsDomain (k ⊗[B ⧸ q] ((B ⧸ q) ⊗[B] R)) :=
      aNeAlgebraMap_2 (B ⧸ q) ((B ⧸ q) ⊗[B] R) Ω
    obtain ⟨c, hc0, hc⟩ := key
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨b, fun hb ↦ hc0 (Ideal.Quotient.eq_zero_iff_mem.2 hb),
      fun q' _ hMulEqLinearCombination hPowEqMulLeMulOfNonnegLeft_2 k _ _ hk ↦ ?_⟩
    have hAddLeB : ∀ x ∈ q, algebraMap B k x = 0 := fun x hx ↦ by
      rw [← RingHom.mem_ker, hk]
      exact hMulEqLinearCombination hx
    let : Algebra (B ⧸ q) k := (Ideal.Quotient.lift q (algebraMap B k) hAddLeB).toAlgebra
    have : IsScalarTower B (B ⧸ q) k :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (Ideal.Quotient.lift_mk q _ hAddLeB).symm
    have := hc k (by
      rw [RingHom.algebraMap_toAlgebra, Ideal.Quotient.lift_mk, Ne, ← RingHom.mem_ker, hk]
      exact hPowEqMulLeMulOfNonnegLeft_2)
    exact isDomainInProof_23 q)
  refine ⟨a, ha0, fun k _ _ hk ↦ ?_⟩
  exact ha (RingHom.ker (algebraMap B k)) (RingHom.ker_isPrime _)
    (fun hmem ↦ hk (RingHom.mem_ker.1 hmem)) k rfl

end AwayLocalizationTheory
