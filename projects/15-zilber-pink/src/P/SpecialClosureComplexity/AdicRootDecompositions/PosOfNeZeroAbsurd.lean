import P.SpecialClosureComplexity.AdicRootDecompositions.ResLagrange
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix PureShimura.L LieModule LieAlgebra
section SchemeSetting
variable {n : ℕ} (L : LieLattice n)
end SchemeSetting
section Decomp
variable {n : ℕ} (L : LieLattice n)
variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Decomp
section Roots
open LieAlgebra.IsKilling
variable {n : ℕ} {L : LieLattice n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Roots
section EndSubmoduleCondition
open Polynomial
variable {n : ℕ}
end EndSubmoduleCondition
section Delta
open Polynomial
variable {n : ℕ} (δ : FlipCondition n ℚ)
end Delta
section EncArrTopEncData
variable {n : ℕ}
end EncArrTopEncData
section Setup
open Polynomial
variable {n : ℕ} (L : LieLattice n) (δ : FlipCondition n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))
variable {L δ 𝔱}
end Setup
section PrimeNeZeroCondition
open Polynomial
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end PrimeNeZeroCondition
section ProjectiveVarietiesCondition_5
open Polynomial
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end ProjectiveVarietiesCondition_5
section Pos
open Complex
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pos
section Pair
open PureShimura
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pair
section CharZeroIsAlgClosedCondition_9
open PureShimura
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end CharZeroIsAlgClosedCondition_9
section Maps
open PureShimura Polynomial
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Maps
section FieldOfModuli
open PureShimura Polynomial
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end FieldOfModuli
section resInProof_31
open PureShimura Polynomial
variable {n : ℕ} {δ : FlipCondition n ℚ} {N : ℕ} {A : FlipCondition n ℤ}
end resInProof_31
section Res
open PureShimura Polynomial
variable {n : ℕ} {δ : FlipCondition n ℚ} {N : ℕ} {A : FlipCondition n ℤ}
end Res
section resInProof_33
open PureShimura Polynomial
variable {n : ℕ} {δ : FlipCondition n ℚ} {N : ℕ} {A : FlipCondition n ℤ}
end resInProof_33
section submoduleCompletion
open PureShimura
variable {n : ℕ} {L : LieLattice n} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end submoduleCompletion
section FiniteDimensionalStarCondition
open PureShimura Polynomial
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end FiniteDimensionalStarCondition
section Main
open PureShimura Polynomial
theorem posOfNeZeroAbsurd_2 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] [SizedSubringUnivDescPochhammerClass] : PureShimura.AdicIndexBounds.T.PolynomialIsIntegralCondition := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, hcen, hIsRealIff⟩, ⟨hhom, ⟨N, intermediateFieldInProof_132, hDn⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (isKillingDistinct D.L ℚ).det ≠ 0 := detNeZero D.mem
  have hDetNeZero : (isKillingDistinct D.L ℂ).det ≠ 0 := detNeZero D.mem
  obtain ⟨inlInr, hdetImpl, A, -, hA, -⟩ := hDn
  have hs : CardMonoCondition.mvPolynomialInProof_2 D.L δ 𝔱 := ⟨hk, hhom.1, hdetImpl, hIsRealIff, hcen, hsep, hreg, hn⟩
  have hxp : x ∈ pts D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := CardMonoCondition.aevalEqU hIsRealIff hadm.2.2
  have hu : ∀ l ∈ CardMonoCondition.aevalIdentity_2 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, hv0Impl, hvImpl⟩ := CardMonoCondition.existsAevalCharpoly δ hl
    exact CardMonoCondition.submoduleSubmodule_7 hs x hxp hfix hv0Impl hvImpl
  have hy : CardMonoCondition.filterInProof_5 D.L δ 𝔱 := ⟨hs, hDetNeZero, hu⟩
  obtain ⟨r, hr0, hrle, hIsIntegralIdentity_14⟩ := CardMonoCondition.finrankBound hA inlInr hsep hn hu
  have hdegImpl : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ CardMonoCondition.aevalIdentity_2 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => CardMonoCondition.intermediateFieldMembership_3 μ h
  have hst : ∀ i, (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i)).map star =
      CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ (CardMonoCondition.valuationSubringInProof_2 δ i)) := by
    intro i
    rw [show (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i)).map star =
      (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, CardMonoCondition.aevalIdentityIdentity_47 hs _ (CardMonoCondition.lamMemAevalIdentity i),
      CardMonoCondition.lamEqStar hy]
    rfl
  refine ⟨CardMonoCondition.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos inlInr hr0, CardMonoCondition.comapIffValuation_2 hy D.mem⟩, fun i => ?_, ?_⟩, hdegImpl, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((CardMonoCondition.aevalIdentity_2 δ).card * (CardMonoCondition.aevalIdentity_2 δ).card) := by exact_mod_cast hrle
    have hd : (CardMonoCondition.aevalIdentity_2 δ).card ≤ D.n := by rw [CardMonoCondition.aevalIdentityEqMinpoly δ hsep]; exact     hdegImpl
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((CardMonoCondition.aevalIdentity_2 δ).card * (CardMonoCondition.aevalIdentity_2 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨CardMonoCondition.aevalIdentityMemAdjoin _, fun p j => ?_, fun p j => CardMonoCondition.aevalIdentityMemK _ hK (CardMonoCondition.lamMemAevalIdentity i) p j, fun j => CardMonoCondition.kMembership_9 _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have hNi : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact hNi.mul (hIsIntegralIdentity_14 _ (CardMonoCondition.lamMemAevalIdentity i) p j)
    · have hσ : σ (CardMonoCondition.lam δ i) ∈ CardMonoCondition.matrixInProof_59 δ := by
        refine Finset.mem_erase.2 ⟨fun h => CardMonoCondition.lamNeOne_2 i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact CardMonoCondition.aevalIdentityMembership_7 σ.toRingHom (CardMonoCondition.lamMemAevalIdentity i)
      obtain ⟨j, hj⟩ := CardMonoCondition.lamEqL hσ
      refine ⟨j, ?_⟩
      show (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i)).map σ = CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ j)
      rw [CardMonoCondition.aevalIdentityIdentity_47 hs σ (CardMonoCondition.lamMemAevalIdentity i), ← hj]
  · intro c a ha hz
    exact CardMonoCondition.grImpl (CardMonoCondition.R hy) D.mem (fun i => CardMonoCondition.valuationSubringEqI hy i) hst _ (fun i p j => CardMonoCondition.aevalIdentityMemK _ hK (CardMonoCondition.lamMemAevalIdentity i) p j) c a ha hz
  · intro χ hχ
    rw [CardMonoCondition.minpolyEqAevalIdentity_2, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (CardMonoCondition.isIntegralInProof_38 hA hχ)
end Main
end PureShimura.AdicIndexBounds
