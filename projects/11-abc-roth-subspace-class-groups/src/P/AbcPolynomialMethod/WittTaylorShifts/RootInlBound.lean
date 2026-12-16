import P.AbcPolynomialMethod.WittTaylorShifts.InlBound
import P.AbcPolynomialMethod.FinalStage.MonotoneConditionCondition

noncomputable section

namespace ExplicitBounds.PrimeCharPCondition_6

open MvPolynomial SharpInequalityReduction

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def rootInlBound {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
    {Φ : SpaceSubmoduleMonoParentData K R s H} {B : Type} [DecidableEq B] (𝒯 : MinpolyNatDegreeCondition p K Φ g B)
    (η : B → Fin m → mvPolynomialInProof_51 R s m) (N : ℕ) (Q₀ : mvPolynomialInProof_51 R s m) :
    ℕ → B → mvPolynomialInProof_51 R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      inlBound_2 (𝒯.pos β) (η β) (𝒯.exchange β h).elimPderiv_2 N
        (rootInlBound 𝒯 η N Q₀ n (𝒯.parent β))

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
  {Φ : SpaceSubmoduleMonoParentData K R s H} {B : Type} [DecidableEq B] (𝒯 : MinpolyNatDegreeCondition p K Φ g B)
  (η : B → Fin m → mvPolynomialInProof_51 R s m) (N : ℕ)

omit [CharP K p] [DecidableEq B] in
private theorem rootIdentity_15 {β : B} (h : 𝒯.depth β = 0) : β = 𝒯.root := by
  by_contra hβ
  have := (𝒯.step β hβ).1
  omega

omit [CharP K p] in
theorem rootIdentity (Q₀ : mvPolynomialInProof_51 R s m) (n : ℕ) :
    rootInlBound p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [rootInlBound]

omit [CharP K p] in
private theorem addEqInlBound (Q₀ : mvPolynomialInProof_51 R s m) (n : ℕ) {β : B}
    (h : β ≠ 𝒯.root) :
    rootInlBound p K 𝒯 η N Q₀ (n + 1) β =
      inlBound_2 (𝒯.pos β) (η β) (𝒯.exchange β h).elimPderiv_2 N
        (rootInlBound p K 𝒯 η N Q₀ n (𝒯.parent β)) := by
  simp [rootInlBound, h]

omit [CharP K p] in
theorem existsLinearMapSucc (n : ℕ) (β : B) :
    ∃ L : mvPolynomialInProof_51 R s m →ₗ[R] mvPolynomialInProof_51 R s m, ∀ Q₀,
      rootInlBound p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun _ => rfl⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, rootIdentity]; rfl⟩
    obtain ⟨L, hL⟩ := ih (𝒯.parent β)
    refine ⟨LinearMap.mulLeft R (C ((𝒯.exchange β h).elimPderiv_2 ^ N)) ∘ₗ
      (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
      fun Q₀ => ?_⟩
    rw [addEqInlBound 𝒯 η N Q₀ n h, hL]
    rfl

omit [CharP K p] in
private theorem rootIdentityLeZeroEq (Q₀ : mvPolynomialInProof_51 R s m) {n n' : ℕ} {β : B}
    (hn : 𝒯.depth β ≤ n) (hn' : 𝒯.depth β ≤ n') :
    rootInlBound p K 𝒯 η N Q₀ n β = rootInlBound p K 𝒯 η N Q₀ n' β := by
  induction n generalizing n' β with
  | zero =>
    rw [rootIdentity_15 𝒯 (Nat.le_zero.1 hn)]
    cases n' <;> simp [rootInlBound]
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · subst h
      cases n' <;> simp [rootInlBound]
    have hlt := (𝒯.step β h).1
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [addEqInlBound 𝒯 η N Q₀ n h, addEqInlBound 𝒯 η N Q₀ k h,
      ih (n' := k) (β := 𝒯.parent β) (by omega) (by omega)]

omit [CharP K p] in
theorem depthEqInlBound (Q₀ : mvPolynomialInProof_51 R s m) {β : B} (h : β ≠ 𝒯.root) :
    rootInlBound p K 𝒯 η N Q₀ (𝒯.depth β) β =
      inlBound_2 (𝒯.pos β) (η β) (𝒯.exchange β h).elimPderiv_2 N
      (rootInlBound p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)) := by
  have hlt := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.depth β = r + 1 := ⟨𝒯.depth β - 1, by omega⟩
  rw [hr, addEqInlBound 𝒯 η N Q₀ r h,
    rootIdentityLeZeroEq 𝒯 η N Q₀ (n := r) (n' := 𝒯.depth (𝒯.parent β)) (by omega) le_rfl]

theorem evalEqJac
    (hη : ∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
      (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f (𝒯.ξ (𝒯.parent β) (𝒯.pos β)) →
      (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (wittVector_65 p K
          (fun o : Option (Fin s) => o.elim Y x) (𝒯.exchange β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
        eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j))
    (Q₀ : mvPolynomialInProof_51 R s m) (A : Type) [CommRing A] [Algebra K A]
    (z : 𝒯.IsPointWittVectorCondition p K m A) (β : B) :
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
        (rootInlBound p K 𝒯 η N Q₀ (𝒯.depth β) β) := by
  induction hn : 𝒯.depth β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  subst hn
  by_cases hr : β = 𝒯.root
  · subst hr
    simp [rootIdentity, 𝒯.genEqOne]
  have hCastGtIdentity : (fun v : Fin s × Fin m => eval₂ z.f.toRingHom
      (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
      (if v.1 = 𝒯.pos β then η β v.2 else X v)) =
      fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1) := by
    funext v
    split_ifs with hvImpl
    · rw [hvImpl]
      exact (hη β hr A z.f _ _ (z.coeff_zero _ _) (z.coeff_zero β) (z.hWittVectorBound β hr)
          v.2).symm
    · rw [eval₂_X]
      exact (z.coeff_eq β hr v.1 hvImpl _ v.2.isLt).symm
  have hMulEqOne_2 : z.f (𝒯.exchange β hr).elimPderiv ^ N * z.f (𝒯.exchange β hr).elimPderiv_2 ^ N
      = 1 := by
    rw [← mul_pow, ← map_mul, mulEqOne_32, map_one, one_pow]
  have hbind := eval₂Hom_bind₁ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
    (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v)
    (rootInlBound p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β))
  simp only [coe_eval₂Hom] at hbind
  rw [depthEqInlBound 𝒯 η N Q₀ hr, inlBound_2, eval₂_mul, eval₂_C, aeval_eq_bind₁, hbind, hCastGtIdentity,
    𝒯.genIdentity_5 β hr, map_mul, mul_pow,
    ih _ (𝒯.step β hr).1 (𝒯.parent β) rfl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
  linear_combination (-(z.f (𝒯.jac (𝒯.parent β)) ^ N * eval₂ (z.f : R →+* A)
    (fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1))
    (rootInlBound p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)))) * hMulEqOne_2

end ExplicitBounds.PrimeCharPCondition_6
