module
public import Mathlib

@[expose] public section

open NumberField

namespace ZeroFreeHalfPlane.Field

variable {L : Type*} [Field L] [NumberField L]

theorem powMembership_43 {P : ℕ} (hP : P.Prime) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hIdealMembership : (P : 𝓞 L) ∈ 𝔓) (N : ℕ) :
    ∃ ε : 𝓞 L, ε - 1 ∈ 𝔓 ^ N ∧
      ∀ idealInProof_68 : Ideal (𝓞 L), idealInProof_68.IsPrime → (P : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε ∈ idealInProof_68 ^ N := by
  classical
  have hP0 : (P : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne_zero
  have hspanImpl : Ideal.span {(P : 𝓞 L)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  let s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(P : 𝓞 L)})).toFinset
  have hIdealIsPrime : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (P : 𝓞 L) ∈ Q → Q ∈ s := fun Q hQ hPQ =>
    Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hspanImpl).mpr
      ⟨hQ, (Ideal.span_singleton_le_iff_mem _).mpr hPQ⟩)
  have hUniqueFactorizationMonoid_2 : 𝔓 ∈ s := hIdealIsPrime 𝔓 inferInstance hIdealMembership
  obtain ⟨ε, hε⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id (fun _ => N)
    (fun Q hQ => UniqueFactorizationMonoid.prime_of_normalized_factor Q
      (Multiset.mem_toFinset.mp hQ))
    (fun _ _ _ _ hij => hij) (fun Q => if (Q : Ideal (𝓞 L)) = 𝔓 then 1 else 0)
  refine ⟨ε, by simpa using hε 𝔓 hUniqueFactorizationMonoid_2, fun Q hQ hPQ hNeInProof => ?_⟩
  simpa [hNeInProof] using hε Q (hIdealIsPrime Q hQ hPQ)

end ZeroFreeHalfPlane.Field
