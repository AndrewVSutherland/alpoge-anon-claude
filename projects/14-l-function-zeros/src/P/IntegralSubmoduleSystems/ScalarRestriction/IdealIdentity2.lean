module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SubCondition

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem idealIdentity_66 [IsDedekindDomain O] {P : Nat.Primes} {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    (𝔓 : Ideal O) [𝔓.IsPrime] (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal O), idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε N ∈ idealInProof_68 ^ N)
    (a : O) (ha : ∀ idealInProof_68 : Ideal O, idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → a ∉ idealInProof_68) (N : ℕ) :
    ∃ c x : O, (1 : O) = a * c + x ∧ x * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, 1, by ring, by simp⟩
  set I : Ideal O := Ideal.span {((P : ℕ) : O) ^ N} with hI
  let J : Ideal O :=
    { carrier := {x | x * (1 - ε N) ∈ I}
      add_mem' := fun {x y} hx hy => by
        show (x + y) * (1 - ε N) ∈ I
        rw [add_mul]
        exact I.add_mem hx hy
      zero_mem' := by
        show (0 : O) * (1 - ε N) ∈ I
        rw [zero_mul]
        exact I.zero_mem
      smul_mem' := fun c x hx => by
        show (c * x) * (1 - ε N) ∈ I
        rw [mul_assoc]
        exact I.mul_mem_left c hx }
  have hPJ : ((P : ℕ) : O) ^ N ∈ J := by
    show ((P : ℕ) : O) ^ N * (1 - ε N) ∈ I
    exact I.mul_mem_right _ (Ideal.mem_span_singleton_self _)
  have hAddEqFieldSimp : ε N ∈ J := by
    show ε N * (1 - ε N) ∈ I
    have h := (hε N).1
    rw [show ε N * (1 - ε N) = -(ε N * ε N - ε N) by ring]
    exact I.neg_mem h
  have hSubMemIdentity : ε N ∉ 𝔓 := by
    intro h
    have h1 : ε N - 1 ∈ 𝔓 := Ideal.pow_le_self hN.ne' (hSubMemPow N)
    apply Ideal.IsPrime.ne_top ‹𝔓.IsPrime›
    rw [Ideal.eq_top_iff_one]
    have h2 := 𝔓.sub_mem h h1
    rwa [sub_sub_cancel] at h2
  have htop : Ideal.span {a} ⊔ J = ⊤ := by
    by_contra hNeInProof
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hNeInProof
    have argumentInProof_8 : J ≤ M := le_trans le_sup_right hle
    have haM : a ∈ M := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
    have hPowBound_76 : ((P : ℕ) : O) ∈ M := hM.isPrime.mem_of_pow_mem N (argumentInProof_8 hPJ)
    by_cases hMLeP : M = 𝔓
    · exact hSubMemIdentity (hMLeP ▸ argumentInProof_8 hAddEqFieldSimp)
    · exact ha M hM.isPrime hPowBound_76 hMLeP haM
  have h1 : (1 : O) ∈ Ideal.span {a} ⊔ J := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  exact ⟨c, z, by rw [← hyz]; ring, hz⟩

end ZeroFreeHalfPlane.Field
