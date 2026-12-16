module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SubCondition
public import P.IntegralSubmoduleSystems.ScalarRestriction.ExistsDecEqSubsingleton
public import P.IntegralSubmoduleSystems.ScalarRestriction.ClosedClosedSBound
public import P.IntegralSubmoduleSystems.ScalarRestriction.AppIdentity
public import P.IntegralSubmoduleSystems.ScalarRestriction.BotIdentity
public import P.IntegralSubmoduleSystems.ScalarRestriction.ClosedSBoundLe
public import P.IntegralSubmoduleSystems.ScalarRestriction.SIdentity
public import P.IntegralSubmoduleSystems.ScalarRestriction.IdealIdentity
public import P.IntegralSubmoduleSystems.ScalarRestriction.IdealIdentity2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem existsSubCondition {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε) :
    ∃ u, SubCondition T ω ε u :=
  existsDecEqSubsingleton T ω hT hε

theorem subCondition {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) :
    T.IsPure (u κ) ∧ SubCondition_2 T ω (u κ) :=
  closedClosedSBound T ω hT hε hu

theorem isPrimeLe {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) (t : Matrix κ' κ O) :
    subInProof_33 T ω t (u κ) ≤ u κ' :=
  closedSBoundLe_2 T ω hT hε hu t

theorem appIdentity_28 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) {Γ : Type} [Group Γ]
    (a : T.Action Γ) (g : Γ) : a.app g (u κ) = u κ :=
  appIdentity_53 T ω hT hε hu a g

theorem botIdentity_9 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u)
    (hu' : SubCondition T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ :=
  botIdentity_40 T ω hT hε hu hu'

theorem powNeZeroPropEq [IsDedekindDomain O] {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O}
    (hε : IdealSpanCondition_2 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hvalImpl : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal O), idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε N ∈ idealInProof_68 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : SubCondition_2 T ω S) (φ : ℝ) (hle : S ≤ T.scale (-φ) (u κ)) (a : O) (ha : a ≠ 0) :
    subInProof_36 T ω a S = T.scale (val a : ℝ) S := by
  have hP0 : ((P : ℕ) : ℤ) ^ val a ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.prop.pos.ne')
  have hSumMemRange : subInProof_36 T ω (((P : ℕ) : O) ^ val a) S = T.scale (val a : ℝ) S := by
    have h := padicValIntIdentity_5 T ω hT S hS (((P : ℕ) : ℤ) ^ val a) hP0
    have : Fact (P : ℕ).Prime := ⟨P.prop⟩
    push_cast at h
    rw [h]
    congr 1
    simp [padicValInt]
  apply le_antisymm
  · rw [← hSumMemRange]
    exact closedSBoundLe T ω hT hu S hS hst φ hle a _
      (fun N => (idealIdentity_49 hε 𝔓 val hvalImpl hP hSubMemPow hε0 a ha N).1)
  · rw [← hSumMemRange]
    exact closedSBoundLe T ω hT hu S hS hst φ hle _ a
      (fun N => (idealIdentity_49 hε 𝔓 val hvalImpl hP hSubMemPow hε0 a ha N).2)

theorem sIdentity_34 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O}
    (hε : IdealSpanCondition_2 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal O), idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε N ∈ idealInProof_68 ^ N)
    {u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu' : SubCondition T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hst : SubCondition_2 T ω S) (φ : ℝ) (hle : S ≤ T.scale (-φ) (u' κ))
    (a : O) (ha : ∀ idealInProof_68 : Ideal O, idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → a ∉ idealInProof_68) :
    subInProof_36 T ω a S = S := by
  refine le_antisymm (hst a) ?_
  have h1 := closedSBoundLe T ω hT hu' S hS hst φ hle 1 a
    (fun N => idealIdentity_66 hε 𝔓 hSubMemPow hε0 a ha N)
  rwa [sIdentity_48] at h1

end ZeroFreeHalfPlane.Field
