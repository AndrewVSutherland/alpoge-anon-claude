module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SublatticeSub
public import P.IntegralSubmoduleSystems.ScalarRestriction.SIdentity2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem infMemSubringClosureEq [IsDedekindDomain O] {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hvalImpl : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal O), idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε N ∈ idealInProof_68 ^ N)
    {f : ℕ} (B : ClosedBasisSubPureData T ω f) (hu : SubCondition T ω ε B.u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : T.Sub (κ × D)} (hX : X ∈ T.C (κ × D)) (hst : SubCondition_2 T ω X) (hIn : B.subalgebraInProof X) (a : O) (ha : a ≠ 0) :
    subInProof_36 T ω a X = T.scale (val a : ℝ) X := by
  have hC : ∀ φ : ℝ, X ⊓ T.scale (-φ) (B.u κ) ∈ T.C (κ × D) := fun φ =>
    (T.C _).inf_mem hX (T.scale_mem_C _ _ B.subringClosure)
  have hS : ∀ φ : ℝ, SubCondition_2 T ω (X ⊓ T.scale (-φ) (B.u κ)) := fun φ =>
    unfoldLeInf (h := hst) (h' := unfoldClosed B.subringClosure (B.intermediateFieldAlgebraicNumbers κ) _)
  have hscImpl : ∀ φ : ℝ, subInProof_36 T ω a (X ⊓ T.scale (-φ) (B.u κ)) = T.scale (val a : ℝ) (X ⊓ T.scale (-φ) (B.u κ)) :=
    fun φ => powNeZeroPropEq T ω hT hε 𝔓 val hvalImpl hP hSubMemPow hε0 hu _ (hC φ) (hS φ) φ inf_le_right a ha
  have hlim : Tendsto (fun φ : ℝ => T.rel X (X ⊓ T.scale (-φ) (B.u κ))) atTop (𝓝 0) :=
    hIn.congr (fun φ => (T.rel_inf _ _).symm)
  have hW1Impl : ∀ φ : ℝ, subInProof_36 T ω a (X ⊓ T.scale (-φ) (B.u κ)) ≤ subInProof_36 T ω a X := fun φ =>
    SubmoduleSystem.Sub.monoIdentity _ inf_le_left
  have hW2Impl : ∀ φ : ℝ, subInProof_36 T ω a (X ⊓ T.scale (-φ) (B.u κ)) ≤ T.scale (val a : ℝ) X := fun φ => by
    rw [hscImpl φ]
    exact (ClosedSubmoduleSystem.monotoneInProof _ (hC φ) hX).2 inf_le_left
  have key1Impl : ∀ φ : ℝ, T.rel (subInProof_36 T ω a X) (T.scale (val a : ℝ) X) ≤ T.rel X (X ⊓ T.scale (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (subInProof_36 T ω a X) (T.scale (val a : ℝ) X)
          ≤ T.rel (subInProof_36 T ω a X) (subInProof_36 T ω a (X ⊓ T.scale (-φ) (B.u κ)))
            + T.rel (subInProof_36 T ω a (X ⊓ T.scale (-φ) (B.u κ))) (T.scale (val a : ℝ) X) :=
            MeasuredSubmoduleSystem.relBound_2 _ _ _ _
        _ = T.rel (subInProof_36 T ω a X) (subInProof_36 T ω a (X ⊓ T.scale (-φ) (B.u κ))) := by
            rw [T.rel_eq_zero_of_le (hW2Impl φ), add_zero]
        _ ≤ T.rel X (X ⊓ T.scale (-φ) (B.u κ)) := MeasuredSubmoduleSystem.relBound_5 _ _ _ _
  have key2Impl : ∀ φ : ℝ, T.rel (T.scale (val a : ℝ) X) (subInProof_36 T ω a X) ≤ T.rel X (X ⊓ T.scale (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (T.scale (val a : ℝ) X) (subInProof_36 T ω a X)
          ≤ T.rel (T.scale (val a : ℝ) X) (subInProof_36 T ω a (X ⊓ T.scale (-φ) (B.u κ)))
            + T.rel (subInProof_36 T ω a (X ⊓ T.scale (-φ) (B.u κ))) (subInProof_36 T ω a X) :=
            MeasuredSubmoduleSystem.relBound_2 _ _ _ _
        _ = T.rel (T.scale (val a : ℝ) X) (T.scale (val a : ℝ) (X ⊓ T.scale (-φ) (B.u κ))) := by
            rw [T.rel_eq_zero_of_le (hW1Impl φ), add_zero, hscImpl φ]
        _ = T.rel X (X ⊓ T.scale (-φ) (B.u κ)) := ClosedSubmoduleSystem.relEqENNReal _ hX (hC φ)
  have h1 : T.rel (subInProof_36 T ω a X) (T.scale (val a : ℝ) X) ≤ 0 := ge_of_tendsto' hlim key1Impl
  have h2 : T.rel (T.scale (val a : ℝ) X) (subInProof_36 T ω a X) ≤ 0 := ge_of_tendsto' hlim key2Impl
  exact le_antisymm (T.strict (le_antisymm h1 bot_le)) (T.strict (le_antisymm h2 bot_le))

end ZeroFreeHalfPlane.Field
