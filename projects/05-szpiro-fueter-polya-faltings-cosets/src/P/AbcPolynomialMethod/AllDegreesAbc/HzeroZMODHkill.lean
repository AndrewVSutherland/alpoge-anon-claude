import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition2

noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem nullBound {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

theorem idealDistinct {α : Type} (q p n : ℕ) (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q) (y : α → ℤ) (e : α → ℕ) :
    ∃ y' : α → ℤ, ZMODCondition q ((p : ℤ) ^ n) y e y' := by
  have hpq' : ¬ p ∣ q := fun h => hpq (by exact_mod_cast h)
  have hc : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq')
  choose a b hab using fun l => (hc.symm.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

theorem hzeroZMODHkill : ArithmeticCondition_329 := by
  intro hKc hzeroZMOD ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs AevalIdentitySubmoduleSystem J z ρ u g τ γ q hJImpl hH p _ hpq hkill
  obtain ⟨z', hz'⟩ := idealDistinct q p n (Fact.out) hpq (y' n k q J z u) (e' n k q J τ z u)
  have key : ∀ j ≤ s, ∀ F ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k
      (fun i => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)) τ γ
      (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) j,
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, mvPolynomialInProof_1019⟩ :=
        hKc ι κ φ n s k hn hι hκ hφ hnk hs AevalIdentitySubmoduleSystem J z ρ u g τ γ hJImpl hH p j (by omega) b hb
      exact hzeroZMOD ι φ n s k hn J z u τ q p hpq (arithmeticInProof_15 n k γ j) b hle z' hz'
        (hkill z' hz' _ (nullBound p _ n (traceEqMul k) _ _ _ _ (by omega : j + 1 ≤ s) mvPolynomialInProof_1019))
  exact key s le_rfl

end Arithmetic.E.ConstantHAbcStatementCondition
