module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.LogIdealSub

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem ClosedBasisPrimesIsoData.appEqLogIdeal {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (logIdeal_4 : ClosedBasisPrimesIsoData T ω P 𝔓 u f) {Γ : Type} [Group Γ]
    (a : T.Action Γ) (a' : logIdeal_4.T'.Action Γ)
    (ha : ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ logIdeal_4.T'.C κ, logIdeal_4.J κ (a'.app g S) = a.app g (logIdeal_4.J κ S))
    (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : logIdeal_4.T'.Sub κ) (hS : S ∈ logIdeal_4.T'.C κ) :
    a'.app g (logIdeal_4.iso κ' (((logIdeal_4.iso κ).symm S).map t)) = logIdeal_4.iso κ' (((logIdeal_4.iso κ).symm (a'.app g S)).map t) := by
  apply (logIdeal_4.J κ').injective
  rw [ha g _ (logIdeal_4.matrixInProof_159 t S hS), logIdeal_4.matrixSub_4, logIdeal_4.matrixSub_4, ha g S hS, subInProof_33, subInProof_33,
    a.map g _ _ ((logIdeal_4.castInProof_15 S).1 hS).1]

end ZeroFreeHalfPlane.Field
