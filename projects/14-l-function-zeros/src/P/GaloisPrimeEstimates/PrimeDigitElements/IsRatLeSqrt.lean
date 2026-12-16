module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace BasisPrimesNeZeroData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem isRatLeSqrt (q₀ : Nat.Primes) (e n N B₀ R' : ℕ) [NeZero B₀] [NeZero R'] (π : ℕ → 𝓞 L) (realInProof_12 : ℝ)
    (law : BasisOneLeCardLeHouseData b c) (he : 1 ≤ e) (hOneLeReal_2 : 1 ≤ realInProof_12) (hπ : ∀ k, NumberField.house (π k : L) ≤ realInProof_12)
    (hu : c ^ 4 * realInProof_12 ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ))
    (hB : c ^ 4 * realInProof_12 * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)) (hdvd : (q₀ : ℕ) ^ e ∣ B₀)
    {Δ : Type} (Z₀ : MixedSampleSpace → Δ) (dependsOnInProof_13 : Loc Z₀) :
    ∃ G : BasisPrimesNeZeroData b c, G.q₀ = q₀ ∧ G.e = e ∧ G.n = n ∧ G.N = N ∧ G.B₀ = B₀ ∧ G.R' = R' ∧ G.π = π ∧ G.realInProof_12 = realInProof_12 ∧
      Indep (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.unpairPair j ω, G.ZcImpl j ω)))
        Z₀ := by
  classical
  have hq : ∀ m : ℕ, NeZero ((q₀ : ℕ) ^ m * B₀) :=
    fun m => ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : NeZero ((q₀ : ℕ) ^ (2 * e * n) * R') :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : ∀ k : Fin n, NeZero ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀) := fun k => hq _
  obtain ⟨E, hE, hi⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt
    (((k : Fin n) → expIdentity D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)) × expIdentity D B₀ ×
      expIdentity D ((q₀ : ℕ) ^ (2 * e * n) * R') × (Fin N → expIdentity D ((q₀ : ℕ) ^ (2 * e * n) * R') × expIdentity D B₀)) dependsOnInProof_13
  let G : BasisPrimesNeZeroData b c :=
    { q₀ := q₀, e := e, n := n, N := N, B₀ := B₀, R' := R', π := π, realInProof_12 := realInProof_12, law := law,
      oneBound_16 := he, hOneLeReal := hOneLeReal_2, normLeHeight := hπ, le_u := hu, hRealBound_3 := hB, hPowDivisibility := hdvd,
      X := fun k ω => if h : k < n then (E ω).1 ⟨k, h⟩ else 0
      Z := fun ω => (E ω).2.1
      R := fun ω => (E ω).2.2.1
      unpairPair := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0
      ZcImpl := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0
      valuationIdentity_2 := by
        have key : (fun ω => ((fun k : Fin n => if h : (k : ℕ) < n then (E ω).1 ⟨k, h⟩ else 0), (E ω).2.1,
            (E ω).2.2.1, fun j : Fin N => ((if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0),
              if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0))) = E := by
          funext ω
          simp
        rw [key]
        exact hE }
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have key : (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
      fun j : Fin G.N => (G.unpairPair j ω, G.ZcImpl j ω))) = E := by
    funext ω
    simp [G]
  rw [key]
  exact hi

end BasisPrimesNeZeroData
end ZeroFreeHalfPlane.Field
