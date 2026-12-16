module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.IsoToF
public import P.GaloisPrimeEstimates.WitnessPrimePowers.LogIdealIdentity
public import P.GaloisGaussianGeometry.BaseGeometryExistence.RelEqPadicValInt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

structure PrimesIdealIsPrimeExtData (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) where
  ε : ℕ → 𝓞 L
  hε : IdealSpanCondition_2 P ε
  hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N
  hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε N ∈ idealInProof_68 ^ N
  u : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  u' : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  hu : SubCondition (h.A.pl P).T h.ω ε u
  hu' : SubCondition (h.A.pl P).T h.ω (fun N => 1 - ε N) u'
  hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ logIdeal_5 L P 𝔓
  logIdeal_4 : ClosedBasisPrimesIsoData (h.A.pl P).T h.ω P 𝔓 u (logIdeal_5 L P 𝔓)
  a : logIdeal_4.T'.Action (renamingGroup MixedAlphabetIndex)
  ha : ∀ (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ], ∀ S ∈ logIdeal_4.T'.C κ,
    logIdeal_4.J κ (a.app g S) = (h.A.localAct P).app g (logIdeal_4.J κ S)

theorem subGt_27 {O : Type} [CommRing O] {P : ℕ} {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε) :
    IdealSpanCondition_2 P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · have h1 : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
    rw [h1]
    exact (hε N).1
  · have h2 : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
    rw [h2]
    exact neg_mem (hε N).2

theorem PrimesIdealIsPrimeExtData.nonempty_of_isPushforward {P : Nat.Primes} (hP : ValuationCondition L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hIdealMembership : ((P : ℕ) : 𝓞 L) ∈ 𝔓) : Nonempty (h.PrimesIdealIsPrimeExtData P 𝔓) := by
  obtain ⟨ε, hε, hSubMemPow, hε0⟩ := powMembership_18 hP 𝔓 hIdealMembership
  obtain ⟨val, hvalImpl, mvPolynomialInProof_37⟩ := valuationIdentity_17 hP 𝔓 hIdealMembership
  obtain ⟨hf, hcard⟩ := logIdealIdentity (L := L) 𝔓 hIdealMembership
  obtain ⟨u, hu⟩ := existsSubCondition (h.A.pl P).T h.ω (h.A.subgroupEquivProd P) hε
  obtain ⟨u', hu'⟩ := existsSubCondition (h.A.pl P).T h.ω (h.A.subgroupEquivProd P) (subGt_27 hε)
  obtain ⟨logIdeal_4, -⟩ := logIdealEqVal (h.A.pl P).T h.ω (h.A.subgroupEquivProd P) hε 𝔓 val hvalImpl mvPolynomialInProof_37 hSubMemPow hε0 hu
    (logIdeal_5 L P 𝔓) hf hcard (fun p hp => ArithmeticProofFramework.EvalIdentityCastNeZeroCondition.relEqPadicValInt h.A P hp)
  obtain ⟨a, ha⟩ := logIdealEqApp (h.A.subgroupEquivProd P) hε hu logIdeal_4 (h.A.localAct P)
  exact ⟨⟨ε, hε, hSubMemPow, hε0, u, u', hu, hu', hcard, logIdeal_4, a, ha⟩⟩

end Ext

end ZeroFreeHalfPlane.Field
