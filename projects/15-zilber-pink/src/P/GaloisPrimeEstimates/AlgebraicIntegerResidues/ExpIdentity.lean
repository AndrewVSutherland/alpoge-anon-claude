module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.SubmoduleZMod2
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisNeZeroTheory_6
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl)

def expIdentityAlgebraicNumbers (θ : carrierInProof_14) : expIdentity w.D (AlgebraicNumbersImpl (.inr divisorsImage.j)) :=
  open Classical in if h : ∃ o, divisorsImage.T₁ o = θ then divisorsImage.U (.inr divisorsImage.j) h.choose else 0

theorem divisorsImageIdentity_7 (o : MixedSampleSpace) : expIdentityAlgebraicNumbers divisorsImage (divisorsImage.T₁ o) = divisorsImage.U (.inr divisorsImage.j) o := by
  have h : ∃ o', divisorsImage.T₁ o' = divisorsImage.T₁ o := ⟨o, rfl⟩
  unfold expIdentityAlgebraicNumbers
  rw [dif_pos h]
  exact divisorsImage.inrInProof_3 divisorsImage.j _ _ h.choose_spec

def expIdentity_125 (v : ℤ) (θ : carrierInProof_13 × carrierInProof_14) : expIdentity w.D N :=
  expIdentity_2 (w.linearIndependentMemSubmodule 1) N ((v : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentityAlgebraicNumbers divisorsImage θ.2))

theorem submoduleZModEqRatFunc (v : ℤ) : submoduleZMod_4 divisorsImage v = fun o => divisorsImage.X o + expIdentity_125 divisorsImage v (divisorsImage.T₀ o, divisorsImage.T₁ o) := by
  funext o
  simp only [submoduleZMod_4, PairMemDomUpperData.submoduleSubfieldZMod, expIdentity_3, expIdentity_125, PairMemDomUpperData.submoduleInProof_5, divisorsImageIdentity_7]

theorem submoduleZMod_18 (v : ℤ) : IsUniformLocal (submoduleZMod_4 divisorsImage v) := by
  have h : IsUniformLocal (pairVariables divisorsImage.X fun o => (divisorsImage.T₀ o, divisorsImage.T₁ o)) := divisorsImage.valuationIdentity_2
  rw [submoduleZModEqRatFunc]
  exact (h.addGt (expIdentity_125 divisorsImage v)).computableGt

theorem univSupLeMul {D O : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (v : ℤ) {k : ℕ} (hvImpl : |v| ≤ (k : ℤ) + 2) (x : expIdentity D q) :
    univSup_2 b ((v : O) * lieLeNorm b x) ≤ (k + 2) * q := by
  unfold univSup_2
  refine Finset.sup_le fun i _ => ?_
  have hrep : b.repr ((v : O) * lieLeNorm b x) i = v * ((x i).val : ℤ) := by
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, lieLeNorm, b.repr_sum_self]
  rw [hrep, Int.natAbs_mul, Int.natAbs_natCast]
  have h0 : (v.natAbs : ℤ) ≤ k + 2 := by rw [Int.natCast_natAbs]; exact hvImpl
  have h1 : v.natAbs ≤ k + 2 := by omega
  have h2 : (x i).val ≤ q := (ZMod.val_lt (x i)).le
  exact Nat.mul_le_mul h1 h2

theorem submoduleLeCard (v : ℤ) {k : ℕ} (hvImpl : |v| ≤ (k : ℤ) + 2) :
    eventProbability (fun o => w.submoduleInProof_5 1 (submoduleZMod_4 divisorsImage v) o ≠ w.submoduleInProof_5 1 divisorsImage.X o + (v : 𝓞 L) * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤
      Fintype.card w.D * ((((k + 2) * AlgebraicNumbersImpl (.inr divisorsImage.j) : ℕ)) : ℝ) / N := by
  have h : IsUniformLocal (pairVariables divisorsImage.X fun o => (divisorsImage.T₀ o, divisorsImage.T₁ o)) := divisorsImage.valuationIdentity_2
  have hi : Indep divisorsImage.X fun o => (v : 𝓞 L) * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o := by
    refine AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 h.pEqZero fun o o' hIsOpenIdentity => ?_
    have h1 : divisorsImage.T₁ o = divisorsImage.T₁ o' := congrArg Prod.snd hIsOpenIdentity
    have h2 := divisorsImage.inrInProof_3 divisorsImage.j o o' h1
    simp only [PairMemDomUpperData.submoduleInProof_5, h2]
  exact addLeCard_2 (w.linearIndependentMemSubmodule 1) h.computableGt hi fun o => univSupLeMul (w.linearIndependentMemSubmodule 1) v hvImpl _

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisNeZeroTheory_6
