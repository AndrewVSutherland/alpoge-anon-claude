module
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.ResidueVariableParts.IcoIndicatorLog
public import P.GaloisPrimeEstimates.WitnessPrimePowers.FindPosDivMulLeSelf
public import P.GaloisPrimeEstimates.ResidueVariableParts.PartGram

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def quantitativeInProof_5 (g : TendstoFinsetSumCondition) (T : ℝ) : ℝ := (g.β * T) ^ 3

abbrev quantitativeInProof (p : valuationSubringInProof L) : ℕ := (p.1.P : ℕ)

def logIdealRingHom (p : valuationSubringInProof L) : ℕ := logIdeal_5 L p.1.P (RingHom.ker p.1.ι)

abbrev QuantitativeCarrier (κ : Type) (Ps : Finset (valuationSubringInProof L)) (n : ℕ) : Type := κ ⊕ (Ps × κ × Fin (2 * n + 1))

def elimFind {κ : Type} {Ps : Finset (valuationSubringInProof L)} (g : TendstoFinsetSumCondition) (T : ℝ) (n : ℕ) (q : κ → ℕ) : QuantitativeCarrier κ Ps n → ℕ :=
  Sum.elim q fun x => findInProof_3 (quantitativeInProof x.1.1) (quantitativeInProof_5 g T) n (q x.2.1) (x.2.2.1 + 1)

open Classical in
def inlLeRfl {κ : Type} {Ps : Finset (valuationSubringInProof L)} (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) :
    QuantitativeCarrier κ Ps n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  | (Sum.inl α, τ') => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof
  | (Sum.inr x, τ') => if σ = 1 then 0 else
      (univInProof g σ n (iA x.2.1) (tA x.2.1) (logInProof_30 g (iA x.2.1) (quantitativeInProof x.1.1)) (S x.2.1) (x.2.2.1 + 1) τ').of_applyInProof

def inlInr_18 {κ : Type} {Ps : Finset (valuationSubringInProof L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) : QuantitativeCarrier κ Ps n :=
  if j = 0 then Sum.inl α else Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

def logLeFloor (g : TendstoFinsetSumCondition) (T : ℝ) : TendstoFinsetSumCondition :=
  { g with K := g.K + ⌈Real.log T / g.η⌉₊ }

def QuantitativeCondition_2 (w : PairMemDomUpperData L) (sc sc₂ : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (c₂ cF : ℕ) : Prop :=
  (sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc₂.T = sc.T ^ 30) ∧ sc₂.e = (sc₂.T ^ c₂)⁻¹ ∧
    (sc₂.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc₂.τ ∧ sc₂.τ ≤ (sc₂.T ^ (4 * c₂ + 44))⁻¹) ∧
    sc₂.T ^ 10 * sc.G ≤ sc₂.G ∧ (g.β * sc₂.T) ^ cF ≤ sc₂.G ∧ w.RpowNonnegCondition c₂ sc₂ (logLeFloor g sc.T)

structure NeZeroSubmoduleExpIdentityPhiData (w : PairMemDomUpperData L) (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L))
    (s : κ → valuationSubringInProof L → ℝ) : Prop where
  logBound : w.RpowNonnegCondition c sc g
  eta : sc.T⁻¹ ≤ g.η
  card : (Fintype.card κ : ℝ) ≤ sc.T
  tiles : ∀ α, iA α ≤ tA α ∧ tA α ≤ g.K
  phi : ∀ α i, (S α).φ i = 1
  depth : ∀ α i, (S α).f i ≤ sc.n
  below : ∀ α i, iA α ≤ i → (S α).f i = 0
  side : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α
  theta : ∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T
  valuationIdentity_2 : IsUniformLocal (fun o α => (X α o, V α o))
  idealNeZero : ∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
    w.algebraMapInProof < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
    ∀ α, 16 * Real.exp ((tA α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)
  weights : ∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T

open Classical in
structure NeZeroLeRflOfApplyPhiData (w : PairMemDomUpperData L) (c : ℕ) (sc sc₂ : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α))
    (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) where
  carrierInProof : Type
  [carrierValuationIdentity_2 : Fintype carrierInProof]
  [carrierValuationIdentity : DecidableEq carrierInProof]
  Z : MixedSampleSpace → carrierInProof
  valuationIdentity_2 : IsUniformLocal (fun o => ((fun α => (X α o, V α o)), Z o))
  subringMvPolynomial : w.W.M.F
  topInProof_2 : IsPolarToInvariants subringMvPolynomial
  fix : IsFixedByStabilizer Z subringMvPolynomial
  filterLeB : radius subringMvPolynomial ≤ sc.T ^ 4
  approx : w.IsHomogeneousSubalgebraCondition subringMvPolynomial (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹
  [letIInProof_74 : ∀ γ : QuantitativeCarrier κ Ps sc.n, NeZero (elimFind (Ps := Ps) g sc.T sc.n q γ)]
  hExpIdentityIdentity : ∀ γ : QuantitativeCarrier κ Ps sc.n, MixedSampleSpace → expIdentity w.D (elimFind (Ps := Ps) g sc.T sc.n q γ)
  hInlIdentity : ∀ α, hExpIdentityIdentity (Sum.inl α) = X α
  hExpIdentityIdentity_2 : ∀ x, ∃ f : carrierInProof → expIdentity w.D (elimFind (Ps := Ps) g sc.T sc.n q (Sum.inr x)), ∀ o, hExpIdentityIdentity (Sum.inr x) o = f (Z o)
  hGt_3 : IsUniformLocal (fun o => ((fun γ => hExpIdentityIdentity γ o), (fun α => V α o)))
  Λ : w.FamImpl sc₂ (QuantitativeCarrier κ Ps sc.n) (elimFind (Ps := Ps) g sc.T sc.n q) (inlLeRfl g σ sc.n iA tA S) (sc₂.T ^ 5)⁻¹
  wittVectorIdentity : Λ.mvPolynomialEqAeval hExpIdentityIdentity = w.spanUniv_8 J X ⊞₂ subringMvPolynomial
  existsValuationSubringAlgebraic_2 : ∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
