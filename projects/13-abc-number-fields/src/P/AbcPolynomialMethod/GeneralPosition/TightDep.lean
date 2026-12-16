import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import P.AbcPolynomialMethod.GeneralPosition.TightAtom
import P.AbcPolynomialMethod.GeneralPosition.Matrix

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 matrixInProof_7 UltrafilterTendstoAtTopRepData)

section tightInProof
variable {ι : Type} (dep : ι → ℕ)

abbrev FamElimInrDepNilData : Type := PrimePowerModules.WittCoordinatePolynomials.elimInr dep
def FamElimInrDepNilData.submatrixIdentity {dep : ι → ℕ} (β : FamElimInrDepNilData dep) : ι := β.1.1
def FamElimInrDepNilData.matrixDep {dep : ι → ℕ} (β : FamElimInrDepNilData dep) : ℕ := β.1.2
abbrev matrixInProof_2 : Type := FamElimInrDepNilData dep × Bool

def finrankIdentity {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : matrixInProof_2 dep → M) : matrixInProof_2 dep → M
  | (β, false) => E (β, false) + y (FamElimInrDepNilData.submatrixIdentity β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : FamElimInrDepNilData dep → ℝ≥0) : matrixInProof_2 dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = FamElimInrDepNilData.matrixDep q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def subgroupEquivEval [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : FamElimInrDepNilData dep => FamElimInrDepNilData.submatrixIdentity β ∈ T).card

structure DepTightData (V : Type) where
  y : V
  s : FamElimInrDepNilData dep → ℝ≥0
  t : FamElimInrDepNilData dep → ℝ≥0
  β : ℝ

variable {dep}
def DepTightData.map {V V' : Type} (f : V → V') (x : DepTightData dep V) : DepTightData dep V' := ⟨f x.y, x.s, x.t, x.β⟩
def DepTightData.ElimInrCondition_2 {V : Type} (x : DepTightData dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def prodGt_2 [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}
    (ζ : Ultralimits.BotStepLinesCases W n) (E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) (σ : ℝ)
    (x : DepTightData dep (ι → ZMod (p ^ n))) :
    W.M.Sub Unit :=
  (ζ (finrankIdentity dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def pointInProof {V V' : Type} (f : V → V') : IhCases ι V → IhCases ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace UltrafilterTendstoAtTopRepData
variable (dep) (s : UltrafilterTendstoAtTopRepData) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]
def integralIdentity (β : FamElimInrDepNilData dep) (α : ℝ) : DepTightData dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def aevalEqRange (ω : ι → ℝ≥0) (γ : ℝ) : DepTightData dep V := ⟨0, 0, fun β => ω (FamElimInrDepNilData.submatrixIdentity β), γ * s.N⟩
def isOpenMemTarget (z : V) (T : Finset ι) (θ : ℝ) : DepTightData dep V :=
  ⟨z, fun β => if FamElimInrDepNilData.submatrixIdentity β ∈ T then 1 else 0, 0, subgroupEquivEval dep T * s.A - θ * s.N⟩
def depInProof_7 (β : FamElimInrDepNilData dep) : submoduleInProof_6 (DepTightData dep V) := .atom (integralIdentity dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩
def M : submoduleInProof_6 (DepTightData dep V) :=
  match (Finset.univ : Finset (FamElimInrDepNilData dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .submoduleInProof_118 (depInProof_7 dep s β) (l.map (depInProof_7 dep s))
def idealMvPowerSeries : submoduleInProof_6 (DepTightData dep V) :=
  M dep s ⊓ .submoduleInProof_45 (.atom (aevalEqRange dep s 1 1)) ((Finset.univ : Finset (FamElimInrDepNilData dep)).toList.map fun β =>
    .atom (integralIdentity dep β (s.A + s.ε * s.N)))
def S : IhCases ι V → submoduleInProof_6 (DepTightData dep V)
  | .t z T θ => (M dep s ⊓ .atom (isOpenMemTarget dep s z T θ)) ⊔ idealMvPowerSeries dep s
  | .c ω γ => (M dep s ⊓ .atom (aevalEqRange dep s ω γ)) ⊔ idealMvPowerSeries dep s
end UltrafilterTendstoAtTopRepData
end tightInProof

section PairMemDomUpperData
variable {ι : Type}

def NatAbsMinCondition (R : UltrafilterFilterAtTopUniformOnData) (τ : ι → ℝ≥0) (x : ι → uniformOnInProof) : Prop :=
  ∀ l, R.FilterExpCondition_2 (x l) ∧ R.logHeightLeFinrank_2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
def LogMaxCondition (R : UltrafilterFilterAtTopUniformOnData) (x : ι → uniformOnInProof) : Prop :=
  ∀ l, R.FilterExpCondition_2 (x l) ∧ R.logHeightLeFinrank_2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
def residueFieldValuationSubring (i m : ℕ) (x : ι → uniformOnInProof) : ι → ZMod m := fun l => (x l i : ZMod m)

variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
structure MatrixDepTightData (X : matrixInProof_7) (R : UltrafilterFilterAtTopUniformOnData) (τ : ι → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CompleteRankLattice 𝔏]
  val : DepTightData dep (ι → uniformOnInProof) → 𝔏
  Tight : (ι → uniformOnInProof) → Set 𝔏
  ixImpl : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, NatAbsMinCondition R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : FamElimInrDepNilData dep → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  valuationPrimesMembership : ∀ x : DepTightData dep (ι → uniformOnInProof), NatAbsMinCondition R τ x.y → x.ElimInrCondition_2 → val x ∈ Tight x.y
  valuationPrimesMembership_2 : ∀ x : DepTightData dep (ι → uniformOnInProof), LogMaxCondition R x.y → x.ElimInrCondition_2 → val x ∈ Tight 0
  hTightMembership_2 : ∀ z, NatAbsMinCondition R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  hTightMembership : ∀ z, NatAbsMinCondition R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  finBound_2 : ∀ u g S S', (valuationSubringInProof.fin u).SubringLamCondition R → 0 ≤ g → ixImpl u g S S' ≤
      (valuationSubringInProof.fin u).depth R * g * RealValuedLattice.rel S S'
  addBound_25 : ∀ u g S S' S'', (valuationSubringInProof.fin u).SubringLamCondition R → 0 ≤ g → ixImpl u g S S'' ≤ ixImpl u g S S' + ixImpl u g S' S''
  valuationPrimesLeAdd_2 : ∀ u g z S', (valuationSubringInProof.fin u).SubringLamCondition R → 0 ≤ g → NatAbsMinCondition R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixImpl u g (S₁ ⊔ S₂) S' ≤ ixImpl u g S₁ S' + ixImpl u g S₂ S'
  valuationPrimesLeAdd : ∀ u g z S, (valuationSubringInProof.fin u).SubringLamCondition R → 0 ≤ g → NatAbsMinCondition R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixImpl u g S (S₁ ⊓ S₂) ≤ ixImpl u g S S₁ + ixImpl u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (valuationSubringInProof.fin u).SubringLamCondition R → 0 < (valuationSubringInProof.fin u).depth R →
      2 * (valuationSubringInProof.fin u).depth R < τ l →
    0 ≤ g → NatAbsMinCondition R τ z → z l = coeffEqSupport u → (∀ b, s b = if FamElimInrDepNilData.submatrixIdentity b = l then 1 else 0) →
    ixImpl u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  finLeSum : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0)
      (γ : ℝ) S K,
    (∀ f, (valuationSubringInProof.fin (u f)).SubringLamCondition R ∧ 0 ≤ g f) →
        Pairwise (fun f f' => (valuationSubringInProof.fin (u f)).LinearIndependentCondition_2 R (.fin (u f'))) →
    NatAbsMinCondition R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z →
        K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (FamElimInrDepNilData.submatrixIdentity β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (FamElimInrDepNilData.submatrixIdentity β), γ⟩ ≤ K →
    (∑ f, (valuationSubringInProof.fin (u f)).depth R * g f - γ) * RealValuedLattice.rel S K ≤ ∑ f, ixImpl (u f) (g f) S K
  W : ∀ P : Nat.Primes, ResidueGeometry.ResidueGaussianGeometry P
  ζ : ∀ p : ℕ × Nat.Primes, BotStepLinesCases (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.filterPrimes, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ ResidueGeometry.IsUniformLocal fun ω α => E p α ω
  factorialBound : Tendsto σ R.filterPrimes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterPrimes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : submoduleInProof_6 (DepTightData dep (ι → uniformOnInProof)), x.ForAllDataInProof (fun a => NatAbsMinCondition R τ a.y ∧ a.ElimInrCondition_2) →
    x'.ForAllDataInProof (fun a => NatAbsMinCondition R τ a.y ∧ a.ElimInrCondition_2) →
    Tendsto (fun p : ℕ × Nat.Primes => RealValuedLattice.rel
        ((x.map (DepTightData.map (residueFieldValuationSubring p.1 _))).eval (prodGt_2 (ζ p) (E p) (σ p)))
      ((x'.map (DepTightData.map (residueFieldValuationSubring p.1 _))).eval (prodGt_2 (ζ p) (E p) (σ p)))) R.filterPrimes
      (𝓝 (RealValuedLattice.rel (x.eval val) (x'.eval val)))

attribute [instance] MatrixDepTightData.rk

variable {dep}
def MatrixDepTightData.eval {X : matrixInProof_7} {R : UltrafilterFilterAtTopUniformOnData} {τ : ι → ℝ≥0} (W : MatrixDepTightData dep X R τ) (s : UltrafilterTendstoAtTopRepData)
    {V : Type} (Y : V → ι → uniformOnInProof)
    (x : submoduleInProof_6 (IhCases ι V)) : W.𝔏 :=
  (x.accCard fun a => UltrafilterTendstoAtTopRepData.S dep s (pointInProof Y a)).eval W.val
end PairMemDomUpperData

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}
def subInProof_4 (s : UltrafilterTendstoAtTopRepData) (ζ : Ultralimits.BotStepLinesCases W n) (E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) (σ : ℝ)
    {V : Type}
    (y : V → ι → ℤ) (x : submoduleInProof_6 (IhCases ι V)) : W.M.Sub Unit :=
  (x.accCard fun a => UltrafilterTendstoAtTopRepData.S dep s (pointInProof (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
      (prodGt_2 ζ E σ)
def relDep (s : UltrafilterTendstoAtTopRepData) (ζ : Ultralimits.BotStepLinesCases W n) (E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  RealValuedLattice.rel ((UltrafilterTendstoAtTopRepData.M dep s (V := ι → ZMod (p ^ n))).eval (prodGt_2 ζ E σ))
      ((UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → ZMod (p ^ n))).eval (prodGt_2 ζ E σ))
end Mod

end Arithmetic.G
