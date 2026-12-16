module
public import P.ThetaNullHeights.SymmetricForms.LiftCondition2
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_14
open MvPolynomial Arithmetic.V.EffectiveForm Fintype

def PrimeCharPCondition_128 : Prop := ∀ (p : ℕ) [Fact p.Prime] (σ S : Type) [CommRing S] [CharP S p]
  (P : StandardEtalePair (MvPolynomial σ ℤ)) (x : P.Ring →+* S) (ξ : σ → S),
    ∃ δ, PDerivationLifts.MapAddDepMapMulLeftEqAddData p x 1 δ ∧ ∀ j, δ (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)) = ξ j

def MvPolynomialIsHomogeneousCondition_48 : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Δ f : MvPolynomial (Fin (n + 1)) k)
  (g : MvPolynomial (Fin n) k), Δ.IsHomogeneous Δ.totalDegree → Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 →
    g ≠ 0 → Prime f → f ∣ Δ → ¬ f ∣ rename Fin.succ g

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Field K] [CharZero K]

def encodeBound {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : PolynomialMvPolynomialNumRelData s ρ w θ u v n)
    {S : Type} [Field S] (t : Fin (n + 2) → S) (y : S) (o : Option ι) : S :=
  (aeval t π.Δ)⁻¹ * (π.num o).eval₂ (aeval t).toRingHom y

def InjectiveAevalCondition {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : PolynomialMvPolynomialNumRelData s ρ w θ u v n)
    {k S : Type} [Field k] [Field S] [Algebra k S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) k) : Prop :=
  Function.Injective (aeval (R := k) t) ∧ Prime f ∧ f ∣ map (Int.castRingHom k) π.Δ ∧
    (∀ a, aeval t a ∈ O ∧ (O.valuation (aeval t a) < 1 ↔ f ∣ a)) ∧ π.F.eval₂ (aeval t).toRingHom y = 0

def CharZeroPrimeCondition_2 : Prop := PrimeCharPCondition_152 → PrimeCharPCondition_128 → MvPolynomialIsHomogeneousCondition_48 →
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ b n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : PolynomialMvPolynomialNumRelData s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  (∃ a, w (θ a) = 1) → ∀ c : MvPolynomial ι (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p),
  (∀ (S : Type) [Field S] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S] (O : ValuationSubring S) (x : ι → S) δ a,
    Specialises w x → AevalMvPolynomialCondition p (EffectiveAlgebra.evalEqZero_4 w) x δ → ArithmeticAbelianHeightsCondition_82 p O (x ∘ θ) (fun b => δ (X (θ b))) a →
      ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))) →
  ∀ (S : Type) [Field S] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)), InjectiveAevalCondition π O t y f → ∀ i j a,
    aeval (encodeBound π t y ∘ some) c * (encodeBound π t y (some (v j)) * encodeBound π t y (some (θ a))) ^ p *
      encodeBound π t y (some (u i)) ^ b * encodeBound π t y none ^ (p + b) ∈ O

def IdealSpanCondition {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : PolynomialMvPolynomialNumRelData s ρ w θ u v n)
    {k : Type} [Field k] (G : MvPolynomial (Option ι) k) (P : MvPolynomial (Option (Fin (n + 2))) k) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra k S] (t : Fin (n + 2) → S) (y : S) (D : Sˣ), aeval t π.Δ = D →
    π.F.eval₂ (aeval t).toRingHom y = 0 →
    aeval (fun o : Option _ => o.elim y t) P = π.F.derivative.eval₂ (aeval t).toRingHom y *
      aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G

def CharZeroPrimeCondition_5 : Prop := IsDomainUniqueFactorizationMonoid →
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : PolynomialMvPolynomialNumRelData s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  ∀ G : MvPolynomial (Option ι) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p),
  (∀ (S : Type) [Field S] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)), InjectiveAevalCondition π O t y f → aeval (encodeBound π t y) G ∈ O) →
    ∃ P, IdealSpanCondition π G P

def CharZeroPrimeCondition_3 : Prop :=
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : PolynomialMvPolynomialNumRelData s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  ∀ (G : MvPolynomial (Option ι) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (e : ℕ) P,
    G.IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) e → IdealSpanCondition π G P →
    ∃ P', P'.IsWeightedHomogeneous (fun o => o.elim π.wt fun _ => 1) (e + (π.F.natDegree - 1) * π.wt) ∧
      IdealSpanCondition π G P'

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_14
