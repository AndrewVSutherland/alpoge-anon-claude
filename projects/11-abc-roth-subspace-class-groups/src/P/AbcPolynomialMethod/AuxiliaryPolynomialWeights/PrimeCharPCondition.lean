import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ArithmeticRothCondition
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def wittVectorAevalIdentity_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m N : ℕ) :
    Pt p (Fin N) (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) :=
  fun i => wittVector_17 p (m + 1) (aevalIdentity p (fun _ : Fin (N + 1) => m + 1) K 0) *
    aevalIdentity p (fun _ : Fin (N + 1) => m + 1) K i.succ

def PrimeWittVectorCondition_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ) (β : Type) [Fintype β]
    (c : β → WittVector p K) (l : β → ι), ∀ j < n,
    ∀ a ∈ ((∑ b, WittVector.map (C : K →+* idealMvPowerSeries K fun _ : ι => n) (c b) *
        aevalIdentity p (fun _ : ι => n) K (l b)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 ∈ Set.range l) ∧ asIdealEqP p 1 a = (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n

def PrimeCharPCondition_32 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (i : Fin N), ∀ j < m + 1,
    ∀ a ∈ ((wittVectorAevalIdentity_3 p K m N i).coeff j).support,
      mapDomainEqDegree p a 0 = m * p ^ j ∧ mapDomainEqDegree p a i.succ = p ^ j ∧ ∀ k : Fin N, k ≠ i → mapDomainEqDegree p a k.succ = 0

def PrimeWittVectorCondition_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι] (n N : ℕ) (c : Fin N →
      WittVector p K)
    (u e : ι) (y : Fin N → ι), u ≠ e → (∀ k, y k ≠ u ∧ y k ≠ e) → Function.Injective y → ∀ j < n,
    ∀ a ∈ ((aevalIdentity p (fun _ : ι => n) K u - aevalIdentity p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* idealMvPowerSeries K fun _ : ι => n) (c k) * aevalIdentity p (fun _ : ι => n) K (y
            k)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) ∧
      mapDomainEqDegree p a u + mapDomainEqDegree p a e = p ^ j ∧ mapDomainEqDegree p a u + ∑ k, mapDomainEqDegree p a (y k) = p ^ j

def PrimeSubmoduleDepCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (P : idealMvPowerSeries K fun _ : Fin N => m + 1) (γ : ℝ),
    P ∈ submoduleDep_2 p (fun _ : Fin N => m + 1) K 1 γ → ∃ W : ℕ, (P ≠ 0 → (W : ℝ) = γ * (p : ℝ) ^ m) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : Pt p (Fin N) S) (x : S),
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) P =
          x ^ W * ev K (fun _ : Fin N => m + 1) z P

def PrimeCharPCondition_30 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (matrixInProof_20 : Matrix (Fin N) (Fin N)
      (WittVector p K)),
    matrixInProof_20.det.coeff 0 ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] (z : Pt p (Fin N) S)
      (P : idealMvPowerSeries K fun _ : Fin N => m + 1),
      ev K (fun _ : Fin N => m + 1) (fun i => ∑ j, WittVector.map (algebraMap K S) (matrixInProof_20 i j) * z j)
          (ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p K m N matrixInProof_20⁻¹) P) = ev K (fun _ : Fin N => m +
              1) z P

end ExplicitBounds.SubspaceTheorem
