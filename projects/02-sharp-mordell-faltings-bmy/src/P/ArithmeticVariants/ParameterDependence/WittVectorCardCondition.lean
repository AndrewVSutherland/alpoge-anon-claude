module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.JacPar

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.CharPAuxiliary

structure GenFrRootJacData (Λ 𝒜 : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (s g ρ : ℕ) (G B : Type) where
  gen : G → 𝒜
  fr : B → Fin s → G
  fr' : B → Fin s → G
  inv : ∀ β i, gen (fr β i) * gen (fr' β i) = 1
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
  P : B → MvPolynomial (Option (Fin s)) Λ
  u : B → G
  u' : B → G
  deg : ∀ β, (P β).totalDegree < g
  rel : ∀ β ≠ root, aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (P β) = 0 ∧
    gen (u β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (pderiv none (P β)) = 1 ∧
    gen (u' β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (pderiv (some (pos β)) (P β)) = 1
  jac : B → 𝒜
  genEqOne : jac root = 1
  genIdentity_5 : ∀ β ≠ root, jac β * gen (u' β) = -(jac (par β) * gen (u β))
  δ : MvPolynomial (Fin s) Λ
  ω : Fin (ρ + 1) → 𝒜
  hOneIdentity_2 : ω 0 = 1
  hIsUnitLeG : IsUnit (aeval (fun i => gen (fr root i)) δ) ∧ δ.totalDegree ≤ g
  table : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval (fun i => gen (fr root i)) δ * gen x * ω a = ∑ b, aeval (fun i => gen (fr root i)) (μ b) * ω b

namespace GenFrRootJacData
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}

def existsMatrixTrace (M : GenFrRootJacData Λ 𝒜 s g ρ G B) (β : B) : 𝒜 := M.jac β * ∏ i, M.gen (M.fr β i)

end GenFrRootJacData

abbrev jacInProof (s m : ℕ) := (Option (Fin s) × Fin (m + 1)) ⊕ Fin s

variable (p : ℕ) [Fact p.Prime]

def smoothTransitionLog {s m : ℕ} : jacInProof s m → ℕ := Sum.elim (fun v => p ^ (v.2 : ℕ)) fun _ => 1

def elimCoeff {s m : ℕ} {A : Type} [CommRing A] (u : WittVector p A) (u' : Fin s → WittVector p A) (t : Fin s → A) :
    jacInProof s m → A :=
  Sum.elim (fun v => (v.1.elim u u').coeff v.2) t

variable (K : Type) [Field K] [CharP K p]

def GenFrRootJacData.MvPolynomialElimCondition {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}
    (M : GenFrRootJacData Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (l m D κ : ℕ) (Q : idealMvPowerSeries K fun _ : Fin s => m + 1)
    (β : B) (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ R : MvPolynomial (G ⊕ jacInProof s m) K, PolynomialCondition (Sum.elim 1 0) D R ∧ PolynomialCondition (Sum.elim 0 (smoothTransitionLog p)) κ R ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
      (u : WittVector p S) (u' : Fin s → WittVector p S) (t : Fin s → S),
      (∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) →
      IsUnit (u.coeff 0) → (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, χ (M.gen (M.fr β i)) * WittVector.truncate (m + 1) u ^ (-e i).toNat =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i)) →
      u.coeff 0 ^ N * ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
        (χ (M.existsMatrixTrace β)).coeff 0 ^ (l * p ^ m) * aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (elimCoeff p u u' t)) R

def WittVectorCardCondition : Prop := ∀ (Λ 𝒜 G B : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Fintype B] [DecidableEq B]
  (s g ρ l c' : ℕ) (M : GenFrRootJacData Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K), 0 < s → 2 * 2 ^ l ≤ p →
  100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  ∃ Q : idealMvPowerSeries K (fun _ : Fin s => 2 ^ l + 1), Q ≠ 0 ∧ Q ∈ submoduleDep p _ K 1 (s * (l + 4 * c' + 1) : ℕ) ∧ ∀ β,
    M.MvPolynomialElimCondition p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
      (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β 0 0 0 ∧
    (∀ e : Fin s → ℤ, (∃ i, ¬ (p : ℤ) ∣ e i) →
      M.MvPolynomialElimCondition p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
        (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 0
        (min (l + 4 * c' + ∑ i, (e i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)) ∧
    ∀ e : Fin s → ℤ, M.MvPolynomialElimCondition p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
      (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 1 ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)

end Arithmetic.WittVectorMethod.BlowupSubstitution
