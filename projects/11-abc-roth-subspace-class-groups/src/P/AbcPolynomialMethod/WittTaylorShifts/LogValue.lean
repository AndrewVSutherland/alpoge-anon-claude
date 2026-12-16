import P.AbcPolynomialMethod.WittTaylorShifts.CoordBlowupSubst

noncomputable section
namespace ExplicitBounds.SharpInequalityReduction
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

structure GenFrRootJacData_2 (Λ 𝒜 : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (s g ρ : ℕ)
    (G B : Type) where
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
  rel : ∀ β ≠ root,
    aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (P β) = 0 ∧
    gen (u β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv none (P β)) = 1 ∧
    gen (u' β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv (some (pos β)) (P β)) = 1
  jac : B → 𝒜
  genEqOne : jac root = 1
  genIdentity_5 : ∀ β ≠ root, jac β * gen (u' β) = -(jac (par β) * gen (u β))
  δ : MvPolynomial (Fin s) Λ
  ω : Fin (ρ + 1) → 𝒜
  hOneIdentity_2 : ω 0 = 1
  hIsUnitLeG : IsUnit (aeval (fun i => gen (fr root i)) δ) ∧ δ.totalDegree ≤ g
  table : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval (fun i => gen (fr root i)) δ * gen x * ω a =
      ∑ b, aeval (fun i => gen (fr root i)) (μ b) * ω b

namespace GenFrRootJacData_2
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}

def jacGen (M : GenFrRootJacData_2 Λ 𝒜 s g ρ G B) (β : B) : 𝒜 :=
  M.jac β * ∏ i, M.gen (M.fr β i)

end GenFrRootJacData_2

abbrev jacInProof_2 (s m : ℕ) := (Option (Fin s) × Fin (m + 1)) ⊕ Fin s

variable (p : ℕ) [Fact p.Prime]

def smoothTransitionLog {s m : ℕ} : jacInProof_2 s m → ℕ := Sum.elim (fun v => p ^ (v.2 : ℕ)) fun _ => 1

def logValueImpl {s m : ℕ} {A : Type} [CommRing A] (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) : jacInProof_2 s m → A :=
  Sum.elim (fun v => (v.1.elim u u').coeff v.2) t

variable (K : Type) [Field K] [CharP K p]

def GenFrRootJacData_2.MvPolynomialElimCondition {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}
    (M : GenFrRootJacData_2 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (l m D κ : ℕ)
    (Q : idealMvPowerSeries K fun _ : Fin s => m + 1) (β : B) (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ R : MvPolynomial (G ⊕ jacInProof_2 s m) K, PolynomialCondition (Sum.elim 1 0) D R ∧
    PolynomialCondition (Sum.elim 0 (smoothTransitionLog p)) κ R ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
      (u : WittVector p S) (u' : Fin s → WittVector p S) (t : Fin s → S),
      (∀ c, χ (algebraMap Λ 𝒜 c) =
        WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) →
      IsUnit (u.coeff 0) → (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, χ (M.gen (M.fr β i)) * WittVector.truncate (m + 1) u ^ (-e i).toNat =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i)) →
      u.coeff 0 ^ N * ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
        (χ (M.jacGen β)).coeff 0 ^ (l * p ^ m) *
          aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (logValueImpl p u u' t)) R

def WittVectorCardCondition : Prop :=
  ∀ (Λ 𝒜 G B : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Fintype B] [DecidableEq B]
    (s g ρ l c' : ℕ) (M : GenFrRootJacData_2 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K), 0 < s →
    2 * 2 ^ l ≤ p →
    100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
    ∃ Q : idealMvPowerSeries K (fun _ : Fin s => 2 ^ l + 1), Q ≠ 0 ∧ Q ∈ submoduleDep p _ K 1 (s * (l + 4 * c' + 1) : ℕ) ∧
      ∀ β,
        M.MvPolynomialElimCondition p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
          (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β 0 0 0 ∧
        (∀ e : Fin s → ℤ, (∃ i, ¬ (p : ℤ) ∣ e i) →
          M.MvPolynomialElimCondition p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
            (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 0
            (min (l + 4 * c' + ∑ i, (e i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') *
              p ^ 2 ^ l)) ∧
        ∀ e : Fin s → ℤ,
          M.MvPolynomialElimCondition p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
            (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 1
            ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)

def SubalgebraEndMvPolynomialCondition {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ)
    (q : mvPolynomialInProof_51 R s m) (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ subalgebraEnd_3 : MvPolynomial (jacInProof_2 s m) R, (∀ a, subalgebraEnd_3.coeff a ∈ V) ∧ PolynomialCondition (smoothTransitionLog p) κ subalgebraEnd_3 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A)
      (u : WittVector p A) (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) →
      IsUnit (u.coeff 0) → (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N *
          eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (logValueImpl p u u' t) subalgebraEnd_3

def SubmoduleCoeffCondition_3 : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvPolynomialInProof_51 R s m),
    (∀ b, q.coeff b ∈ V) → PolynomialCondition (elimInProof_12 p) W q → SubalgebraEndMvPolynomialCondition p K V (2 * W) q 0 0 0

def SubmoduleCoeffCondition_2 : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvPolynomialInProof_51 R s m),
    (∀ b, q.coeff b ∈ V) → PolynomialCondition (elimInProof_12 p) W q →
    ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
      PolynomialCondition (natCastNonneg p i₀) N (coordBlowupSubst p R m e i₀ q) →
      SubalgebraEndMvPolynomialCondition p K V (4 * W) q e 0 (min N W)

def SubmoduleCoeffCondition_4 : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvPolynomialInProof_51 R s m),
    (∀ b, q.coeff b ∈ V) → PolynomialCondition (elimInProof_12 p) W q → ∀ e : Fin s → ℤ,
      SubalgebraEndMvPolynomialCondition p K V (2 * W) q e 1 W

def CharPWittVectorCondition_3 : Prop :=
  ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
    x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 →
    (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
    ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
      ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def MvPolynomialPolynomialCondition_11 : Prop :=
  ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
    (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ),
    PolynomialCondition d N q → (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
    z i₀ ^ N * eval₂ f y q =
      eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
        ∏ v ∈ b.support, G v ^ b v)

def GenMvPolynomialCondition : Prop :=
  ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
    (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) →
    δ.totalDegree ≤ g → 0 < g →
    (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
      aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
    ∃ Φ : SpaceSubmoduleMonoParentData K R s ((ρ + 1) * g ^ s), ∀ D,
      Φ.space D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def CardConditionCondition_11 : Prop :=
  CardMvPolynomialCondition_14 p K → SubmoduleCoeffCondition_3 p K → SubmoduleCoeffCondition_2 p K → SubmoduleCoeffCondition_4 p K →
    GenMvPolynomialCondition K → WittVectorCardCondition p K

def ArithmeticSubmoduleMatrixCondition_14 : Prop := MvPolynomialPolynomialCondition_11 → SubmoduleCoeffCondition_3 p K

def ArithmeticSubmoduleMatrixCondition_9 : Prop := CharPWittVectorCondition_3 p → MvPolynomialPolynomialCondition_11 → SubmoduleCoeffCondition_2 p K

def ArithmeticSubmoduleMatrixCondition_7 : Prop := CharPWittVectorCondition_3 p → MvPolynomialPolynomialCondition_11 → SubmoduleCoeffCondition_4 p K

end ExplicitBounds.SharpInequalityReduction
