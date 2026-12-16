import P.FixedDegreeWittMethod.WittCoordinateIdeals.Index

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def submoduleMvPolynomial_8 {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (𝔅 : Submodule K S) :
    Submodule K (MvPolynomial σ S) where
  carrier := {f | ∀ b, f.coeff b ∈ 𝔅}
  add_mem' ha hb b := by simpa using 𝔅.add_mem (ha b) (hb b)
  zero_mem' b := by simp
  smul_mem' a f hf b := by simpa using 𝔅.smul_mem a (hf b)

def matrixWittVector_5 (S ι κ : Type) [CommRing S] :
    Matrix ι κ (WittVector p (idealMvPowerSeries S fun _ : ι × κ => m + 1)) :=
  fun l k => aevalIdentity p (fun _ : ι × κ => m + 1) S (l, k)

def matrixWittVector_6 {R ι κ : Type} [CommRing R] [DecidableEq κ] (a : ι → ℕ) (k : κ)
    (ν : Matrix ι κ (WittVector p R)) : Matrix ι κ (WittVector p (idealMvPowerSeries R fun _ : ι => m + 1)) :=
  fun l k' => if k' = k then (a l : WittVector p _) + aevalIdentity p (fun _ : ι => m + 1) R l
    else WittVector.map C (ν l k')

end Defs

def PrimeCharPCondition_59 : Prop := PrimeCharPCondition_19 → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ d : ℕ)
  (K S ι κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ]
  [DecidableEq κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (x : Pt p ι S) (𝔅 : Submodule K S)
  (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → Q ∈ submoduleDep p _ K 1 d → SubmoduleCondition p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m →
    ∃ G : idealMvPowerSeries (idealMvPowerSeries S fun _ : ι × κ => m + 1) fun _ : ι => m + 1,
      (∀ ν : Matrix ι κ (WittVector p S), (filterInProof_3 p m x ν Q).coeff I =
        ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom)) ∧
      (∀ a : ι → ℕ, ev (idealMvPowerSeries S fun _ : ι × κ => m + 1) _
          (fun l => (a l : WittVector p (idealMvPowerSeries (idealMvPowerSeries S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
            aevalIdentity p _ _ l) G =
        (filterInProof_3 p m (Pt.map C (Pt.map C x)) (matrixWittVector_6 p m a k (matrixWittVector_5 p m S ι κ)) Q).coeff
          I) ∧
      (∀ γ, G.coeff γ ∉ submoduleMvPolynomial_8 𝔅 →
        2 * Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
          Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) ∧
      ∀ γ b, (G.coeff γ).coeff b ≠ 0 → asIdealEqP p 1 γ + asIdealEqP p 1 b ≤ d

def PrimeCharPCondition_43 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m B T : ℕ) (K R ι κ : Type) [Field K]
  [CharP K p] [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ] [DecidableEq κ]
  (Q : MatrixCoeffCarrier K (m + 1) ι) (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ)
  (I : ProjectiveVarietiesCondition fun _ : κ => m + 1), (∀ l, 1 ≤ a l ∧ a l ≤ B) → FilterAevalIdentityCondition_2 p m B T Q →
  (T + 1) * p ^ m ≤ mapDomainEqDegree p I k →
    ∀ c ∈ ((filterInProof_3 p m (Pt.map C x) (matrixWittVector_6 p m a k ν) Q).coeff I).support,
      p ^ m ≤ Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) c

def PrimeCharPCondition_62 : Prop := MvPolynomialTotalDegreeCondition_15 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ) (K ι : Type) [Field K]
  [CharP K p] [Fintype ι] (f : idealMvPowerSeries K fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ b ∈ f.support,
    2 * Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b < p ^ m ∧
      Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
    ∀ c ∈ (ev K _ (fun l => (a l : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)) + aevalIdentity p _ K l) f).support,
      p ^ m ≤ Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) c) →
  f = 0

def PrimeCharPCondition_65 : Prop := PrimeCharPCondition_62 → MvPolynomialTotalDegreeCondition_15 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ)
  (K A ι : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Fintype ι] (Z : Submodule K A)
  (G : idealMvPowerSeries A fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ γ, G.coeff γ ∉ Z →
    2 * Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
      Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) → ∀ c,
    (ev A _ (fun l => (a l : WittVector p (idealMvPowerSeries A fun _ : ι => m + 1)) + aevalIdentity p _ A l) G).coeff c ∉ Z →
      p ^ m ≤ Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) c) →
  ∀ γ, G.coeff γ ∈ Z

def PrimeCharPCondition_60 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ)
  (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (k : κ)
  (G : idealMvPowerSeries (idealMvPowerSeries S fun _ : ι × κ => m + 1) fun _ : ι => m + 1), (∀ l a, OfEquivEquivCondition p K (m + 1) w c (ν l a)) →
  (∀ γ, G.coeff γ ∈ submoduleMvPolynomial_8 𝔅) → (∀ γ b, (G.coeff γ).coeff b ≠ 0 → asIdealEqP p 1 γ + asIdealEqP p 1 b ≤ d) →
    ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) ∈
      𝔅 * submoduleInProof_17 p K (m + 1) w (c * d : ℕ)

end Arithmetic.FixedDegree
