import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldLogFinrankCondition

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

section PairFilterLogUpdateCommData
variable (F : Type) [Field F] [NumberField F]
def indicatorIdentity_2 : ℕ := Nat.clog 2 (finrank ℚ F) + 2
def logInProof_4 : ℝ := Real.log (3 * finrankExp F) + cfInProof F
end PairFilterLogUpdateCommData

def valueImpl {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R :=
  ∑ J, (c J : R) * phaseInProof s ∅ J

structure NumberFieldLiftValueHouseData {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) :
    Prop where
  lift : ∀ x : 𝓞 F, ∃ c, valueImpl s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  isOpenMemTarget : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J,
      (x J : ℂ) * phaseInProof (fun i => φ (s i)) ∅ J = 0) →
    ∃ c, valueImpl s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ

def NumberFieldIndicatorIdentity_3 : Prop := ∀ (F : Type) [Field F] [NumberField F],
    ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * indicatorIdentity_2 F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * indicatorIdentity_2 F * logInProof_4 F)) ∧
  NumberFieldLiftValueHouseData s (10 ^ 5 * indicatorIdentity_2 F ^ 2 * logInProof_4 F)

def phaseInProof_6 {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R)
    (g : Matrix (CardCarrier_2 m r) (CardCarrier_2 m r) R) (I : CardCarrier_2 m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * phaseInProof s I'.1 J

def ExpCardCondition {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop :=
  ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B

structure NumberFieldMatrixUnitHouseData {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ)
    (ℓ H E : ℝ) where
  g : Matrix (CardCarrier_2 m r) (CardCarrier_2 m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card ≤ I.1.card
  rank : CardCarrier_2 m r → ℕ
  rank_inj : Function.Injective rank
  step : CardCarrier_2 m r → 𝓞 F
  finsuppDistinct : ∀ I, step I ≠ 0 ∧ house ((step I : 𝓞 F) : F) ≤ Real.exp H
  wt : CardCarrier_2 m r → ℝ
  eNNRealLeMul : ∀ I, |wt I| ≤ H
  shift : ∀ I (N : ℤ), ∃ c, valueImpl s c = 0 ∧ phaseInProof_6 s g I c = N * step I ∧
      (∀ I', rank I < rank I' → phaseInProof_6 s g I' c = 0) ∧
    ExpCardCondition ℓ c (|(N : ℝ)| * Real.exp (wt I) + Real.exp H)
  total : ∑ I, ((m : ℝ) - I.1.card) * (wt I - ℓ * I.1.card) ≤ E

structure NumberFieldRLeIndicatorIdentityData (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * indicatorIdentity_2 F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  normLeHeight : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  lift : ∀ x : 𝓞 F, ∃ c, valueImpl s c = x ∧ ExpCardCondition ℓ c (Real.exp T * house (x : F) + Real.exp H)
  flag : ∀ m, m ≤ n → NumberFieldMatrixUnitHouseData s m ℓ H (n ^ 5 * logInProof_4 F + T)

def indicatorIdentityLog (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * indicatorIdentity_2 F ^ 2 * (logInProof_4 F + Real.log (K + 1))
def indicatorIdentity_3 (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * indicatorIdentity_2 F) ^ (n + 3)

def NumberFieldIndicatorIdentity : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (NumberFieldRLeIndicatorIdentityData F n K (indicatorIdentityLog F n K) (indicatorIdentity_3 F n))

end Arithmetic.AllDegreesForm
