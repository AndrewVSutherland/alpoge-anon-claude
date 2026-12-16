module
public import P.DiophantineApplications.AbcStatementSettings.Hyperbolic
public import P.DiophantineApplications.AbcStatementSettings.CastSuccSucc

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement Arithmetic.AmpleCotangent.FilterCondition

def elimInr_30 {k n : ℕ} (j : Fin (k + 1)) : Fin (k + n + 1) := ⟨j, by omega⟩

def arithmeticInProof_291 {k n : ℕ} (i : Fin n) : Fin (k + n + 1) := ⟨k + 1 + i, by omega⟩

def valuationLtOne_7 {A : Type} {k n : ℕ} (ρ : Fin (k + 1) → A) (x : Fin n → A) : Fin (k + n + 1) → A := fun i =>
  if h : (i : ℕ) < k + 1 then ρ ⟨i, h⟩ else x ⟨i - (k + 1), by have := i.isLt; omega⟩

def mvPolynomialInProof_804 {k n : ℕ} (a : Fin (k + 2)) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  Fin.cases 0 (fun j => X (elimInr_30 j)) a

def univFilter_52 (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter fun p => p.1 < p.2

def mvPolynomialInProof_853 (k n : ℕ) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  (∏ j : Fin (k + 1), X (elimInr_30 j)) * (∏ p ∈ univFilter_52 k, (X (elimInr_30 p.1) - X (elimInr_30 p.2))) *
    ∏ i : Fin n, ∏ a : Fin (k + 2), (X (arithmeticInProof_291 i) - mvPolynomialInProof_804 a)

def univFilterCard (k n : ℕ) : ℕ := (k + 1) + (univFilter_52 k).card + n * (k + 2)

theorem mvPolynomialIsHomogeneous_46 (k n : ℕ) : (mvPolynomialInProof_853 k n).IsHomogeneous (univFilterCard k n) := by
  have hlinImpl : ∀ (i : Fin n) (a : Fin (k + 2)),
      (X (arithmeticInProof_291 i) - mvPolynomialInProof_804 a : MvPolynomial (Fin (k + n + 1)) ℤ).IsHomogeneous 1 := by
    intro i a
    refine (isHomogeneous_X _ _).sub ?_
    cases a using Fin.cases with
    | zero => exact isHomogeneous_zero _ _ _
    | succ j => exact isHomogeneous_X _ _
  have h1 := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 1))) (fun j => X (elimInr_30 j)) (fun _ => 1)
    (fun j _ => isHomogeneous_X (R := ℤ) (elimInr_30 (n := n) j))
  have h2 := IsHomogeneous.prod (univFilter_52 k) (fun p => (X (elimInr_30 p.1) - X (elimInr_30 p.2) :
    MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => 1) (fun p _ => (isHomogeneous_X _ _).sub (isHomogeneous_X _ _))
  have h3 := IsHomogeneous.prod (Finset.univ : Finset (Fin n)) (fun i => ∏ a : Fin (k + 2),
    (X (arithmeticInProof_291 i) - mvPolynomialInProof_804 a : MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => k + 2)
    (fun i _ => by
      simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) _ (fun _ => 1) (fun a _ => hlinImpl i a))
  have := (h1.mul h2).mul h3
  simpa [mvPolynomialInProof_853, univFilterCard, mul_comm] using this

def pairInProof_22 {k n : ℕ} (Q : PrimeWittVectorCondition (k + n)) {d : ℕ} (aevalEqPolynomial : Basis (Fin d) Q.K (Derivation ℚ Q.K Q.K))
    (hg : aeval Q.x (mvPolynomialInProof_853 k n) ≠ 0) : Pair where
  K := Q.K
  M := k + n
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  hIntermediateFieldEqTop := Q.hIntermediateFieldEqTop
  n := d
  aevalEqPolynomial := aevalEqPolynomial
  r := 1
  g := fun _ => mvPolynomialInProof_853 k n
  deg := fun _ => univFilterCard k n
  homogeneous := fun _ => mvPolynomialIsHomogeneous_46 k n
  proper := ⟨0, hg⟩

def IdealMvPolynomialCondition_82 : Prop :=
  ∀ (k n e : ℕ) (ε : ℝ), 0 < ε → ∀ P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ), P₀.IsPrime → X 0 - 1 ∈ P₀ →
    (∀ j, X j ∉ P₀) → (∀ j l, j ≠ l → X j - X l ∉ P₀) →
    ∃ (q : MvPolynomial (Fin (k + n + 1)) ℚ) (C : ℝ), q ∉ Ideal.map (rename (elimInr_30 (n := n))) P₀ ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
        (∀ G ∈ P₀, aeval ρ G = 0) → ∀ x : Fin n → L, aeval (valuationLtOne_7 ρ x) q ≠ 0 →
          ∑ i, logHeightAevalIdentity ρ (x i) ≤ normFinrank_2 (heightOneSpectrum_7 ρ ∪ ⋃ i, heightOneSpectrum_9 ρ (x i)) +
            ε * logHeight (valuationLtOne_7 ρ x) + log |(discr L : ℝ)| + e * C

end Arithmetic.SuperellipticCurves
