import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsRat

namespace ChartsAndUniformization

open Matrix MvPolynomial ThetaCharacteristics.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev ZmultiplesCarrier (n : Type) : Type := (n → ℚ) × (n → ℚ)

def subIsSymm (a b : ZmultiplesCarrier n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def submoduleInProof_19 (n : Type) : AddSubgroup (ZmultiplesCarrier n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def natDegreeEqEval {m : ℕ} (b : toLexInProof n m) : ZmultiplesCarrier n := (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def existsEncArr (a : ZmultiplesCarrier n) : V n := (fun i => a.1 i, fun i => a.2 i)

structure EvenSubmoduleCardZmultiplesData (r : ℕ) (e : ℚ → k) (θ : ZmultiplesCarrier n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  mapsToIdentity : ∀ a, ∀ l ∈ submoduleInProof_19 n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + subIsSymm a l) * θ a
  prodLeSum : ∃ c : toLexInProof n r → ℚ, ∀ a : Fin (2 * r) → ZmultiplesCarrier n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + subIsSymm (natDegreeEqEval b) (∑ j, a j)) * ∏ i, θ (a i + natDegreeEqEval b)

def ElimCondition (r : ℕ) (θ : ZmultiplesCarrier n → k) : Prop := ∀ a, ∃ b, r • b ∈ submoduleInProof_19 n ∧ θ (a + b) ≠ 0

def subIffIdeal (m : ℕ) (e : ℚ → k) (θ : ZmultiplesCarrier n → k) (a : ZmultiplesCarrier n) (b : toLexInProof n m) : k :=
  e (subIsSymm (natDegreeEqEval b) (m • a)) * θ (m • a + natDegreeEqEval b)

end ChartsAndUniformization
