module
public import P.EffectiveHeightBounds.FormHeights.InfiniteNorm

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure EvenAevalIdentityValuationData (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

def EvenAevalIdentityValuationData.RegularImpl (A : EvenAevalIdentityValuationData K n) : Prop :=
  (∀ w, (A.inf w).det ≠ 0) ∧ ∀ v ∈ A.T, (A.fin v).det ≠ 0

def EvenAevalIdentityValuationData.infMatrix {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) : EvenAevalIdentityValuationData K n where
  T := T
  inf w := Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j
  fin v := Matrix.of fun i j => L (submoduleZMod_2 v i) j

def IsIntegralHouseCondition {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁

def logDiscr_5 (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|

def idealAbsNorm_2 (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def weierstrassPIdentity (A : EvenAevalIdentityValuationData K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ idealAbsNorm_2 v ^ (-(a v i : ℤ))}

def infinitePlaceExp (A : EvenAevalIdentityValuationData K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)

def infinitePlaceMult_3 (A : EvenAevalIdentityValuationData K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v)

def maximalIdealMembership (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

def LinearIndependentLamCondition (A : EvenAevalIdentityValuationData K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ weierstrassPIdentity A a ∧ lam k = infinitePlaceExp A b (x k) ∧
    ∀ z ∈ weierstrassPIdentity A a, z ∉ maximalIdealMembership x k.val → lam k ≤ infinitePlaceExp A b z

def castLEInProof (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)

abbrev cardInProof_27 (n s : ℕ) := {I : Finset (Fin n) // I.card = s}

def cardInProof_11 (n s : ℕ) : cardInProof_27 n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

def cardOrderEmbOfFin (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((cardInProof_11 n s).symm I).1.orderEmbOfFin ((cardInProof_11 n s).symm I).2

def matrixInProof_120 {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (cardOrderEmbOfFin n s I) (cardOrderEmbOfFin n s J)).det

def dimInProof_4 {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (cardOrderEmbOfFin n s I a)).det

def finrankInProof_2 (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)

def affineHeightDim (U : Submodule K (Fin n → K)) : ℝ := affineHeight (dimInProof_4 (finrankInProof_2 U))

def dimInProof_6 {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  dimInProof_4 fun a => L (J a)

def submoduleInProof_107 {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) where
  carrier := {vMembership_5 | ∀ J : Fin k → Fin R, dimInProof_6 L J ⬝ᵥ om = 0 → dimInProof_6 L J ⬝ᵥ vMembership_5 = 0}
  add_mem' := by
    intro p q hp hq J hJImpl
    simp [dotProduct_add, hp J hJImpl, hq J hJImpl]
  zero_mem' := by
    intro J _
    simp
  smul_mem' := by
    intro t p hp J hJImpl
    simp [dotProduct_smul, hp J hJImpl]

def ProjectiveVarietiesGeneralTypeCase {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ submoduleInProof_107 L (dimInProof_4 (finrankInProof_2 T)) = Submodule.span K {dimInProof_4 (finrankInProof_2 T)}

end Arithmetic.Roth.Subspace
