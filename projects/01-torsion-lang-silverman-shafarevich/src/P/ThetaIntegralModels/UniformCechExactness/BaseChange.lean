module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial

variable {ι : Type*} {B : Type*} [CommRing B]

abbrev addMonoidAlgebra_2 (ι : Type*) (B : Type*) [CommRing B] := AddMonoidAlgebra B (ι → ℤ)

def toFunMapZero (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def mvPolynomialInProof_123 (ι : Type*) (B : Type*) [CommRing B] : MvPolynomial ι B →+* addMonoidAlgebra_2 ι B :=
  AddMonoidAlgebra.mapDomainRingHom B (toFunMapZero ι)

def RenamingDisjointCondition (J : Finset ι) (f : addMonoidAlgebra_2 ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∀ i ∉ J, 0 ≤ a i

def CoeffSupportCondition_2 [Fintype ι] (m : ℤ) (f : addMonoidAlgebra_2 ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∑ i, a i = m

structure CardEqCardRenamingZIdentityVertex {κ : Type*} (n : ℕ) (c : Finset ι → κ → addMonoidAlgebra_2 ι B) : Prop where
  card_eq : ∀ J, c J ≠ 0 → J.card = n
  renamingZIdentity : ∀ J l, RenamingDisjointCondition J (c J l)

def VertexCondition [Fintype ι] {κ : Type*} (μ : κ → ℤ)
    (c : Finset ι → κ → addMonoidAlgebra_2 ι B) : Prop :=
  ∀ J l, CoeffSupportCondition_2 (μ l) (c J l)

def filterCard_2 [LinearOrder ι] {M : Type*} [AddCommGroup M] (c : Finset ι → M) (J : Finset ι) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • c (J.erase j)

structure RankTwistDiffVertexData (ι : Type*) (B : Type*) [CommRing B] where
  rank : ℕ → ℕ
  twist : (j : ℕ) → Fin (rank j) → ℤ
  diff : (j : ℕ) → Matrix (Fin (rank j)) (Fin (rank (j + 1))) (MvPolynomial ι B)
  homogeneous : ∀ j k l, diff j k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = twist (j + 1) l - twist j k ∧ (diff j k l).IsHomogeneous n
  diff_mul_diff : ∀ j, diff j * diff (j + 1) = 0

namespace RankTwistDiffVertexData

variable (C : RankTwistDiffVertexData ι B)

def rankInProof_2 (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → addMonoidAlgebra_2 ι B) :
    Finset ι → Fin (C.rank j) → addMonoidAlgebra_2 ι B :=
  fun J => ((C.diff j).map (mvPolynomialInProof_123 ι B)).mulVec (c J)

def rankInProof (j : ℕ) (m : ℤ) : Fin (C.rank j) → ℤ := fun l => m - C.twist j l

def iteratedPreimage (j : ℕ) (d : ℤ) : Submodule B (Fin (C.rank j) → MvPolynomial ι B) :=
  Submodule.pi Set.univ fun l =>
    if 0 ≤ d - C.twist j l then homogeneousSubmodule ι B (d - C.twist j l).toNat else ⊥

def baseChangeImpl {B' : Type*} [CommRing B'] (φ : B →+* B') : RankTwistDiffVertexData ι B' where
  rank := C.rank
  twist := C.twist
  diff j := (C.diff j).map (MvPolynomial.map φ)
  homogeneous j k l h := by
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l (fun h0 => h (by simp [h0]))
    exact ⟨n, hn, hh.map φ⟩
  diff_mul_diff j := by
    rw [← Matrix.map_mul, C.diff_mul_diff, Matrix.map_zero _ (map_zero _)]

def IteratedPreimageDiffCondition (j : ℕ) (d₀ : ℤ) : Prop :=
  ∀ d, d₀ ≤ d → ∀ v ∈ C.iteratedPreimage (j + 1) d, (C.diff j).mulVec v = 0 →
    ∃ u, (C.diff (j + 1)).mulVec u = v

abbrev submoduleIdentity (d : ℤ) : Type _ :=
  C.iteratedPreimage 0 d ⧸ (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
    (C.iteratedPreimage 0 d).subtype

variable [Fintype ι] [LinearOrder ι]

def RankFilterCardCondition (q n : ℕ) (m : ℤ) : Prop :=
  ∀ (c : Finset ι → Fin (C.rank q) → addMonoidAlgebra_2 ι B)
    (e : Finset ι → Fin (C.rank (q + 1)) → addMonoidAlgebra_2 ι B),
    CardEqCardRenamingZIdentityVertex n c → VertexCondition (C.rankInProof q m) c → CardEqCardRenamingZIdentityVertex (n + 1) e →
      filterCard_2 c = C.rankInProof_2 q e →
      ∃ (b : Finset ι → Fin (C.rank q) → addMonoidAlgebra_2 ι B)
        (f : Finset ι → Fin (C.rank (q + 1)) → addMonoidAlgebra_2 ι B),
        CardEqCardRenamingZIdentityVertex (n - 1) b ∧ VertexCondition (C.rankInProof q m) b ∧
        CardEqCardRenamingZIdentityVertex n f ∧ VertexCondition (C.rankInProof (q + 1) m) f ∧
        c = filterCard_2 b + C.rankInProof_2 q f

end RankTwistDiffVertexData

open Classical in
def vertexInProof (i₀ : ι) (a : ι → ℤ) : ι :=
  if h : ∃ i, 0 ≤ a i then h.choose else i₀

def addMonoidAlgebraOfCoeff [Fintype ι] [LinearOrder ι] {κ : Type*} (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → addMonoidAlgebra_2 ι B) : Finset ι → κ → addMonoidAlgebra_2 ι B :=
  fun K l => AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset (Finset.univ.biUnion fun i => (c (insert i K) l).coeff.support)
      (fun a => if vertex a ∈ K then 0 else
        (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a)
      (by
        intro a ha
        by_cases hvImpl : vertex a ∈ K
        · simp [hvImpl] at ha
        · simp only [hvImpl, ↓reduceIte] at ha
          exact Finset.mem_biUnion.2 ⟨vertex a, Finset.mem_univ _,
            Finsupp.mem_support_iff.2 fun h0 => ha (by simp [h0])⟩)

end Arithmetic.AbelianHeights.UniformCechExactness
