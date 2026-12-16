import P.TranscendenceValuations.ProjectiveLineMaps.EvalEvalBivariate
import P.TranscendenceValuations.ProjectiveLineMaps.LogMax

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics
open Polynomial NumberField Height Module
open Polynomial.Bivariate (swap)

abbrev AlgebraicNumbersImpl : Type := AlgebraicClosure ℚ

section Curves
variable {L : Type} [Field L]

def ev (G : L[X][X]) (z : L × L) : L := evalEval z.1 z.2 G

def submoduleInProof_219 (L : Type) [Field L] (p q : ℕ) : Submodule L (L × L → L) :=
  Submodule.span L (ev '' (box p q : Set L[X][X]))

def finrankLeMinpoly {Pt : Type} (V : Submodule L (Pt → L)) (Z : Finset Pt) : ℕ :=
  finrank L (V.map (LinearMap.funLeft L L (Subtype.val : Z → Pt)))

def ringHomBound (G : L[X][X]) (x : L) : L[X] := G.map (evalRingHom x)

open Classical in
def pts (G : L[X][X]) (x : L) : Finset L := (ringHomBound G x).roots.toFinset

def MatrixTranslateIsSymmPhaseCases (O₁ O₂ : L[X][X]) (x x' : L) : Prop := ∃ y ∈ pts O₁ x, x' ∈ pts (swap O₂) y

def FullImpl (O₁ O₂ : L[X][X]) (x : L) : Prop :=
  (pts O₁ x).card = natDegreeInProof_2 O₁ ∧ ∀ y ∈ pts O₁ x, (pts (swap O₂) y).card = mvPolynomialLeOne O₂

def primrecGtUnpair_2 (O₁ O₂ : L[X][X]) (x : L) : L :=
  ((natDegreeInProof_2 O₁ * mvPolynomialLeOne O₂ : ℕ) : L) * x - ∑ y ∈ pts O₁ x, ∑ x' ∈ pts (swap O₂) y, x'

def DisjointSubgroupEquivCondition (G : L[X][X]) (n : ℕ) : L → Prop :=
  Nat.rec (motive := fun _ => L → Prop) (fun _ => True)
    (fun _ ih v => (ringHomBound G v).Splits ∧ (ringHomBound (swap G) v).Splits ∧ (∀ r ∈ pts G v, ih r) ∧ ∀ r ∈ pts (swap G) v, ih r) n

theorem indepCondition_4 (G : L[X][X]) (v : L) : DisjointSubgroupEquivCondition G 0 v := trivial

theorem addIffSplits (G : L[X][X]) (n : ℕ) (v : L) : DisjointSubgroupEquivCondition G (n + 1) v ↔ (ringHomBound G v).Splits ∧ (ringHomBound (swap G) v).Splits ∧
    (∀ r ∈ pts G v, DisjointSubgroupEquivCondition G n r) ∧ ∀ r ∈ pts (swap G) v, DisjointSubgroupEquivCondition G n r := Iff.rfl

def polynomialMvPolynomial_2 {r : ℕ} (v : AbsoluteValue L ℝ) (M : Matrix (Fin r) (Fin r) L) : ℝ :=
  ∑ i, Real.log (⨆ l, v (M i l)) - Real.log (v M.det)

end Curves

section primeAlgebraicNumbers
variable {K L : Type} [Field K] [Field L] [NumberField L]

structure SrcSubMembershipConstSrcData (s s' : K →+* L) (p₀ : ℕ) where
  S : Finset (FinitePlace L)
  p : FinitePlace L → ℕ
  prime : ∀ w ∈ S, (p w).Prime
  factorialBound : ∀ w ∈ S, p₀ < p w
  small : ∀ w ∈ S, w ((p w : ℕ) : L) < 1
  law : ∀ w ∈ S, ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

variable {s s' : K →+* L} {p₀ : ℕ}

def SrcSubMembershipConstSrcData.submatrixIdentity (Λ : SrcSubMembershipConstSrcData s s' p₀) (w : FinitePlace L) : ℝ := -Real.log (w ((Λ.p w : ℕ) : L))

def SrcSubMembershipConstSrcData.wt (Λ : SrcSubMembershipConstSrcData s s' p₀) : ℝ := ∑ w ∈ Λ.S, Λ.submatrixIdentity w

def SrcSubMembershipConstSrcData.distIdentity_32 (Λ : SrcSubMembershipConstSrcData s s' p₀) (D : ℕ) (c c' : FinitePlace L → L) : ℝ :=
  ∑ w ∈ Λ.S, logMax_2 D w (Λ.p w) ![c w, 1] ![c' w, 1]

structure NumberFieldFinitePlaceSetupData (K L : Type) [Field K] [Field L] [NumberField L] where
  a : FinitePlace L → K
  c : FinitePlace L → K
  ne : ∀ w, c w ≠ 0

def NumberFieldFinitePlaceSetupData.u (τ : NumberFieldFinitePlaceSetupData K L) (s : K →+* L) (x : L) : FinitePlace L → L := fun w => (x - s (τ.a w)) / s (τ.c w)

def SecNilIsNilpotentSecData (σ σ' : K →+* AlgebraicNumbersImpl) (p₀ : ℕ) (θ : ℝ) : Prop :=
  ∀ Y : Finset AlgebraicNumbersImpl, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* AlgebraicNumbersImpl) (s s' : K →+* L),
    j.comp s = σ ∧ j.comp s' = σ' ∧ (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : SrcSubMembershipConstSrcData s s' p₀, θ * finrank ℚ L ≤ Λ.wt

def TruncCarrier (U : ℝ) (n : ℕ) (A : Set L) : Prop :=
  ∃ g : Fin (n ^ 2) → L[X], Submodule.span L (Set.range g) = degreeLT L (n ^ 2) ∧
    ∀ x ∈ A, logHeight (fun a => (g a).eval x) ≤ 2 * n * U

end primeAlgebraicNumbers

structure IdealIndRenameBindData where
  (D Q s₀ m j₀ M M' T s₁ j₁ E N p₀ : ℕ)
  hD : 1 ≤ D
  hQ : 1 ≤ Q
  hm : s₀ ^ 2 = m + 1
  hMBound : 3 ≤ m
  hMulLeAdd : 8 * j₀ * D ≤ m + 1
  hMulStrictBound : 64 * Q * s₀ < j₀
  hM : 6 * (m + 1) + 1 ≤ M
  hM' : 5760 * m ^ 2 * Q * D ≤ M'
  hT : 3456 * M' * m ^ 4 ≤ T
  hj₁ : 4 * T * j₁ * D ≤ s₁ ^ 2
  hMulStrictBound_2 : 32 * T * Q * s₁ < j₁
  hs₁ : 2 * (m + 1) ≤ s₁
  hE : 60 * m ^ 3 * (44 * m ^ 4 * M ^ 2) * s₁ ≤ E
  hN : 4096 * m ^ 2 * M' * (3 * m ^ 2 * (16 * m ^ 4 * M * E + 8 * m ^ 2 * s₁ ^ 2 + 8 * m ^ 3)) ≤ N
  hp : 4 * m * s₁ ^ 2 + 2 ≤ p₀

namespace IdealIndRenameBindData
variable (P : IdealIndRenameBindData)
def ValuationMvPolynomialCondition : ℕ := 44 * P.m ^ 4 * P.M ^ 2
def oneLeMulOfOneLeOfOneLe : ℕ := 16 * P.m ^ 4 * P.M * P.E + 8 * P.m ^ 2 * P.s₁ ^ 2 + 8 * P.m ^ 3
def fail : ℕ := 3 * P.m ^ 2 * P.oneLeMulOfOneLeOfOneLe
def evalGtIdentity : ℝ := P.M / (P.M - 1)
end IdealIndRenameBindData

section Setup
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

structure NumberFieldCloseLogHeightSetupData (L : Type) [Field L] [NumberField L] (P : IdealIndRenameBindData) (U : ℝ) where
  hh : L → ℝ
  nonneg : ∀ x, 0 ≤ hh x
  close : ∀ x, |hh x - logHeight₁ x| ≤ U
  B₀ : L[X]
  B₁ : L[X]
  eReal_5 : B₀.natDegree ≤ P.E
  logInProof_16 : B₁.natDegree ≤ P.E
  hValueNeZero_3 : B₁ ≠ 0
  hMulNeZero : ∀ c : L, B₀ - C c * B₁ ≠ 0
  mul : ∀ x, B₁.eval x ≠ 0 → hh (B₀.eval x / B₁.eval x) = P.E * hh x
  hTruncCarrierBound_2 : TruncCarrier U P.s₀ {x | P.s₀ * hh x ≤ U}
  hTruncCarrierBound : TruncCarrier U P.s₁ {x | P.s₁ * hh x ≤ U}

def NumberFieldCloseLogHeightSetupData.SignIdentityWittVectorCondition {P : IdealIndRenameBindData} {U : ℝ} (A : NumberFieldCloseLogHeightSetupData L P U) (s : K →+* L) (X : Finset K) (t : K → K) : Prop :=
  ∀ x ∈ X, A.B₁.eval (s x) ≠ 0 ∧ s (t x) = A.B₀.eval (s x) / A.B₁.eval (s x) ∧ P.E * P.s₀ * A.hh (s x) ≤ U

structure IndepCondition (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] where
  P : IdealIndRenameBindData
  U : ℝ
  s : K →+* L
  s' : K →+* L
  Λ : SrcSubMembershipConstSrcData s s' P.p₀
  A : NumberFieldCloseLogHeightSetupData L P U
  A' : NumberFieldCloseLogHeightSetupData L P U
  X : Finset K
  t : K → K
  hD : finrank ℚ K ^ 2 ≤ P.D
  hU : (finrank ℚ L : ℝ) ≤ U
  hwt : U ≤ P.Q * Λ.wt
  hX : P.m + 1 ≤ X.card
  completionIdentityGt : A.SignIdentityWittVectorCondition s X t
  fits' : A'.SignIdentityWittVectorCondition s' X t

namespace IndepCondition
variable (S : IndepCondition K L)

def ringHomEqSupport (x : K) : L × L := (S.s x, S.s' x)

def equivPerm_2 (τ : NumberFieldFinitePlaceSetupData K L) (z : L × L) : ℝ := S.Λ.distIdentity_32 S.P.D (τ.u S.s z.1) (τ.u S.s' z.2)

def distIdentity_63 (τ : NumberFieldFinitePlaceSetupData K L) (x x' : L) : ℝ := S.Λ.distIdentity_32 S.P.D (τ.u S.s x) (τ.u S.s x')

open Classical in
def on (G : L[X][X]) : Finset K := S.X.filter fun x => ev G (S.ringHomEqSupport x) = 0

open Classical in
def CardFilterCondition (τ : NumberFieldFinitePlaceSetupData K L) (A : Finset K) : Prop :=
  A ⊆ S.X ∧ A.card = S.P.m + 1 ∧
    ∀ w ∈ S.Λ.S, ∀ c : L, 2 * (A.filter fun a => subMemSubmodule w ![τ.u S.s (S.s a) w, 1] ![c, 1] < 1).card ≤ A.card

def FinitePlaceDistIdentityCondition (τ : NumberFieldFinitePlaceSetupData K L) : Prop :=
  ∀ (c : FinitePlace L → L) (T : Finset L),
    (∀ x ∈ T, S.P.s₀ * S.A.hh x ≤ S.U ∧ 8 * S.Λ.distIdentity_32 S.P.D (τ.u S.s x) c ≤ S.Λ.wt) → T.card ≤ S.P.m

def EvalCondition (intermediateFieldInProof : L[X][X]) : Prop :=
  intermediateFieldInProof ≠ 0 ∧ intermediateFieldInProof ∈ box S.P.m S.P.m ∧ ∀ x ∈ S.X, ev intermediateFieldInProof (S.ringHomEqSupport x) = 0 ∧ ev intermediateFieldInProof (S.ringHomEqSupport (S.t x)) = 0

def MatrixIndepConditionFilterPrimesData (intermediateFieldInProof : L[X][X]) : Prop :=
  S.EvalCondition intermediateFieldInProof ∧ ∀ x ∈ S.X, DisjointSubgroupEquivCondition intermediateFieldInProof (2 * S.P.m + 2) (S.s x) ∧ DisjointSubgroupEquivCondition intermediateFieldInProof (2 * S.P.m + 2) (S.s' x)

def SubmoduleIntermediateFieldCondition (intermediateFieldInProof submoduleInProof : L[X][X]) : Prop := IrreducibleSubmoduleCondition S.P.m submoduleInProof ∧ submoduleInProof ∣ intermediateFieldInProof ∧ S.P.N < (S.on submoduleInProof).card

def SubringMapsCondition (ρ : ℝ) (z : L × L) : Prop :=
  S.P.E * S.A'.hh z.2 ≤ ρ * S.P.evalGtIdentity * (S.P.E * S.A.hh z.1) + 2 * S.P.ValuationMvPolynomialCondition * S.U ∧
    S.P.E * S.A.hh z.1 ≤ ρ⁻¹ * S.P.evalGtIdentity * (S.P.E * S.A'.hh z.2) + 2 * S.P.ValuationMvPolynomialCondition * S.U

def IdealInrBoundCondition_2 (submoduleInProof : L[X][X]) (ρ : ℝ) : Prop :=
  1 ≤ S.P.m * ρ ∧ ρ ≤ S.P.m ∧ ∃ matrixInProof_7 : Finset (L × L), matrixInProof_7.card ≤ 8 * S.P.m ^ 4 * S.P.M * S.P.E ∧
    ∀ z, ev submoduleInProof z = 0 → z ∉ matrixInProof_7 → S.SubringMapsCondition ρ z

def SubmoduleTopMatrixConditionFixData (intermediateFieldInProof O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) : Prop :=
  S.MatrixIndepConditionFilterPrimesData intermediateFieldInProof ∧ S.SubmoduleIntermediateFieldCondition intermediateFieldInProof O₁ ∧ S.SubmoduleIntermediateFieldCondition intermediateFieldInProof O₂ ∧ S.IdealInrBoundCondition_2 O₁ ρ₁ ∧ S.IdealInrBoundCondition_2 O₂ ρ₂ ∧ ρ₁ ≤ ρ₂ ∧
    mvPolynomialLeOne O₁ * natDegreeInProof_2 O₂ ≤ natDegreeInProof_2 O₁ * mvPolynomialLeOne O₂ ∧ ¬ (mvPolynomialLeOne O₂ = 1 ∧ Associated O₁ O₂)

def EquivPermCondition_10 (τ₁ τ₂ : NumberFieldFinitePlaceSetupData K L) (ρ : ℝ) (z : L × L) : Prop :=
  S.SubringMapsCondition ρ z ∧ (S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U →
    S.P.T * S.equivPerm_2 τ₁ z ≤ S.Λ.wt ∧ S.P.T * S.equivPerm_2 τ₂ z ≤ S.Λ.wt)

def inlInProof_9 (O₁ O₂ : L[X][X]) (τ : NumberFieldFinitePlaceSetupData K L) (x : L) (submoduleResidueField : Finset L) : Prop :=
  (∀ v, v ∈ submoduleResidueField ↔ Relation.ReflTransGen (MatrixTranslateIsSymmPhaseCases O₁ O₂) x v) ∧ submoduleResidueField.card ≤ S.P.m ∧
    ∀ v ∈ submoduleResidueField, FullImpl O₁ O₂ v ∧ (∃ v', MatrixTranslateIsSymmPhaseCases O₁ O₂ v v' ∧ v' ≠ v) ∧ S.P.T * S.distIdentity_63 τ x v ≤ 2 * S.P.m * S.Λ.wt

end IndepCondition
end Setup
end ProjectiveLineDynamics
