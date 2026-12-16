import P.SiegelThetaBounds.MonodromyBounds.AckAbsOne
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H.G
open PureShimura PureShimura.H PureShimura.MonodromyBounds Matrix PureShimuraBounds.K
open SiegelModularVarieties.GaloisOrbitLemmas (Bd)
variable {s : Sc} {i j n : ℕ} {D : Dt}
def matrixInProof_7 (s : Sc) (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c, mulIdentity s c j ∧ P c
def mulIdentity_169 (D : Dt) := ValInvImpTheory.valuationLePow fun h : MatrixContainsSpecialLinearCondition => h D
def mulIdentity_491 (D : Dt) := ValInvImpTheory.valuationLePow fun h : LieLinearIndependentCondition => h D
def mulIdentity_331 (D : Dt) := ValInvImpTheory.valuationLePow fun h : H.ContainsSpecialLinearCardCondition => h D
def mulIdentityMatrix (D : Dt) := ValInvImpTheory.valuationLePow fun h : DifferentiableCondition => h D
def mulIdentityMatrix_2 (D : Dt) := ValInvImpTheory.valuationLePow fun h : FamSubmonoidCondition => h D
def mulIdentityMatrix_3 (n : ℕ) := ValInvImpTheory.valuationLePow fun h : SiegelModularVarieties.GaloisOrbitLemmas.LinearIndependentCondition_3 => h (Fin n × Fin n)
theorem existsIsUnitFactorial_2 (s : Sc) (K : ℝ) (a k : ℕ) [h : mulIdentity s (a + k) i] (e : K ≤ a := by push_cast; rfl) :
    matrixInProof_7 s i fun c => ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := ⟨_, h, starRingEndEqPadicAlgCl e k⟩
structure Z (s : Sc) (D : Dt) : Prop extends SizedSubringUnivDescPochhammerClass D s.R where
  kroneckerMapEqTrace : Bd s.R (isKillingDistinct D.L ℝ) ∧ Bd s.R (isKillingDistinct D.L ℝ)⁻¹
  toSubringInProof : Bd s.R (isKillingDistinct D.L ℂ) ∧ Bd s.R (isKillingDistinct D.L ℂ)⁻¹
  w : Bd s.R (spanInsert ((isKillingDistinct D.L ℤ).det • (isKillingDistinct D.L ℤ).adjugate))
  dt : mulIdentity s (isKillingDistinct D.L ℤ).det.natAbs 0
theorem Z.nonnegativeInProof (z : Z s D) : mulIdentity s D.n 0 := ⟨z.sz.1⟩
theorem t3Impl {a b c : ℕ} (p : a ≤ s.mvPolynomialInProof_3 j) (q : b ≤ s.mvPolynomialInProof_3 j) (r : c ≤ s.mvPolynomialInProof_3 j) : a + (b + c) ≤ s.mvPolynomialInProof_3 (j + 1) :=
  le_trans (by omega) (subgroupEquivEval s (3 * s.mvPolynomialInProof_3 j) _)
section
variable {X K : Type} [NormedField K] {w : X → ℝ → Prop} {m : X → ℝ} {M M' : X → FlipCondition n K}
variable (s w m) in
def MvPolynomialSubmatrixIdentity (j : ℕ) (M : X → FlipCondition n K) : Prop := ExpLieCondition w m (s.mvPolynomialInProof_3 j) M
theorem MvPolynomialSubmatrixIdentity.up (h : MvPolynomialSubmatrixIdentity s w m i M) (j : ℕ) (l : i ≤ j := by omega) : MvPolynomialSubmatrixIdentity s w m j M := ExpLieCondition.up h (s.up l)
theorem MvPolynomialSubmatrixIdentity.submatrixIdentity [mulIdentity s n 0] (h : MvPolynomialSubmatrixIdentity s w 1 i M) (k : MvPolynomialSubmatrixIdentity s w m j M') : MvPolynomialSubmatrixIdentity s w m (max i j + 1) fun x => M x * M' x :=
  (ExpLieCondition.submatrixIdentity h k).up (t3Impl (subgroupEquivEval s n _) s.up s.up)
theorem MvPolynomialSubmatrixIdentity.r [mulIdentity s n 0] (h : MvPolynomialSubmatrixIdentity s w m i M) (k : MvPolynomialSubmatrixIdentity s w 1 j M') : MvPolynomialSubmatrixIdentity s w m (max i j + 1) fun x => M x * M' x :=
  (ExpLieCondition.r h k).up (t3Impl (subgroupEquivEval s n _) s.up s.up)
theorem MvPolynomialSubmatrixIdentity.add (h : MvPolynomialSubmatrixIdentity s w m i M) (k : MvPolynomialSubmatrixIdentity s w m j M') : MvPolynomialSubmatrixIdentity s w m (max i j + 1) fun x => M x + M' x :=
  (ExpLieCondition.add h k).up (t3Impl (subgroupEquivEval s 2 _) s.up s.up)
theorem MvPolynomialSubmatrixIdentity.intermediateFieldGt (h : MvPolynomialSubmatrixIdentity s w m i M) (k : MvPolynomialSubmatrixIdentity s w m j M') : MvPolynomialSubmatrixIdentity s w m (max i j + 1) fun x => M x - M' x :=
  (ExpLieCondition.intermediateFieldGt h k).up (t3Impl (subgroupEquivEval s 2 _) s.up s.up)
theorem MvPolynomialSubmatrixIdentity.existsCharZeroIsAlgClosed (h : MvPolynomialSubmatrixIdentity s w m i M) : MvPolynomialSubmatrixIdentity s w m i fun x => -M x := ExpLieCondition.existsCharZeroIsAlgClosed h
theorem MvPolynomialSubmatrixIdentity.algebraicIndependentEqZero (h : MvPolynomialSubmatrixIdentity s w m i M) : MvPolynomialSubmatrixIdentity s w m i fun x => (M x)ᵀ := ExpLieCondition.algebraicIndependentEqZero h
theorem MvPolynomialSubmatrixIdentity.smul (h : MvPolynomialSubmatrixIdentity s w m i M) (r : K) (e : ‖r‖ ≤ (2 : ℕ) := by norm_num) : MvPolynomialSubmatrixIdentity s w m (i + 1) fun x => r • M x :=
  (ExpLieCondition.smul r e h).up (subgroupEquivEval s _ _)
theorem MvPolynomialSubmatrixIdentity.const {C : FlipCondition n K} (h : Bd s.R C) : MvPolynomialSubmatrixIdentity s w 1 0 fun _ => C := ExpLieCondition.const h
theorem MvPolynomialSubmatrixIdentity.ackMembership : MvPolynomialSubmatrixIdentity s w 1 0 fun _ => (1 : FlipCondition n K) := ExpLieCondition.ackMembership.up (Nat.zero_le _)
theorem MvPolynomialSubmatrixIdentity.existsArithmeticAbelianHeights (h : ∀ x B, w x B → Bd B (M x)) : MvPolynomialSubmatrixIdentity s w 1 0 M := (ExpLieCondition.existsArithmeticAbelianHeights h).up (subgroupEquivEval s 1 _)
theorem MvPolynomialSubmatrixIdentity.wt (h : ∀ x B, w x B → Bd (m x) (M x)) : MvPolynomialSubmatrixIdentity s w m 0 M := (ExpLieCondition.wt h).up (Nat.zero_le _)
theorem MvPolynomialSubmatrixIdentity.countableLeIntermediateField (z : Z s D) {v : X → MatrixMvPolynomialCondition D.n K} (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ s.R ∨ ‖v x‖ ≤ B) :
    MvPolynomialSubmatrixIdentity s w 1 3 fun x => ad D.L K (v x) :=
  have := z.nonnegativeInProof
  have r : (1 : ℝ) ≤ s.R := Nat.one_le_cast.2 (subgroupEquivEval s 1 0)
  (ExpLieCondition.countableLeIntermediateField z.sz s.R fun x B b p => (h x B b p).elim (·.trans (by nlinarith)) (·.trans (by nlinarith))).up
    (subgroupEquivEval s (D.n * (s.mvPolynomialInProof_3 0 * s.mvPolynomialInProof_3 0) + 1) 3)
end
end PureShimuraBounds.H.G
