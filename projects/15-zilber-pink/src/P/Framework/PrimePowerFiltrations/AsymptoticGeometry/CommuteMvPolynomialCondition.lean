module

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {S : Set (X × X)} {n n' x x' y z : X}

theorem leAntisymmMatrixNonpos (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ conePairing z n) (h₂ : 0 ≤ conePairing z n') : IdealIndRenameBindData n n' z :=
  le_antisymm (matrixNonpos_2 h z) (add_nonneg h₁ h₂)
theorem matrixNonneg_5 (h₁ : 0 ≤ conePairing z x) (h₂ : 0 ≤ conePairing z y) : 0 ≤ conePairing z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (matrixBound z x y)
def AtTopCondition_3 (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, IdealIndRenameBindData q.1 q.2 z
def AlgebraMapCondition_3 (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ AtTopCondition_3 S x ∧ AtTopCondition_3 S x' ∧ ∀ z, AtTopCondition_3 S z → IdealIndRenameBindData x x' z}
structure CommuteMvPolynomialCondition (S : Set (X × X)) : Prop where
  topInProof : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  comapBound : ∀ q ∈ S, AtTopCondition_3 S q.1 ∧ AtTopCondition_3 S q.2

theorem AlgebraMapCondition_3.comapBoundZeroLeOneLe (hx : x ∈ AlgebraMapCondition_3 S) : AtTopCondition_3 S x :=
  hx.choose_spec.2.1
theorem AlgebraMapCondition_3.matrixBound (hx : x ∈ AlgebraMapCondition_3 S) (hy : AtTopCondition_3 S y) (hz : AtTopCondition_3 S z) :
    conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  rw [boxMidIdentityEq, IdealIndRenameBindData.matrixBound h (hp y hy) (hp z hz), add_comm]
theorem AlgebraMapCondition_3.elimInProof (hx : x ∈ AlgebraMapCondition_3 S) (hy : AtTopCondition_3 S y) (hz : AtTopCondition_3 S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  simpa only [boxMidIdentityEq] using (IdealIndRenameBindData.elimInProof h (hp z hz) (hp y hy)).symm
namespace CommuteMvPolynomialCondition
variable (h : CommuteMvPolynomialCondition S)
include h
theorem zModIff (hn : (n, n') ∈ S) : n ∈ AlgebraMapCondition_3 S :=
  ⟨n', h.topInProof _ hn, (h.comapBound _ hn).1, (h.comapBound _ hn).2, fun _ hz => hz _ hn⟩
theorem boxTop (hx : AtTopCondition_3 S x) (hy : AtTopCondition_3 S y) : AtTopCondition_3 S (x ⊞₂ y) :=
  fun q hq => IdealIndRenameBindData.box (h.topInProof q hq) (hx q hq) (hy q hq)
theorem evalIffSmul_5 : SmulBoxMatrixInfixlData (AlgebraMapCondition_3 S) :=
  ⟨⟨0, boxEqTop 0, fun _ _ => evalIff_2 _ _, fun _ _ => evalIff_2 _ _, fun _ _ => by simp [IdealIndRenameBindData]⟩,
    fun a x ⟨x', e, hk, hk', hp⟩ => ⟨a • x', valueEqZero_12 e a, fun q hq => (hk q hq).smul a,
      fun q hq => (hk' q hq).smul a, fun z hz => (hp z hz).stepCondition a⟩,
    fun x ⟨x', e, hk, hk', hp⟩ y ⟨y', f, hl, hl', hq⟩ =>
      let ⟨o, p⟩ := matrixIdentityHnEq f e (hq x hk) (hq x' hk')
      ⟨x' ⊞₂ y', o, h.boxTop hk hl, h.boxTop hk' hl', fun z hz => p z (hq z hz) (hp z hz)⟩,
    fun x hx y hy z hz => AlgebraMapCondition_3.matrixBound hx (AlgebraMapCondition_3.comapBoundZeroLeOneLe hy) (AlgebraMapCondition_3.comapBoundZeroLeOneLe hz)⟩
theorem matrixIdentity_363 (hz : AtTopCondition_3 S z) : ResidueGeometry.SmulBoxSpanDisjointUnionRightData {x | x ∈ AlgebraMapCondition_3 S ∧ conePairing z x = 0} :=
  ⟨⟨h.evalIffSmul_5.zero, matrixEqZero z⟩,
    fun a x ⟨hx, e⟩ => ⟨h.evalIffSmul_5.smul a x hx, by simp [matrixIdentity_2, e]⟩,
    fun x ⟨hx, e⟩ y ⟨hy, f⟩ => ⟨h.evalIffSmul_5.box x hx y hy, by
      simp [AlgebraMapCondition_3.matrixBound hx (AlgebraMapCondition_3.comapBoundZeroLeOneLe hy) hz, e, f]⟩⟩
end CommuteMvPolynomialCondition

end ArithmeticProofFramework.RadialMetricAction
