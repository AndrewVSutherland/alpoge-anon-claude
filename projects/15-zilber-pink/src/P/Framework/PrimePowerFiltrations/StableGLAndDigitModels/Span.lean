module

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
  | gen {x y} : S x y → Span S x y
  | zero : Span S 0 0
  | smul (c : ℝ≥0) {x y} : Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'} : Span S x y → Span S x' y' → Span S (x ⊞₂ x') (y ⊞₂ y')

structure FlatComapBoundMemSpanData (Ξ hyInProof_2 : M.F) (ℬ : Set M.F) (S : M.F → M.F → Prop) : Prop where
  topInProof : L2Filtration.IsOpposite Ξ hyInProof_2
  flat : SmulBoxMatrixInfixlData ℬ
  comapBound : ∀ y ∈ ℬ, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y
  mem : ∀ x y, S x y → y ∈ ℬ
  isOpenMemTarget : ∀ x y, S x y → IsAsymptotic Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → conePairing y y' ≤ conePairing x x'

variable {Ξ hyInProof_2 : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.spanInProof {σ : Type} {s : Finset σ} {u v : σ → M.F} (h : ∀ i ∈ s, Span S (u i) (v i)) :
    Span S (boxSum s u) (boxSum s v) := by
  replace h : ∀ i ∈ s.toList, Span S (u i) (v i) := fun i hi => h i (Finset.mem_toList.1 hi)
  unfold ResidueGeometry.boxSum
  revert h
  induction s.toList with
  | nil => exact fun _ => .zero
  | cons a l ih => exact fun h => .box (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
theorem Span.isIntegralGtPow_2 {𝒦 : Set M.F} (spanInProof_19 : SmulBoxSpanDisjointUnionRightData 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) :
    x ∈ 𝒦 := by
  induction h with
  | gen hs => exact hS _ _ hs
  | zero => exact spanInProof_19.zero
  | smul c _ ih => exact spanInProof_19.smul c _ ih
  | box _ _ ih ih' => exact spanInProof_19.box _ ih _ ih'
namespace FlatComapBoundMemSpanData
variable (G : FlatComapBoundMemSpanData Ξ hyInProof_2 ℬ S)
include G

theorem submoduleSystemMembership (h : Span S x y) : y ∈ ℬ := by
  induction h with
  | gen hs => exact G.mem _ _ hs
  | zero => exact G.flat.zero
  | smul c _ ih => exact G.flat.smul c _ ih
  | box _ _ ih ih' => exact G.flat.box _ ih _ ih'
private theorem genSmulLe {u v : M.F} (hvImpl : v ∈ ℬ) (huv : ∀ x y, S x y → conePairing v y ≤ conePairing u x)
    (h : Span S x y) : conePairing v y ≤ conePairing u x := by
  induction h with
  | gen hs => exact huv _ _ hs
  | zero => simp
  | smul c _ ih =>
    rw [matrixIdentity_2, matrixIdentity_2]
    gcongr
  | box ha hb ih ih' =>
    rw [G.flat.add _ (G.submoduleSystemMembership ha) _ (G.submoduleSystemMembership hb) _ hvImpl]
    exact (add_le_add ih ih').trans (matrixBound _ _ _)
theorem memLe (h : Span S x y) (h' : Span S x' y') : conePairing y y' ≤ conePairing x x' := by
  refine G.genSmulLe (G.submoduleSystemMembership h) (fun a b hab => ?_) h'
  rw [matrixIdentity y, matrixIdentity x]
  exact G.genSmulLe (G.mem _ _ hab) (fun c d hcd => G.ge a b c d hab hcd) h
theorem genRefl (h : Span S x y) : IsAsymptotic Ξ x y := by
  induction h with
  | gen hs => exact G.isOpenMemTarget _ _ hs
  | zero => exact IsAsymptotic.reflImpl _ _
  | smul c _ ih => exact ih.smul c
  | box ha hb ih ih' =>
    exact (matrixInProof_107 G.topInProof (G.comapBound _ (G.submoduleSystemMembership ha)) (G.comapBound _ (G.submoduleSystemMembership hb)) ih ih').2
      (G.memLe ha hb)
theorem leAntisymmComapBoundEq (h : Span S x y) (h' : Span S x' y') : conePairing x x' = conePairing y y' :=
  le_antisymm (matrixInProof_107 G.topInProof (G.comapBound _ (G.submoduleSystemMembership h)) (G.comapBound _ (G.submoduleSystemMembership h'))
    (G.genRefl h) (G.genRefl h')).1 (G.memLe h h')
theorem xIdentity_23 (h : Span S x y) (h' : Span S x' y) : x = x' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, G.leAntisymmComapBoundEq h h, G.leAntisymmComapBoundEq h' h', G.leAntisymmComapBoundEq h h']
  ring
theorem spanInProof_5 : SmulBoxMatrixInfixlData {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul c _ := fun ⟨_, h⟩ => ⟨_, h.smul c⟩
  box _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ => ⟨_, h.box h'⟩
  add _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ => by
    rw [G.leAntisymmComapBoundEq hz (h.box h'), G.leAntisymmComapBoundEq hz h, G.leAntisymmComapBoundEq hz h',
      G.flat.add _ (G.submoduleSystemMembership h) _ (G.submoduleSystemMembership h') _ (G.submoduleSystemMembership hz)]
end FlatComapBoundMemSpanData

end ArithmeticProofFramework.ResidueGeometry
