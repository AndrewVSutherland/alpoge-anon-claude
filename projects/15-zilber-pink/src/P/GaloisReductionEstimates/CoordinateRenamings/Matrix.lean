module
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.MatrixIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem polynomialIff_4 (x : h.W.M.F) : IsRenamingInvariant (polynomialIff x) :=
  (projIdentity (isClosedInProof_2 (X := h.W.M.F)).1 (isClosedInProof_2 (X := h.W.M.F)).2 x).1

theorem matrixIdentity_226 (x p : h.W.M.F) (hp : IsRenamingInvariant p) : conePairing x p = conePairing (polynomialIff x) p := by
  obtain ⟨p', hp', -, hsum⟩ := h.xEqZero_7 p hp
  have hc := projIdentity (isClosedInProof_2 (X := h.W.M.F)).1 (isClosedInProof_2 (X := h.W.M.F)).2 x
  have h1 : conePairing x p ≤ conePairing (polynomialIff x) p := hc.2.2.1 p hp
  have h2 : conePairing x p' ≤ conePairing (polynomialIff x) p' := hc.2.2.1 p' hp'
  have h3 := hsum x
  have h4 := hsum (polynomialIff x)
  linarith

theorem matrixConditionIffPolynomialIff (x : h.W.M.F) : IsPolarToInvariants x ↔ ∀ p : h.W.M.F, IsRenamingInvariant p → conePairing x p = 0 := by
  constructor
  · intro hx p hp
    obtain ⟨p', hp', -, hsum⟩ := h.xEqZero_7 p hp
    have h1 := hx p hp
    have h2 := hx p' hp'
    have h3 := hsum x
    linarith
  · intro hx p hp
    exact (hx p hp).le

theorem isClosedMatrixCondition : IsClosed {x : h.W.M.F | IsPolarToInvariants x} ∧ (∀ x y : h.W.M.F, IsPolarToInvariants x → IsPolarToInvariants y → IsPolarToInvariants (x ⊞₂ y)) ∧
    ∀ (c : ℝ≥0) (x : h.W.M.F), IsPolarToInvariants x → IsPolarToInvariants (c • x) := by
  refine ⟨isClosedMatrixCondition_2, fun x y hx hy => ?_, fun c x hx => hx.smul c⟩
  intro p hp
  rw [(h.matrixIdentity_144 p hp x y).1]
  have h1 := hx p hp
  have h2 := hy p hp
  linarith

theorem polynomialIffEqQ (z q : h.W.M.F) (hq : IsRenamingInvariant q) (e : ∀ u : h.W.M.F, IsRenamingInvariant u → conePairing z u = conePairing q u) :
    polynomialIff z = q := by
  have h1 : polynomialIff z = polynomialIff q := projectionToBase_congr (isClosedInProof_2 (X := h.W.M.F)).1 (isClosedInProof_2 (X := h.W.M.F)).2 e
  rw [h1]
  exact IsCompleteCAT0.projEqX ((isClosedInProof_2 (X := h.W.M.F)).1.projIdentitySmul (isClosedInProof_2 (X := h.W.M.F)).2) hq

theorem polynomialIffIdentity_3 (x y : h.W.M.F) (c : ℝ≥0) (g : renamingGroup MixedAlphabetIndex) :
    IsRenamingInvariant (polynomialIff x) ∧ polynomialIff (x ⊞₂ y) = polynomialIff x ⊞₂ polynomialIff y ∧ polynomialIff (c • x) = c • polynomialIff x ∧ polynomialIff (g • x) = polynomialIff x := by
  refine ⟨h.polynomialIff_4 x, ?_, ?_, (polynomialIffIdentity g x).1⟩
  · apply h.polynomialIffEqQ
    · exact (isClosedInProof_2 (X := h.W.M.F)).1.box _ (h.polynomialIff_4 x) _ (h.polynomialIff_4 y)
    · intro u hu
      rw [(h.matrixIdentity_144 u hu x y).1, (h.matrixIdentity_144 u hu (polynomialIff x) (polynomialIff y)).1, ← h.matrixIdentity_226 x u hu,
        ← h.matrixIdentity_226 y u hu]
  · apply h.polynomialIffEqQ
    · exact (isClosedInProof_2 (X := h.W.M.F)).1.smul c _ (h.polynomialIff_4 x)
    · intro u hu
      rw [matrixIdentity_4, matrixIdentity_4, ← h.matrixIdentity_226 x u hu]

def matrixInProof_12 (x : h.W.M.F) : h.W.M.F := x ⊞₂ (h.xEqZero_7 (polynomialIff x) (h.polynomialIffIdentity_3 x x 0 1).1).choose

theorem polynomialIffEqMatrix (x : h.W.M.F) : ∃ p' : h.W.M.F, IsRenamingInvariant p' ∧ polynomialIff x ⊞₂ p' = 0 ∧
    (∀ y : h.W.M.F, conePairing y (polynomialIff x) + conePairing y p' = 0) ∧ h.matrixInProof_12 x = x ⊞₂ p' := by
  obtain ⟨a, b, c⟩ := (h.xEqZero_7 (polynomialIff x) (h.polynomialIffIdentity_3 x x 0 1).1).choose_spec
  exact ⟨_, a, b, c, rfl⟩

theorem extEq {a b : h.W.M.F} (ha : IsRenamingInvariant a) (hb : IsRenamingInvariant b) (e : a = b) :
    (h.xEqZero_7 a ha).choose = (h.xEqZero_7 b hb).choose := by
  subst e
  rfl

theorem matrixIdentity_575 (q : h.W.M.F) (hq : IsRenamingInvariant q) (z n : h.W.M.F) :
    conePairing z (n ⊞₂ q) = conePairing z n + conePairing z q := by
  obtain ⟨q', -, ihInProof_2, hsum⟩ := h.xEqZero_7 q hq
  have uInProof_3 : q ⊞₂ q' = 0 := ihInProof_2
  exact IdealIndRenameBindData.matrixBound uInProof_3 (hsum n) (hsum z)

theorem matrixIdentity_845 (n n' q q' : h.W.M.F) (hn : IsPolarToInvariants n) (hn' : IsPolarToInvariants n') (hq : IsRenamingInvariant q) (hq' : IsRenamingInvariant q') :
    conePairing (n ⊞₂ q) (n' ⊞₂ q') = conePairing n n' + conePairing q q' := by
  rw [h.matrixIdentity_575 q' hq', (h.matrixIdentity_144 q' hq' n q).1, (h.matrixConditionIffPolynomialIff n).1 hn q' hq', matrixIdentity (n ⊞₂ q) n',
    h.matrixIdentity_575 q hq, (h.matrixConditionIffPolynomialIff n').1 hn' q hq, matrixIdentity n' n]
  ring

theorem distIdentity_125 (n n' q q' : h.W.M.F) (hn : IsPolarToInvariants n) (hn' : IsPolarToInvariants n') (hq : IsRenamingInvariant q) (hq' : IsRenamingInvariant q') :
    dist (n ⊞₂ q) (n' ⊞₂ q') ^ 2 = dist n n' ^ 2 + dist q q' ^ 2 := by
  have e1 := integrableOnEqIoi (n ⊞₂ q) (n' ⊞₂ q')
  have e2 := integrableOnEqIoi n n'
  have e3Impl := integrableOnEqIoi q q'
  have s1 := h.matrixIdentity_845 n n' q q' hn hn' hq hq'
  have s2 := h.matrixIdentity_845 n n q q hn hn hq hq
  have s3Impl := h.matrixIdentity_845 n' n' q' q' hn' hn' hq' hq'
  rw [matrixEqPow, matrixEqPow, matrixEqPow] at s2 s3Impl
  linarith

theorem distIdentity_149 (n q : h.W.M.F) (hn : IsPolarToInvariants n) (hq : IsRenamingInvariant q) : dist n (n ⊞₂ q) = radius q := by
  have e := h.distIdentity_125 n n 0 q hn hn (isClosedInProof_2 (X := h.W.M.F)).1.zero hq
  rw [boxEqTop, dist_self] at e
  have hq0Impl : 0 ≤ radius q := dist_nonneg
  have e' : dist n (n ⊞₂ q) ^ 2 = radius q ^ 2 := by
    rw [e, dist_comm]
    show (0 : ℝ) ^ 2 + dist q 0 ^ 2 = dist q 0 ^ 2
    ring
  nlinarith [dist_nonneg (x := n) (y := n ⊞₂ q)]

theorem matrixConditionEqMatrix (x : h.W.M.F) : IsPolarToInvariants (h.matrixInProof_12 x) ∧ x = h.matrixInProof_12 x ⊞₂ polynomialIff x ∧ dist (h.matrixInProof_12 x) x = radius (polynomialIff x) := by
  obtain ⟨p', hp', ihInProof_2, hsum, hrc⟩ := h.polynomialIffEqMatrix x
  have hn : IsPolarToInvariants (h.matrixInProof_12 x) := by
    intro p hp
    have e : conePairing (h.matrixInProof_12 x) p = 0 := by
      rw [hrc, (h.matrixIdentity_144 p hp x p').1, h.matrixIdentity_226 x p hp, ← (h.matrixIdentity_144 p hp (polynomialIff x) p').1, ihInProof_2,
        matrixEqZero_2]
    exact e.le
  have hx : x = h.matrixInProof_12 x ⊞₂ polynomialIff x := by
    have hopImpl : p' ⊞₂ polynomialIff x = 0 := by rw [boxMidIdentityEq]; exact ihInProof_2
    have hparImpl : IdealIndRenameBindData p' (polynomialIff x) x := by
      show conePairing x p' + conePairing x (polynomialIff x) = 0
      rw [add_comm]
      exact hsum x
    rw [hrc]
    exact (IdealIndRenameBindData.equivEqZero hopImpl hparImpl).symm
  refine ⟨hn, hx, ?_⟩
  have e := h.distIdentity_149 (h.matrixInProof_12 x) (polynomialIff x) hn (h.polynomialIff_4 x)
  rw [← hx] at e
  exact e

theorem matrixSubmoduleMatrix (x : h.W.M.F) (I : Finset MixedAlphabetIndex) {Γ : Type} (Z : MixedSampleSpace → Γ) :
    (RenamingDisjointCondition I x → RenamingDisjointCondition I (h.matrixInProof_12 x)) ∧ (IsFixedByStabilizer Z x → IsFixedByStabilizer Z (h.matrixInProof_12 x)) := by
  obtain ⟨p', hp', -, -, hrc⟩ := h.polynomialIffEqMatrix x
  constructor
  · intro hl g I' hg hd
    rw [hrc, isometrySmulLipschitzWithEq, hl g I' hg hd, hp' g]
  · intro hf g hg
    rw [hrc, isometrySmulLipschitzWithEq, hf g hg, hp' g]

theorem matrixIdentity_155 (g : renamingGroup MixedAlphabetIndex) (x : h.W.M.F) : h.matrixInProof_12 (g • x) = g • h.matrixInProof_12 x := by
  have hc := h.extEq (h.polynomialIffIdentity_3 (g • x) (g • x) 0 1).1 (h.polynomialIffIdentity_3 x x 0 1).1 (polynomialIffIdentity g x).1
  have hinv : IsRenamingInvariant (h.xEqZero_7 (polynomialIff x) (h.polynomialIffIdentity_3 x x 0 1).1).choose :=
    (h.xEqZero_7 (polynomialIff x) (h.polynomialIffIdentity_3 x x 0 1).1).choose_spec.1
  show g • x ⊞₂ (h.xEqZero_7 (polynomialIff (g • x)) (h.polynomialIffIdentity_3 (g • x) (g • x) 0 1).1).choose =
    g • (x ⊞₂ (h.xEqZero_7 (polynomialIff x) (h.polynomialIffIdentity_3 x x 0 1).1).choose)
  rw [hc, isometrySmulLipschitzWithEq, hinv g]

theorem distBound_100 (x y : h.W.M.F) : dist (h.matrixInProof_12 x) (h.matrixInProof_12 y) ≤ dist x y := by
  obtain ⟨hnx, hx, -⟩ := h.matrixConditionEqMatrix x
  obtain ⟨hny, hy, -⟩ := h.matrixConditionEqMatrix y
  have e := h.distIdentity_125 (h.matrixInProof_12 x) (h.matrixInProof_12 y) (polynomialIff x) (polynomialIff y) hnx hny (h.polynomialIff_4 x)
    (h.polynomialIff_4 y)
  rw [← hx, ← hy] at e
  nlinarith [dist_nonneg (x := h.matrixInProof_12 x) (y := h.matrixInProof_12 y), dist_nonneg (x := x) (y := y),
    sq_nonneg (dist (polynomialIff x) (polynomialIff y))]

theorem matrixEqX_2 (x : h.W.M.F) (hx : IsPolarToInvariants x) : h.matrixInProof_12 x = x := by
  have h0 : polynomialIff x = 0 := (ArithmeticProofFramework.ResidueGeometry.matrixConditionIffPolynomialIff x).1 hx
  have e := (h.matrixConditionEqMatrix x).2.1
  rw [h0, boxEqTop] at e
  exact e.symm

end Ext

end ZeroFreeHalfPlane.Field
