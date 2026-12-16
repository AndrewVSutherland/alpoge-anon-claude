module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.LogBound
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.VleftIdentityLeRfl2
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.PosNode

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem logLeAdd_22 (C : LiouvilleFlatCertificate) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → EuclideanPlane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {specCommRingCat_9 j h G : ℝ} (hValueNonneg_4 : 0 < specCommRingCat_9) (hj : 0 ≤ j)
    (hG : Flat.Vleft y ≤ G) (hG0Impl : 0 < G)
    (intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData T y (C.F.val (labelledTensor T y) - specCommRingCat_9) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → SInfData V) :
    ∑ ℓ ∈ S, Real.log ℓ *
      (C.F.val (labelledTensor (tensorKroneckerProduct T (z ℓ).evalEqSum) y) - isAlgClosedIsLocalRing C.F.toTensorValuation ℓ G (tensorKroneckerProduct T (z ℓ).evalEqSum) y) ≤ h + j := by
  haveI : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := SInfData.prodIdentity_13 fun i : S => z i
  obtain ⟨ord, hordImpl, ht⟩ := OrdOrientedTheory.injectiveNeOrd t
  have aMemB : OrdOrientedTheory.OrdLogCardCondition (tensorKroneckerProduct T w.evalEqSum) y ord (h + 0) (j + 0)
      {F | C.F.val (labelledTensor (tensorKroneckerProduct T w.evalEqSum) y) - specCommRingCat_9 ≤ F.val (labelledTensor (tensorKroneckerProduct T w.evalEqSum) y)} := by
    refine (OrdOrientedTheory.ordInProof_4 hordImpl ht A hA (fun F hF => intermediateFieldAdjoin_53 F ?_) hh).kroneckerMapEqTrace
      (OrdOrientedTheory.ordInProof_6 hordImpl w) h0 w.valueNeZero_31
    rw [Set.mem_setOf_eq, C.F.mul _ _ y h0 w.valueNeZero_31, F.mul _ _ y h0 w.valueNeZero_31] at hF
    linarith [OrdOrientedTheory.polynomialIdentity_36 C.F F w y]
  have hsum := OrdOrientedTheory.OrdLogCardCondition.logLeAdd_8 C (hT.kroneckerMapEqTrace w.valuationLeMul)
    (valueNeZero_9 h0 w.valueNeZero_31) hValueNonneg_4 (by linarith) hG hG0Impl aMemB hS
  simp only [add_zero] at hsum
  refine le_trans (sum_le_sum fun ℓ hℓ => ?_) hsum
  exact mul_le_mul_of_nonneg_left (OrdOrientedTheory.posNodeBound (hS ℓ hℓ)
    ((C.F.vleftIdentity y).trans_le hG) hG0Impl hw h0 ⟨ℓ, hℓ⟩) (Real.log_natCast_nonneg ℓ)

theorem powDvdIdeal (C : LiouvilleFlatCertificate) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → EuclideanPlane) {G : ℝ}
    (hG : Flat.Vleft y ≤ G)
    (hG0Impl : 0 < G) : lamInProof C.F.toTensorValuation ℓ G y := by
  intro z
  have h1 := logLeAdd_22 (specCommRingCat_9 := 1) (j := 0) (h := 0) C (integralInProof_2 (A := Unit) univ)
    (neIffArbitrary univ) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _) one_pos le_rfl
    hG hG0Impl (fun F _ => by simpa using logCard_6 (M := Unit) F univ_nonempty y)
    (fun a => by simp [equalityTensor]) {ℓ} (by simpa using hℓ) fun _ => z
  have he : ProtectedCondition (tensorKroneckerProduct (equalityTensor (A := Unit) (univ : Finset V)) z.evalEqSum) z.evalEqSum :=
    ProtectedCondition.of_isomorphic (fun _ => Equiv.uniqueProd _ _) fun x => by simp [tensorKroneckerProduct, equalityTensor]
  have hd := OrdOrientedTheory.posNodeIdentity hℓ ((C.F.vleftIdentity y).trans_le hG) hG0Impl he z.valueNeZero_31
  simp only [OrdOrientedTheory.posNode_2] at hd
  simp only [sum_singleton, add_zero, hd] at h1
  by_contra hc
  linarith [mul_pos (Real.log_pos (Nat.one_lt_cast.2 hℓ.one_lt)) (sub_pos.2 (not_le.1 hc))]

theorem logLeAdd_5 (C : LiouvilleFlatCertificate) {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (y : V → EuclideanPlane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {specCommRingCat_9 j h G : ℝ} (hValueNonneg_4 : 0 < specCommRingCat_9) (hj : 0 ≤ j)
    (hG : Flat.Vleft y ≤ G) (hG0Impl : 0 < G)
    (intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData T y (C.F.val (labelledTensor T y) - specCommRingCat_9) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (labelledTensor T y) - sInfPolynomial C.F.toTensorValuation ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hLogIdentity_49⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz : ∀ ℓ : ℕ, ∃ z : SInfData V, isAlgClosedIsLocalRing C.F.toTensorValuation ℓ G (tensorKroneckerProduct T z.evalEqSum) y - C.F.val (labelledTensor z.evalEqSum y) <
      sInfPolynomial C.F.toTensorValuation ℓ G T y + ε := fun ℓ => by
    obtain ⟨r, ⟨z, rfl⟩, hr⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : SInfData V, r = isAlgClosedIsLocalRing C.F.toTensorValuation ℓ G (tensorKroneckerProduct T z.evalEqSum) y - C.F.val (labelledTensor z.evalEqSum y)})
      ⟨_, ⟨0, finZeroElim, finZeroElim⟩, rfl⟩ hε
    exact ⟨z, hr⟩
  choose z hz using hz
  have key := logLeAdd_22 C hT h0 y t A hA hValueNonneg_4 hj hG hG0Impl intermediateFieldAdjoin_53 hh S hS z
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (labelledTensor T y) - sInfPolynomial C.F.toTensorValuation ℓ G T y) ≤
      ∑ ℓ ∈ S, (Real.log ℓ *
        (C.F.val (labelledTensor (tensorKroneckerProduct T (z ℓ).evalEqSum) y) - isAlgClosedIsLocalRing C.F.toTensorValuation ℓ G (tensorKroneckerProduct T (z ℓ).evalEqSum) y) +
        Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [C.F.mul _ _ y h0 (z ℓ).valueNeZero_31, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith

def _root_.ArithmeticProofFramework.LiouvilleFlatCertificate.vleftIdentityLeRfl (C : LiouvilleFlatCertificate) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (y : V → EuclideanPlane) (hy : 0 < Flat.Vleft y) : GNonnegMonoGNonnegData V :=
  FlatRealization.vleftIdentityLeRfl hℓ (C.F.vleftIdentity y).le hy (powDvdIdeal C hℓ y le_rfl hy)

end ArithmeticProofFramework.FlatRealization
