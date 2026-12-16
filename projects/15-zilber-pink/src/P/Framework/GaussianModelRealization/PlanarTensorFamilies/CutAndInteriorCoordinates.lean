module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpIdentity
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
open Flat (Vleft)

variable (F : Flat) {A : Type} [Fintype A]

theorem keyProdIteZero {a b : kroneckerMapTraceEnd} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v')
    (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.supportLeUniv x ≤ b.supportLeUniv (ψ x)) : a.ZXCondition b := by
  refine (kroneckerMapTraceEnd.iffSubmonoid (K := fun x x' => aevalIdentity_3 (x' = ψ x)) ?_ (fun x => ?_) ?_).evalDistinct
  · refine aevalIdentityMemSubmonoid b.y (fun j x x' => x' j = ψ x j) (fun j x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff
    show (x₁' j = ψ x₁ j) = (x₂' j = ψ x₂ j)
    rw [h' j rfl, hψ j x₁ x₂ h]
  · rw [hT, aevalIdentityIdentity_8]
  · intro x x' hb hK
    obtain rfl := aevalIdentityIffP.1 hK
    exact hw x (hT x ▸ hb)

theorem zModBound_17 (a : kroneckerMapTraceEnd) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → EuclideanPlane)
    (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.leftInvSourceEq y a.wt a.finsuppStrictBound).zMod_7 F ≤ a.zMod_7 F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have hu : y = Function.update a.y v (y v) := Function.eq_update_iff.2 ⟨rfl, hy⟩
  have := updateLeSSup F.toTensorValuation h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [card_univ, F.d_eq_dist, ← hu, mul_comm] at this
  change (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T a.wt + a.finsuppStrictBound ≤ (polynomialGNonneg F.toTensorValuation a.y).sSupInProof_2 a.T a.wt + a.finsuppStrictBound + _
  linarith

theorem recGtLeZMod {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : kroneckerMapTraceEnd)
    (h0 : a.T ≠ 0) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.recGt v₀ c q).zMod_7 F ≤ a.zMod_7 F + Real.pi * R * Real.log (Fintype.card M) := by
  have h := kroneckerMapTraceEnd.recGtLeExp F a v₀ c q hR hq one_pos
  rw [kroneckerMapTraceEnd.expIdentity_20 F 1 ((a.evalDistinct_6 v₀ c q).lamNeZero h0), kroneckerMapTraceEnd.expIdentity_20 F 1 h0,
    ← Real.exp_add, Real.exp_le_exp] at h
  simpa using h

theorem zModBound_12 (a : kroneckerMapTraceEnd) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.leftInvSourceEq (s • y + t • y') (s • w + t • w') (s * c + t * c')).zMod_7 F ≤
      s * (a.leftInvSourceEq y w c).zMod_7 F + t * (a.leftInvSourceEq y' w' c').zMod_7 F := by
  have h := (sSupGt F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  change (polynomialGNonneg F.toTensorValuation (s • y + t • y')).sSupInProof_2 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T w + c) + t * ((polynomialGNonneg F.toTensorValuation y').sSupInProof_2 a.T w' + c')
  linarith

theorem eqUpdateIffEq (a : kroneckerMapTraceEnd) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.leftInvSourceEq y w c = a.leftInvSourceEq y' w' c' := by
  subst hy hw hc; rfl

theorem addIdentity_172 (s t : ℝ) : (!₂[0, s] : EuclideanPlane) + !₂[0, t] = !₂[0, s + t] := by
  ext i; fin_cases i <;> simp

theorem mulIdentity_333 (s t : ℝ) : s • (!₂[0, t] : EuclideanPlane) = !₂[0, s * t] := by
  ext i; fin_cases i <;> simp

theorem mulEqZero_9 : (!₂[0, 0] : EuclideanPlane) = 0 := by
  ext i; fin_cases i <;> simp

theorem normEqS {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : EuclideanPlane)‖ = s := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq hs]

def submoduleMatrixSubmodule (s : ℝ) (t u : mvPolynomialMatrix A) : kroneckerMapTraceEnd := integralIdentityIdentity_2 s t u fun β α => aevalIdentity_3 (β = α)

theorem zModIdentity_69 (s : ℝ) (t u : mvPolynomialMatrix A) :
    (evalEqZero s t u).zMod_7 F + s * Real.log (Fintype.card A) = (submoduleMatrixSubmodule s t u).zMod_7 F := by
  simp only [evalEqZero, kroneckerMapTraceEnd.zModIdentity_21, neg_add_cancel_right]; rfl

theorem inlIdentity_32 (s : ℝ) (t u : mvPolynomialMatrix A) (z) :
    (submoduleMatrixSubmodule s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  simp only [submoduleMatrixSubmodule, integralIdentityIdentity_2, mul_assoc]
  exact sum_congr rfl fun β _ => aevalIdentityIdentity_7 β fun α => t.T β _ * u.T α _

theorem aevalIdentityIdentity_24 (ω : A) (z) : (mvPolynomialMatrix.subInProof_9 A).T ω z = aevalIdentity_3 (z () = ω) := by
  rfl

theorem valueEqZero_217 (z) : (mvPolynomialMatrix.subInProof_9 A).supportLeUniv z = 0 := by
  simp [mvPolynomialMatrix.supportLeUniv, mvPolynomialMatrix.subInProof_9]

theorem valueNeZero_43 [Nonempty A] : ∃ ω, (mvPolynomialMatrix.subInProof_9 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  exact ⟨ω, Function.ne_iff.2 ⟨fun _ => ω, show aevalIdentity_3 (ω = ω) ≠ 0 by simp [aevalIdentity_3]⟩⟩

def cutOutInWeightGt (s : ℝ) (u : mvPolynomialMatrix A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).X v :=
  Sum.rec (fun _ => ω) x

theorem inlIdentitySumCongrEq (s : ℝ) (u : mvPolynomialMatrix A) (ω x) : (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).T (cutOutInWeightGt s u ω x) = u.T ω x := by
  rw [inlIdentity_32]
  simp only [cutOutInWeightGt]
  exact aevalIdentityIdentity_7 ω fun ω' => u.T ω' x

theorem inlIdentityZeroAddEq (s : ℝ) (u : mvPolynomialMatrix A) (ω x) :
    (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).supportLeUniv (cutOutInWeightGt s u ω x) = u.supportLeUniv x := by
  exact (inlIdentity_5 s _ u _ (cutOutInWeightGt s u ω x)).trans
    ((congrArg (· + _) (valueEqZero_217 _)).trans (zero_add _))

theorem valueNeZero_56 (s : ℝ) {u : mvPolynomialMatrix A} (hu : ∃ ω, u.T ω ≠ 0) : (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨cutOutInWeightGt s u ω x, by rwa [inlIdentitySumCongrEq]⟩

section cutAndInteriorCoordinates
variable (s : ℝ) (u : mvPolynomialMatrix A) (m : ℕ)

def cutAndInteriorCoordinates : kroneckerMapTraceEnd := IteNeRightIffFlatTheory.productSubmodules fun _ : Fin m => submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u

variable {m} in
def cutAndInteriorCoordinates_2 (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (cutAndInteriorCoordinates s u m).X v :=
  fun p => cutOutInWeightGt s u (ω p.1) (x p.1) p.2

theorem cutAndInteriorCoordinatesEqProd (ω x) : (cutAndInteriorCoordinates s u m).T (cutAndInteriorCoordinates_2 s u ω x) = ∏ p, u.T (ω p) (x p) := by
  show ∏ p, (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).T (cutOutInWeightGt s u (ω p) (x p)) = _
  exact prod_congr rfl fun p _ => inlIdentitySumCongrEq s u (ω p) (x p)

theorem cutAndInteriorCoordinatesEqSum (ω x) : (cutAndInteriorCoordinates s u m).supportLeUniv (cutAndInteriorCoordinates_2 s u ω x) = ∑ p, u.supportLeUniv (x p) := by
  exact (IteNeRightIffFlatTheory.productSubmodulesEqSum _ (cutAndInteriorCoordinates_2 s u ω x)).trans
    (sum_congr rfl fun p _ => inlIdentityZeroAddEq s u (ω p) (x p))

variable {u}
theorem cutAndInteriorCoordinatesNeZero (hu : ∃ ω, u.T ω ≠ 0) : (cutAndInteriorCoordinates s u m).T ≠ 0 := by
  exact IteNeRightIffFlatTheory.productSubmodulesNeZero fun _ => valueNeZero_56 s hu

theorem cutAndInteriorCoordinatesEqZMod (hu : ∃ ω, u.T ω ≠ 0) : (cutAndInteriorCoordinates s u m).zMod_7 F = m * (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).zMod_7 F := by
  unfold cutAndInteriorCoordinates
  rw [IteNeRightIffFlatTheory.productSubmodulesEqSum_2 F _ fun _ => valueNeZero_56 s hu, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
end cutAndInteriorCoordinates

theorem zModEqLog [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) (mvPolynomialMatrix.subInProof_9 A)).zMod_7 F = s * Real.log (Fintype.card A) := by
  have h := oneIdentity_13 F (A := A) hs 1
  unfold kroneckerMapTraceEnd.ex at h
  split_ifs at h with hT
  · norm_num at h
  rw [div_one, Real.exp_eq_one_iff] at h
  rw [← zModIdentity_69, h, zero_add]

end ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
