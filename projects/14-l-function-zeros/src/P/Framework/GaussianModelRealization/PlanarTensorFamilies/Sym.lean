module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.CutAndInteriorCoordinates

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
open Flat (Vleft)

variable (F : Flat) {A : Type} [Fintype A] (c u : mvPolynomialMatrix A) (n : ℕ) (l : ℝ) (q : EuclideanPlane)

def sym : kroneckerMapTraceEnd :=
  { submoduleMatrixSubmodule 0 (recInl_3 c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev symInProof_2 : (sym c u n l q).V := .inl (.inl false)

section encodeBound
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def comapDistinct : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def mulEqSubring (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def numMemSpan (v : u.L) : u.X v := z (.inr v)

theorem symEqTop : (sym c u n l q).T z =
    u.T (top z (comapDistinct z)) (numMemSpan z) * ∏ p, c.T (top z ((comapDistinct z).succAbove p)) (mulEqSubring z p) := by
  refine (inlIdentity_32 0 (recInl_3 c n 0 0) u z).trans ?_
  simp only [recInl_3, aevalIdentityIdentity_5, mul_assoc, aevalIdentityIdentity_7]
  exact mul_comm _ _

theorem symEqSum : (sym c u n l q).supportLeUniv z = u.supportLeUniv (numMemSpan z) + ∑ p, c.supportLeUniv (mulEqSubring z p) := by
  refine (inlIdentity_5 0 (recInl_3 c n 0 0) u (fun β α => aevalIdentity_3 (β = α)) z).trans ?_
  rw [add_comm]
  congr 1
  refine (congrArg (· + _) (Fintype.sum_sum_type (α₁ := Bool) (α₂ := Fin n × c.L) _)).trans ?_
  simp [mvPolynomialMatrix.supportLeUniv, recInl_3, mulEqSubring, Fintype.sum_prod_type, sum_add_distrib]
end encodeBound

variable {c u} in
theorem symNeZero (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, h⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  obtain ⟨ω', h'⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h'
  refine Function.ne_iff.2 ⟨fun
    | .inl (.inl false) => (0 : Fin (n + 1))
    | .inl (.inl true) => (Fin.cons ω' fun _ => ω : Fin (n + 1) → A)
    | .inl (.inr p) => x p.2
    | .inr v => x' v, ?_⟩
  rw [symEqTop]
  refine mul_ne_zero hx' (prod_ne_zero_iff.2 fun p _ => ?_)
  exact hx

theorem recInlEqSym_2 (δ h : ℝ) : submoduleMatrixSubmodule δ (recInl_3 c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine eqUpdateIffEq (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · exact zero_add _
  · show !₂[0, h] + !₂[0, δ] = !₂[0, δ + h]
    rw [addIdentity_172, add_comm h δ]
  · exact sub_add_cancel _ _
  · rfl

theorem recInlEqSym (δ h : ℝ) :
    (submoduleMatrixSubmodule 0 (recInl_3 c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  refine eqUpdateIffEq (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · show 0 + !₂[0, 0] + !₂[0, δ] = !₂[0, δ]
    rw [mulEqZero_9, zero_add, zero_add]
  · show !₂[0, h] + !₂[0, 0] + !₂[0, δ] = !₂[0, δ + h]
    rw [mulEqZero_9, add_zero, addIdentity_172, add_comm h δ]
  · show c.d _ - !₂[0, δ] + !₂[0, 0] + !₂[0, δ] = c.d _
    rw [mulEqZero_9, add_zero, sub_add_cancel]
  · rfl

variable {c u} in
theorem symBound (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : EuclideanPlane) :
    (sym c u n l q').zMod_7 F ≤ (sym c u n l q).zMod_7 F + dist q q' * Real.log (n + 1) := by
  refine (zModBound_17 F (sym c u n l q) (symNeZero n l q hc hu) (symInProof_2 c u n l q) (sym c u n l q').y
    (by rintro (((_ | _) | _) | _) h <;> first | exact (h rfl).elim | rfl)).trans_eq ?_
  show _ + dist q q' * Real.log (Fintype.card (Fin (n + 1))) = _
  rw [Fintype.card_fin, Nat.cast_succ]

theorem symZXCondition : (sym c u n l !₂[0, l]).ZXCondition ((submoduleMatrixSubmodule l (mvPolynomialMatrix.subInProof_9 A) u).mul (cutAndInteriorCoordinates l c n)) := by
  refine keyProdIteZero (fun z v => match v with
    | .inl v => cutOutInWeightGt l u (top z (comapDistinct z)) (numMemSpan z) v
    | .inr v => cutAndInteriorCoordinates_2 l c (fun p => top z ((comapDistinct z).succAbove p)) (mulEqSubring z) v) ?_
    (fun z => (symEqTop z).trans (congrArg₂ (· * ·) (inlIdentitySumCongrEq l u _ _).symm (cutAndInteriorCoordinatesEqProd l c n _ _).symm))
    fun z _ => by
      rw [IteNeRightIffFlatTheory.inlIdentity_4, symEqSum]
      exact (congrArg₂ (· + ·) (inlIdentityZeroAddEq l u (top z (comapDistinct z)) (numMemSpan z))
        (cutAndInteriorCoordinatesEqSum l c n (fun p => top z ((comapDistinct z).succAbove p)) (mulEqSubring z))).ge
  rintro ((⟨⟩ | v) | ⟨p, ⟨⟩ | v⟩) x₁ x₂ h
  · show top x₁ (comapDistinct x₁) = top x₂ (comapDistinct x₂)
    exact congr (h (.inl (.inl true)) (zero_add _).symm) (h (.inl (.inl false)) (zero_add _).symm)
  · exact h (.inr v) rfl
  · show top x₁ ((comapDistinct x₁).succAbove p) = top x₂ ((comapDistinct x₂).succAbove p)
    exact congr (h (.inl (.inl true)) (zero_add _).symm)
      (congrArg (fun i : Fin (n + 1) => i.succAbove p) (h (.inl (.inl false)) (zero_add _).symm))
  · exact h (.inl (.inr (p, v))) rfl

variable {c u} in
theorem symLeZMod (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).zMod_7 F ≤
    (submoduleMatrixSubmodule l (mvPolynomialMatrix.subInProof_9 A) u).zMod_7 F + n * (submoduleMatrixSubmodule l (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F :=
  ((symZXCondition c u n l).zModBound F (symNeZero n l _ hc hu)).trans_eq (by
    rw [kroneckerMapTraceEnd.submatrixIdentity_7 F (valueNeZero_56 l hu) (cutAndInteriorCoordinatesNeZero l n hc), cutAndInteriorCoordinatesEqZMod F l n hc])

abbrev symRecGt_2 : kroneckerMapTraceEnd := (sym c c n l 0).recGt (M := Fin (n + 1)) (symInProof_2 c c n l 0) (fun i => i) c.d

abbrev cardLeMul : kroneckerMapTraceEnd := kroneckerMapTraceEnd.mvPolynomialIdentity (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem zXConditionCutAndInterior : (symRecGt_2 c n l).ZXCondition ((cardLeMul c n).mul (cutAndInteriorCoordinates l c (n + 1))) := by
  classical
  let w (z : ∀ v, (symRecGt_2 c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (z (.inr v)) (z (.inl (.inr v)))
      (fun p => z (.inl (.inl (.inr (p, v))))) j
  have hw (z : ∀ v, (symRecGt_2 c n l).X v)
      (hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false)))) :
      w z (z (.inl (.inl (.inl false)))) = (fun v => z (.inl (.inr v))) ∧
        ∀ p, w z (Fin.succAbove (z (.inl (.inl (.inl false)))) p) =
          fun v => z (.inl (.inl (.inr (p, v)))) :=
    ⟨funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_same _ _ _,
      fun p => funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_succAbove _ _ _ _⟩
  refine keyProdIteZero (fun z v => match v with
    | .inl o => o.elim (z (.inl (.inl (.inl false)))) fun v => z (.inr v)
    | .inr v => cutAndInteriorCoordinates_2 l c (z (.inl (.inl (.inl true)))) (w z) v) ?_ (fun z => ?_) fun z h0 => ?_
  · rintro ((_ | v) | ⟨j, ⟨⟩ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have e3Impl : ∀ p, x₁ (.inl (.inl (.inr (p, v)))) = x₂ (.inl (.inl (.inr (p, v)))) :=
        fun p => h _ rfl
      show w x₁ j v = w x₂ j v
      simp only [w, h (.inr v) rfl, h (.inl (.inr v)) rfl, e3Impl]
  · show (if _ then _ else _) = (if _ then _ else _) * (cutAndInteriorCoordinates l c (n + 1)).T (cutAndInteriorCoordinates_2 l c _ (w z))
    refine Eq.trans ?_ (congrArg (_ * ·) (cutAndInteriorCoordinatesEqProd l c (n + 1) _ _).symm)
    split_ifs with hA hB hB
    · obtain ⟨h1, h2⟩ := hw z hA
      rw [one_mul]
      refine (symEqTop _).trans ?_
      rw [Fin.prod_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
      simp only [h2]
      rfl
    · refine absurd ?_ hB
      rintro (_ | a) (_ | b)
      exacts [rfl, (hA b).symm, hA a, (hA a).trans (hA b).symm]
    · exact (hA fun v => hB (some v) none).elim
    · rw [zero_mul]
  · have hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false))) := by
      by_contra hz
      exact h0 (by
        show (if _ then _ else _) = _
        split_ifs with h <;> first | rfl | exact (hz h).elim)
    obtain ⟨h1, h2⟩ := hw z hz
    refine le_of_eq (((kroneckerMapTraceEnd.inlIdentity_6 _ _ _ _ z).trans (symEqSum _)).trans
      (Eq.trans ?_ (IteNeRightIffFlatTheory.inlIdentity_4 _ _ _).symm))
    refine Eq.trans ?_ ((congrArg (· + _)
      (by simp [cardLeMul, kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.mvPolynomialIdentity] : (cardLeMul c n).supportLeUniv _ = 0)).trans (zero_add _)).symm
    refine Eq.trans ?_ (cutAndInteriorCoordinatesEqSum l c (n + 1) (z (.inl (.inl (.inl true)))) (w z)).symm
    rw [Fin.sum_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
    simp only [h2]
    rfl

variable {c} in
theorem symLeZMod_2 (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.idealMembership ≤ R) : (sym c c n l 0).zMod_7 F ≤
    (n + 1) * (submoduleMatrixSubmodule l (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F + Real.pi * R * Real.log (n + 1) := by
  have hR0Impl : 0 ≤ R := c.valueNonneg_30.trans hR
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  have hV : Vleft (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (vleftBound_2 _ (fun _ => 0) hR0Impl ?_).trans_eq (by rw [vleftEqZero, zero_add])
    rintro (_ | v)
    · simpa using hR0Impl
    · simpa using (c.normBoundInProof_6 v).trans hR
  have hNeInProof : (cardLeMul c n).T ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)), by simp [cardLeMul, kroneckerMapTraceEnd.mvPolynomialIdentity]; exact one_ne_zero⟩
  have h1 := ((kroneckerMapTraceEnd.evalDistinct_6 (sym c c n l 0) (symInProof_2 c c n l 0) (fun i : Fin (n + 1) => i)
    c.d).trans (zXConditionCutAndInterior c n l)).zModBound F (symNeZero n l 0 hc hc)
  rw [kroneckerMapTraceEnd.submatrixIdentity_7 F hNeInProof (cutAndInteriorCoordinatesNeZero l (n + 1) hc), kroneckerMapTraceEnd.zModEqVleft F, cutAndInteriorCoordinatesEqZMod F l (n + 1) hc,
    Fintype.card_fin, Nat.cast_succ] at h1
  linarith [mul_le_mul_of_nonneg_right hV hL]

variable {c} in
theorem symBound_2 (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.evalIff s) n l !₂[0, t * l]).zMod_7 F ≤
      s * (sym c c n l 0).zMod_7 F + t * (sym c (c.evalIff 0) n l !₂[0, l]).zMod_7 F := by
  refine le_of_eq_of_le (congrArg (kroneckerMapTraceEnd.zMod_7 F) (eqUpdateIffEq (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (zModBound_12 F (sym c c n l 0) (symNeZero n l 0 hc hc) _ (sym c (c.evalIff 0) n l !₂[0, l]).y _
      (sym c (c.evalIff 0) n l !₂[0, l]).wt _ (sym c (c.evalIff 0) n l !₂[0, l]).finsuppStrictBound hs ht hst)
  · rintro (((_ | _) | _) | v)
    · show !₂[0, t * l] = s • (0 : EuclideanPlane) + t • !₂[0, l]
      rw [smul_zero, zero_add, mulIdentity_333]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · show s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (((_ | _) | ⟨p, v⟩) | v) <;> funext x
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show c.wt v x = s * c.wt v x + t * c.wt v x
      linear_combination (-c.wt v x) * hst
    · show s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · show (n : ℝ) * c.finsuppStrictBound + s * c.finsuppStrictBound = s * (n * c.finsuppStrictBound + c.finsuppStrictBound) + t * (n * c.finsuppStrictBound + 0 * c.finsuppStrictBound)
    linear_combination (-(n * c.finsuppStrictBound)) * hst

end ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
