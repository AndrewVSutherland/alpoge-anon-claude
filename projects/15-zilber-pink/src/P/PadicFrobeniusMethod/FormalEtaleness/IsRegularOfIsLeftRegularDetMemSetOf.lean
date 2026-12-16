import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesIsRegular
import P.PadicFrobeniusMethod.FrobeniusDeformations.K1MemSetOf

set_option autoImplicit false
noncomputable section
namespace PureShimura.sourceInProof_2
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l p N : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {g g' u G' Γ : FlipCondition n A} {Z x : MatrixMvPolynomialCondition n A}
variable (H μ) in
def grImpl (g : FlipCondition n A) : FlipCondition n A := of fun i j => if H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ then g i j else 0
variable (H μ) in
def submoduleCompletion (g : FlipCondition n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ → g i j = 0
theorem valueEqZero_263 : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g ↔ ∀ i j, H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ → g i j = 0 := by simp only [AddSubgroupMonoEqZeroOfNegEqZeroOf, dotProduct_neg, neg_lt_neg_iff]
theorem mulMemSubmoduleCompletion (a : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g) (b : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g') : grImpl H μ (g * g') = grImpl H μ g * grImpl H μ g' := by
  ext i j
  rw [valueEqZero_263] at a b
  simp only [grImpl, of_apply, Matrix.mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun m _ => ?_
    rcases lt_trichotomy (H.wt m ⬝ᵥ μ) (H.wt i ⬝ᵥ μ) with c | c | c
    · simp [a i m c]
    · rw [if_pos c.symm, if_pos (c.trans h)]
    · simp [b m j (h ▸ c)]
  · exact (Finset.sum_eq_zero fun m _ => by
      split_ifs with c d
      exacts [absurd (c.trans d) h, mul_zero _, zero_mul _, zero_mul _]).symm
theorem submoduleCompletion.eq (a : submoduleCompletion H μ g) : grImpl H μ g = g := Matrix.ext fun i j => by
  rw [grImpl, of_apply]; split_ifs with h
  exacts [rfl, (a i j h).symm]
theorem submoduleCompletion.lo (a : submoduleCompletion H μ g) : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g := valueEqZero_263.2 fun i j h => a i j h.ne'
theorem tBoundHzEq_2 : submoduleCompletion H μ (grImpl H μ g) := fun _ _ h => if_neg h
theorem submoduleCompletionDiagonal (d : Fin n → A) : submoduleCompletion H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h (e ▸ rfl)
theorem submoduleCompletionMembership : grImpl H μ (g.map φ) = (grImpl H μ g).map φ := Matrix.ext fun i j => by simp [grImpl, apply_ite φ]
theorem finsuppIdentity_27 : submoduleCompletion H μ g ↔ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ ChevalleyGroups.evalGt ⊤ μ := forall₂_congr fun i j =>
  not_imp_comm.trans (imp_congr_right fun _ => by
    rw [← sub_eq_zero, ← sub_dotProduct]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)
theorem submoduleCompletion.derivationSubmodule (a : submoduleCompletion H μ g) : Commute g (derivationSubmodule p H μ A) := Matrix.ext fun i j => by
  rw [PadicFrobenius.derivationSubmodule, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
  · rw [c]
  · rw [a i j c, mul_zero, mul_zero]
theorem derivationSubmoduleEqPow_2 {s : ℕ} (h : ∀ i, x i ≠ 0 → H.wt i ⬝ᵥ μ + s = 1) : (derivationSubmodule p H μ A ^ N) *ᵥ x = (p : A) ^ (s * N) • x := funext fun i => by
  rw [derivationSubmodule, diagonal_pow, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, pow_mul]
  by_cases c : x i = 0
  · rw [c, mul_zero, mul_zero]
  · rw [show (1 - H.wt i ⬝ᵥ μ).toNat = s by have := h i c; omega]
variable (E : FrobeniusMatrices.TwoFamGenSymData H μ A)
include E
omit E in
theorem mulEqComap (z : SubmoduleCondition H μ ⊤ Z) : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) (ex H Z) ∧ grImpl H μ (ex H Z) = 1 := by
  have a := FrobeniusMatrices.TwoFamGenSymData.lo z
  have b := a.mul (U := {s | s ⬝ᵥ μ = -2}) a fun s (c : _ = _) t (d : _ = _) => by rw [Set.mem_setOf, add_dotProduct, c, d]; rfl
  have q : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : FlipCondition n A) i j := fun i j h => by
    rw [ex, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, pow_two,
      not_not.1 (mt (a i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)),
      not_not.1 (mt (b i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)), smul_zero, add_zero, add_zero]
  refine ⟨valueEqZero_263.2 fun i j h => (q i j h.le).trans (one_apply_ne fun e => h.ne (e ▸ rfl)), Matrix.ext fun i j => ?_⟩
  rw [grImpl, of_apply]; split_ifs with h
  exacts [q i j h.ge, (one_apply_ne fun e : i = j => h (e ▸ rfl)).symm]
variable (r : IsRegular (p : A))
include r
theorem submoduleZMod_26 (N : ℕ) : ∀ g, DerivationSubmoduleDiagonalCondition H ⊤ g → AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g → ∃ g', DerivationSubmoduleDiagonalCondition H ⊤ g' ∧ derivationSubmodule p H μ A ^ N * g = g' * derivationSubmodule p H μ A ^ N := by
  induction N with
  | zero => exact fun g a _ => ⟨g, a, by simp⟩
  | succ N ih =>
    intro g a b
    have e := E.existsCharZeroIsAlgClosed.mvPolynomialEq (p := p) b
    obtain ⟨g', c, d⟩ := ih _ (E.existsCharZeroIsAlgClosed.detDetMul r a e) (blockTriangularIff.2 (rightNeZeroOfMulDerivation (blockTriangularIff.1 b)))
    have f : derivationSubmodule p H μ A * g = mvPolynomialPolynomial_2 p H (-μ) g * derivationSubmodule p H μ A := gIdentity_2 (r.pow 2) (by
      have h := E.derivationSubmoduleEqPow (p := p)
      have h' := (submoduleCompletionDiagonal _).derivationSubmodule.eq.trans h
      rw [← mul_one (_ * g), ← mul_smul_comm, ← h', ← one_mul (mvPolynomialPolynomial_2 p H (-μ) g * _), ← smul_mul_assoc, ← h, mul_assoc, mul_assoc,
        ← mul_assoc g, ← mul_assoc (derivationSubmodule p H (-μ) A), ← e]
      rfl)
    exact ⟨g', c, by rw [pow_succ, mul_assoc, f, ← mul_assoc, d, mul_assoc]⟩
theorem valuationBoundIdentity_34 (a : DerivationSubmoduleDiagonalCondition H ⊤ g) (b : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g) (N : ℕ) : ∃ k, DerivationSubmoduleDiagonalCondition H ⊤ k ∧ submonoidCharZero φ (derivationSubmodule p H μ A * g) N = k * derivationSubmodule p H μ A ^ N := by
  induction N with
  | zero => exact ⟨1, isUnitOneDiagonal, by simp [submonoidCharZero]⟩
  | succ N ih =>
    obtain ⟨k, c, d⟩ := ih
    obtain ⟨g', e, f⟩ := submoduleZMod_26 E r (N + 1) g a b
    exact ⟨_, addMemIsUnitNonsingInvIff (aevalIdentity_7 c φ) e, by
      rw [submonoidCharZero, d, Matrix.map_mul, Matrix.map_pow, derivationSubmoduleIdentity, mul_assoc, ← mul_assoc _ _ g, ← pow_succ, f, mul_assoc]⟩
theorem split (a : mvPolynomialInProof_6 p H ⊤ N Γ) (b : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) Γ) : mvPolynomialInProof_6 p H (ChevalleyGroups.evalGt ⊤ μ) N (grImpl H μ Γ) ∧
    ∃ k, DerivationSubmoduleDiagonalCondition H ⊤ k ∧ derivationSubmodule p H μ A ^ N * Γ = k * (derivationSubmodule p H μ A ^ N * grImpl H μ Γ) := by
  have y := E.submoduleZeroMem_2 r a b
  generalize hY : Γ *ᵥ E.h - (p : A) ^ N • E.h = Y at y
  have y' : SubmoduleCondition H μ ⊤ (-Y) := fun i h => y i (neg_ne_zero.1 h)
  have d : ∀ N, mvPolynomialInProof_6 p H ⊤ N (derivationSubmodule p H μ A ^ N) := fun N => by
    induction N with
    | zero => exact mvPolynomialInProof_100 isUnitOneDiagonal
    | succ N ih => exact pow_succ (derivationSubmodule p H μ A) N ▸ valuationIdentity_14 ih (E.mvPolynomialInProof_273 ⟨1, isUnitOneDiagonal, (mul_one _).symm⟩)
  have dg : submoduleCompletion H μ (derivationSubmodule p H μ A ^ N) := by rw [derivationSubmodule, diagonal_pow]; exact submoduleCompletionDiagonal _
  have t := (valuationIdentity_14 (mvPolynomialInProof_100 (p := p) (E.submoduleIsUnitIffIsUnitDet y')) (valuationIdentity_14 (d N) a)).1
  have t1 := t E.h
  rw [← mulVec_mulVec, ← mulVec_mulVec, eq_add_of_sub_eq hY, mulVec_add, mulVec_smul, derivationSubmoduleEqPow_2 (s := 2) fun i h => by rw [(y i h).1]; rfl,
    derivationSubmoduleEqPow_2 (s := 1) fun i h => by rw [show H.wt i = 0 from E.submoduleInProof_174 i h, zero_dotProduct]; rfl, smul_smul, ← pow_add, one_mul, two_mul,
    ← smul_add, mulVec_smul, mulVec_add, E.mulEqComap y' y, E.addIdentity_65 y', add_comm E.h, add_neg_cancel_left, L.matrixMapSmulEq, smul_mul_assoc,
    zero_add, E.submoduleMvPolynomialEq] at t1
  have t2 : submoduleCompletion H μ (ex H (-Y) * (derivationSubmodule p H μ A ^ N * Γ)) := fun i j h => by
    have := congrFun (congrFun (gIdentity_2 (r.pow _) t1) i) j
    rw [arithmeticInProof_3, mul_diagonal, diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul, ← Int.cast_sub] at this
    refine (isUnit_of_dvd_unit ?_ E.powEqDet).mul_right_eq_zero.1 this
    have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
    have : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ ∣ 6 := by
      generalize hz : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = z
      obtain rfl | rfl | rfl | rfl : z = -2 ∨ z = -1 ∨ z = 1 ∨ z = 2 := by omega
      all_goals decide
    exact_mod_cast Int.cast_dvd_cast (α := A) _ _ this
  have t3Impl := t2.eq
  rw [mulMemSubmoduleCompletion (mulEqComap y').1 (mulEqSubmodule dg.lo b), mulMemSubmoduleCompletion dg.lo b, (mulEqComap y').2, one_mul, dg.eq] at t3Impl
  obtain ⟨Γ', e⟩ := a.2.1
  have coeffIffRange := isRegular_of_isLeftRegular_det (isRegularDet r a).left
  have s : submoduleCompletion H μ ((p : A) ^ (2 * N) • (1 : FlipCondition n A)) := by rw [smul_one_eq_diagonal]; exact submoduleCompletionDiagonal _
  have b' : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) Γ' := aIdentityAddMem b (isRegularDet r a) (by
    rw [show Γ' * Γ = (p : A) ^ (2 * N) • 1 from coeffIffRange.left (by
      dsimp only; rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])]
    exact s.lo)
  refine ⟨⟨fun x => (isRegular_of_isLeftRegular_det (isRegularDet r (d N)).left).left (gIdentity_2 (r.pow N) ?_),
    ⟨grImpl H μ Γ', by rw [← mulMemSubmoduleCompletion b b', e, s.eq]⟩, finsuppIdentity_27.1 tBoundHzEq_2⟩, _, E.submoduleIsUnitIffIsUnitDet y, by
      rw [t3Impl, ← mul_assoc, mul_eq_one_comm.1 (E.unfoldExpNegEq y), one_mul]⟩
  have := t x
  rw [← t3Impl, ← mulVec_mulVec, ← mul_assoc (ad _ _ _), ← (d N).1, zero_add, pow_add, mul_smul, mul_assoc, smul_mul_assoc, mul_assoc] at this
  dsimp only
  rw [mul_smul_comm, this]
omit r in
theorem polynomialIdentity (P : IsRegularIsAdicCompleteCondition p A) (z : SubmoduleCondition H μ ⊤ Z) (hu : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) u) (h : IsUnit (coeffEqSum H μ G'))
    (q : Pair p H μ ⊤ φ N (derivationSubmodule p H μ A * ex H Z * u) G' Γ) : ∃ Γ₀ w k, mvPolynomialInProof_6 p H (ChevalleyGroups.evalGt ⊤ μ) N Γ₀ ∧ Γ₀.map φ * u = w * Γ₀ ∧
      DerivationSubmoduleDiagonalCondition H ⊤ k ∧ constInProof φ (derivationSubmodule p H μ A * ex H Z * u) Γ N = k * (Γ₀ * derivationSubmodule p H μ A ^ N) := by
  rw [mul_assoc] at q ⊢
  obtain ⟨k, g, k1Impl, -, g1, g2, c⟩ := E.expLen P φ q.wn.2 h
  have u1 := finsuppIdentity_27.2 hu.2
  have c1 := coeffMemW q.mvPolynomialNeAeval c
  have b0Impl := mulEqSubmodule (mulEqComap z).1 u1.lo
  have b := E.finitePlaceLeInfinitePlace P g1 b0Impl g2 c1 (analyticAtGtDet (addMemIsUnitNonsingInvIff (E.submoduleIsUnitIffIsUnitDet z) ⟨hu.1, fun _ _ _ => trivial⟩))
  obtain ⟨a, k', k2Impl, e⟩ := split E P.1 (N := N) (by simpa using valuationIdentity_14 (mvPolynomialInProof_100 (p := p) k1Impl) q.up) b
  obtain ⟨k'', k3, e'⟩ := valuationBoundIdentity_34 (φ := φ) E P.1 g1 g2 N
  have dg : submoduleCompletion H μ (derivationSubmodule p H μ A) := submoduleCompletionDiagonal _
  have c2 := congrArg (grImpl H μ) c1
  rw [mulMemSubmoduleCompletion (mulEqSubmodule dg.lo g2) b, mulMemSubmoduleCompletion dg.lo g2, mulMemSubmoduleCompletion (kerRange b φ) (mulEqSubmodule dg.lo b0Impl), mulMemSubmoduleCompletion dg.lo b0Impl, mulMemSubmoduleCompletion (mulEqComap z).1 u1.lo,
    (mulEqComap z).2, one_mul, dg.eq, u1.eq, ← mul_assoc (grImpl H μ _), tBoundHzEq_2.derivationSubmodule.eq, submoduleCompletionMembership, mul_assoc, mul_assoc] at c2
  have k4 := aevalIdentity_7 k1Impl (φ ^ N : A →+* A)
  refine ⟨_, _, _, a, (gIdentity_3 P.1 c2).symm, addMemIsUnitNonsingInvIff (isAlgebraicValuation k4) (addMemIsUnitNonsingInvIff k3 k2Impl), ?_⟩
  rw [(tBoundHzEq_2.derivationSubmodule.pow_right N).eq, mul_assoc, mul_assoc, ← e, ← mul_assoc k'', ← e', mulEqPow_6 c1, Matrix.map_mul, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet k4), constInProof]
end PureShimura.sourceInProof_2
