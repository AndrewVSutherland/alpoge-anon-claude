import P.SpecialClosureComplexity.HilbertFunctionBounds.ToHRef
import P.SpecialClosureComplexity.HilbertFunctionBounds.NormMulLeCoeUnitsInv
import P.SpecialClosureComplexity.HilbertFunctionBounds.MulMemCancelLeftSubsetRfl
import P.SpecialClosureComplexity.HilbertFunctionBounds.ExistsGenAlgebraicIndependentIff

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.MulLtMulOfLtOfLeMulLeIffLeOneLeftTheory
open Matrix PureShimura.E PureShimura.E.IsRegularIsAdicCompleteCondition PureShimura.Z.subringInProof PureShimura.L IsUltrametricDist ExistsSubsetImageFiniteAndNonsingTheory MaximalTowTheory PureShimura.GaloisActionOnPoints.K
open W (aevalIff_2 IsStarProjectionCondition)
open SiegelModularVarieties.F (submoduleMatrix submoduleMatrix_9 ModelClosedConditionCondition_2 ModelClosedConditionCondition ClosedImpl Subvariety dim)
variable {l : ℕ} [Fact l.Prime] {D : Dt} {M a b B : ℕ} {ε : FlipCondition D.n ℚ_[l]} {n : ℕ} {A u v : FlipCondition n ℚ_[l]} {s t : ℚ_[l]}

def ex (A : FlipCondition n ℚ_[l]) (s : ℚ_[l]) : FlipCondition n ℚ_[l] := IsNilpotent.exp (s • A)
theorem addEqMul (h : IsNilpotent A) (s t : ℚ_[l]) : ex A (s + t) = ex A s * ex A t := by
  rw [ex, add_smul]
  exact IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)
theorem oneIdentity : ex A 0 = 1 := by rw [ex, zero_smul, IsNilpotent.exp_zero]
theorem unfoldExpNegEq (h : IsNilpotent A) (e : s + t = 0) : ex A s * ex A t = 1 := by rw [← addEqMul h, e, oneIdentity]
theorem mulIdentity_46 (h : IsNilpotent A) (e : A * (A * u) = 0) : ex A s * u = u + s • (A * u) := by
  obtain ⟨k, h⟩ := h
  rw [ex, IsNilpotent.exp_eq_sum (k := k + 2) (by rw [smul_pow, pow_add A, h, zero_mul, smul_zero]), Finset.sum_mul, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
      rw [smul_pow, pow_succ A, pow_succ A, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, e]; simp]
  simp [add_comm]
theorem sumLeCard (h : IsNilpotent A) : ∃ c : ℕ, ∀ (b : ℕ) s, ‖s‖ ≤ (l : ℝ) ^ b → ‖ex A s‖ ≤ (l : ℝ) ^ (c * (b + 1)) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range k, ‖(i.factorial : ℚ)⁻¹ • A ^ i‖) (expLeY (l := l))
  refine ⟨c + k, fun b s p => ?_⟩
  rw [ex, IsNilpotent.exp_eq_sum (k := k) (by rw [smul_pow, h, smul_zero])]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => ?_
  rw [smul_pow, smul_comm, norm_smul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) p i) ((Finset.single_le_sum (fun _ _ => norm_nonneg _) m).trans e.le)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ expLeY.le (by nlinarith [Finset.mem_range.1 m, Nat.zero_le (c * b)])
theorem normLePow_62 (h : IsNilpotent A) (z : A ≠ 0) : ∃ c : ℕ, ∀ s, ‖ex A s‖ ≤ 1 → ‖s‖ ≤ (l : ℝ) ^ c := by
  obtain ⟨k, p, q⟩ : ∃ k, A * A ^ k ≠ 0 ∧ A * (A * A ^ k) = 0 := by_contra fun c => by
    obtain ⟨k, h⟩ := h
    have : ∀ k, A * A ^ k ≠ 0 := fun k => k.rec (by simpa using z) fun k i e => c ⟨k, i, by rwa [pow_succ'] at e⟩
    exact this k (by rw [h, mul_zero])
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (‖A ^ k‖ / ‖A * A ^ k‖) (expLeY (l := l))
  refine ⟨c, fun s m => le_trans ((le_div_iff₀ (norm_pos_iff.2 p)).2 ?_) e.le⟩
  rw [← norm_smul, ← sub_eq_iff_eq_add'.2 (mulIdentity_46 h q), sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) m)) (norm_neg _).le)
theorem normLeOneInProof_35 (h : ‖u - 1‖ < 1) : ‖u‖ ≤ 1 := (unfoldInl h).elim fun _ p => p.2.1
theorem normStrictBound_3 (h : ‖u - 1‖ < 1) (h' : ‖v - 1‖ < 1) : ‖u * v - 1‖ < 1 := by
  rw [show u * v - 1 = u * (v - 1) + (u - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt (((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (normLeOneInProof_35 h))).trans_lt h') h)
theorem subringMembership_11 (h : ‖u - 1‖ < 1) (e : u * v = 1) : ‖v - 1‖ < 1 := by
  obtain ⟨w, p, -, q⟩ := unfoldInl h
  obtain rfl : w = v := by rw [← mul_one w, ← e, ← mul_assoc, mul_eq_one_comm.1 p, one_mul]
  rw [norm_sub_rev, show 1 - w = (u - 1) * w by rw [sub_mul, p, one_mul]]
  exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) q)).trans_lt h
variable (o : SubringLamCondition D M ε) {A : FlipCondition D.n ℚ_[l]} (h : IsNilpotent A)
def UniformBoundsImpl (b B : ℕ) : Subgroup (subgroupInProof_70 o) where
  carrier := {g | ∃ s, (‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B) ∧ ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex A (-t) * Q o g * ex A (s + t) - 1‖ < 1}
  one_mem' := ⟨0, by simp, fun t _ => by rw [map_one, mul_one, unfoldExpNegEq h (by ring), sub_self, norm_zero]; exact one_pos⟩
  mul_mem' := fun {g g'} ⟨s, p, q⟩ ⟨s', p', q'⟩ => ⟨s' + s, ⟨(norm_add_le_max _ _).trans (max_le p'.1 p.1),
    (norm_add_le_max _ _).trans (max_le p'.2 p.2)⟩, fun t m => by
      have := normStrictBound_3 (q t m) (q' (s + t) ((norm_add_le_max _ _).trans (max_le p.2 m)))
      rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + t)), unfoldExpNegEq h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        ← add_assoc] at this⟩
  inv_mem' := fun {g} ⟨s, p, q⟩ => ⟨-s, by simpa using p, fun t m => subringMembership_11 (q (-s + t) ((norm_add_le_max _ _).trans
    (max_le (by simpa using p.2) m))) (by
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + _)), unfoldExpNegEq h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        mul_inv_cancel, map_one, mul_one, unfoldExpNegEq h (by ring)])⟩
theorem normBoundInProof_144 {g : subgroupInProof_70 o} (m : g ∈ UniformBoundsImpl o h b B) : ∃ s, ‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B ∧ ‖Q o g * ex A s - 1‖ < 1 :=
  m.imp fun s p => ⟨p.1.1, p.1.2, by simpa [oneIdentity] using p.2 0 (by simp)⟩
theorem lNeCard (mulBoundInProof : DerivationCondition) (c : SubfieldExplicitInequalities D) (M0 : 0 < M) {Z : MatrixMvPolynomialCondition D.n ℚ_[l]} (z : ε *ᵥ Z = Z) (h : IsNilpotent (ad D.L ℚ_[l] Z)) (z0 : Z ≠ 0) :
    ∃ c : ℕ, ∀ b B, b + c ≤ B → ∃ α : Fin (l ^ b) → subgroupInProof_70 o, (∀ j, α j ∈ UniformBoundsImpl o h (b + c) B) ∧
      ∀ j j', α j * (α j')⁻¹ ∈ subgroupInProof_12 o 1 → j = j' := by
  obtain ⟨c₀, e₀⟩ := sumLeCard h
  obtain ⟨c₁, e₁⟩ := normLePow_62 h fun e => z0 (injectiveLieAlgebra D.mem (e.trans (map_zero (matrixInProof_14 D.L ℚ_[l])).symm))
  have p0 := zero_lt_one.trans (expLeY (l := l))
  have mvPolynomialInProof : ad D.L ℚ_[l] Z * (1 - ε) = 0 := ext_iff_mulVec.2 fun x => by
    rw [mul_sub, mul_one, ← o.pl.1.2.1, sub_mulVec, ← mulVec_mulVec, mulVecDotProductEq, mulVec_neg, mulVec_mulVec, o.pl.1.2.1, ← mulVec_mulVec, z,
      sub_self, zero_mulVec]
  have k1Impl : ∀ s, ex (ad D.L ℚ_[l] Z) s * (1 - ε) = 1 - ε := fun s => by rw [mulIdentity_46 h (by rw [mvPolynomialInProof, mul_zero]), mvPolynomialInProof, smul_zero, add_zero]
  have k2Impl : ∀ B s, ‖s‖ ≤ (l : ℝ) ^ B → ∃ g : subgroupInProof_70 o, ∀ t, ‖t‖ ≤ (l : ℝ) ^ B →
      ‖ex (ad D.L ℚ_[l] Z) (-t) * Q o g * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun B s p => by
    obtain ⟨R, tendstoGtAtTop, hR⟩ : ∃ R > 0, ∀ s, ‖s‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) s‖ ≤ R := ⟨_, by positivity, e₀ B⟩
    have e : ad D.L ℚ_[l] (-s • Z) = -s • ad D.L ℚ_[l] Z := map_smul (matrixInProof_14 D.L ℚ_[l]) _ _
    obtain ⟨α, m, q⟩ := mulBoundInProof D l M (-s • Z) c M0 o.isRelPrimeBind (e ▸ h.smul _) (2 * R * R)⁻¹ (by positivity)
    rw [e] at q
    have k : ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) (-t) * idealEqFinrank ℚ_[l] α * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun t x => by
      rw [← unfoldExpNegEq h (show -t + -s + (s + t) = 0 by ring), addEqMul h (-t), ← sub_mul, ← mul_sub]
      refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul (hR _ (by rwa [norm_neg])) ((normIff_3 (by positivity)).2 q).le (norm_nonneg _) tendstoGtAtTop.le)
        (hR _ ((norm_add_le_max _ _).trans (max_le p x))) (norm_nonneg _) (by positivity))).trans_lt ?_
      field_simp; norm_num
    have i : idealEqFinrank ℚ_[l] α * idealEqFinrank ℚ_[l] α⁻¹ = 1 := by rw [← map_mul, mul_nonsing_inv _ (isUnitDet_4 (subsemiringDep_8 m)), map_one]
    have y := k 0 (by simp)
    have y' := k (-s) (by rwa [norm_neg])
    rw [neg_zero, oneIdentity, one_mul, add_zero] at y
    rw [neg_neg, add_neg_cancel, oneIdentity, mul_one] at y'
    replace y' := subringMembership_11 y' (v := idealEqFinrank ℚ_[l] α⁻¹ * ex (ad D.L ℚ_[l] Z) (-s)) (by
      rw [← mul_assoc, mul_assoc _ _ (idealEqFinrank _ α⁻¹), i, mul_one, unfoldExpNegEq h (by ring)])
    obtain ⟨g, rfl⟩ := mk o ((subfieldIff_3 o.pl).2 ⟨m, by
      rw [o.mvPolynomialNeAeval m, ← k1Impl s, ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (normLeOneInProof_35 y) (norm_nonneg _) (castAddNeNatAdd_2 o.pl)), by
      rw [o.mvPolynomialNeAeval (arithmeticActionEqPow m), ← k1Impl (-s), ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (normLeOneInProof_35 y') (norm_nonneg _) (castAddNeNatAdd_2 o.pl))⟩)
    exact ⟨g, k⟩
  refine ⟨c₁, fun b B e => ?_⟩
  have nz : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ = ‖(z : ℚ_[l])‖ * l ^ (b + c₁) := fun z => by
    rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  have n1 : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ ≤ l ^ (b + c₁) := fun z =>
    (nz z).trans_le (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one z))
  choose g hg using fun j : Fin (l ^ b) => k2Impl B _ ((n1 j).trans (pow_le_pow_right₀ expLeY.le e))
  refine ⟨g, fun j => ⟨_, ⟨n1 j, (n1 j).trans (pow_le_pow_right₀ expLeY.le e)⟩, hg j⟩, fun j j' m => ?_⟩
  have y := hg j 0 (by simp)
  have y' := hg j' 0 (by simp)
  rw [neg_zero, oneIdentity, one_mul, add_zero] at y y'
  have := e₁ (-(((j : ℤ) : ℚ_[l]) / l ^ (b + c₁)) + ((j' : ℤ) : ℚ_[l]) / l ^ (b + c₁)) (by
    have := normLeOneInProof_35 (normStrictBound_3 (normStrictBound_3 (subringMembership_11 y (v := ex _ (-_) * Q o (g j)⁻¹) (by
      rw [← mul_assoc, mul_assoc (Q o _), unfoldExpNegEq h (add_neg_cancel _), mul_one, ← map_mul, mul_inv_cancel, map_one]))
      ((subgroupIffNorm.1 m).trans_lt (inv_lt_one_of_one_lt₀ (by simpa using expLeY (l := l))))) y')
    rwa [mul_assoc _ (Q o (g j)⁻¹), ← map_mul, inv_mul_cancel_left, ← mul_assoc, mul_assoc _ (Q o (g j')⁻¹), ← map_mul,
      inv_mul_cancel, map_one, mul_one, ← addEqMul h] at this)
  rw [neg_add_eq_sub, ← sub_div, ← Int.cast_sub, nz, pow_add, ← mul_assoc, mul_le_iff_le_one_left (by positivity),
    ← le_div_iff₀ (by positivity), one_div, ← inv_pow, ← Padic.norm_p (p := l)] at this
  have := Int.eq_zero_of_abs_lt_dvd (natDegreeBound this) (by
    have := j.2; have := j'.2
    rw [← Nat.cast_pow, abs_lt]; omega)
  omega
theorem towerImpl (cn : AutomorphicForms.BasisAevalIdentityCondition) (ch : MonodromyFramework.BasisDifferentiableCondition) (boundedDegreePolynomial : SubringBaseCondition) (al : CharZeroFamCondition) (n1 : submoduleMatrix) (kroneckerMapEqTrace : ModelClosedConditionCondition) (M0 : 0 < M) (M3Impl : 3 ∣ M * l) :
    ∃ T : subgroupInProof (subgroupInProof_70 o) (MatrixMvPolynomialCondition D.n ℝ), T.Ω = D.X ∧ T.addSubgroupInProof = addSubgroupInProof o ∧ ∀ a, T.Γ a = subgroupInProof_12 o (a + 1) ∧ T.F a = finiteDimensionalAdjoin D (D.subMembership (M * l ^ (a + 1))) ∧
      T.submoduleInProof_32 a T.Ω ∧ T.zilberPinkConjectureEqToL a T.Ω = W.existsFderivContDiff D := by
  obtain ⟨c, -⟩ := ch D
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => Nat.mul_pos M0 (pow_pos mvPolynomialPolynomial _)
  have maxLeMaxRightMap : ∀ a, 3 ∣ M * l ^ (a + 1) := fun a => M3Impl.trans (mul_dvd_mul_left _ (dvd_pow_self _ a.succ_ne_zero))
  choose r θ 𝒯 b using fun a => boundedDegreePolynomial D _ (m0 a) (maxLeMaxRightMap a)
  choose k G using fun a => BallDifferentiableOnCondition.existsSubMembership (b a)
  have e : ∀ (g : subgroupInProof_70 o) γ, algebraMapIffMul γ = g.1.1 → (∀ x, g • x = arithmeticAction γ x) ∧ (matrixInProof_4 g.1.1).map Complex.ofReal = γ.1.map Int.cast := fun g γ p =>
    ⟨fun x => (congrArg (aevalIff_2 · x) p).symm.trans (arithmeticActionIdentity_13 γ x), p ▸ Matrix.ext fun _ _ => by simp [matrixInProof_4, algebraMapIffMul]⟩
  have F : ∀ a, subfieldInProof_13 D.X (fun g : subgroupInProof_70 o => D.castGt ((matrixInProof_4 g.1.1).map Complex.ofReal)) (AutomorphicForms.P.subalgebraInProof_6 D) (subgroupInProof_12 o a) = finiteDimensionalAdjoin D (D.subMembership (M * l ^ a)) := fun a =>
    funext fun k => Set.ext fun f => and_congr_right fun _ => ⟨fun p γ m x q => by
      obtain ⟨g, u, v⟩ := existsSubgroup_4 (o := o) m
      rw [← (e g γ v.symm).1, ← (e g γ v.symm).2]; exact p g u x q, fun p g m x q => by
      obtain ⟨γ, u, v⟩ := subgroupIffSubMembership.1 m
      beta_reduce; rw [(e g γ v).1, (e g γ v).2]; exact p γ u x q⟩
  refine ⟨⟨D.X, fun a => subgroupInProof_12 o (a + 1), addSubgroupInProof o, _, AutomorphicForms.P.subalgebraInProof_6 D, r, θ, 𝒯, k, fun g x => subsemiringDepMemOfEqOfMemMem (topEqAlg g), fun g h x m =>
    (castGtDistinct cn (comapIdentity_6 (topEqAlg h)) m).imp_right fun p => Eq.trans ?_ (p _), fun a b e g m => ?_, fun _ _ => gMemAddSubgroup, fun _ _ => addSubgroupMembership_8,
    fun _ _ _ p _ => mulMemAddSubgroup_3 p, addSubgroupGt, fun r a b e g p _ => mulMemSubgroup_3 (by omega) p, fun r a => addSubgroupMembership_16 r _, fun g m x p q => ?_,
    fun g k f => idealMembership_4 cn lieInProof_3 lieInProof_6 c (comapIdentity_6 (topEqAlg g)), fun a => (F _).symm ▸ G a, fun a x p y q u => ?_, n1, kroneckerMapEqTrace⟩,
    rfl, rfl, fun a => ⟨rfl, F _, ?_⟩⟩
  · exact congrArg (D.castGt · x) ((congrArg (Matrix.map · Complex.ofReal) (mulIdentity_4 _ _)).trans (Matrix.map_mul (f := Complex.ofRealHom)))
  · simpa using mulMemSubgroup_3 (a := a + 1) (by omega) (gMemAddSubgroup (one_mem (subgroupInProof_12 o 0))) m
  · obtain ⟨γ, u, v⟩ := subgroupIffSubMembership.1 m
    rw [BallDifferentiableOnCondition.invMulEqOneSubtypeEq (subMembershipLePow (maxLeMaxRightMap 0) u) (one_mem _) p (by rw [← (e g γ v).1, q, AutomorphicForms.P.arithmeticActionEqEval])] at v
    exact Subtype.ext (Units.ext (v.symm.trans idealIdentityEqOne))
  · obtain ⟨γ, v, w⟩ := ((b a).sep x p y q).1 u
    obtain ⟨g, s, t⟩ := existsSubgroup_4 (o := o) v
    exact ⟨g, s, w.trans ((e g γ t.symm).1 x).symm⟩
  · have t := al D _ _ _ _ (m0 a) (maxLeMaxRightMap a) (b a) ⊤ D.y₀ ⟨AutomorphicForms.P.mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩
    rwa [show fixedFieldMemIcc (D.subMembership _) (D.submoduleSubmodule ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact addSubgroupMembership g n.1)
      fun y n => BallDifferentiableOnCondition.xMembership ⟨n, yMemSubmodule⟩, Dt.minpolyIdentity, inf_eq_right.2 fun _ _ => yMemSubmodule] at t
theorem triTransLtEq (W : Set (MatrixMvPolynomialCondition D.n ℝ)) : rangeLeStar (subgroupInProof_12 o a) W = fixedFieldMemIcc (D.subMembership (M * l ^ a)) W := Set.ext fun _ =>
  ⟨fun ⟨g, m, x, p, e⟩ => let ⟨γ, u, v⟩ := subgroupIffSubMembership.1 m; ⟨γ, u, x, p, e.trans ((congrArg (aevalIff_2 · x) v).symm.trans (arithmeticActionIdentity_13 γ x))⟩,
    fun ⟨γ, m, x, p, e⟩ => let ⟨g, u, v⟩ := existsSubgroup_4 (o := o) m; ⟨g, u, x, p, e.trans ((congrArg (aevalIff_2 · x) v).trans (arithmeticActionIdentity_13 γ x)).symm⟩⟩

theorem subringInProof_18 (cn : AutomorphicForms.BasisAevalIdentityCondition) (ch : MonodromyFramework.BasisDifferentiableCondition) (boundedDegreePolynomial : SubringBaseCondition) (al : CharZeroFamCondition) (n1 : submoduleMatrix) (k1Impl : submoduleMatrix_9) (k2Impl : ModelClosedConditionCondition_2) (kroneckerMapEqTrace : ModelClosedConditionCondition) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (mulBoundInProof : DerivationCondition)
    (ul : E7.PrimeCoprimeCondition) (elimInProof_5 : CutOutInWeightRowCondition) (addLtR : SpanBoundMvPolynomialCondition) (bdd : NatAbsCondition_2) : latticeSubgroup := by
  intro D l _ M ε siImpl M3Impl co matrixIdentity_5 pl Z w r z Δ E hx z1Impl z0 h
  have o : SubringLamCondition D M ε := ⟨co, pl, ul D l M Fact.out M3Impl co⟩
  have l2Impl := (Fact.out : l.Prime).two_le
  obtain ⟨T, t1, t2, t3Impl⟩ := towerImpl o cn ch boundedDegreePolynomial al n1 kroneckerMapEqTrace (by omega) matrixIdentity_5
  obtain ⟨c, fx⟩ := ExistsSubsetImageFiniteAndNonsingTheory.rangeIdentity_2 (o := o) hx
  obtain ⟨S, hS⟩ := T.fin c 0
  obtain ⟨c₀, e₀⟩ := sumLeCard h
  obtain ⟨c₁, e₁⟩ := lNeCard o mulBoundInProof (notBallCountable sp siImpl) (by omega) z1Impl h z0
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => by positivity
  have f3Impl : ∀ k f, D.subringInProof_4 3 k f → f ∈ T.F 0 k := fun k f p => (t3Impl 0).2.1 ▸ BallDifferentiableOnCondition.baseSubMembershipSubset (subMembershipLePow (by simpa using matrixIdentity_5)) p
  have finsuppStrictBound := E.pos.2.2.2.1
  have SubgroupIntSubmoduleMatrixToHData : SubgroupIntSubmoduleMatrixToHData T z w := ⟨finsuppStrictBound, fun i => f3Impl _ _ (E.isHomogeneousIdentity i), fun y n => Function.ne_iff.1 fun e : z y = 0 => (E.spanBoundLeK y (t1 ▸ n)).elim
    fun a h => h.1 (by rw [e, dotProduct_zero]), fun a k f p => by
      rw [(t3Impl a).2.1] at p
      exact t1 ▸ (E.int _ k f (m0 a) p).imp fun P u => ⟨u.1, fun m => (u.2.1 m).1, u.2.2⟩,
    fun _ _ _ _ _ _ _ _ _ _ G i v w a _ b c => idealMvPowerSeries_3.existsGenAlgebraicIndependentIff G i v w a b c, k1Impl, k2Impl⟩
  have mvPolynomialInProof_9 : ∀ a W, T.submoduleInProof_32 a W → submoduleInProof_32 D (M * l ^ (a + 1)) W := fun a W s => by
    have : ∀ Y, SiegelModularVarieties.F.ClosedImpl D.X {f | ∃ k, D.subringInProof_4 (M * l ^ (a + 1)) k f} Y ↔ T.submoduleResidueField a Y := fun Y => by
      rw [subgroupInProof.closedIffMvPolynomial, BallDifferentiableOnCondition.isClosedIffTop, (t3Impl a).2.1, t1]
      exact and_congr_right fun _ => forall₃_congr fun _ _ _ => ⟨fun ⟨f, ⟨k, p⟩, q⟩ => ⟨k, f, p, q⟩, fun ⟨k, f, p, q⟩ => ⟨f, ⟨k, p⟩, q⟩⟩
    exact ⟨(this _).2 s.1, s.2.1, fun Y Y' p q => s.2.2 Y Y' ((this _).1 p) ((this _).1 q)⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * S.card * ((W.existsFderivContDiff D).factorial * (2 * w + 1) ^ W.existsFderivContDiff D) * Δ * M ^ D.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = K + (4 * c₀ + 1) * D.n ^ 2 + W.existsFderivContDiff D ^ 2 + c₁ + 1 := ⟨_, rfl⟩
  refine ⟨(l + (1 + 2 * w)) * C ^ (W.existsFderivContDiff D + 1), fun y v f B gy hf ⟨x, x1, x2Impl⟩ valuationBound_4 => ?_⟩
  obtain ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ : ∃ m, 0 < m ∧ (v + w) * w + 1 < l ^ m ∧ l ^ m ≤ (v + 2) ^ (l + (1 + 2 * w)) := by
    refine ⟨_, Nat.succ_pos _, Nat.lt_pow_succ_log_self l2Impl _, ?_⟩
    have p : ∀ k, k + 1 ≤ (v + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
    rw [Nat.pow_succ', pow_add, pow_add, pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul (by linarith [p l]) ((Nat.pow_log_le_self _ (by omega)).trans (le_trans (by nlinarith [Nat.zero_le (v * w * w)])
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (p w) (p w)))))
  rw [pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left maxLeMaxRightMap _)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right mvPolynomialPolynomial (not_lt.1 fun lt => ?_)
  have finsuppAntidiagIffDegree : Monotone fun i => m * C ^ i := fun _ _ e => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) e)
  obtain ⟨j, j0Impl⟩ := SubgroupIntSubmoduleMatrixToHData.ne x (t1 ▸ x1)
  obtain ⟨i, id, H⟩ := jEqCard SubgroupIntSubmoduleMatrixToHData (t2 ▸ fx) hS elimInProof_5 (d := W.existsFderivContDiff D) (Δ := fun a => Δ * (M * l ^ (a + 1)) ^ D.n ^ 2) (ℓ := fun i => c₀ * (m * C ^ i + 1))
    (U := fun i => UniformBoundsImpl o h (m * C ^ i) B) (y := y) (fun a R d C Y e δ => BallDifferentiableOnCondition.mulMembership addLtR (T.minpolyIdentity a) R)
    (fun a => ⟨(t3Impl a).2.2.1, (t3Impl a).2.2.2, fun k f p => by_contra fun n => by
      rw [(t3Impl a).2.1] at p
      rw [t1] at n
      exact (E.dim _ k _ f (m0 a) p (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt
        (Nat.lt_succ_self _)⟩)
    (fun a b e g p => p.imp fun s q => ⟨⟨q.1.1.trans (pow_le_pow_right₀ expLeY.le (finsuppAntidiagIffDegree e)), q.1.2⟩, q.2⟩) (fun i g p => by
      have k : ∀ g ∈ UniformBoundsImpl o h (m * C ^ i) B, ‖Q o g‖ ≤ (l : ℝ) ^ (c₀ * (m * C ^ i + 1)) := fun g p => by
        obtain ⟨s, u, -, t⟩ := normBoundInProof_144 o h p
        rw [← mul_one (Q o g), ← unfoldExpNegEq h (add_neg_cancel s), ← mul_assoc]
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (normLeOneInProof_35 t)).trans (e₀ _ _ (by rwa [norm_neg])))
      exact t2 ▸ ⟨k g p, k _ (inv_mem p)⟩)
    ((T.minpolyIdentity 0).grImpl.mul _ _ _ (f3Impl _ _ hf) _ (SubgroupIntSubmoduleMatrixToHData.isHomogeneousIdentity j)) (by omega) ⟨x, t1 ▸ x1, mul_ne_zero x2Impl j0Impl⟩ (t1 ▸ gy.1) (fun g p =>
      let ⟨s, _, u, t⟩ := normBoundInProof_144 o h p; mul_eq_zero_of_left (valuationBound_4 s _ g.2.1 u ((normIff_3 one_pos).1 t)) _) fun g a W s p n => by
      obtain ⟨r, q⟩ := (lamInProof_50 (o := o)).1 (bdd D l M ε siImpl M3Impl co matrixIdentity_5 pl _ a W (generalPosition_6 g gy) (mvPolynomialInProof_9 a W s) p (t1 ▸ n))
      refine ⟨r, fun α N B e s' u u' t => t2 ▸ q α ⟨N - a, B, ?_, ?_, Set.image_subset_iff.2 t⟩⟩
      · rw [show a + 1 + (N - a) = N + 1 by omega]; exact mvPolynomialInProof_9 N B s'
      · rw [← triTransLtEq o, ← (t3Impl a).1]
        exact Set.Subset.antisymm ((subgroupSubfieldSubset le_rfl (u.trans bInclusion)).trans (subgroupInProof.wInclusion_6 s.1)) u'
  obtain ⟨b, hb⟩ : ∃ b, b = m * C ^ i := ⟨_, rfl⟩
  have b1Impl : m ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  obtain ⟨b', e⟩ : ∃ b', b * C = (K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.existsFderivContDiff D ^ 2 + b') + c₁ := by
    obtain ⟨b', e⟩ := Nat.exists_eq_add_of_le (show K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.existsFderivContDiff D ^ 2 + c₁ ≤ b * C by
      have := Nat.mul_le_mul_right (D.n ^ 2) (show 2 * (c₀ * (b + 1)) + 1 ≤ b * (4 * c₀ + 1) by nlinarith)
      have := Nat.mul_le_mul_right (W.existsFderivContDiff D ^ 2) b1Impl
      have := Nat.le_mul_of_pos_left (K + c₁) (show 0 < b by omega)
      rw [hC]; nlinarith)
    exact ⟨b', by omega⟩
  have e' : m * C ^ (i + 1) = b * C := by rw [hb, pow_succ, mul_assoc]
  obtain ⟨α, a1, a2⟩ := e₁ _ B ((e'.trans e).ge.trans ((finsuppAntidiagIffDegree (Nat.succ_le_succ id)).trans lt.le))
  refine (H _ α (by rwa [e', e]) (by rwa [(t3Impl 0).1])).not_gt ?_
  calc _ = K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * ((v + w) * w + 1) ^ W.existsFderivContDiff D ^ 2 := by rw [hK, ← hb, mul_pow, pow_mul]; ring
    _ < l ^ K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * (l ^ m) ^ W.existsFderivContDiff D ^ 2 := Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self l2Impl) (by positivity)) (Nat.pow_le_pow_left prodEqMul.le _) (by positivity)
    _ ≤ _ := by rw [← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right mvPolynomialPolynomial (Nat.le_add_right _ _)

end PureShimura.SpecialClosureComplexity.MulLtMulOfLtOfLeMulLeIffLeOneLeftTheory
