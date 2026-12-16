import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition2
import P.PureShimuraBounds.AlgebraicPointConditions.SboQuotientGroup
import P.PureShimuraBounds.AlgebraicPointConditions.Index
import P.PureShimuraBounds.AlgebraicPointConditions.SubringMvPolynomial
import P.PureShimuraBounds.AlgebraicPointConditions.QuotientGroupBdd
import P.PureShimuraBounds.AlgebraicPointConditions.SubgroupSubMembership

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SubgroupEqDivIffTheory.EvalSubmoduleCondition
open PureShimura PureShimura.mvPolynomialInProof_2 Matrix MvPolynomial Set PureShimuraBounds.B.subringInProof_13 SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory
variable {D : Dt} {Γ Γ' : Subgroup (memPts D.n)} {M k n r δ a b s : ℕ} {Θ : Fin r → FrameMatrix D.L D.y₀ → ℂ} {γ t : memPts D.n} {y y' : MatrixMvPolynomialCondition D.n ℝ}
  {V W : Set (MatrixMvPolynomialCondition D.n ℝ)} {K : Set ℂ} {ω ω' : ℝ}

theorem valuationLeOne_2 {f} (l : Γ' ≤ Γ) (z : IsForm D.L D.y₀ Γ k f) : IsForm D.L D.y₀ Γ' k f := ⟨z.holo, z.wt, fun γ g => z.inv γ (l g), z.bdd⟩
theorem isFormGtEval_2 (h : ∀ i, IsForm D.L D.y₀ Γ k (Θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous n) :
    IsForm D.L D.y₀ Γ (k * n) fun B => eval (Θ · B) P := by
  rw [show (fun B => eval (Θ · B) P) = ∑ d ∈ P.support, (fun _ => P.coeff d) * ∏ i, Θ i ^ d i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => isForm_4) yEqZero fun d m => ?_
  have e : ∑ i, d i = n := by rw [← p (mem_support_iff.1 m)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  have := isForm (k := 0) (f := fun _ => P.coeff d) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff d‖ ^ 2,
    fun _ _ _ => by simp⟩ (minpolyEqAevalIdentity Finset.univ fun i => isForm_3 (h i) (d i))
  rwa [zero_add, ← Finset.mul_sum, e] at this
theorem cutOutInWeight_2 (h : ∀ i, IsForm D.L D.y₀ Γ k (Θ i)) (c : CutOutOverField D.L D.y₀ Θ K δ V) : CutOutInWeight D.L D.y₀ Γ (k * δ) V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (Θ · B) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun _ => ⟨fun w => ?_, fun w P m => ?_⟩⟩
  · rintro _ ⟨P, m, n, o, rfl⟩
    exact ⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), isFormGtEval_2 h (homogeneousComponent_isHomogeneous n P)⟩
  · rintro _ ⟨P, m, n, o, rfl⟩ B u
    exact (AlgebraicNumbersMatrixIntermediate.aevalNeIdeal P _).1 (fun s z => w P m _ ⟨y, rfl, B, u, s, z, rfl⟩) n o
  · rintro _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact (AlgebraicNumbersMatrixIntermediate.aevalNeIdeal P (Θ · B)).2 (fun n o => w _ ⟨P, m, n, o, rfl⟩ B u) s z
theorem cutOutInWeightMembership (fr : SubringAddSubgroupCondition) {ι : Type} (S : Finset ι) {f : ι → Set (MatrixMvPolynomialCondition D.n ℝ)} (h : ∀ i ∈ S, CutOutInWeight D.L D.y₀ Γ δ (f i)) :
    CutOutInWeight D.L D.y₀ Γ (S.card * δ) (⋃ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨{1}, fun f m => m ▸ ⟨0, Nat.zero_le _, isForm_6⟩, Set.ext fun y => ⟨by simp, fun ⟨u, w⟩ =>
      (tor fr u).elim fun B z => absurd (w 1 rfl B z.1) one_ne_zero⟩⟩
  | insert a S n i =>
    obtain ⟨T', t', e'⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    obtain ⟨T, t, e⟩ := h a (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert, e', e, Finset.card_insert_of_notMem n, add_one_mul, add_comm]
    refine ⟨image2 (· * ·) T T', forall_mem_image2.2 fun f m g m' => ?_, Set.ext fun y => ⟨?_, fun ⟨u, w⟩ => ?_⟩⟩
    · obtain ⟨k, l, z⟩ := t f m
      obtain ⟨k', l', z'⟩ := t' g m'
      exact ⟨_, add_le_add l l', isForm z z'⟩
    · rintro (⟨u, w⟩ | ⟨u, w⟩) <;> refine ⟨u, forall_mem_image2.2 fun f m g m' B z => ?_⟩
      exacts [mul_eq_zero_of_left (w f m B z) _, mul_eq_zero_of_right _ (w g m' B z)]
    obtain ⟨B, z, o⟩ := tor fr u
    refine or_iff_not_imp_left.2 fun x => ⟨u, fun g m' => (t' g m').elim fun _ v => o _ _ _ v.2 (by_contra fun c => x ⟨u, fun f m =>
      (t f m).elim fun _ v => o _ _ _ v.2 ((mul_eq_zero.1 (w _ (mem_image2_of_mem m m') B z)).resolve_right c)⟩)⟩
theorem vMembership_26 (c : CutOutOverField D.L D.y₀ Θ K ω V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ K, σ z = z) (m : y ∈ V) (u : y' ∈ D.X)
    (e : (σ ∘ ·) '' cone D.L D.y₀ Θ {y} = cone D.L D.y₀ Θ {y'}) : y' ∈ V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨u, fun P p => e ▸ forall_mem_image.2 fun x w => ?_⟩
  have : MvPolynomial.map σ.toRingHom P = P := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (f _ ((g P p).2 d))
  rw [← this, eval_map]
  exact (eval₂_comp σ.toRingHom x P).symm.trans (by rw [m.2 P p x w, map_zero])
variable (lv : PureShimura.F.CanonicalHeightsImpl)
include lv
theorem coneIdentity_39 (h : ∀ i, IsForm D.L D.y₀ Γ k (Θ i)) (l : Γ ≤ D.subMembership M) (g : γ ∈ Γ) (y : MatrixMvPolynomialCondition D.n ℝ) :
    cone D.L D.y₀ Θ {arithmeticAction γ y} = cone D.L D.y₀ Θ {y} := by
  have c : ∀ γ ∈ Γ, ∀ y, cone D.L D.y₀ Θ {y} ⊆ cone D.L D.y₀ Θ {arithmeticAction γ y} := by
    rintro γ g y _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact ⟨_, rfl, valuationStrictBound γ B, ofRealIdentity_11 (subgroupEquiv_2 lv (l g)) u, s, z, funext fun i => congrArg (s * ·) ((h i).inv γ g _ B u).symm⟩
  exact ((c _ (inv_mem g) _).trans_eq (by rw [arithmeticActionIdentity_2])).antisymm (c γ g y)
theorem idealEqLog : ∀ γ ∈ D.subMembership 1, ∀ β ∈ D.subMembership M, γ * β * γ⁻¹ ∈ D.subMembership M := fun γ g β u =>
  ((lv D M).1 _).2 ⟨subgroupEquiv_2 lv (mul_mem (mul_mem g (subMembershipMembership lv (subgroupEquiv_2 lv u))) (inv_mem g)), fun i j => by
    rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (by
      rw [mul_apply]; exact Finset.dvd_sum fun l' _ => ((((lv D M).1 β).1 u).2 l' l).mul_left _) _⟩
theorem powMembership_28 (hg : SubMembershipSubgroupCondition D 1 b) (ixImpl : Index D.L D.y₀ Γ s) (g : γ ∈ D.subMembership 1) :
    ∃ t ∈ D.subMembership 1, (∀ i j, |t.1 i j| ≤ ((D.n * b + 1) ^ s : ℕ)) ∧ γ * t⁻¹ ∈ Γ := by
  obtain ⟨T, t1, t2⟩ := ixImpl.2
  obtain ⟨Q, _, o, oneMemPow, starIdentitySubEqAddNeg, -, oneBound, -⟩ := B.toLexInProof.qIdentity_8 (Λ := D.subMembership 1) fun γ g => t2 γ (subgroupEquiv_2 lv g)
  have : Nonempty Q := ⟨(oneBound 1 (one_mem _)).choose⟩
  obtain ⟨l, l1, l2Impl, expLeNorm⟩ := MatrixNatCastNatAbsTheory.indexStrictBound (Γ.subgroupOf (D.subMembership 1)) (starIdentitySubEqAddNeg.trans_ne Fintype.card_ne_zero) {g | subringMvPolynomial b (g : memPts D.n)} (fun ⟨x, hx⟩ => by
    have h1 : x ∈ (Subgroup.closure {γ | γ ∈ D.subMembership 1 ∧ subringMvPolynomial b γ}).toSubmonoid := hg.1 hx
    rw [Subgroup.closure_toSubmonoid] at h1
    refine Exists.snd (p := fun hy : x ∈ D.subMembership 1 => (⟨x, hy⟩ : D.subMembership 1) ∈ Submonoid.closure {g : D.subMembership 1 | subringMvPolynomial b (g : memPts D.n)}) ?_
    clear hx
    induction h1 using Submonoid.closure_induction with
    | mem y h => exact h.elim (fun h => ⟨h.1, Submonoid.subset_closure h.2⟩) fun h =>
        ⟨inv_mem_iff.1 h.1, Submonoid.subset_closure fun i j => (h.2 i j).symm⟩
    | one => exact ⟨one_mem _, one_mem _⟩
    | mul x y _ _ a c => exact ⟨mul_mem a.fst c.fst, mul_mem a.snd c.snd⟩) (⟨γ, g⟩ : D.subMembership 1)⁻¹
  refine ⟨(l.prod.1)⁻¹, inv_mem l.prod.2, fun i j => (MatrixNatCastNatAbsTheory.prodMemPts l l1 i j).2.trans ?_, expLeNorm⟩
  exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) (l2Impl.le.trans (starIdentitySubEqAddNeg.trans_le (oneMemPow.trans t1)))
theorem arithmeticActionSubmodule (g : t ∈ D.subMembership 1) (z : ∀ i j, |t.1 i j| ≤ (a : ℕ)) {A : Set (MatrixMvPolynomialCondition D.n ℤ)} (a1 : ∀ x ∈ A, ∀ i, (|x i| : ℝ) ≤ ω)
    (h : D.Sub (Submodule.span ℚ (zeroLocusGt '' A))) (o : D.n * (a * ω) ≤ ω') :
    ComplexityAtMost D.L D.y₀ Γ ω' (fixedFieldMemIcc Γ (arithmeticAction t '' existsSurjectiveMapRingHom D.L D.y₀ (Submodule.span ℚ (zeroLocusGt '' A)))) := by
  refine ⟨(t.1 *ᵥ ·) '' A, forall_mem_image.2 fun x m i => le_trans ?_ o, ?_⟩
  · rw [mulVec, dotProduct, Int.cast_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * ω) fun j _ => by
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (by exact_mod_cast z i j) (a1 x m j) (abs_nonneg _) a.cast_nonneg).trans_eq (by simp))
  change D.Sub (Submodule.span ℚ (zeroLocusGt '' _)) ∧ _ = fixedFieldMemIcc Γ (existsSurjectiveMapRingHom D.L D.y₀ (Submodule.span ℚ (zeroLocusGt '' _)))
  rw [show zeroLocusGt '' ((t.1 *ᵥ ·) '' A) = (idealIdentity ℚ t).mulVecLin '' (zeroLocusGt '' A) by
    rw [image_image, image_image]; exact congrArg (· '' A) (funext fun x => funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i),
    ← Submodule.map_span]
  generalize Submodule.span ℚ (zeroLocusGt '' A) = U at h
  have e : matrixInProof_4 (idealIdentity ℚ t) = idealIdentity ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ submoduleInProof_2 (U.map (idealIdentity ℚ t).mulVecLin) ↔ ∃ y ∈ submoduleInProof_2 U, arithmeticAction t y = x := fun x => by
    rw [L.submoduleIdentity_3, e]
    rfl
  refine ⟨?_, congrArg _ (Subset.antisymm (forall_mem_image.2 fun y u => ⟨arithmeticActionMembership lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_)⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, idealIdentityIdentity_3 (subgroupEquiv_2 lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (arithmeticActionIdentity_2 t y)).mp (arithmeticActionMembership lv (inv_mem g) u.1), v⟩, rfl⟩
end PureShimuraBounds.SubgroupEqDivIffTheory.EvalSubmoduleCondition
