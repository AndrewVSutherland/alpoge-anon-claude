import P.IntegralShimuraModels.IntegralLieConnections.RowFoldr
import P.PureShimuraVarieties.DerivativeEstimates.BijMulVecMulVec
import P.PureShimuraVarieties.SymplecticEmbeddings.TopologicalClosureCosSqArctan

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.P
open Matrix Finset Complex Filter Topology PureShimura.L
open GaloisActionOnPoints (HasDerivAtCondition)
open matrixInProof_3 (idealEqFinrank)
open GradedRingModels (AlgebraicNumbersImpl)
variable {D : Dt} {K : HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {n : ℕ} (c : LstSubgroupCondition μ n) {y : MatrixMvPolynomialCondition D.n ℝ} {α : FlipCondition D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M}

theorem pairEqFilterCondition (α : FlipCondition D.n ℚ) : (matrixInProof_4 α).map ofReal = idealEqFinrank α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem aevalMemSubmodule (h : D.subsemiringDep D α) : AutomorphicForms.StarCastGtCondition D (matrixInProof_4 α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (bijectiveSubsetMatrix h).1.1), matrixIdentity_14 h.2.2⟩, h.2.2.2⟩
theorem subgroupZModDerivation (h : D.subsemiringDep D α) : N.IsUnitCondition D (idealEqFinrank α) := pairEqFilterCondition α ▸ AdelicGaloisAction.Ab.ofRealInProof_3 (aevalMemSubmodule h).1
def derivationInProof_97 (π : μ.M ≃ₐ[ℂ] μ.M) (d : Derivation ℂ μ.M μ.M) : Derivation ℂ μ.M μ.M :=
  .mk' (π.toLinearMap ∘ₗ d.toLinearMap ∘ₗ π.symm.toLinearMap) fun a b => by simp
theorem derivationIdentity_11 (d : Derivation ℂ μ.M μ.M) (a : μ.M) : derivationInProof_97 π d (π a) = π (d a) := congrArg (fun z => π (d z)) (π.symm_apply_apply a)
def pull (u : IsUnit (idealEqFinrank α).det) (p : μ.SubalgebraAbsoluteValueCondition α π) : LstSubgroupCondition μ n where
  t b := π (c.t b)
  δ b := derivationInProof_97 π (c.δ b)
  dt i j := by rw [derivationIdentity_11, c.dt]; split_ifs <;> simp
  ch x := π.surjective.forall.2 fun a => by simp only [(p _).1, derivationIdentity_11, c.ch _ a, map_sum, map_mul]
  sp b := by
    have e : ∀ a, derivationInProof_97 π (c.δ b) a = ∑ q, π (c.δ b (μ.v q)) * μ.ξ ((idealEqFinrank α)⁻¹ *ᵥ K.Bᵀ q) a := π.surjective.forall.2 fun a => by
      simp only [derivationIdentity_11, (p _).1, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, c.sp b a, map_sum, map_mul]
    intro a
    simp only [e, fun q => μ.ch ((idealEqFinrank α)⁻¹ *ᵥ K.Bᵀ q) a, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
theorem pullEqRow (u : IsUnit (idealEqFinrank α).det) (p : μ.SubalgebraAbsoluteValueCondition α π) (w : List (Fin n)) (b : Fin n) :
    (pull c u p).row w b = (π ∘ c.row w b) ᵥ* (idealEqFinrank α).map (algebraMap ℂ μ.M) := funext fun k => by
  have e : ∀ a, w.foldr ((pull c u p).δ · ·) (π a) = π (w.foldr (c.δ · ·) a) := fun a => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih]; exact derivationIdentity_11 _ _
  refine (congrArg (w.foldr ((pull c u p).δ · ·)) ((p _).1 _)).trans ((e _).trans ?_)
  rw [← rowEqCoeff, mulVec_single_one, dotProduct, map_sum]
  exact sum_congr rfl fun i _ => by simp
theorem pullInProof_13 (u : IsUnit (idealEqFinrank α).det) (p : μ.SubalgebraAbsoluteValueCondition α π) (hy : y ∈ D.X) (r : c.CoeffEvalCondition (matrixInProof_4 α *ᵥ y)) : (pull c u p).CoeffEvalCondition y :=
  ⟨hy, fun b => ⟨((p _).2 y hy).1.2 (r.2 b).1, π.surjective.forall.2 fun a m =>
    (congrArg (· ∈ _) (derivationIdentity_11 _ a)).mpr (((p _).2 y hy).1.2 ((r.2 b).2 a (((p _).2 y hy).1.1 m)))⟩⟩
theorem univMembership {F : Type} [CommRing F] (B : Subring F) {J : FlipCondition n F} (h : ∀ i j, J i j ∈ B) : J.det ∈ B := by
  rw [det_apply']
  exact B.sum_mem fun σ _ => B.mul_mem (intCast_mem B _) (B.prod_mem fun i _ => h _ _)
theorem inv_mem' {F : Type} [Field F] (B : Subring F) {J S : FlipCondition n F} (e : J * S = 1) (h : ∀ i j, J i j ∈ B) (d : J.det⁻¹ ∈ B)
    (i j : Fin n) : S i j ∈ B := by
  rw [← inv_eq_right_inv e, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine B.mul_mem d (univMembership B fun p q => ?_)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [B.one_mem, B.zero_mem, h p q]
theorem mulEqOne_74 (c' : LstSubgroupCondition μ n) : (of fun b u => c.δ u (c'.t b)) * (of fun u j => c'.δ j (c.t u)) = 1 := Matrix.ext fun b j => by
  rw [one_apply, mul_apply, ← ite_cond_congr (propext eq_comm), ← c'.dt, sumIdentity_47 c c']
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem lamEqS : ∃ l : ℂ →+ ℂ, (∀ z, l z = 0 ↔ IsAlgebraic ℚ z) ∧ ∀ a z, IsAlgebraic ℚ a → l (a * z) = a * l z := by
  obtain ⟨q, h⟩ := (LinearMap.range (Algebra.linearMap AlgebraicNumbersImpl ℂ)).exists_isCompl
  exact ⟨q.subtype ∘ₗ q.linearProjOfIsCompl _ h.symm, fun z => (Submodule.coe_eq_zero.trans
    (Submodule.linearProjOfIsCompl_apply_eq_zero_iff h.symm)).trans ⟨by rintro ⟨a, rfl⟩; exact mem_algebraicClosure_iff.1 a.2,
      fun a => ⟨⟨z, mem_algebraicClosure_iff.2 a⟩, rfl⟩⟩, fun a z m =>
    map_smul (q.subtype ∘ₗ q.linearProjOfIsCompl _ h.symm) (⟨a, mem_algebraicClosure_iff.2 m⟩ : AlgebraicNumbersImpl) z⟩
variable {c} in
theorem gEqInl (r : c.CoeffEvalCondition y) : (of fun b => μ.val y ∘ c.row [] b) * (K.B * of fun p a => μ.val y (c.δ a (μ.v p))) = 1 := by
  ext b a
  have := (subringInProof_10.mprInProof r.1 (fun p => subringInProof_10.mul r.1 ⟨(r.2 a).2 _ ((μ.hom y r.1).2.1 p).1, rfl⟩ (subringFoldr r [] b (K.Bᵀ p))) univ).2
  simp only [List.foldr_nil, ← c.sp, c.dt] at this
  rw [← Matrix.mul_assoc, mul_apply, one_apply]
  refine ((sum_congr rfl fun p _ => mul_comm _ _).trans this.symm).trans ?_
  rcases eq_or_ne a b with rfl | e
  · simp [(subringInProof_10.ackMembership r.1).2]
  · simp [e, e.symm, (subringInProof_10.aevalIff r.1).2]

theorem analyticAtMatrix_2 (cn : SubmoduleFiniteDimensionalCondition) (jt : MvPolynomialSpanBoundCondition) (el : GaloisActionOnPoints.IsAlgebraicSubDepCondition) : SubringIsAlgebraicCondition_2 := fun D K μ n c y B cm r hB hπ => by
  obtain ⟨l, analyticAtInProof, l1⟩ := lamEqS
  have hy := r.1
  have on := gEqInl r
  generalize K.B * (of fun p a => μ.val y (c.δ a (μ.v p))) = X₀ at on
  obtain ⟨R, hR⟩ : ∃ R : List (Fin n) → Matrix (Fin n) (Fin D.n) ℂ, R = fun w => of fun b => μ.val y ∘ c.row w b := ⟨_, rfl⟩
  have mvPolynomialInProof : ∀ x, R [] *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := fun x => Iff.trans ⟨fun e w b p => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 p)]; exact congrFun (hR ▸ e :) b, fun e => hR ▸ funext fun b => e [] b le_rfl⟩
    (((jt D K μ n c).2 y r).1 x).1
  have e0 : R [] * (D.pm y * X₀) = 1 := by
    rw [← Matrix.mul_assoc, show R [] * D.pm y = R [] from ext_iff_mulVec.2 fun x => by
      rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_sub, mvPolynomialInProof, mulVec_sub, AdelicGaloisAction.Ab.algOfRealEq hy, sub_self], hR, on]
  have e1 : D.pm y * X₀ * R [] = D.pm y := ext_iff_mulVec.2 fun x => by
    rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub, ← mvPolynomialInProof, mulVec_sub, mulVec_mulVec, hR, on, one_mulVec, sub_self]
  have e2 : D.ofRealIdentity_2 y * (D.pm y * X₀) = -I • (D.pm y * X₀) := ext_iff_mulVec.2 fun x => by
    simp only [smul_mulVec, ← mulVec_mulVec, MonodromyFramework.AlgImpl.mulVecSmulMulVecSubEq (MonodromyFramework.AlgImpl.yMemPts_2 hy)]
  generalize D.pm y * X₀ = Ξ at e0 e1 e2
  suffices ∀ k (w : Fin k → Fin n), (R (List.ofFn w) * Ξ).map l = 0 from ⟨Ξ, _, e1, fun w b a => (analyticAtInProof _).1 (by
    have := congrFun (congrFun (this _ w.get) b) a
    rwa [List.ofFn_get, hR] at this)⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | mvPolynomialInProof
  · exact fun w => by rw [List.ofFn_zero, e0]; ext b a; exact (analyticAtInProof _).2 (by rw [one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero])
  obtain ⟨Z, hZImpl⟩ : ∃ Z : (Fin k → Fin n) → FlipCondition n ℂ, Z = fun w => (R (List.ofFn w) * Ξ).map l := ⟨_, rfl⟩
  let T := fun g : FlipCondition D.n ℝ => R [] * (g.map ofReal * Ξ)
  let S := fun g : FlipCondition D.n ℝ => R [] * ((isKillingDistinct D.L ℂ)⁻¹ * ((g.map ofReal)ᵀ * isKillingDistinct D.L ℂ) * Ξ)
  have cr : Continuous fun g : FlipCondition D.n ℝ => g.map ofReal := continuous_id.matrix_map continuous_ofReal
  have gam_2 : Continuous T := continuous_const.matrix_mul (cr.matrix_mul continuous_const)
  have cS : Continuous S := continuous_const.matrix_mul ((continuous_const.matrix_mul (cr.matrix_transpose.matrix_mul
    continuous_const)).matrix_mul continuous_const)
  intro w
  obtain ⟨g1, g2⟩ := closure_minimal (t := {g | S g * T g = 1} ∩ {g | Z w * T g = ∑ u, (∏ j, S g (u j) (w j)) • (T g * Z u)})
    (by
      rintro _ ⟨α, ⟨-, -, ⟨a, -⟩, f, -⟩, rfl⟩
      obtain ⟨π, p, m⟩ := hπ α a f
      have u := subgroupZModDerivation a
      have t : idealEqFinrank α * Ξ = Ξ * T (matrixInProof_4 α) := by
        rw [← Matrix.mul_assoc Ξ, e1, ← Matrix.mul_assoc, ← f, ← AdelicGaloisAction.Ab.ofRealIdentity_15 (aevalMemSubmodule a).1, ← e1, pairEqFilterCondition, Matrix.mul_assoc,
          Matrix.mul_assoc, e0, Matrix.mul_one]
      have st : S (matrixInProof_4 α) * T (matrixInProof_4 α) = 1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc _ (idealEqFinrank α), pairEqFilterCondition, mul_assoc,
          MvPolynomialIsHomogeneousCondition.isKillingDistinct u.2 (mul_nonsing_inv _ u.1), nonsing_inv_mul _ AutomorphicForms.P.isUnitDet_3, Matrix.one_mul, e0]
      have r' := pullInProof_13 c u.1 p hy (f.symm ▸ r)
      have v : ∀ w b, (μ.val y ∘ (pull c u.1 p).row w b) ᵥ* Ξ = (R w * Ξ * T (matrixInProof_4 α)) b := fun w b => by
        rw [Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, pullEqRow, hR]
        refine congrArg (· ᵥ* Ξ) (funext fun k => (subringInProof_10.mprInProof hy (fun i => subringInProof_10.mul hy (a := π (c.row w b i))
          (z := μ.val y (c.row w b i)) ?_ (subringInProof_10.const hy (idealEqFinrank α i k))) univ).2)
        have := ((p _).2 y hy).1.2 (f.symm ▸ monomialMemK r w b i)
        exact ⟨this, (((p _).2 y hy).2 this).trans (congrArg (μ.val · _) f)⟩
      replace m : ∀ b, (pull c u.1 p).t b ∈ B := m
      generalize pull c u.1 p = c' at r' v m
      have j := mulEqOne_74 c c'
      have j1Impl := fun b u => (hB _ (m b)).2.2.2 u
      have d := univMembership B (J := of fun b u => c.δ u (c'.t b)) j1Impl
      have j2Impl := inv_mem' B j j1Impl ((hB _ d).2.2.1 (left_ne_zero_of_mul_eq_one ((subringInProof_10.mul hy ⟨(hB _ d).1, rfl⟩ ⟨univMembership (μ.O y).toSubring
        (J := of fun u j => c'.δ j (c.t u)) fun u j => (r'.2 j).2 _ (r.2 u).1, rfl⟩).2.symm.trans (by
          rw [← det_mul, j, det_one]; exact (subringInProof_10.ackMembership hy).2))))
      have dot : ∀ {s : MatrixMvPolynomialCondition D.n μ.M} (a), (∀ i, s i ∈ μ.O y) → subringInProof_10 μ y (s ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) (((μ.val y ∘ s) ᵥ* Ξ) a) :=
        fun a h => subringInProof_10.mprInProof hy (fun i => subringInProof_10.mul hy ⟨h i, rfl⟩ (subringInProof_10.const hy _)) univ
      have toPArithmeticAction : ∀ u e a, subringInProof_10 μ y (c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) ((R u * Ξ) e a) := fun u e a => hR ▸ dot a (monomialMemK r u e)
      have hValuationIdentity_15 : ∀ b a, subringInProof_10 μ y (c.δ a (c'.t b)) (T (matrixInProof_4 α) b a) := fun b a => ⟨(hB _ (j1Impl b a)).1, by
        have := (subringInProof_10.mprInProof hy (fun e => (toPArithmeticAction [] e a).mul hy ⟨(hB _ (j1Impl b e)).1, rfl⟩) univ).2
        simp only [rowEqCoeff, List.foldr_nil, ← c.ch, e0, one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at this
        rw [← this, ← Matrix.one_mul (T _), ← e0, ← v, ← (dot a (monomialMemK r' [] b)).2, rowEqCoeff, List.foldr_nil]⟩
      have vS : S (matrixInProof_4 α) = of fun u j => μ.val y (c'.δ j (c.t u)) := left_inv_eq_right_inv st (Matrix.ext fun b a => by
        refine (subringInProof_10.mprInProof hy (fun u => (hValuationIdentity_15 b u).mul hy ⟨(hB _ (j2Impl u a)).1, rfl⟩) univ).2.symm.trans
          ((congrArg _ (congrFun (congrFun j b) a)).trans ?_)
        rw [one_apply, one_apply]; split_ifs; exacts [(subringInProof_10.ackMembership hy).2, (subringInProof_10.aevalIff hy).2])
      refine ⟨st, Matrix.ext fun b a => ?_⟩
      have sp : ∀ s ∈ Submodule.span B {s | ∃ u e, u.length < k ∧ s = c.row u e},
          ∃ z, subringInProof_10 μ y (s ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) z ∧ l z = 0 := fun s h => by
        induction h using Submodule.span_induction with
        | mem s h =>
          obtain ⟨u, e, h, rfl⟩ := h
          exact ⟨_, toPArithmeticAction u e a, by simpa using congrFun (congrFun (ih _ h u.get) e) a⟩
        | zero => exact ⟨0, (congrArg (subringInProof_10 μ y · _) (zero_dotProduct _)).mpr (subringInProof_10.aevalIff hy), map_zero l⟩
        | add s s' _ _ h h' =>
          obtain ⟨z, h1, h2⟩ := h; obtain ⟨z', h3, h4⟩ := h'
          exact ⟨_, (congrArg (subringInProof_10 μ y · _) (add_dotProduct s s' _)).mpr (h1.add hy h3), by rw [map_add, h2, h4, add_zero]⟩
        | smul x s _ h =>
          obtain ⟨z, h1, h2⟩ := h
          exact ⟨_, (congrArg (subringInProof_10 μ y · _) (smul_dotProduct x.1 s _)).mpr (subringInProof_10.mul hy ⟨(hB _ x.2).1, rfl⟩ h1),
            by rw [l1 _ _ (hB _ x.2).2.1, h2, mul_zero]⟩
      obtain ⟨z, z1Impl, z2Impl⟩ := sp _ ((cn D K μ n c).2 n c' B (fun i => ⟨fun x h => (hB x h).2.2.2 i, fun j => ⟨j1Impl j i, j2Impl i j⟩⟩) k w b)
      have pm := fun u : Fin k → Fin n => B.prod_mem (t := univ) fun j _ => j2Impl (u j) (w j)
      have powMemAddSubmonoid := (z1Impl.add hy (subringInProof_10.mprInProof hy (fun u : Fin k → Fin n => subringInProof_10.mprInProof hy (fun e => ((subringInProof_10.inlMemInr hy (fun j =>
        ⟨(hB _ (j2Impl (u j) (w j))).1, rfl⟩) univ).mul hy (hValuationIdentity_15 b e)).mul hy (toPArithmeticAction (List.ofFn u) e a)) univ) univ)).2
      simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, of_apply, sub_add_cancel,
        (dot a (monomialMemK r' _ b)).2, v] at powMemAddSubmonoid
      have tMembership := fun b a => (hValuationIdentity_15 b a).2 ▸ (hB _ (j1Impl b a)).2.1
      have depInProof_5 := fun u : Fin k → Fin n => (subringInProof_10.inlMemInr hy (fun j => ⟨(hB _ (j2Impl (u j) (w j))).1, rfl⟩) univ).2 ▸ (hB _ (pm u)).2.1
      have := congrArg l powMemAddSubmonoid
      simp only [of_apply] at depInProof_5
      rw [mul_apply] at this
      simp only [map_add, z2Impl, zero_add, map_sum, mul_comm _ (T (matrixInProof_4 α) _ a), mul_assoc, l1 _ _ (tMembership _ _), l1 _ _ (depInProof_5 _)] at this
      simp only [hZImpl, vS, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_apply (N := T _), mul_apply (M := T _), map_apply,
        of_apply, mul_sum, mul_comm _ (T (matrixInProof_4 α) _ a)]
      exact this)
    ((isClosed_eq (cS.matrix_mul gam_2) continuous_const).inter (isClosed_eq (continuous_const.matrix_mul gam_2)
      (continuous_finset_sum _ fun u _ => (continuous_finset_prod _ fun j _ => cS.matrix_elem _ _).smul
        (gam_2.matrix_mul continuous_const)))) (((el D).1 y cm).2.2 (Real.pi / k))
  have t : T (NormedSpace.exp (ad D.L ℝ ((Real.pi / k) • y))) = exp (-(Real.pi / k * I)) • 1 := by
    rw [← e0, ← Matrix.mul_smul]
    refine congrArg (R [] * ·) (ext_iff_mulVec.2 fun x : Fin n → ℂ => ?_)
    rw [← mulVec_mulVec, smul_mulVec]
    refine GaloisActionOnPoints.CosAddSinAddTheory.normedSpaceEqExp_2 _ ?_
    rw [← comapIdentityEqOfRealHom, show comapIdentity ((Real.pi / k) • y) = (Real.pi / k : ℂ) • comapIdentity y from funext fun i => by simp [comapIdentity], matrixMapSmulEq, smul_mulVec,
      mulVec_mulVec, show ad D.L ℂ (comapIdentity y) * Ξ = _ from e2, smul_mulVec, smul_smul, mul_neg]
  simp only [Set.mem_setOf_eq, t, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at g1 g2
  rw [(eq_inv_smul_iff₀ (exp_ne_zero _)).2 g1, sum_eq_single w (fun u _ e => by
    obtain ⟨j, e⟩ := Function.ne_iff.1 e
    rw [prod_eq_zero (mem_univ j) (by simp [e]), zero_smul]) (by simp), smul_comm] at g2
  have := smul_right_injective _ (exp_ne_zero _) g2
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, prod_const, card_univ, Fintype.card_fin, ← exp_neg, neg_neg,
    ← exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 mvPolynomialInProof.ne' : (k : ℂ) ≠ 0), exp_pi_mul_I, neg_smul, one_smul] at this
  exact Matrix.ext fun b a => CharZero.eq_neg_self_iff.1 (congrFun (congrFun (hZImpl ▸ this :) b) a)

theorem existsCoprime (h : D.subsemiringDep D α) : ∃ d, matrixInProof_3.DenEqvCondition D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => (aevalMemSubmodule h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _)))
  have i := mul_nonsing_inv α u
  have totalDegreeIffEval : ∀ (A : FlipCondition D.n ℚ) (m : ℕ) i j, (((m * A.den : ℕ) : ℚ) * A i j).den = 1 := fun A m i j => by
    rw [← A.num_div_den i j, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 A.den_ne_zero)]
    exact_mod_cast Rat.den_intCast (m * A.num i j)
  refine ⟨α⁻¹.den * α.den, Nat.pos_of_ne_zero (mul_ne_zero α⁻¹.den_ne_zero α.den_ne_zero), h.2.2, α⁻¹, ⟨MvPolynomialIsHomogeneousCondition.fderivIdentity h.2.2.1 i,
    fun y hy => ?_⟩, nonsing_inv_mul α u, i, fun p q => ⟨totalDegreeIffEval _ _ _ _, mul_comm α.den _ ▸ totalDegreeIffEval _ _ _ _⟩⟩
  obtain ⟨x, m, rfl⟩ := (bijectiveSubsetMatrix h).2 hy
  change matrixInProof_4 α⁻¹ *ᵥ matrixInProof_4 α *ᵥ x ∈ _
  rwa [mulVec_mulVec, ← mulIdentity_4, nonsing_inv_mul α u, matrixEqOne, one_mulVec]
theorem valInProof_2 {T : GradedRingModels.subgroupInProof} {A : Subgroup T.G} {x : T.X} {a : T.F} {z : ℂ} : Val A x a z → Val ⊥ x a z :=
  fun ⟨j, f, _, g, _, h⟩ => ⟨j, f, by rintro _ rfl; simp, g, by rintro _ rfl; simp, h⟩
variable {c} in
theorem filterUpwardsSelfMemNhdsWithin (r : c.CoeffEvalCondition y) : ∀ᶠ x in 𝓝[D.X] y, c.CoeffEvalCondition x := by
  have e := fun a h => ((μ.hom y r.1).2.2.2 a h).2.2.1
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun b => e _ (r.2 b).1,
    eventually_all.2 fun b => eventually_all.2 fun p => e _ ((r.2 b).2 _ ((μ.hom y r.1).2.1 p).1)] with x m h h'
  exact ⟨m, fun b => ⟨h b, fun a o => c.sp b a ▸ sum_mem fun p _ => mul_mem (h' b p) (subringMatrixMem m o _)⟩⟩

theorem totalDegreeEqAeval (va : FiniteDimensionalFinrankCondition_2) (jt : MvPolynomialSpanBoundCondition) (evalFderiv : SubringIsAlgebraicCondition_2) (pl : AlgebraMapFintCondition) : MvPolynomialAnalyticOnNhdCondition := fun T D o m K μ ψ n a c x L prodEqZero hc coeffIffRange axImpl hL ι κ _ _ z f w b li e i => by
  have r := coeffIffRange x axImpl
  have arrGt := fun i j => let ⟨_, h⟩ := (hL _).1 (f i j).2; ((prodEqZero.val _ _ _).1 (valInProof_2 h)).1
  have ev : ∀ y, c.CoeffEvalCondition y → (∀ i j, ψ (f i j) ∈ μ.O y) → ∀ i k, subringInProof_10 μ y ((∑ j, ψ (f i j) • c.row (w j) (b j)) k)
      (∑ j, μ.val y (ψ (f i j)) * μ.val y (c.row (w j) (b j) k)) := fun y r h i k => by
    rw [Finset.sum_apply]; exact subringInProof_10.mprInProof r.1 (fun j => subringInProof_10.mul r.1 ⟨h i j, rfl⟩ ⟨monomialMemK r _ _ k, rfl⟩) univ
  refine pl D K μ _ (fun v h => by simp [sum_dotProduct, (jt D K μ n c).1 v h]) _ r.1 (fun k => (ev _ r arrGt i k).1) ?_
  filter_upwards [filterUpwardsSelfMemNhdsWithin r, eventually_all.2 fun i => eventually_all.2 fun j => ((μ.hom _ r.1).2.2.2 _ (arrGt i j)).2.2.1]
    with y r h cm
  obtain ⟨x, rfl⟩ := o.im.1.ge r.1
  have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => prodEqZero.cm x cm g _ ((prodEqZero.val _ _ _).2 ⟨p, rfl⟩)
  obtain ⟨Ξ, G, g1, g2⟩ := evalFderiv D K μ n c _ (ψ.range ⊓ (μ.O (o.pr x)).toSubring) cm r (by
    rintro _ ⟨⟨g, rfl⟩, p⟩
    exact ⟨p, al g p, fun s => ⟨⟨g⁻¹, map_inv₀ _ _⟩, ((μ.hom _ r.1).2.2.2 _ p).1 s⟩, fun i => ⟨⟨_, (hc i).2 g⟩, (r.2 i).2 _ p⟩⟩)
    fun α h s => by
      obtain ⟨g, rfl⟩ := (o.inj.2 α).2 (existsCoprime h)
      obtain ⟨π, p, -⟩ := (va T).2.1 g
      obtain ⟨π', p1, p2⟩ := prodEqZero.pull g π p
      exact ⟨π', p1, fun b => ⟨⟨_, (p2 _).trans (congrArg π' (hc b).1)⟩, ((p1 _).2 _ r.1).1.2 (s.symm ▸ (r.2 b).1)⟩⟩
  have q : ∀ i s, ((μ.val (o.pr x) ∘ ∑ j, ψ (f i j) • c.row (w j) (b j)) ᵥ* Ξ) s =
      ∑ j, μ.val (o.pr x) (ψ (f i j)) * ((μ.val (o.pr x) ∘ c.row (w j) (b j)) ᵥ* Ξ) s := fun i s => by
    simp only [vecMul, dotProduct, Function.comp_apply, (ev _ r h i _).2, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [← g1, ← vecMul_vecMul, show _ ᵥ* Ξ = 0 from funext fun s => congrArg Subtype.val (Fintype.linearIndependent_iff.1 li
    (fun i => ⟨_, (congrArg (· ∈ AlgebraicNumbersImpl) (q i s)).mpr (sum_mem fun j _ => mul_mem (mem_algebraicClosure_iff.2 (al _ (h i j)))
      (mem_algebraicClosure_iff.2 (g2 _ _ s)))⟩) ?_ i), zero_vecMul]
  have t : ∀ k, ∑ i, z i * μ.val (o.pr x) ((∑ j, ψ (f i j) • c.row (w j) (b j)) k) = 0 := fun k =>
    (subringInProof_10.mprInProof r.1 (fun i => subringInProof_10.smul r.1 (z i) ⟨(ev _ r h i k).1, rfl⟩) univ).2.symm.trans
      ((congrArg _ ((Finset.sum_apply _ _ _).symm.trans (congrFun e k))).trans (subringInProof_10.aevalIff r.1).2)
  refine (sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_sum _ _ _)).trans (sum_comm.trans (sum_eq_zero fun k _ => ?_))
  simp only [← mul_assoc, ← sum_mul, Function.comp_apply, t, zero_mul]

end PureShimura.IntegralLieConnections.P
