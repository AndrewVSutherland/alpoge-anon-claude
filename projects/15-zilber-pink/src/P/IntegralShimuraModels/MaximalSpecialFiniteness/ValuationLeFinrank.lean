import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting
import P.PureShimuraVarieties.LieLattices.SubmoduleMatrixBinaryPolynomial
import P.PureShimuraVarieties.AdelicGaloisAction.ValueEqZero
import P.PureShimuraVarieties.RootsAndWeights.LieMulVecZero
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubringSubtype
import P.PureShimuraVarieties.AdelicGaloisAction.OneLtLog

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.MapComapEqMapInjectiveOfInjectiveTheory
open Matrix Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.hMulEqZero_9 PureShimura.Top.MulVecNegTopTheory Submodule
open matrixInProof_3 (ValuationPrimesFinrankCondition ContainsSpecialLinearImpl)

theorem completeSpaceCoeMemConnected (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (c2 : F.C2Impl) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) : SubringRangeCastCondition := fun D d α Λ h l a b => by
  obtain ⟨U, c, u1, primrecGtUnpair⟩ := (sp D).1
  have := (ch D).2.2.1.completeSpace_coe
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  have : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (memPts D.n) := Units.val_injective.countable
  obtain ⟨⟨γ, g⟩, y, m⟩ := nonempty_interior_of_iUnion_of_closed (f := fun γ : Λ => {x : D.X | matrixInProof_4 (α - algebraMapIffMul γ.1) *ᵥ x.1 = 0})
    (fun γ => isClosed_eq (continuous_const.matrix_mulVec continuous_subtype_val) continuous_const)
    (Set.eq_univ_of_forall fun x => let ⟨γ, g, e⟩ := b x x.2; Set.mem_iUnion.2 ⟨⟨γ, g⟩, show matrixInProof_4 (α - algebraMapIffMul γ) *ᵥ x.1 = 0 by
      rw [show matrixInProof_4 (α - algebraMapIffMul γ) = matrixInProof_4 α - matrixInProof_4 (algebraMapIffMul γ) from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mulVec, TorCondition.matrixEqArithmeticAction]
      exact sub_eq_zero.2 e⟩)
  obtain ⟨_, s, ⟨O, o, rfl⟩, m⟩ := mem_interior.1 m
  have auImpl := (((lv D 3).1 γ).1 (l g)).1
  have k : ∀ x ∈ D.X, x ∈ O → x ∈ submoduleInProof_2 ((⊥ : CoeffConstantZeroCondition D.n).comap (α - algebraMapIffMul γ).mulVecLin) := fun x p q =>
    submoduleIffMatrix.2 ((show matrixInProof_4 (α - algebraMapIffMul γ) *ᵥ x = 0 from s (a := ⟨x, p⟩) q) ▸ zero_mem _)
  have i : ∀ x, x ∈ (⊥ : CoeffConstantZeroCondition D.n).comap (α - algebraMapIffMul γ).mulVecLin ↔ α *ᵥ x = algebraMapIffMul γ *ᵥ x := fun x => by simp [sub_eq_zero]
  have n := submoduleSpanInduction ⟨y.2, fun x p x' q => (i _).2 (by
    rw [MvPolynomialIsHomogeneousCondition.colIdentity h.2.1.1, MvPolynomialIsHomogeneousCondition.colIdentity ((lv D 3).2 γ auImpl).2.2.1, (i x).1 p, (i x').1 q]), k y y.2 m⟩
  obtain ⟨t, y1Impl, -⟩ := primrecGtUnpair y y.2
  obtain ⟨_, rfl, w⟩ := (dimInProof_3 D U y t.1).2.2 O {_} o m (Set.finite_singleton _) (fun _ e => ⟨_, _, n, e⟩) fun x p =>
    ⟨_, rfl, p.2.1, sub_mem (k x p.2.1 p.1) (k y y.2 m)⟩
  have e : D.submoduleSubmodule U y = D.X := Set.sep_eq_self_iff_mem_true.2 fun x p => sub_mem (primrecGtUnpair x p).2.1 y1Impl
  exact ⟨γ, g, ext_iff_mulVec.2 fun x => (i x).1 (sup_le (((dimInProof_2 D U y).2 t).2.2 _ _ n w) (fun z p => (i z).2
    ((a z ((u1 z).1 p)).trans ((c2 D U y γ (l g) t (e.symm ▸ auImpl.2)).2 z p).symm)) (c.sup_eq_top.ge trivial))⟩

theorem aevalEqZero_2 {n : ℕ} {X H : FlipCondition n ℚ} (h : X * H - H * X = X) : IsNilpotent X := by_contra fun z =>
  Module.Finite.not_linearIndependent_of_infinite _ (End.eigenvectors_linearIndependent'
    (LinearMap.mulRight ℚ H - LinearMap.mulLeft ℚ H) (fun k : ℕ => (k : ℚ)) Nat.cast_injective (X ^ ·) fun k =>
      ⟨End.mem_eigenspace_iff.2 (show X ^ k * H - H * X ^ k = _ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← smul_mul_assoc, ← ih]
          linear_combination (norm := noncomm_ring) X ^ k * h), fun e => z ⟨k, e⟩⟩)
theorem xIdentity_63 (D : Dt) {x} (h : IsNilpotent (ad D.L ℚ x)) : ∃ y, ad D.L ℚ x *ᵥ y = x := by_contra fun z => by
  obtain ⟨f, f1, f2⟩ := exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad D.L ℚ x).mulVecLin) z inferInstance
  have d := detNeZero (R := ℚ) D.mem
  obtain ⟨w, e⟩ : ∃ w, ∀ y, w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ y = f y := ⟨(fun i => f (Pi.single i 1)) ᵥ* (isKillingDistinct D.L ℚ)⁻¹, fun y => by
    rw [← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec, f.pi_apply_eq_sum_univ y]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg (y i * f ·) (funext fun j => by
      simp [Pi.single_apply, eq_comm]))⟩
  have c : ad D.L ℚ x *ᵥ w = 0 := eq_zero_of_mulVec_eq_zero d (funext fun i => by
    have := vecMulTransposeDotProductMulVecEq (L := D.L) x w (Pi.single i 1)
    rwa [e, show f (ad D.L ℚ x *ᵥ Pi.single i 1) = 0 from f2.le ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩, neg_zero, traceIdentityTraceMulCommEq,
      single_one_dotProduct] at this)
  have := mulIdentity_3 (L := D.L) x w
  rw [c, valueEqZero, eq_comm, sub_eq_zero] at this
  exact f1 (by rw [← e, traceIdentity, (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_left this.symm h)).eq_zero])

theorem valuationLeFinrank (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) : SubalgebraCastCondition := fun D c 𝔱 U b r => by
  have t := r.1
  have logDetGt := ((dimInProof_2 D U c).2 t).2.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := valueEqZero_126 addBound_3 sp t.1 logDetGt
  have iq := LinearMap.ker_eq_bot.1 (linearMapEqBot inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := castInProof_8 hom ℝ
  have hq := castInProof_8 hom ℚ
  have toFunFinsupp := uEqSubmodule la
  have ez := matrixEqCast_2 φ
  rw [← ez] at z hr
  refine ⟨D₁, 𝔱.comap (φ.map Int.cast).mulVecLin, φ, c - φ.map Int.cast *ᵥ D₁.y₀, ?_⟩
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → IntegralExpansions.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.KInProof D₁ D α (c - matrixInProof_4 α *ᵥ D₁.y₀) ∧
      D.submoduleSubmodule U c = (matrixInProof_4 α *ᵥ · + (c - matrixInProof_4 α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨k1Impl, k2Impl, k3, k4⟩ := k _ rfl
    ⟨⟨k1Impl, b, r⟩, ⟨ez ▸ k2Impl, inj, la⟩, ⟨(add_sub_cancel _ _).symm, ez ▸ k3⟩, k4⟩
  intro α eα
  simp only [← eα] at iq hq hr toFunFinsupp z
  clear eα ez la hom inj φ
  have colIdentity : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ matrixInProof_4 α *ᵥ v = matrixInProof_4 α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [subIdentity, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have powIdentity_6 : ∀ x, x ∈ submoduleInProof_2 U ↔ ∃ z, matrixInProof_4 α *ᵥ z = x := fun x => by
    rw [toFunFinsupp, submoduleIdentity_3]; exact exists_congr fun z => and_iff_right yMemSubmodule
  have pderivGt : subalgebraInProof_9 D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨submoduleInfEqRight x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => colIdentity x x', by rw [← matrixIdentity_8, e]⟩⟩
    refine (map_injective_of_injective iq ((toFunFinsupp.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, colIdentity x x'⟩
    · obtain ⟨v, rfl⟩ := (powIdentity_6 w).1 c.1
      rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq t.1.1 c.2, e, e, submoduleIdentity_3]
      exact ⟨_, b ⟨yMemSubmodule, _, rfl⟩, rfl⟩
  have addBound_2 : D.cenImpl 𝔱 = 𝔱 := Submodule.ext fun a => cenIff.trans
    ((forall₂_congr fun x _ => by rw [mulVecDotProductEq, neg_eq_zero]).trans (b.2.1 a).symm)
  have nInProof_4 : ∀ y ∈ submoduleInProof_2 𝔱, ∀ a ∈ submoduleInProof_2 U, y - a ∈ submoduleInProof_2 (D.cenImpl U) → a ∈ submoduleInProof_2 𝔱 := fun y p a q o => addBound_2 ▸ submoduleIff_4.2 fun s w => by
    have n := submoduleMembership_3 (L := D.L) (W := submoduleInProof_2 U) (fun x a x' b => submoduleMembership (r.2.1 x a x' b)) s w
    refine xEqZero_13 sp t.1 logDetGt (n a q) (submoduleIff_4.2 fun u m => ?_)
    have := arithmeticEqMvPolynomial (L := D.L) s u (y - a)
    rwa [submoduleIff_4.1 o u m, submoduleIff_4.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, submoduleIff_4.1 (addBound_2.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have y1Impl := nInProof_4 c b.1.2.2 _ ((powIdentity_6 _).2 ⟨_, rfl⟩) (submoduleIff_4.2 fun u m => by
    obtain ⟨v, rfl⟩ := (powIdentity_6 u).1 m
    rw [mulVecDotProductEq, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, toFunFinsupp, Submodule.map_top]
  have fr := fun V : CoeffConstantZeroCondition D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : ValuationPrimesFinrankCondition D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨pderivGt.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← toFunFinsupp, r.2.2.1],
    fun x _ n => (xIdentity_63 D₁ n).elim fun y q => iq ((r.2.2.2 _ (toFunFinsupp.ge ⟨x, trivial, rfl⟩) (aevalEqZero_2 (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← mulIdentity_3, ← colIdentity, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, matrixInProof_4 α *ᵥ x + (c - matrixInProof_4 α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (subringSubtype _ _ _ _ _ _ pderivGt x ⟨p, yMemSubmodule⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from colIdentity x x' ▸ b.1.2.1 _ p _ q, submoduleIffMatrix.2 y1Impl⟩, fun a => ⟨fun p x q =>
    iq ((colIdentity a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 yMemSubmodule)⟩, r1⟩, ⟨hq, ⟨z, Top.U.subDepIff_2.2 fun φ ψ =>
        have := toRMemSubmodule.1 (sub_mem b.1.2.2 y1Impl); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (powIdentity_6 _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, primrecGtUnpair⟩ := subEqZero_6 U (fun w => TorCondition.wEqZero t.1) s
    have o : s - u ∈ D.cenImpl U := cenIff.2 fun x m => TorCondition.wEqZero t.1 (by
      rw [mulVec_sub, mulVecDotProductEq]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [vecMulTransposeDotProductMulVecEq, primrecGtUnpair _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, submoduleIff_8.1 (nInProof_4 _ (submoduleMembership w) _ (submoduleMembership u1)
      ((congrArg (· ∈ submoduleInProof_2 (D.cenImpl U)) (funext fun _ => Rat.cast_sub _ _)).mp (submoduleMembership o)))⟩
    have := cenIff.1 o _ (toFunFinsupp.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← colIdentity, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show isAdicCompleteIdeal 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (expIdentityLieSub D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (powIdentity_6 Y).1 a
    refine ⟨_, expMembership Y x0, ?_⟩
    have := expIdentity_6 (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := matrixInProof_4 α) (A' := ad D.L ℝ (matrixInProof_4 α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [mulVecDotProductEq, mulVecDotProductEq (matrixInProof_4 α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end PureShimura.HeckeFrobenius.MapComapEqMapInjectiveOfInjectiveTheory
