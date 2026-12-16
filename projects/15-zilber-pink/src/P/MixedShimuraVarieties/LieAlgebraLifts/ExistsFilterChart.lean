import P.MixedShimuraVarieties.MixedLieSubalgebras.AutHasDerivAtPi
import P.MixedShimuraVarieties.LieAlgebraLifts.InsertLeSpan
import P.MixedShimuraVarieties.LieAlgebraLifts.CommuteMembership

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix PureShimura SubmoduleFinAttributeCandData
variable {g r : ℕ} {B : SubmoduleFinAttributeCandData g}

theorem existsFilter_5 (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) (P : memPts B.E.n) {c : ℝ} (hc : 0 < c) : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N →
    OptimalSubvarieties.MorGtSubmoduleCondition c p.1 → B.E.KillingFormToSubmoduleCondition P c (B.filterInProof_4 p) → IntegralIdentityLogCondition l p → TotalDegreeCondition l N → ∃ v, CardSubMembershipCondition l (C * N ^ (e + 2)) v := by
  obtain ⟨e, ms⟩ := a.l.conjInProof_46 g r c hc
  obtain ⟨C, leCiSupBddAboveRangeLe⟩ := b.powBoundInProof_36 B.E P c hc
  have c1 : (1 : ℝ) ≤ 3 ^ e := one_le_pow₀ (by norm_num)
  refine ⟨3 ^ e + |C|, e, le_add_of_le_of_nonneg c1 (abs_nonneg C), fun N l p n1 h1 h2 h3 ⟨h4, N', h5, h6Impl⟩ => ?_⟩
  obtain ⟨H, L, b1Impl, b2Impl, b3Impl⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨v, v1, v2⟩ := leCiSupBddAboveRangeLe _ _ N' h2 (SubmoduleCondition_4.submoduleSubmoduleIdentity h3.2) h6Impl
  have n2Impl : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n1
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ (3 ^ e + |C|) * N ^ (e + 2) := fun z h =>
    le_trans (by exact_mod_cast h) (((pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans_eq
      (mul_pow _ _ _)).trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg C)) (pow_le_pow_right₀ n2Impl le_self_add)
        (by positivity) (by positivity)))
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => v x.1 x.2, Sum.rec (fun x => y _ (b1Impl _ _ _).1) fun x => (v1 _ _).trans
    (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_left (by positivity))) ((pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.2 h5) 2).trans (pow_le_pow_right₀ n2Impl le_add_self)) (by positivity) (by positivity)),
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans b2Impl.symm,
    ⟨L, fun k i j => y _ (b1Impl k i j).2, b3Impl⟩, N', h6Impl.1, v2⟩

theorem existsFilterChart (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition) : BaseMvPolynomialCondition := fun g r B M δ κ β _ _ θ 𝒯 P 𝔠 c ε hM h3 hθ hc hε => by
  obtain ⟨C₁, e, c1, hd⟩ := existsFilter_5 (r := r) a b P hc
  obtain ⟨n, _, 𝔊, g1, g2⟩ := insertLeSpan (g := g) (r := r) a.G.chartImpl a.G.prodLeNorm hM hc
  obtain ⟨n', _, matrixInProof_963, continuousLinearMapInProof, subgroupInProof_2⟩ := commuteMembership b.aut b.fixedFieldMemIcc hM b.slice b.valuationLePow b.hsRange h3 hθ 𝔠
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : SiegelModularVarieties.Pt (g + r)), OptimalSubvarieties.bMemV U T < m ∧ OptimalSubvarieties.rNeDistBound U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := NormedAddCommGroupNormedSpace_2.valuationIdentity_6 (fun i : (n × n') × Fin m × Fin m => logLeFinrank (β := β) (δ := δ) a b (algebraicIndependentAlgebraic b.aut b.fixedFieldMemIcc (g1 i.1.1) (continuousLinearMapInProof i.1.2) hc)
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.2.1, i.2.2)) (matrixInProof_963 := {q | KillingFormToSubmoduleCondition P 𝔠 c q.1}) fun q h =>
      let ⟨i, u⟩ := g2 _ h.1
      let ⟨j, w⟩ := subgroupInProof_2 _ h.2.1
      ⟨((i, j), ⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), ⟨u, w, h.1⟩, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, addBound, rfl, zMod_4, hboundaryEq, hideal, baseInProof_2⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, primrecGtUnpair, wittVector, u4⟩ := hF p m
      ⟨u1, u4, u1.1, primrecGtUnpair, hd N _ p n1 u1.1 u1.2.2 primrecGtUnpair wittVector⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := minpolyIdentityGt a b l1 l2Impl r1 r2 addBound zMod_4 hboundaryEq hideal fun t m => (baseInProof_2 t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, addBound, rfl,
    fun t m => (baseInProof_2 t m).1, t2⟩

end MixedShimura.N
