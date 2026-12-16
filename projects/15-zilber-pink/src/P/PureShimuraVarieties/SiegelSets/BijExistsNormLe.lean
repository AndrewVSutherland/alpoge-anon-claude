import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraVarieties.SiegelSets.EqvBij

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.ExistsNormLeMemClosedBallIffNormTheory
open PureShimura PureShimura.Dt Matrix Complex Metric Filter Topology K
open MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory (natDegreeNeEval)
variable {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) {R b : ℕ}

def matrixEqExp (g g' : Matrix (Fin c.N) (Fin c.N) ℂ) (h : g * g' = 1) : MatrixIsOpenConvexIsConnectedData D :=
  have e : ∀ v, g *ᵥ g' *ᵥ v = v := fun v => by rw [mulVec_mulVec, h, one_mulVec]
  have e' : ∀ v, g' *ᵥ g *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_eq_one_comm.1 h, one_mulVec]
  have o : IsOpen (g.mulVec ⁻¹' c.Ω) := c.op.1.preimage (continuous_const.matrix_mulVec continuous_id)
  have a : AnalyticOnNhd ℝ (fun v => c.pt (g *ᵥ v)) (g.mulVec ⁻¹' c.Ω) := fun v m =>
    AnalyticAt.comp (g := c.pt) (f := g.mulVec) (c.analyticAtGtPolynomial.1 _ m) (natDegreeNeEval (g.mulVecLin.restrictScalars ℝ) v)
  { N := c.N
    B := c.B * g
    Ω := g.mulVec ⁻¹' c.Ω
    pt := fun v => c.pt (g *ᵥ v)
    cd := fun y => g' *ᵥ c.cd y
    op := ⟨o, c.op.2.1.linear_preimage (g.mulVecLin.restrictScalars ℝ),
      ((LinearMap.toContinuousLinearMap g'.mulVecLin).lipschitz.isBounded_image c.op.2.2.1).subset fun v m => ⟨_, m, e' v⟩,
      fun v w k => by
        rw [← mulVec_mulVec, ← mulVec_mulVec] at k
        rw [← e' v, c.op.2.2.2.1 k, e'], by rw [← Matrix.mul_assoc, c.op.2.2.2.2]⟩
    bij := ⟨fun v m => ⟨(c.bij.1 _ m).1, by rw [(c.bij.1 _ m).2, e']⟩, fun y m =>
      ⟨Set.mem_preimage.2 (Set.mem_of_eq_of_mem (e _) (c.bij.2 y m).1), by rw [e, (c.bij.2 y m).2.1], by rw [← mulVec_mulVec, e, (c.bij.2 y m).2.2]⟩⟩
    analyticAtGtPolynomial := ⟨a, (continuous_const.matrix_mulVec continuous_id).comp_continuousOn c.analyticAtGtPolynomial.2⟩
    cr := fun v m => MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.fderivEqZero L.lieInProof_3 L.lieInProof_6 (c.B * g) (a v m).differentiableAt (mem_of_superset (o.mem_nhds m) fun x k =>
      ⟨(c.bij.1 _ k).1, by rw [← (c.bij.2 _ (c.bij.1 _ k).1).2.2, (c.bij.1 _ k).2, mulVec_mulVec]⟩)
    differentiableAtGtTop := fun γ k v m => AnalyticAt.comp (g := g'.mulVec) (natDegreeNeEval g'.mulVecLin _)
      (AnalyticAt.comp (g := fun v => c.cd (arithmeticAction γ (c.pt v))) (f := g.mulVec) (c.differentiableAtGtTop γ k _ m) (natDegreeNeEval g.mulVecLin v)) }

theorem dim : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1

theorem differentiableAtEqToP (B : Matrix (Fin D.n) (Fin c.N) ℂ) (h : ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) :
    ∃ g g' : Matrix (Fin c.N) (Fin c.N) ℂ, g * g' = 1 ∧ c.B * g = B := by
  have t : (LinearMap.range B.mulVecLin).comap c.B.mulVecLin = ⊤ := Submodule.eq_top_of_nonempty_interior' _ ⟨_, mem_interior.2
    ⟨c.Ω, fun v m => (h _ (c.bij.1 v m).1).imp fun w e => e.trans ((c.bij.2 _ (c.bij.1 v m).1).2.2.symm.trans
      (congrArg _ (c.bij.1 v m).2)), c.op.1, (c.bij.2 _ MonodromyFramework.AlgImpl.memConnectedComponentInMemMem).1⟩⟩
  choose u hu using fun j => (t.ge (Submodule.mem_top (x := Pi.single j 1)) : ∃ w, B *ᵥ w = c.B *ᵥ Pi.single j 1)
  have e : B * (of u)ᵀ = c.B := Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)
  have i : IsUnit (of u)ᵀ := mulVec_injective_iff_isUnit.1 fun v w k => c.op.2.2.2.1 (by rw [← e, ← mulVec_mulVec, ← mulVec_mulVec, k])
  rw [isUnit_iff_isUnit_det] at i
  exact ⟨_, _, nonsing_inv_mul _ i, by rw [← e, mul_nonsing_inv_cancel_right _ _ i]⟩

theorem small (h : mvPowerSeries_3 D R) : ∃ c : MatrixIsOpenConvexIsConnectedData D, MvPolynomialMatrixCondition ℂ (A 106 R) c.B := by
  obtain ⟨c⟩ := MonodromyBounds.PbImpl.subringInProof_26 D
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl h.1
  have : Dd (sAImpl h.1) D 0 := ⟨h⟩
  have : mulIdentity (sAImpl h.1) c.N 0 := ⟨(dim c).trans h.2.1.1⟩
  obtain ⟨B, m, a⟩ := (ncardBound (ValInvImpTheory.factorialBound h.1 (j := 100)) (subgroupEquivEval (sAImpl h.1) _ 100)
    (S := fun B : Matrix (Fin D.n) (Fin c.N) ℂ => ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) (aMembership_2 (sAImpl h.1) 100)
    fun y m => ⟨_, (c.bij.2 y m).2.2⟩).1
  obtain ⟨g, g', e, rfl⟩ := differentiableAtEqToP c B m
  rw [ValInvImpTheory.addIdentity_4] at a
  exact ⟨matrixEqExp c g g' e, fun j => ValInvImpTheory.addIdentity_4 (j := 1) (k := 105) ▸ (ForAllDataInProof.algebraicIndependentAlgebraic_2.2.2 _ _ (ValInvImpTheory.factorialBound h.1)).2 fun i => a (j.1, j.2.1, i)⟩

def G (v : Fin c.N → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ c.B *ᵥ v = D.co D.y₀ y
variable {c} {v : Fin c.N → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem G.contDiffAtEqFderiv (h : G c v y) : c.cd y = v := c.op.2.2.2.1 ((c.bij.2 y h.1).2.2.trans h.2.symm)
theorem G.zModIff (h : G c v y) : v ∈ c.Ω := h.contDiffAtEqFderiv ▸ (c.bij.2 y h.1).1
theorem G.mvPolynomialEqAeval (h : G c v y) : c.pt v = y := h.contDiffAtEqFderiv ▸ (c.bij.2 y h.1).2.1
theorem bijMvPolynomial (h : y ∈ D.X) : G c (c.cd y) y := ⟨h, (c.bij.2 y h).2.2⟩
theorem bijMvPolynomial_2 (h : v ∈ c.Ω) : G c v (c.pt v) := by
  have := bijMvPolynomial (c := c) (c.bij.1 v h).1
  rwa [(c.bij.1 v h).2] at this
theorem intermediateFieldMulIdentity {s : Sc} {j : ℕ} (h : MvPolynomialMatrixCondition ℂ (s.mvPolynomialInProof_3 j) c.B) : K.CsImpl ℝ s c.B (j + 1) :=
  ⟨fun y => (K.CsImpl.subringLinearMap (K := ℝ) (z := c.B y.1 y.2.1) (h (y.1, y.2.1, ()))).al y.2.2⟩
section
variable {s : Sc} {j k : ℕ} [FInProof intermediateFieldInProof_9 s] [u : Dd s D j] [K.CsImpl ℝ s c.B k]
instance instMulIdentity_5 : mulIdentity s c.N j := ⟨(dim c).trans u.h.2.1.1⟩
theorem maxGt_9 : logDet intermediateFieldInProof_9 s (fun _ (p : (Fin c.N → ℂ) × MatrixMvPolynomialCondition D.n ℝ) => G c p.1 p.2) (max j k + 70) :=
  (inferInstance : logDet intermediateFieldInProof_9 s (fun _ (p : (Fin c.N → ℂ) × MatrixMvPolynomialCondition D.n ℝ) => p.2 ∈ D.X ∧ c.B *ᵥ p.1 = D.co D.y₀ p.2) _).up'
instance instLogDetMax {α : Type} [LstSubgroupCondition ℝ α] {f : α → Fin c.N → ℂ} {g : α → MatrixMvPolynomialCondition D.n ℝ} {i l : ℕ} [MvPolynomialCarrier_3 ℝ s f i] [MvPolynomialCarrier_3 ℝ s g l] :
    logDet intermediateFieldInProof_9 s (fun _ a => G c (f a) (g a)) (max (max j k + 70) (max i l) + 1) := maxGt_9.comp₂ (S := fun _ => G c) α f g i l
end

theorem evalBoundInProof {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {f : E → E'} {K : Set E} (k : IsCompact K) (a : AnalyticOnNhd ℝ f K) : ∀ᶠ u : ℝ in atTop, ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ u * ‖x - y‖ := by
  obtain ⟨C, h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact k (f := f) fun x m =>
    let ⟨C, t, ht, h⟩ := ((a x m).contDiffAt (n := 1)).exists_lipschitzOnWith
    ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  exact (eventually_ge_atTop (C : ℝ)).mono fun u l x m y m' =>
    (h.norm_sub_le m m').trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))
theorem existsValuationSubringAlgebraMap (D : Dt) (t : ℝ) : IsCompact (D.X ∩ closedBall 0 t) :=
  (isCompact_closedBall 0 t).inter_left (L.lieInProof_3 _ D.L _ D.mem).2.2.2.1

variable (c)
theorem toAffinePoint_6 : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖v‖ ≤ u :=
  let ⟨C, h⟩ := c.op.2.2.1.exists_norm_le
  (eventually_ge_atTop C).mono fun _ l v _ m => (h v m.zModIff).trans l
theorem expIdentity_5 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → (∀ w, (1 + t) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ u := by
  have s : (⋂ w ∈ c.Ωᶜ, {v | 1 ≤ (1 + t) * ‖w - v‖}) ⊆ c.Ω := fun v m => by_contra fun n => by
    have : 1 ≤ (1 + t) * ‖v - v‖ := Set.mem_iInter₂.1 m v n
    rw [sub_self, norm_zero, mul_zero] at this
    exact not_lt.2 this one_pos
  obtain ⟨C, h⟩ := (isCompact_of_isClosed_isBounded (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop))
    (c.op.2.2.1.subset s)).exists_bound_of_continuousOn (c.analyticAtGtPolynomial.1.continuousOn.mono s)
  exact (eventually_ge_atTop C).mono fun u l v y m k => m.mvPolynomialEqAeval ▸ (h v (Set.mem_iInter₂.2 fun w n => not_lt.1 fun q =>
    (k w q).elim fun _ p => n p.zModIff)).trans l
theorem e2 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w, u * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ u * ‖w - v‖ := by
  have k := (existsValuationSubringAlgebraMap D t).image_of_continuousOn (c.analyticAtGtPolynomial.2.mono Set.inter_subset_left)
  obtain ⟨δ, δ0, s⟩ := k.exists_cthickening_subset_open c.op.1 (Set.image_subset_iff.2 fun y m => (c.bij.2 y m.1).1)
  filter_upwards [evalBoundInProof k.cthickening (c.analyticAtGtPolynomial.1.mono s), eventually_ge_atTop δ⁻¹] with u h l v y m n w q
  have p : v ∈ c.cd '' (D.X ∩ closedBall 0 t) := ⟨y, ⟨m.1, mem_closedBall_zero_iff.2 n⟩, m.contDiffAtEqFderiv⟩
  have p' := mem_cthickening_of_dist_le w v δ _ p (by
    rw [dist_eq_norm, ← inv_mul_le_one₀ δ0]; exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans q)
  exact ⟨_, bijMvPolynomial_2 (s p'), m.mvPolynomialEqAeval ▸ h w p' v (self_subset_cthickening _ p)⟩
theorem e3Impl (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w x, G c w x → ‖w - v‖ ≤ u * ‖x - y‖ := by
  obtain ⟨F, -, hF⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [evalBoundInProof (existsValuationSubringAlgebraMap D (t + 1)) (f := fun y => F (D.co D.y₀ y)) fun y m => AnalyticAt.comp (g := F)
    (natDegreeNeEval (F.restrictScalars ℝ) _) (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.analyticAtGtSym_2 L.lieInProof_3 L.lieInProof_6 MonodromyFramework.AlgImpl.memConnectedComponentInMemMem m.1), eventually_ge_atTop (C + C)] with u h l v y m n w x m'
  have k := (norm_sub_le w v).trans ((add_le_add (hC w m'.zModIff) (hC v m.zModIff)).trans l)
  rcases le_total ‖x‖ (t + 1) with q | q
  · have := h x ⟨m'.1, mem_closedBall_zero_iff.2 q⟩ y ⟨m.1, mem_closedBall_zero_iff.2 (by linarith)⟩
    rwa [hF _ m.1, hF _ m'.1, m.contDiffAtEqFderiv, m'.contDiffAtEqFderiv] at this
  · exact k.trans (le_mul_of_one_le_right ((norm_nonneg _).trans k) (by linarith [norm_sub_norm_le x y]))

section
variable {s : Sc} [FInProof intermediateFieldInProof_9 s] [Dd s D 0] [K.CsImpl ℝ s c.B 1]
theorem finrankStrictBound : elimCard (s.mvPolynomialInProof_3 99) fun u : ℝ => ∀ v y, G c v y → ‖v‖ ≤ u := mvPolynomialValuationSubring s 99
theorem inrLeCard : elimCard (s.mvPolynomialInProof_3 99) fun p : ℝ × ℝ => ∀ v y, G c v y → (∀ w, (1 + p.1) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ p.2 := aMembership_2 s 99
theorem hasDerivAtGtEval : elimCard (s.mvPolynomialInProof_3 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w, p.2 * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ p.2 * ‖w - v‖ :=
  aMembership_2 s 99
theorem mulIdentityCardGtLe : elimCard (s.mvPolynomialInProof_3 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w x, G c w x → ‖w - v‖ ≤ p.2 * ‖x - y‖ := aMembership_2 s 99
end

theorem subMemSubmodule (h : mvPowerSeries_3 D R) (a : MvPolynomialMatrixCondition ℂ R c.B) (l : A 100 R ≤ b) : HasDerivAtCondition D b c := by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl h.1
  have : Dd (sAImpl h.1) D 0 := ⟨h⟩
  have := intermediateFieldMulIdentity (s := sAImpl h.1) (j := 0) a
  have B := ValInvImpTheory.factorialBound h.1 (j := 99)
  have l' : A 1 (A 99 R) ≤ b := ValInvImpTheory.addIdentity_4.trans_le l
  refine ⟨subringMonoMatrix a ((ValInvImpTheory.powIdentity_2 le_rfl).trans l), fun v ρ r s => ?_, fun y m => ⟨asIdealIdentity_2 B (finrankStrictBound c (s := sAImpl h.1)) (toAffinePoint_6 c) l' le_rfl _ y (bijMvPolynomial m),
    fun w q => ?_, fun x m' => ?_⟩⟩
  · have tendstoGtAtTop := one_pos.trans_le r
    refine oneLeCastForAllData B (inrLeCard c (s := sAImpl h.1)) (expIdentity_5 c) (fun t t' u t0 l k v y m n => k v y m fun w q => n w
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt q)) l' (sub_nonneg.2 r) (by rw [add_sub_cancel]) v _
      (bijMvPolynomial_2 (s (mem_ball_self (inv_pos.2 tendstoGtAtTop)))) fun w q => ⟨_, bijMvPolynomial_2 (s ?_)⟩
    rw [add_sub_cancel] at q
    rwa [mem_ball_iff_norm, ← one_div, lt_div_iff₀' tendstoGtAtTop]
  · obtain ⟨x, m', k⟩ := oneLeCastForAllData B (hasDerivAtGtEval c (s := sAImpl h.1)) (e2 c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := natDegreeNeEval_2 b y) le_rfl _ y (bijMvPolynomial m) le_rfl w (by rwa [mem_closedBall_iff_norm, ← one_div, le_div_iff₀' valuePos_23] at q)
    exact ⟨m'.zModIff, m'.mvPolynomialEqAeval ▸ k⟩
  · exact oneLeCastForAllData B (mulIdentityCardGtLe c (s := sAImpl h.1)) (e3Impl c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := natDegreeNeEval_2 b y) le_rfl _ y (bijMvPolynomial m) le_rfl _ x (bijMvPolynomial m')

theorem smallImp (h : mvPowerSeries_3 D R) (l : A 206 R ≤ b) : SubMembershipSummableCondition D R b :=
  ⟨(small h).imp fun c a => subMemSubmodule c (castLeMatrix h (ValInvImpTheory.powIdentity_2 le_rfl)) a (ValInvImpTheory.addIdentity_4.trans_le l), fun c a => subMemSubmodule c h a ((ValInvImpTheory.up le_rfl).trans l)⟩
theorem subringInProof_26 {F : ℕ → ℕ} (g : submoduleCompletion F) : BasisDifferentiableCondition (casesZero F) := fun _ R _ h l => smallImp h ((powBoundInProof_5 g (n := 99) (by omega) R).trans l)

end PureShimuraBounds.SiegelSetBounds.ExistsNormLeMemClosedBallIffNormTheory
