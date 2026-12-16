import P.PureShimuraVarieties.GaloisActionOnPoints.RTendstoUniformlyOn
import P.PureShimuraVarieties.GaloisActionOnPoints.SubIdentityEval
import P.PureShimuraVarieties.GaloisActionOnPoints.BijDenNeZero

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.GaloisActionOnPoints.EqOfNhdsWithinFgIffTheory
open Matrix Complex Filter Topology PureShimura.AutomorphicForms.P PureShimura.GaloisActionOnPoints.Ab
open AutomorphicForms (adjoinEqA)
open SiegelModularVarieties (IdealIndRenameBindData)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
open MvPolynomial (eval)
variable {D : Dt} {K : HasDerivAtCondition D} (cn : AutomorphicForms.BasisAevalIdentityCondition) (ofRealIdentity : ToRCondition) (matrixIdentityEqToP : LamBijectiveCondition) (it : DifferentiableAnalyticOnNhdCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) {k M N : ℕ} {f g f' g' : DerivationMatrixCondition D}
  {y : MatrixMvPolynomialCondition D.n ℝ} {β γ δ : memPts D.n} {c : numberFieldHeight D}

theorem subMembershipLePow (d : M ∣ N) : D.subMembership N ≤ D.subMembership M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem submoduleInProof_117 : submoduleInProof_28 D D.X := by
  exact fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem idealEqSubring : idealInProof D (matrixInProof_4 (algebraMapIffMul γ)) k f = AutomorphicForms.idealInProof D γ k f := by
  rw [K.subringEqIdeal, show matrixInProof_4 (algebraMapIffMul γ) = L.idealIdentity ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
theorem residueEqZero (ixImpl : mvPolynomialInProof_2.OneCardCondition) (D : Dt) (h : 0 < N) : ∃ Δ : Set (memPts D.n), Δ.Finite ∧ Δ ⊆ D.subMembership 3 ∧
    ∀ γ ∈ D.subMembership 3, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ D.subMembership N := by
  exact K.submoduleZModEqAlg fun z => ((ixImpl D).1 N h).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right (subMembershipLePow (one_dvd 3)) z)
theorem finiteIicSubsetDvd (h : 0 < N) : Finite {M // 3 ∣ M ∧ M ∣ N} := by
  exact ((Set.finite_Iic N).subset (t := {M | 3 ∣ M ∧ M ∣ N}) fun _ m => Nat.le_of_dvd h m.2).to_subtype

section
include cn
theorem existsSubringIdeal (m : D.subringInProof_4 M k f) (h : γ ∈ D.subMembership M) (hy : y ∈ D.X) : AutomorphicForms.idealInProof D γ k f y = f y := by
  exact (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (valuationSubringValuation cn (canonicalHeightsMulNonneg h) hy).1))
theorem subringIdentity_9 (m : D.subringInProof_4 M k f) (h : δ ∈ D.subMembership 3) (e : γ * δ⁻¹ ∈ D.subMembership M) (hy : y ∈ D.X) :
    AutomorphicForms.idealInProof D δ k f y = AutomorphicForms.idealInProof D γ k f y := by
  rw [← inv_mul_cancel_right γ δ, ← mulEqAdd_3 cn h hy]
  exact congrArg (· / _) (existsSubringIdeal cn m e (arithmeticActionMembership (canonicalHeightsMulNonneg h) hy)).symm
include mulBoundInProof in
theorem finrankLeMinpoly (ixImpl : mvPolynomialInProof_2.OneCardCondition) (h0 : 0 < M) (m : D.subringInProof_4 M k f) (h : β ∈ D.subMembership 3) : CardMonoCondition D k (AutomorphicForms.idealInProof D β k f) ∧ CardMonoCondition D k f := by
  obtain ⟨Δ, a, b, e⟩ := residueEqZero ixImpl D h0
  have : (fun γ (y : D.X) => AutomorphicForms.idealInProof D γ k f y) '' D.subMembership 3 ⊆ (fun γ (y : D.X) => AutomorphicForms.idealInProof D γ k f y) '' Δ := by
    rintro _ ⟨γ, p, rfl⟩
    exact (e γ p).imp fun δ q => ⟨q.1, funext fun y => subringIdentity_9 cn m (b q.1) q.2 y.2⟩
  refine ⟨⟨((mulBoundInProof D).2.2 β k f (canonicalHeightsMulNonneg h)).1 m.1, ((a.image _).subset this).subset ?_⟩, m.1, (a.image _).subset this⟩
  rintro _ ⟨γ, p, rfl⟩
  exact ⟨β * γ, mul_mem h p, funext fun y => (mulEqAdd_3 cn p y.2).symm⟩
theorem subringInProof_476 (d : 3 ∣ M) {S : Set (memPts D.n)} (s : D.subMembership M ≤ Subgroup.closure (S ∩ D.subMembership M)) (m : f ∈ D.castGtDet)
    (h : ∀ γ ∈ S, γ ∈ D.subMembership M → ∀ y ∈ D.X, AutomorphicForms.idealInProof D γ k f y = f y) : D.subringInProof_4 M k f := by
  have : ∀ γ ∈ Subgroup.closure (S ∩ D.subMembership M), γ ∈ D.subMembership 3 ∧ ∀ y ∈ D.X, AutomorphicForms.idealInProof D γ k f y = f y := fun γ p => by
    induction p using Subgroup.closure_induction with
    | mem γ p => exact ⟨subMembershipLePow d p.2, h γ p.1 p.2⟩
    | one => exact ⟨one_mem _, fun y hy => by
        rw [AutomorphicForms.idealInProof, arithmeticActionEqEval, show adjoinEqA D 1 = 1 from L.idealIdentityEqOne, castGtEqOne cn hy, one_pow, div_one]⟩
    | mul γ δ _ _ a b => exact ⟨mul_mem a.1 b.1, fun y hy => (mulEqAdd_3 cn b.1 hy).symm.trans
        ((congrArg (· / _) (a.2 _ (arithmeticActionMembership (canonicalHeightsMulNonneg b.1) hy))).trans (b.2 y hy))⟩
    | inv γ _ a => exact ⟨inv_mem a.1, fun y hy => (congrArg (· / _) (a.2 _ (arithmeticActionMembership (canonicalHeightsMulNonneg (inv_mem a.1)) hy)).symm).trans
        (specialLinearGroupSL2InvExplEq cn a.1 hy)⟩
  exact ⟨m, fun γ p y hy => ((div_eq_iff (pow_ne_zero k (valuationSubringValuation cn (canonicalHeightsMulNonneg p) hy).1)).1 ((this γ (s p)).2 y hy)).trans
    (mul_comm _ _)⟩
end

include matrixIdentityEqToP
theorem eventuallyMemNhdsWithinMono (h : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' := by
  exact (iffSubMembershipSubring K matrixIdentityEqToP ((((matrixIdentityEqToP D K c).2.2.2.1 _ _ _ h).2.2.2.1 g').2 (eventually_mem_nhdsWithin.mono b))).2
    (eventually_mem_nhdsWithin.mono a)
theorem mapSubMapOne (h : K.J c k f f') (a : ℂ) : K.J c k (a • f) (c.σ a • f') := by
  have := (((matrixIdentityEqToP D K c).2.2.2.1 _ _ _ h).2.2.2.2 _ _ _ (a - 1) h).2 rfl
  rwa [map_sub, map_one, sub_smul, sub_smul, one_smul, one_smul, sub_add_cancel, sub_add_cancel] at this
theorem powNeZeroIdeal {κ : Type} {θ θ' : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (h : K.idealInProof_4 c k θ θ') : IdealIndRenameBindData (θ' c.y') (c.σ ∘ θ c.y) := by
  exact ⟨_, pow_ne_zero k c.ok.2.2.2.1, funext fun i => ((matrixIdentityEqToP D K c).2.2.2.1 _ _ _ (h i)).2.2.1⟩
include it in
theorem colLeSpan {r j : ℕ} {θ θ' : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (B : BsImpl M k θ) (h : K.idealInProof_4 c k θ θ') {P : MvPolynomial (Fin r) ℂ}
    (p : P.IsHomogeneous j) (z : ∀ x ∈ D.X, eval (θ' x) (P.map (c.σ : ℂ →+* ℂ)) = 0) : ∀ x ∈ D.X, eval (θ x) P = 0 := by
  obtain ⟨⟨_, B, -⟩, -⟩ := B
  obtain ⟨_, -, u⟩ := B.full
  have a := (matrixIdentityEqToP D K c).2.2.2.2.1 _ _ _ _ _ P h p
  exact (it D _).2.2 0 _ submoduleInProof_117 isPreconnected_connectedComponentIn (fun x m => ⟨(it D _).1.1 ((u j _).2
    ⟨P, p, fun _ _ => rfl⟩).1.1 x m, 0, analyticAt_const, .of_forall fun _ => rfl⟩) _ c.ok.1 ((iffSubMembershipSubring K matrixIdentityEqToP a).1
      (eventuallyMemNhdsWithinMono matrixIdentityEqToP (mapSubMapOne matrixIdentityEqToP a 0) (fun _ _ => zero_mul _) fun x m => by simp [z x m]))
include cn it in
theorem submoduleMemSubring {r : ℕ} {η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (d : 3 ∣ M) (B : BsImpl M k η) (R : MatrixMvPolynomialCondition_25 η) {S : Set (memPts D.n)}
    (s : D.subMembership M ≤ Subgroup.closure (S ∩ D.subMembership M)) : ∃ Q : Set (MatrixMvPolynomialCondition D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.FiniteDimensionalStarCondition q) ∧
    ∀ (σ : ℂ ≃+* ℂ) (η' : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), (∀ i, (η' · i) ∈ D.castGtDet) → (∀ x ∈ D.X,
      (∃ c : numberFieldHeight D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ K.idealInProof_4 c k η η') ∧ ∃ c : numberFieldHeight D, c.y' = x ∧ K.idealInProof_4 c k η η' ∧
        ∀ γ ∈ S, ∀ i, K.J c k (AutomorphicForms.idealInProof D γ k (η · i)) (AutomorphicForms.idealInProof D γ k (η' · i))) → ∃ t : ℂ, t ≠ 0 ∧ ∀ x ∈ D.X, η' x = t • η x := by
  obtain ⟨Q, q1Impl, q2Impl, R⟩ := R
  refine ⟨Q, q1Impl, q2Impl, fun σ η' m h => ?_⟩
  choose A hA using fun i => show ∃ a : Fin r → ℂ, ∀ x ∈ D.X, η' x i = a ⬝ᵥ η x by
    obtain ⟨P, p, e⟩ := B.2.2.2.2 1 (η' · i) ((mul_one k).symm ▸ subringInProof_476 cn d s (m i) fun γ a b x hx => by
      obtain ⟨c, rfl, u, v⟩ := (h x hx).2
      exact (((((matrixIdentityEqToP D K c).2.2.2.1 _ _ _ (u i)).2.2.2.1 _).1 (eventuallyMemNhdsWithinMono matrixIdentityEqToP (v γ a i) (fun _ => existsSubringIdeal cn (B.2.2.1 i) b)
        fun _ _ => rfl)).eq_of_nhdsWithin hx).symm)
    rw [← MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.homogeneousSubmodule_one_eq_span_X,
      Submodule.mem_span_range_iff_exists_fun] at p
    obtain ⟨a, rfl⟩ := p
    exact ⟨a, fun x hx => (e x hx).trans (by simp [dotProduct])⟩
  have e : ∀ x ∈ D.X, of A *ᵥ η x = η' x := fun x hx => funext fun i => (hA i x hx).symm
  obtain ⟨t, t0, ht⟩ := R σ (of A) (fun x hx => by
    obtain ⟨c, rfl, rfl, u, v⟩ := (h x hx).1
    exact ⟨c.y, c.ok.1, (e _ hx).symm ▸ powNeZeroIdeal matrixIdentityEqToP v, u⟩) fun j P p => ⟨fun z x hx => by
      obtain ⟨c, rfl, rfl, -, v⟩ := (h x hx).1
      have := ((matrixIdentityEqToP D K c).2.2.2.1 _ _ _ ((matrixIdentityEqToP D K c).2.2.2.2.1 _ _ _ _ _ P v p)).2.2.1
      simp only [z _ c.ok.1, map_zero] at this
      rw [e _ hx]
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ c.ok.2.2.2.1), fun z => by
      obtain ⟨c, rfl, -, -, v⟩ := (h _ mvPolynomialEqSum).1
      exact colLeSpan matrixIdentityEqToP it B v p fun x hx => e x hx ▸ z x hx⟩
  exact ⟨t, t0, fun x hx => by rw [← e x hx, ht, smul_mulVec, one_mulVec]⟩

include cn it mulBoundInProof in
theorem subgroupFgIff (ixImpl : mvPolynomialInProof_2.OneCardCondition) (fg : IntermediateFieldAdjoinCondition) (el : IsAlgebraicSubDepCondition) (ex : ProConditionCondition) : SubgroupRingAutCondition := by
  intro D K Y N h0
  have h3 : 0 < 3 * N := by positivity
  obtain ⟨Δ, d1, d2, d3⟩ := residueEqZero ixImpl D h3
  obtain ⟨S, s1, s2⟩ := (Subgroup.fg_iff _).1 (fg D _ h3)
  have s3Impl : S ⊆ D.subMembership (3 * N) := s1 ▸ Subgroup.subset_closure
  have := finiteIicSubsetDvd h3
  let ι := {M // 3 ∣ M ∧ M ∣ 3 * N}
  have := Fintype.ofFinite ι
  have b := fun M : ι => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h3) M.2.1
  choose j hj using fun M => (b M).1
  choose Q q1Impl q2Impl q3Impl using fun M : ι => submoduleMemSubring (K := K) cn matrixIdentityEqToP it M.2.1 (b M).2.1 (b M).2.2 (S := S ∪ Δ) fun γ p => by
    obtain ⟨δ, u, v⟩ := d3 γ (subMembershipLePow M.2.1 p)
    rw [← inv_mul_cancel_right γ δ]
    exact mul_mem (Subgroup.closure_mono (Set.subset_inter Set.subset_union_left fun a q => subMembershipLePow M.2.2 (s3Impl q)) (s1.ge v))
      (Subgroup.subset_closure ⟨.inr u, inv_mem_iff.1 ((mul_mem_cancel_left p).1 (subMembershipLePow M.2.2 v))⟩)
  let o : ι := ⟨3, dvd_rfl, dvd_mul_right _ _⟩
  refine (ex D K _ _ _ (b o).2.1 (Σ M : ι, Fin (Y.r M)) (fun a => j a.1) (fun a x => Y.η a.1 x a.2) (algebraMapIffMul '' (S ∪ Δ)) _
    (fun a => hj a.1 ▸ (finrankLeMinpoly cn mulBoundInProof ixImpl (Nat.pos_of_dvd_of_pos a.1.2.2 h3) ((b a.1).2.1.2.2.1 a.2) (one_mem _)).2)
    ((s2.union d1).image _) (Set.forall_mem_image.2 fun γ p => (el D).2.2.1 γ (p.elim (fun p => subMembershipLePow o.2.2 (s3Impl p)) (d2 ·)))
    (Set.finite_iUnion q1Impl) fun q p => (Set.mem_iUnion.1 p).elim fun M => q2Impl M q).mono fun σ ⟨θ', f', _, m, h⟩ x hx => ?_
  have e : ∀ (d : numberFieldHeight D) γ, Eqv K (Y.w 3) (Y.η 3) d θ' (fun a : Σ M : ι, Fin (Y.r M) => j a.1) (fun a x => Y.η a.1 x a.2) f'
      (algebraMapIffMul γ) → ∀ (M : ι) i, K.J d (Y.w M) (AutomorphicForms.idealInProof D γ (Y.w M) (Y.η M · i)) (AutomorphicForms.idealInProof D γ (Y.w M) (f' ⟨M, i⟩)) :=
    fun d γ a M i => by rw [← idealEqSubring, ← idealEqSubring, hj M]; exact a.2 ⟨M, i⟩
  choose t t0 ht using fun M : ι => q3Impl M σ (fun x i => f' ⟨M, i⟩ x) (fun i => m _) fun x hx => by
    obtain ⟨⟨c, u, v, w⟩, d, u', v', w'⟩ := h x hx
    exact ⟨⟨c, u.1, u.2.1, fun q => v (Set.mem_iUnion.2 ⟨M, q⟩), fun i => hj M ▸ w ⟨M, i⟩⟩, d, u'.2.1,
      fun i => hj M ▸ v' ⟨M, i⟩, fun γ p => e d γ (w' _ ⟨γ, p, rfl⟩) M⟩
  obtain ⟨d, u, -, w⟩ := (h x hx).2
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (t o) (b o).2.1.2.1
  have mvPowerSeriesConstantCoeff_5 : τ ≠ 0 := fun z => t0 o (by rw [← hτ, z, zero_pow (b o).2.1.2.1.ne'])
  obtain ⟨c, c1, -, c2, -, -, c3Impl⟩ := (matrixIdentityEqToP D K d).2.2.2.2.2.1 τ mvPowerSeriesConstantCoeff_5
  have a : ∀ M : ι, ∀ γ ∈ D.subMembership 3, ∀ i, K.J c (Y.w M) (AutomorphicForms.idealInProof D γ (Y.w M) (Y.η M · i))
      ((t M / τ ^ Y.w M) • AutomorphicForms.idealInProof D γ (Y.w M) (Y.η M · i)) := fun M γ p i => by
    obtain ⟨δ, q, q'⟩ := d3 γ p
    have r := fun x => subringIdentity_9 cn ((b M).2.1.2.2.1 i) (d2 q) (subMembershipLePow M.2.2 q') (y := x)
    rw [c3Impl, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ mvPowerSeriesConstantCoeff_5)]
    refine eventuallyMemNhdsWithinMono matrixIdentityEqToP (e d δ (w _ ⟨δ, .inr q, rfl⟩) M i) r fun x m => ?_
    rw [Pi.smul_apply, ← r x m]
    exact (congrArg (· / _) (congrFun (ht M _ (arithmeticActionMembership (canonicalHeightsMulNonneg (d2 q)) m)) i)).trans (mul_div_assoc _ _ _)
  refine ⟨c, c1.trans u.1, c2.trans u.2.1, fun i => ?_, fun M p q => ⟨_, div_ne_zero (t0 ⟨M, p, q.mul_left 3⟩)
    (pow_ne_zero _ mvPowerSeriesConstantCoeff_5), a ⟨M, p, q.mul_left 3⟩⟩⟩
  have r := fun x => existsSubringIdeal cn ((b o).2.1.2.2.1 i) (one_mem _) (y := x)
  exact eventuallyMemNhdsWithinMono matrixIdentityEqToP (a o 1 (one_mem _) i) r fun x m => by rw [hτ, div_self (t0 o), one_smul]; exact r x m

include ofRealIdentity in
theorem matrixEqExp (c : numberFieldHeight D) (h : β ∈ D.subMembership 3) (hy : y ∈ D.X) : ∃ m : numberFieldHeight D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = arithmeticAction β y ∧
    ∀ k f, AnalyticAtCondition_2 D f (arithmeticAction β y) → K.J m k (AutomorphicForms.idealInProof D β k f) f := by
  have a := mulEqArithmeticAction (canonicalHeightsMulNonneg h)
  obtain ⟨t, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := (matrixIdentityEqToP D K c).2.2.2.2.2.2.2.2.2 _ a.1 _ hy _ (a.2.2 _ hy)
  refine ⟨t, t1, t2, t3Impl, fun k f o => (((matrixIdentityEqToP D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨t3Impl ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩⟩
  rw [ltOfLeOfNeSubAddCancel, one_pow, one_smul, univPiFinset, isHomogeneousEqEval_3, arithmeticActionIdentity_59 K ofRealIdentity h hx]
  rfl
include cn ofRealIdentity it mulBoundInProof in
theorem supportLeUniv {Y : IsSymmSubCondition D} {σ : ℂ ≃+* ℂ} (h0 : 0 < N) (h : ∀ x ∈ D.X, ∃ c : numberFieldHeight D, c.σ = σ ∧ c.y' = x ∧ TwoFamGenSymData K Y N c) :
    inrIdentitySubmodule σ (TwoFamGenSymData K Y N) := by
  refine fun y hy => ⟨?_, h y hy⟩
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨𝒯, b, -⟩ := B.1
  obtain ⟨x, hx, s, s0, e⟩ := b.model.image (σ ∘ Y.η 3 y) (fun z => b.model.ne y hy (funext fun i =>
    (map_eq_zero σ).1 (congrFun z i))) ((b.model.aevalIdentity_3 y hy).imp fun T p => ⟨p.1, fun z => p.2 ((map_eq_zero σ).1
      ((map_prod σ _ _).trans z))⟩) fun j P p z => by
    obtain ⟨c, rfl, -, u, -⟩ := h y hy
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (c.σ : ℂ →+* ℂ) c.σ.surjective P
    have := congrArg (c.σ : ℂ →+* ℂ) (colLeSpan matrixIdentityEqToP it B u (p.of_map c.σ.injective) z y hy)
    rwa [MvPolynomial.map_eval, map_zero] at this
  obtain ⟨c, rfl, rfl, u, v⟩ := h x hx
  obtain ⟨s', s1, e'⟩ := powNeZeroIdeal matrixIdentityEqToP u
  obtain ⟨β, p, rfl⟩ := (b.sep _ c.ok.1 _ hy).1 ⟨c.σ.symm (s / s'), (map_ne_zero _).2 (div_ne_zero s0 s1), funext fun i =>
    c.σ.injective ((congrFun e i).trans (by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, c.σ.apply_symm_apply,
        show c.σ _ = s' * _ from congrFun e' i, ← mul_assoc, div_mul_cancel₀ _ s1]))⟩
  obtain ⟨m, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := matrixEqExp (K := K) ofRealIdentity matrixIdentityEqToP c p c.ok.1
  obtain ⟨n, n1, n2Impl, -, powBoundInProof_3⟩ := matrixEqExp (K := K) ofRealIdentity matrixIdentityEqToP c p hx
  obtain ⟨l, l1, l2Impl, expLeNorm, -, -, logLeMul⟩ := (matrixIdentityEqToP D K m).2.2.2.2.2.2.1
  obtain ⟨d, d1, d2, d3, -, -, -, mulLePow⟩ := (matrixIdentityEqToP D K l).2.2.2.2.2.2.2.1 c (expLeNorm.trans prodEqMul).symm
  obtain ⟨a, a1, a2, -, -, -, -, a4Impl⟩ := (matrixIdentityEqToP D K d).2.2.2.2.2.2.2.1 n (n2Impl.trans d3.symm)
  have w : ∀ k (t : ℂ), ∀ f ∈ D.castGtDet, K.J c k (AutomorphicForms.idealInProof D β k f) (t • AutomorphicForms.idealInProof D β k f) → K.J a k f (t • f) := fun k t f o j => by
    have := mapSubMapOne matrixIdentityEqToP (powBoundInProof_3 k f ((it D f).1.1 o.1 _ (arithmeticActionMembership (canonicalHeightsMulNonneg p) hx))) t
    rw [n1] at this
    exact a4Impl _ _ _ _ (mulLePow _ _ _ _ ((logLeMul _ _ _).1 (modelInProof k f ((it D f).1.1 o.1 _ hy))) j) this
  refine ⟨a, by rw [a1, d1, l1, m1, n1]; rfl, a2.trans (d2.trans (l2Impl.trans maxLeMaxRightMap)), fun i => ?_, fun M q q' => (v M q q').imp
    fun t z => ⟨z.1, fun γ o i => w _ _ _ (((mulBoundInProof D).2.2 γ _ _ (canonicalHeightsMulNonneg o)).1 ((Y.bs M (Nat.pos_of_dvd_of_pos q' h0) q).2.1.2.2.1
      i).1) (eventuallyMemNhdsWithinMono matrixIdentityEqToP (z.2 _ (mul_mem o p) i) (fun x m => (mulEqAdd_3 cn p m).symm) fun x m => congrArg (t * ·) (mulEqAdd_3 cn p m).symm)⟩⟩
  have r := fun x m => (existsSubringIdeal cn (B.2.2.1 i) p (y := x) m).symm
  simpa only [one_smul] using w _ 1 _ (B.2.2.1 i).1 (eventuallyMemNhdsWithinMono matrixIdentityEqToP (u i) r fun x m => (r x m).trans (one_mul _).symm)
include cn it mulBoundInProof in
theorem existsThreePosDvdRfl (ixImpl : mvPolynomialInProof_2.OneCardCondition) (subIsSymm : MatrixSubmoduleCondition_2) (pf : submoduleSubmodule_2) (differentiableOnGtEval : IntermediateFieldCountableCondition) (sp : FullCondition_2) (natDegreeEqQ : ProConditionSubmoduleCondition) (fromBlocksIdentity : ContractibleSpaceIsPreconnected) (Y : IsSymmSubCondition D) (h0 : 0 < N) :
    ∃ b : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → ∀ x ∈ D.X, ∃ c : numberFieldHeight D, c.σ = σ ∧ c.y' = x ∧ TwoFamGenSymData K Y N c := by
  classical
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨Δ, d1, d2, d3⟩ := residueEqZero ixImpl D h0
  obtain ⟨⟨𝒢, g1, g2, continuousLinearMapInProof⟩, -⟩ := subIsSymm D K _ _ _ B
  have := finiteIicSubsetDvd h0
  have := d1.to_subtype
  have := g1.fintype
  let ι := Σ M : {M // 3 ∣ M ∧ M ∣ N}, Fin (Y.r M) × Δ
  have := Fintype.ofFinite ι
  have b := fun M : {M // 3 ∣ M ∧ M ∣ N} => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h0) M.2.1
  choose j hj using fun M => (b M).1
  have r : ∀ a : ι, CardMonoCondition D (Y.w 3 * j a.1) (AutomorphicForms.idealInProof D a.2.2 (Y.w a.1) (Y.η a.1 · a.2.1)) := fun a =>
    hj a.1 ▸ (finrankLeMinpoly cn mulBoundInProof ixImpl (Nat.pos_of_dvd_of_pos a.1.2.2 h0) ((b a.1).2.1.2.2.1 _) (d2 a.2.2.2)).1
  have P := pf D K _ _ _ B _ mvPolynomialEqSum
  choose b1Impl h1 using fun i => (differentiableOnGtEval D K _ _ _ mvPolynomialEqSum ((P 1).1 (Y.η 3 · i) (by
    rw [mul_one]; exact (finrankLeMinpoly cn mulBoundInProof ixImpl three_pos (B.2.2.1 i) (one_mem _)).2))).2.1
  choose b2Impl h2 using fun a : 𝒢 × Fin D.n × Fin D.n => (differentiableOnGtEval D K _ _ _ mvPolynomialEqSum ((P _).2 _ (g2 _ a.1.2) a.2.1 a.2.2)).2.1
  choose b3Impl h3 using fun a => (differentiableOnGtEval D K _ _ _ mvPolynomialEqSum ((P _).1 _ (r a))).2.1
  refine ⟨Finset.univ.biUnion b1Impl ∪ Finset.univ.biUnion b2Impl ∪ Finset.univ.biUnion b3Impl ∪
    Finset.univ.image fun a : Fin D.n × Fin D.n => D.natDegreeNeEval_2 D.y₀ a.1 a.2, fun σ h x hx => ?_⟩
  simp only [Finset.forall_mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.forall_mem_image,
    forall_exists_index, forall_true_left] at h
  obtain ⟨⟨⟨k1Impl, k2Impl⟩, k3⟩, k4⟩ := h
  let c : numberFieldHeight D := ⟨σ, _, _, 1, 1, mvPolynomialEqSum, mvPolynomialEqSum, ⟨by simp, by simp⟩, one_ne_zero, by
    rw [show (D.natDegreeNeEval_2 D.y₀).map σ = D.natDegreeNeEval_2 D.y₀ from Matrix.ext fun i j => @k4 (i, j), mul_one, one_mul, MonodromyFramework.AlgImpl.mulIdentity_73 D.mem]⟩
  have u : K.idealInProof_4 c (Y.w 3) (Y.η 3) (Y.η 3) := fun i => by
    simpa only [mul_one] using h1 i c rfl rfl rfl rfl fun z => k1Impl z i
  obtain ⟨f', v, w⟩ := natDegreeEqQ D K _ _ _ B c _ _ ι _ _ submoduleInProof_117 (fromBlocksIdentity D _ mvPolynomialEqSum).2.1 (fun x hx => by
    obtain ⟨G, p, q⟩ := continuousLinearMapInProof x hx
    obtain ⟨𝒯, t, -⟩ := B.1
    obtain ⟨s1, s2⟩ := sp D K _ _ _ B c _ _ _ G.2 _ (g2 G p) u (fun i l => h2 (⟨G, p⟩, i, l) c rfl rfl rfl rfl fun z => k2Impl z _)
      submoduleInProof_117 isPreconnected_connectedComponentIn mvPolynomialEqSum (fun y hy => ⟨fun i => (it D _).1.1 (t.differentiableAtGtTop i).1 y hy,
        fun i l => (it D _).1.1 ((g2 G p).1 i l).1 y hy⟩) x hx
    obtain ⟨y, hy, e⟩ := s1 𝒯 t (t.model.aevalIdentity_3 x hx) (t.model.ne x hx)
    exact (s2 y hy q e).imp fun d z => ⟨z.1, z.2.2.1, z.2.2.2.1⟩) mvPolynomialEqSum u r
  obtain ⟨d, a, a'⟩ := w x hx
  refine ⟨d, a.1, a.2.1, a.2.2, fun M p q => ⟨1, one_ne_zero, fun γ o i => ?_⟩⟩
  obtain ⟨δ, s, s'⟩ := d3 γ o
  have z := fun x => subringIdentity_9 cn ((b ⟨M, p, q⟩).2.1.2.2.1 i) (d2 s) (subMembershipLePow q s') (y := x)
  have e := (it D _).2.2 _ _ submoduleInProof_117 isPreconnected_connectedComponentIn (fun y hy => ⟨(w y hy).elim fun d z => z.1.2.1 ▸
    ((matrixIdentityEqToP D K d).2.2.2.1 _ _ _ (z.2 _)).2.1, (it D _).1.1 (r _).1.1 y hy⟩) _ mvPolynomialEqSum ((((matrixIdentityEqToP D K c).2.2.2.1 _ _ _
      (v ⟨⟨M, p, q⟩, i, δ, s⟩)).2.2.2.1 _).1 (h3 _ c rfl rfl rfl rfl fun z => k3 z _))
  have := eventuallyMemNhdsWithinMono matrixIdentityEqToP (a' ⟨⟨M, p, q⟩, i, δ, s⟩) z fun x m => (e m).trans (z x m)
  rw [one_smul]
  exact hj ⟨M, p, q⟩ ▸ this
include cn ofRealIdentity it mulBoundInProof in
theorem mulBoundCarrier (ixImpl : mvPolynomialInProof_2.OneCardCondition) (subIsSymm : MatrixSubmoduleCondition_2) (pf : submoduleSubmodule_2) (differentiableOnGtEval : IntermediateFieldCountableCondition) (sp : FullCondition_2) (natDegreeEqQ : ProConditionSubmoduleCondition) (fromBlocksIdentity : ContractibleSpaceIsPreconnected) (grImpl : AddSubgroupMatrixCondition) (finrankEqProd : SubgroupRingAutCondition) : IsAlgebraicCondition_4 := by
  intro D K Y N h0
  obtain ⟨b, hb⟩ := existsThreePosDvdRfl (K := K) cn matrixIdentityEqToP it mulBoundInProof ixImpl subIsSymm pf differentiableOnGtEval sp natDegreeEqQ fromBlocksIdentity Y h0
  have T := fun σ => supportLeUniv (K := K) (Y := Y) (σ := σ) cn ofRealIdentity matrixIdentityEqToP it mulBoundInProof h0
  exact grImpl
    { carrier := {σ | inrIdentitySubmodule σ (TwoFamGenSymData K Y N)}
      one_mem' := T _ (hb _ fun _ _ => rfl)
      mul_mem' := fun p q => T _ fun x hx => by
        obtain ⟨d, rfl, rfl, u, v⟩ := (p x hx).2
        obtain ⟨c, rfl, e, u', v'⟩ := (q _ d.ok.1).2
        obtain ⟨a, a1, -, a2, -, -, -, a3⟩ := (matrixIdentityEqToP D K c).2.2.2.2.2.2.2.1 d e.symm
        refine ⟨a, a1, a2, fun i => a3 _ _ _ _ (u' i) (u i), fun M m m' => ?_⟩
        obtain ⟨t, t0, w⟩ := v M m m'
        obtain ⟨s, s0, w'⟩ := v' M m m'
        exact ⟨_, mul_ne_zero ((map_ne_zero d.σ).2 s0) t0, fun γ o i => by
          rw [← smul_smul]; exact a3 _ _ _ _ (w' γ o i) (mapSubMapOne matrixIdentityEqToP (w γ o i) s)⟩
      inv_mem' := fun p => T _ fun x hx => by
        obtain ⟨c, rfl, rfl, u, v⟩ := (p x hx).1
        obtain ⟨a, a1, -, a2, -, -, a3⟩ := (matrixIdentityEqToP D K c).2.2.2.2.2.2.1
        refine ⟨a, a1, a2, fun i => (a3 _ _ _).1 (u i), fun M m m' => (v M m m').elim fun t w =>
          ⟨_, (map_ne_zero a.σ).2 (inv_ne_zero w.1), fun γ o i => ?_⟩⟩
        simpa only [inv_smul_smul₀ w.1] using mapSubMapOne matrixIdentityEqToP ((a3 _ _ _).1 (w.2 γ o i)) t⁻¹ }
    b (fun σ h => T σ (hb σ h)) ((finrankEqProd D K Y N h0).mono T)

omit matrixIdentityEqToP
theorem all : True ∧ True := (fun _ _ => ⟨trivial, trivial⟩) @subgroupFgIff @mulBoundCarrier
end PureShimura.GaloisActionOnPoints.EqOfNhdsWithinFgIffTheory
