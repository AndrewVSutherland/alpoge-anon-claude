import P.SiegelModularVarieties.TangentSpaceHeights.InvRel
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open Matrix Complex SiegelModularVarieties Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

theorem powDistinct_5 {k : Type} [Field k] (v : AbsoluteValue k ℝ) {ρ : ℕ} {P : ℝ} {A : (Fin ρ → k) → ℝ → Prop}
    (H : ∀ (r : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, A (r j) (b j)) → v (Matrix.of r).det ≤ P * ∏ j, b j) (h1 : ∀ j, A (fun i => if j = i then 1 else 0) 1)
    (z : Fin ρ) {r : Fin ρ → k} {b : ℝ} (h : A r b) : v (r z) ≤ P * b := by
  have := H (Function.update (fun j i => if j = i then 1 else 0) z r) (Function.update (fun _ => 1) z b) fun j => by
    by_cases e : j = z
    · rw [e, Function.update_self, Function.update_self]; exact h
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h1 j
  rw [Finset.prod_update_of_mem (Finset.mem_univ z), Finset.prod_const_one, mul_one] at this
  have e : ((1 : Matrix (Fin ρ) (Fin ρ) k).updateRow z r).det = r z := by
    rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    rfl
  exact e ▸ this
theorem normStrictBound_2 {E P a b f : ℝ} {n n' : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P * 1) (hf : f ≤ P * 1) (ha : a ≤ P * max 1 f ^ 2)
    (hb : b ≤ E ^ n) (hn : n ≤ n') : a ≤ E ^ n' * P ^ 3 ∧ b ≤ E ^ n' * P ^ 3 ∧ 1 ≤ E ^ (n' + 1) * P ^ 3 := by
  rw [mul_one] at hP hf
  have p3Impl : 1 ≤ P ^ 3 := one_le_pow₀ hP
  refine ⟨ha.trans (le_trans ?_ (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hE))),
    (hb.trans (pow_le_pow_right₀ hE hn)).trans (le_mul_of_one_le_right (by positivity) p3Impl),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) p3Impl⟩
  rw [pow_succ' P 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le hP hf) 2) (by linarith)

namespace CardSubMembershipCondition
variable {S : UltrafilterNumberFieldPosGermData} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] {D : CardSubMembershipCondition S O C X}
theorem SubringLamCondition.valueNonposIdentity_3 (hD : D.SubringLamCondition) (δ : D.PolynomialIdentityCondition) (h : ∀ o b, δ (D.submoduleInProof δ o b) = 0) (χ : X) {c : O → C}
    (hc : ∀ o, D.x o (c o) 0 ≠ 0) : D.adjugateEqDet δ χ = δ (D.matrixIdentity_10 δ (D.prodIdentity_3 χ c)) - ∑ o, D.e χ o * D.submoduleInProof_105 δ o (c o) := by
  rw [hD.matrixIdentityIdentity_18 δ χ hc, map_add, map_sum, adjugateEqDet]
  simp only [rangeExp, hD.j2Impl δ h _ _ (hc _), mul_sub, Finset.sum_sub_distrib]
  ring

theorem SubringLamCondition.withBotRecBotCoe (hD : D.SubringLamCondition) [Nonempty C] (h0 : submoduleField) (tanInProof : SubfieldDerivationCondition) {ρ : ℕ} (htrImpl : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.PolynomialIdentityCondition) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) (J : Fin ρ → O × C) (z : Fin ρ)
    (hJImpl : ∀ i j, D.submoduleInProof (δ i) (J j).1 (J j).2 = if j = i then 1 else 0) (mvPowerSeriesPderiv : ∀ o b, D.submoduleInProof (δ z) o b ∈ D.k₀) (χ : X) :
    D.adjugateEqDet (δ z) χ ∈ D.k₀ := by
  classical
  have lm : ∀ c, toFunInvFun_3 S (D.prodIdentity_3 χ c) ∈ D.K := fun c => degreeLTMembership (φ := Empty.elim) (fun f => f.elim) (.inr (.inl (χ, c)))
  have zilberPinkConjectureEqToL : ∀ c, D.matrixIdentity_10 (δ z) (D.prodIdentity_3 χ c) ∈ D.K := fun c => mul_mem (inv_mem (lm c)) (hK _ _ (lm c))
  choose φ hφ using fun c => hD.rep (zilberPinkConjectureEqToL c)
  have hφ' : ∀ c, toFunInvFun_3 S (φ c) ∈ D.K := fun c => (hφ c).symm ▸ zilberPinkConjectureEqToL c
  obtain ⟨d, ω, hd, hω⟩ := hD.submoduleZModEqAlg δ hK hφ'
  obtain ⟨P, hP⟩ : ∃ P : (O → C) → MvPolynomial (O × Option (Fin 4 × C)) ℚ, ∀ c,
    P c = -∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c o)) := ⟨_, fun _ => rfl⟩
  choose n Q hn using fun c => algebraMapLePow_2 (P c)
  let pointSubmodule_2 : (O → C) → dEqAdd S := fun c => d z (.inr (.inr c)) +
    aeval (fun p : O × _ => mvPowerSeriesDegree D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2) (P c)
  have hy : ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → toFunInvFun_3 S (pointSubmodule_2 c) = D.adjugateEqDet (δ z) χ := fun c hc => by
    rw [hD.valueNonposIdentity_3 _ (fun o b => toSubringInProof _ (mvPowerSeriesPderiv o b)) χ hc, map_add, hd, mvPolynomialIdentity_26, hP, map_neg, map_sum, ← hφ, sub_eq_add_neg]
    refine congrArg (fun y => _ + -y) (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename, submoduleInProof_105, ← funext (hω z o), ← finCasesExactsGt (toFunInvFun_3 S) divEqMulInvMapMulEq_2]
    rfl
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have key := hD.use h0 tanInProof htrImpl δ hφ' hd hω
    (Sum.elim (fun p : O × _ => mvPowerSeriesDegree D.ζ D.u (ω z p.1) D.u p.2) fun q : Finset.univ.biUnion Q => algebraMap ℚ _ q.1) (by
      rintro (⟨o, i⟩ | q)
      · exact finCasesExacts_2 (fun z => toFunInvFun_3 S z ∈ D.k₀) hD.coeffEqSupport.1 (fun c => ⟨hD.coeffEqSupport.2 c, inv_mem (hD.coeffEqSupport.2 c)⟩)
          (fun b => (hω z o b).symm ▸ mvPowerSeriesPderiv o b) hD.coeffEqSupport.2 i
      · exact ((toFunInvFun_3 S).map_rat_algebraMap q.1).symm ▸ algebraMapMembership_2 q.1) 3 (Finset.univ.sup n + 1) (by norm_num) (pointSubmodule_2 D.c₀) 1 ?_
  · rwa [map_one, div_one, hy _ c0] at key
  have e1 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → pointSubmodule_2 D.c₀ m = pointSubmodule_2 c m :=
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => filterIff_15.1 ((hy _ c0).trans (hy c hc).symm)
  have e2 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, φ c m = ((D.prodIdentity_3 χ c)⁻¹ * d z (.inr (.inl (χ, c)))) m :=
    eventually_all.2 fun c => filterIff_15.1 (by rw [hφ, map_mul, divEqMulInvMapMulEq_2, hd]; rfl)
  have e3Impl : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ j i, ω i (J j).1 (J j).2 m = (if j = i then 1 else 0 : dEqAdd S) m :=
    eventually_all.2 fun j => eventually_all.2 fun i => filterIff_15.1 (by rw [hω, hJImpl, apply_ite (toFunInvFun_3 S), map_one, map_zero])
  filter_upwards [e1, e2, e3Impl] with m e1 e2 e3Impl
  refine ⟨one_ne_zero, fun v c E R hc hE ht H => ?_⟩
  have h1 : ∀ j, AdImpl v (fun i o e => ω i o e m) (D.evalEqZero_3 φ · m) (fun i j => d i j m) c (fun i => if j = i then 1 else 0) 1 :=
    fun j => ⟨le_rfl, .inl ⟨(J j).1, (J j).2, funext fun i => ((e3Impl j i).trans (ite_apply _ _ _ _)).symm⟩⟩
  have a1 := powDistinct_5 v H h1 z (h1 z)
  have a2 := powDistinct_5 v H h1 z ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := powDistinct_5 v H h1 z ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨c, rfl, le_rfl⟩)⟩
  have a4Impl := hn c (S.k m) v E
    (fun p : O × _ => mvPowerSeriesDegree D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2 m) hE
    (fun p => finCasesExacts_2 (fun z : dEqAdd S => v (z m) ≤ E) (ht (.inl (p.1, none)))
      (fun e => ⟨ht (.inl (p.1, some (0, e))), ht (.inl (p.1, some (1, e)))⟩) (fun e => ht (.inl (p.1, some (2, e))))
      (fun c' => ((hc p.1).2 c').trans hE.1) p.2)
    fun q hq => ht (.inr ⟨q, Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hq⟩⟩)
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := normStrictBound_2 hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1))
    ((congrArg v (e2 c)).le.trans a2) a3 a4Impl (Finset.le_sup (Finset.mem_univ c))
  refine ⟨?_, (map_one v).le.trans b3Impl⟩
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, pow_succ', mul_assoc]
  exact hE.add b1Impl ((congrArg v (mvPolynomialIdentity_26 (Pi.evalRingHom (fun m => S.k m) m) _ _)).le.trans b2Impl)

theorem SubringLamCondition.matrixMembership_3 (hD : D.SubringLamCondition) [Nonempty C] (h0 : submoduleField) (tanInProof : SubfieldDerivationCondition) {ρ : ℕ} (htrImpl : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.PolynomialIdentityCondition) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Ω : O × C → Fin ρ → S.G} {L : X → Fin ρ → S.G}
    (mvPowerSeriesPderiv : ∀ p i, Ω p i = D.submoduleInProof (δ i) p.1 p.2) (hL : ∀ χ i, L χ i = D.matrixIdentity_10 (δ i) (D.l χ)) (I I' : Fin ρ → (O × C) ⊕ X)
    (h : ∀ j, ((I j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank)) :
    (Matrix.of fun j => Sum.elim Ω L (I j)).det / (Matrix.of fun j => Sum.elim Ω L (I' j)).det ∈ D.k₀ := by
  classical
  obtain ⟨d, ω, hd, hω⟩ := hD.submoduleZModEqAlg δ hK (φ := Empty.elim) fun f => f.elim
  obtain ⟨𝒟, -, j1Impl⟩ := hD.j1Impl
  let rr : (O → C) → (O × C) ⊕ X → Fin ρ → dEqAdd S := fun c =>
    Sum.elim (fun p i => ω i p.1 p.2) fun χ i => (D.prodIdentity_3 χ c)⁻¹ * d i (.inr (.inl (χ, c)))
  have key : ∀ I : Fin ρ → (O × C) ⊕ X, (∀ j : Fin ρ, (j : ℕ) < (Matrix.of Ω).rank → (I j).isLeft = true) →
      (Matrix.of fun j => Sum.elim Ω L (I j)).det ≠ 0 → ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) →
      toFunInvFun_3 S (Matrix.of fun j => rr c (I j)).det = (Matrix.of fun j => Sum.elim Ω L (I j)).det := fun I hI hNeInProof c hc => by
    have r1 : ∀ p, (fun i => toFunInvFun_3 S (rr c (.inl p) i)) = Ω p := fun p => funext fun i => (hω i _ _).trans (mvPowerSeriesPderiv p i).symm
    refine ((toFunInvFun_3 S).map_det _).trans (matrixIdentity_431 ((Matrix.rank_le_card_width (Matrix.of Ω)).trans (Fintype.card_fin ρ).le) (Submodule.span _ (Set.range Ω))
      (Matrix.rank_eq_finrank_span_row (Matrix.of Ω)).symm _ (fun j i => toFunInvFun_3 S (rr c (I j) i)) (fun j hj => ?_)
      (fun j => ?_) hNeInProof)
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, r1 p⟩
    · rcases I j with p | χ
      · exact (sub_eq_zero.2 (r1 p)).symm ▸ zero_mem _
      · have : (fun i => toFunInvFun_3 S (rr c (.inr χ) i)) - L χ =
            ∑ o, ∑ b, (D.e χ o * ((toFunInvFun_3 S (D.x o (c o)))⁻¹ * 𝒟 o (c o) b)) • Ω (o, b) := funext fun i => by
          have e : toFunInvFun_3 S (rr c (.inr χ) i) = D.matrixIdentity_10 (δ i) (D.prodIdentity_3 χ c) := (map_mul _ _ _).trans (by rw [divEqMulInvMapMulEq_2, hd]; rfl)
          rw [Pi.sub_apply, e, hD.matrixIdentityIdentity_18 _ χ hc, hL, add_sub_cancel_left]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mvPowerSeriesPderiv, matrixIdentity_10, j1Impl, Finset.mul_sum, mul_assoc]
        exact this.symm ▸ sum_mem fun o _ => sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  by_cases n1 : (Matrix.of fun j => Sum.elim Ω L (I j)).det = 0
  · rw [n1, zero_div]; exact zero_mem _
  by_cases n2Impl : (Matrix.of fun j => Sum.elim Ω L (I' j)).det = 0
  · rw [n2Impl, div_zero]; exact zero_mem _
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have k1Impl := key I (fun j => (h j).1.2) n1
  have k2Impl := key I' (fun j => (h j).2.2) n2Impl
  rw [← k1Impl _ c0, ← k2Impl _ c0]
  refine hD.use h0 tanInProof htrImpl δ (fun f => f.elim) hd hω Empty.elim (fun f => f.elim) 1 0 one_pos _ _ ?_
  filter_upwards [filterIff_11.1 ((k2Impl _ c0).trans_ne n2Impl),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => filterIff_15.1 ((k1Impl _ c0).trans (k1Impl c hc).symm),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => filterIff_15.1 ((k2Impl _ c0).trans (k2Impl c hc).symm)]
    with m e0 e1 e2
  refine ⟨e0, fun v c E P hc _ _ H => ?_⟩
  have fin : ∀ I : Fin ρ → (O × C) ⊕ X, v ((Matrix.of fun j => rr c (I j)).det m) ≤ E ^ 0 * P ^ 1 := fun I => by
    refine (congrArg v ((Pi.evalRingHom (fun m => S.k m) m).map_det _)).le.trans
      ((H (fun j i => rr c (I j) i m) (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp))
    rcases I j with p | χ
    · exact .inl ⟨p.1, p.2, rfl⟩
    · exact .inr (.inl ⟨χ, rfl⟩)
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, e2 c fun o => hD.nz _ _ _ _ (hc o).1]
  exact ⟨fin I, fin I'⟩

theorem SubringLamCondition.sMemEval (hD : D.SubringLamCondition) [Nonempty C] (h0 : submoduleField) (tanInProof : SubfieldDerivationCondition) (algebraicIndependentIdentity : SubfieldMatrixCondition_2) :
    ∃ δ : D.PolynomialIdentityCondition, (∃ j, δ (D.gen j) ≠ 0) ∧ (∀ o b, δ (D.submoduleInProof δ o b) = 0) ∧ ∀ χ, δ (D.adjugateEqDet δ χ) = 0 := by
  classical
  obtain ⟨ρ, I, δ, tr, hI, hK, hz⟩ := linearIndependentMemSubmodule (F := D.k₀) D.gen
  have hρ : 0 < ρ := Nat.pos_of_ne_zero fun e => by
    obtain ⟨p | χ, h⟩ := hD.pos
    · exact h (hD.alg _ (hz e (.inl p)))
    · exact h (hD.alg _ (hz e (.inr χ)))
  obtain ⟨𝒟, j0Impl, j1Impl⟩ := hD.j1Impl
  obtain ⟨Ω, mvPowerSeriesPderiv⟩ : ∃ Ω : O × C → Fin ρ → S.G, ∀ p i, Ω p i = D.submoduleInProof (δ i) p.1 p.2 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : X → Fin ρ → S.G, ∀ χ i, L χ i = D.matrixIdentity_10 (δ i) (D.l χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨cbImpl, hcb⟩ : ∃ cbImpl : (Fin ρ → S.G) → D.PolynomialIdentityCondition, ∀ x a, cbImpl x a = (fun i => δ i a) ⬝ᵥ x := ⟨_, fun x => sumMemSubmodule x δ⟩
  have oneMemPow : ∀ x o b, D.submoduleInProof (cbImpl x) o b = Ω (o, b) ⬝ᵥ x := fun x o b => by
    simp only [submoduleInProof, hcb, dotProduct, mvPowerSeriesPderiv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have powBoundInProof : ∀ x χ, D.matrixIdentity_10 (cbImpl x) (D.l χ) = L χ ⬝ᵥ x := fun x χ => by
    simp only [matrixIdentity_10, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have inj : ∀ x, (∀ j, cbImpl x (D.gen j) = 0) → x = 0 := fun x h => funext fun j => by
    have := h (I j)
    rw [hcb] at this
    simpa [dotProduct, hI] using this
  have oneBound : ∀ δ : D.PolynomialIdentityCondition, (∀ o b, D.submoduleInProof δ o b = 0) → ∀ o c, δ (toFunInvFun_3 S (D.x o c)) = 0 := fun δ h o c => by
    simp only [j1Impl, h, mul_zero, Finset.sum_const_zero]
  have mulBoundInProof_4 : ∀ δ : D.PolynomialIdentityCondition, (∀ o c, δ (toFunInvFun_3 S (D.x o c)) = 0) → ∀ o b, D.submoduleInProof δ o b = 0 := fun δ h o b => by
    simp only [submoduleInProof, h, mul_zero, Finset.sum_const_zero]
  have rk : (Matrix.of (Sum.elim Ω L)).rank = ρ := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x ?_),
      Module.finrank_fin_fun]
    rintro (p | χ)
    · exact oneBound _ (fun o b => (oneMemPow x o b).trans (congrFun hx (.inl (o, b)))) _ _
    · exact (mul_eq_zero.1 ((powBoundInProof x χ).trans (congrFun hx (.inr χ)))).resolve_left
        (inv_ne_zero (filterIff_11.2 (.of_forall (hD.uniformPoints_10 χ))))
  obtain ⟨x, x0, x1, x2Impl⟩ | ⟨Y, J, y1Impl, y2⟩ := algebraicIndependentIdentity S.G D.k₀ ρ _ _ _ Ω L rfl rk hρ (hD.matrixMembership_3 h0 tanInProof tr δ hK mvPowerSeriesPderiv hL)
  · have a1 : ∀ o b, D.submoduleInProof (cbImpl x) o b = 0 := fun o b => (oneMemPow x o b).trans (x1 _)
    refine ⟨cbImpl x, not_forall.1 fun h => x0 (inj x h), fun o b => by rw [a1, map_zero], fun χ => ?_⟩
    rw [adjugateEqDet, powBoundInProof, toSubringInProof _ (x2Impl χ), zero_sub, map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [rangeExp, submoduleInProof_105, aevalElim _ _ (finCasesExacts_2 (fun z => cbImpl x z = 0) (toSubringInProof _ hD.coeffEqSupport.1)
      (fun c => ⟨toSubringInProof _ (hD.coeffEqSupport.2 c), toSubringInProof _ (inv_mem (hD.coeffEqSupport.2 c))⟩) (fun b => by rw [a1, map_zero]) fun c => by
        rw [divEqMulInvMapMulEq, Derivation.leibniz_div, oneBound _ a1, oneBound _ a1, smul_zero, smul_zero, sub_zero, smul_zero])
      fun q => toSubringInProof _ (algebraMapMembership_2 q), mul_zero]
  · have a1 : ∀ i o b, D.submoduleInProof (cbImpl fun j => Y j i) o b ∈ D.k₀ := fun i o b => (oneMemPow _ o b).symm ▸ y2 (o, b) i
    have a2 : ∀ i j, D.submoduleInProof (cbImpl fun j => Y j i) (J j).1 (J j).2 = if j = i then 1 else 0 := fun i j =>
      (oneMemPow _ _ _).trans (congrFun (congrFun y1Impl j) i)
    have a3 : ∀ i j, Y j i ∈ D.K := fun i => bindEqAdd D.K (fun (p : O × C) i => δ i (toFunInvFun_3 S (D.x p.1 p.2)))
      (fun p i => hK i _ (evalNeZero_2 (.inl p))) (fun x hx => by
        have : (Matrix.of fun j => Ω (J j)) *ᵥ x = 0 := funext fun j =>
          (oneMemPow x _ _).symm.trans (mulBoundInProof_4 _ (fun o c => (hcb x _).trans (hx (o, c))) _ _)
        rw [← Matrix.one_mulVec x, ← mul_eq_one_comm.1 y1Impl, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero])
      (fun j => Y j i) fun p => by
        rw [← hcb, j1Impl]
        exact sum_mem fun b _ => mul_mem (j0Impl _ _ _) (D.K.algebraMap_mem ⟨_, a1 i _ b⟩)
    refine ⟨cbImpl fun j => Y j ⟨0, hρ⟩, not_forall.1 fun h => ?_, fun o b => toSubringInProof _ (a1 _ o b), fun χ => toSubringInProof _
      (hD.withBotRecBotCoe h0 tanInProof tr (fun i => cbImpl fun j => Y j i) (fun i a ha => ?_) J ⟨0, hρ⟩ a2 (a1 _) χ)⟩
    · have := a2 ⟨0, hρ⟩ ⟨0, hρ⟩
      rw [mulBoundInProof_4 _ fun o c => h (.inl (o, c)), if_pos rfl] at this
      exact zero_ne_one this
    · rw [hcb]
      exact sum_mem fun j _ => mul_mem (hK j a ha) (a3 i j)
end CardSubMembershipCondition

end OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
