import P.IntegralShimuraModels.AutomorphicGradedModel.CompAevalApplyEqMulInvIffMulEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AutomorphicModel.G
open Matrix Complex MvPolynomial PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.GradedRingModels
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank isAlgebraicIff)
variable {D D' : Dt} {c : MatrixIsOpenConvexIsConnectedData D} {Y : filterInProof_5} {relIndexNeZero : IsOpenIsPreconnectedCondition} {T : subgroupInProof} (K : (existsMvPolynomialIdeal c Y relIndexNeZero).SubmoduleParSubalgebraMatrixBindData T)

theorem surjectiveSymmApplyApplyEq (s : ℂˣ) (x : T.X) : (K.pt.symm (s • x)).2 = (K.pt.symm x).2 := by
  obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
  rw [K.sc, K.pt.symm_apply_apply, K.pt.symm_apply_apply]
theorem wittVectorIdentity (x : T.X) : x = (K.pt.symm x).1 • K.pt (1, (K.pt.symm x).2) := by rw [K.sc, mul_one]; exact (K.pt.apply_symm_apply x).symm
theorem iffSubringSubMembership {M : ℕ} {P : T.G → Prop} : (∀ γ ∈ submonoidInProof_18.subringInProof M, P (K.g γ)) ↔ ∀ g, ∀ γ ∈ D.subMembership M, (K.g.symm g).1.1 = isAlgebraicIff γ.1 → P g :=
  ⟨fun h g γ a e => K.g.apply_symm_apply g ▸ h _ (submonoidInProof_18.zModIff.2 ⟨γ, a, (one_mul _).trans (e.trans (mul_one _).symm)⟩), fun h g m =>
    let ⟨γ, a, e⟩ := submonoidInProof_18.zModIff.1 m; h _ γ a ((congrArg (·.1.1) (K.g.symm_apply_apply g)).trans ((one_mul _).symm.trans (e.trans (mul_one _))))⟩
open scoped Classical in
def zEqZero_3 (y : MatrixMvPolynomialCondition D.n ℝ) : D.X := if h : y ∈ D.X then ⟨y, h⟩ else ⟨_, mvPolynomialEqSum⟩
theorem difPosMatEq {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) : zEqZero_3 y = ⟨y, h⟩ := dif_pos h
def subringIdentityColIdentity (J : subringMvPowerSeries_5 (D := D) (D' := D) 1 1) (n : c.N = complexDimension D.L D.y₀) : SubgroupMatRangeMatData T D where
  pr x := (K.pt.symm x).2.1
  mat := (Units.coeHom _).comp ((subgroupEquiv D).subtype.comp K.g.symm.toMonoidHom)
  im := ⟨(Set.range_subset_iff.2 fun x => (K.pt.symm x).2.2).antisymm fun y h => ⟨K.pt (1, ⟨y, h⟩), congrArg (·.2.1)
    (K.pt.symm_apply_apply _)⟩, fun x x' => ⟨fun e => ⟨(K.pt.symm x').1 * (K.pt.symm x).1⁻¹, by
      rw [mul_smul, inv_smul_eq_iff.2 (wittVectorIdentity K x), show (K.pt.symm x).2 = (K.pt.symm x').2 from Subtype.ext e]
      exact wittVectorIdentity K x'⟩, fun ⟨s, e⟩ => by rw [e, surjectiveSymmApplyApplyEq]⟩⟩
  inj := ⟨Units.val_injective.comp (Subtype.val_injective.comp K.g.symm.injective), fun α => ⟨fun ⟨g, e⟩ => e ▸ (submonoidInProof_21 (K.g.symm g)).existsDetNatAbs,
    fun ⟨_, _, a, β, b, e, e', _⟩ => ⟨K.g ⟨⟨α, β, e', e⟩, a, b⟩, congrArg (·.1.1) (K.g.symm_apply_apply _)⟩⟩⟩
  eqv g x := by
    obtain ⟨s, e, -⟩ := K.act (K.g.symm g) (K.pt.symm x).2
    rw [K.g.apply_symm_apply] at e
    rw [congrArg (g • ·) (wittVectorIdentity K x), T.mvPolynomialNeAeval, surjectiveSymmApplyApplyEq, ← surjectiveSymmApplyApplyEq K s, ← e, K.pt.symm_apply_apply]
    rfl
  op A := (K.op A).trans (exists_congr fun _ => and_congr_right fun _ => iffSubringSubMembership K (P := (· ∈ A)))
  can := ⟨K.can.1, K.can.2.trans n⟩
  sec y := K.pt (1, zEqZero_3 y)
  sc y h := ⟨by rw [K.pt.symm_apply_apply, difPosMatEq h], fun g => by
    obtain ⟨s, e, k⟩ := K.act (K.g.symm g) ⟨y, h⟩
    rw [K.g.apply_symm_apply] at e
    exact ⟨s, (congrArg (fun z => K.pt (1, z)) (difPosMatEq ((K.g.symm g).2.1.2 y h))).trans (e.trans (by rw [difPosMatEq h])),
      k.trans (congrArg (· ^ _) (detEqCastGt c Y _ _))⟩⟩
  isHomogeneousIdentity M i f p := by
    have q : ∀ {f} (m : f ∈ D.castGtDet), (existsMvPolynomialIdeal c Y relIndexNeZero).subringInProof_4 (submonoidInProof_18.subringInProof M) (T.k * i) (mk m) ↔ D.subringInProof_4 M (T.k * i) f := fun m =>
      subringIff_22 c Y relIndexNeZero submonoidInProof_18 J m fun y => by rw [adjoinIff, Pi.one_apply, inv_one, one_pow, mul_one]; rfl
    refine ⟨fun k => (K.isHomogeneousIdentity _ ⟨M, p, le_rfl⟩ i _ ((q k.1).2 k)).imp fun l => .imp fun a => .imp fun b e => ⟨fun z => ⟨(e.1 z).1,
      (iffSubringSubMembership K (P := fun g => T.ρ g (b z) = b z)).1 (e.1 z).2⟩, fun y h => by rw [difPosMatEq h]; exact e.2 ⟨y, h⟩⟩, fun ⟨l, a, b, u, e⟩ => ?_⟩
    choose F hF using K.differentiableAtGtTop
    replace e : ∀ y : D.X, f y = ∑ z, a z * T.ev (K.pt (1, y)) (b z) := fun y => (e _ y.2).trans (by rw [difPosMatEq y.2])
    refine (q (powGtMem (sumIdentity_5 Finset.univ fun z => (subalgebraInProof_6 D).smul_mem (mulMembership_5 (F (b z))) (a z)) fun y h => (e ⟨y, h⟩).trans
      (Finset.sum_congr rfl fun z _ => congrArg (a z * ·) ((matrixIdentity_261 _ h).trans (hF _ _)).symm))).1 fun (g : subgroupEquiv D) m => (isHomogeneousEqEval_5 c Y relIndexNeZero g).2 fun y =>
        (e (g • y)).trans (.trans ?_ (congrArg _ (e y).symm))
    obtain ⟨s, k, k'⟩ := K.act g y
    rw [Finset.mul_sum, pow_mul, ← k'.trans (congrArg (· ^ _) (detEqCastGt c Y g y))]
    refine Finset.sum_congr rfl fun z _ => (congrArg (a z * T.ev · _) k).trans ?_
    have r := T.algebraicNumbersIdentity (K.g g) (b z) (K.pt (1, y))
    rw [show T.ρ (K.g g) (b z) = b z from (iffSubringSubMembership K (P := fun g => T.ρ g (b z) = b z)).2 (u z).2 g m] at r
    exact (congrArg (a z * ·) (((u z).1 s _).trans (congrArg (_ * ·) r))).trans (mul_left_comm _ _ _)
theorem secEqProd (J₁ n) {α β j} (h : submonoidInProof_6 D D' α β) (J : subringMvPowerSeries_5 α j) (C : D'.BaseBaseIsAlgebraicYData) {M w e : ℕ} (p : 0 < M) (d : 3 ∣ M) (wt : mvPolynomialInProof_2.submoduleInProof_3 D' M (C.θ M) w)
    (k : T.k = w * (e + 1)) : ∃ m, Is (subringIdentityColIdentity K J₁ n) α C M m ∧ ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s : ℂ), ∀ y ∈ D.X, ∀ i,
      T.ev ((subringIdentityColIdentity K J₁ n).sec y) (m.z i) = ∏ l, C.θ M (algebraicIndependentEqZero α y) (ε i l) * (s * (j y)⁻¹ ^ w) := by
  obtain ⟨s, θ, s0, hθ, b⟩ := derivationEqTop c Y relIndexNeZero h J C p d wt
  obtain ⟨m, ε, m1, prodEqMul, maxLeMaxRightMap, modelInProof, E, sizeInProof⟩ := K.minpolyIdentity _ _ _ _ _ e b k
  replace prodEqMul := fun y i => (prodEqMul y i).trans (Finset.prod_congr rfl fun l _ => hθ y (ε i l))
  obtain ⟨ζ, z1Impl, z2Impl⟩ := HeckeWronskians.P.monicEqAlgebraMap ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  refine ⟨m, ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (m1 _)).trans h.zModIff, ⟨e, ε, fun x =>
    ⟨(K.pt.symm x).1 * (s * (j (K.pt.symm x).2.1)⁻¹ ^ w) ^ (e + 1), fun i => (congrArg (T.ev · _) (wittVectorIdentity K x)).trans
      ((m.z1Impl i _ _).trans ?_)⟩, maxLeMaxRightMap, modelInProof⟩, ζ, (z1Impl.tower_top (A := ℚ)).isAlgebraic, fun σ y y' u a q r => ?_⟩, ε, s, fun y q i =>
        (congrArg (fun z => T.ev (K.pt (1, z)) _) (difPosMatEq q)).trans (prodEqMul ⟨y, q⟩ i)⟩
  · beta_reduce
    rw [prodEqMul, pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_assoc, mul_comm (∏ l, _)]
    rfl
  have analyticAtInProof : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  obtain ⟨Φ, f1, f2, f3Impl⟩ := sizeInProof σ _ _ (fun b t => HeckeWronskians.P.eqLocusFieldRingHomEq (z2Impl _ (.inr ⟨b, t, rfl⟩)) a) (dimEqDim c Y relIndexNeZero h J C p d q)
    (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
      rw [mul_one] at t'
      have := mulGt_17 ((C.ex M σ p d (HeckeWronskians.P.eqLocusFieldRingHomEq (z2Impl _ (.inl rfl)) a)).2 _ _ v t (AdelicGaloisAction.expSym_2 t' r)).2.2 ((map_ne_zero σ).2 (analyticAtInProof y)) (analyticAtInProof y')
      simp only [← map_mul, ← hθ] at this
      exact this
  refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
  have := f3Impl N A t (fun γ m => (h.zModIff.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
    (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
  rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this

theorem ptsSubfieldIff (Y : filterInProof_5) : DomCondition := fun mapDomainEqDegree relIndexNeZero aevalMemSubmodule_2 => by
  have tj : ∀ {D D' : Dt} {α β}, submonoidInProof_6 D D' α β → ∃ j, subringMvPowerSeries_5 α j ∧ (D = D' → α ≍ (1 : FlipCondition D.n ℚ) → j = 1) := fun h =>
    h.existsDetNatAbs.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := aevalMemSubmodule_2 _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : Dt, subringMvPowerSeries_5 (D := D) (D' := D) 1 1 := fun D => (tj submonoidInProof_18).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : Dt} {α β j}, submonoidInProof_6 D D' α β → subringMvPowerSeries_5 α j → ∀ (C : D'.BaseBaseIsAlgebraicYData) {M w}, 0 < M → 3 ∣ M → mvPolynomialInProof_2.submoduleInProof_3 D' M (C.θ M) w → ∀ e,
      ∃ (c : MatrixIsOpenConvexIsConnectedData D) (T : subgroupInProof), c.N = complexDimension D.L D.y₀ ∧ T.k = w * (e + 1) ∧ Nonempty ((existsMvPolynomialIdeal c Y relIndexNeZero).SubmoduleParSubalgebraMatrixBindData T) := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.addBound_2 D) (Y.addBound_2 D')
    obtain ⟨_, θ, -, -, m⟩ := derivationEqTop c Y relIndexNeZero h J C p d wt
    obtain ⟨T, k⟩ := mapDomainEqDegree (existsMvPolynomialIdeal c Y relIndexNeZero) _ ⟨⟨_, w, _, e, θ, m.toBsImpl, rfl⟩, rNeAlgebraMap c Y relIndexNeZero h J C⟩
    have := (Y.mulVecLinArithmeticAction D D' α ⊤ _ h.topEqAlg AutomorphicForms.IntermediateFieldAdjoinCondition.inlEqMvPolynomial).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.minpolyIdentity ⊤ D.y₀ = complexDimension D.L D.y₀ by rw [Dt.minpolyIdentity, show submoduleInProof_2 (⊤ : CoeffConstantZeroCondition D.n) = ⊤ from top_unique fun _ _ => L.yMemSubmodule, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ mvPolynomialEqSum)).1.trans this), k⟩
  refine ⟨fun D l D' C α M analyticAtInProof h => ?_, fun D C M p d => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, submonoidInProof_6 D (D' i) (α i) β)
    choose j J _ using fun i => tj (v i)
    choose w wt using fun i => ((C i).base _ (h i).2.1 (h i).2.2).1.full
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, ⟨K⟩⟩ := key (v ⟨0, analyticAtInProof⟩) (J _) (C _) (h _).2.1 (h _).2.2 (wt _) (e ⟨0, analyticAtInProof⟩)
    exact ⟨T, subringIdentityColIdentity K (J₁ D) n, fun i => (secEqProd K _ n (v i) (J i) (C i) (h i).2.1 (h i).2.2 (wt i) (k.trans ((he _).symm.trans (he i)))).imp
      fun _ => And.left⟩
  obtain ⟨w, wt⟩ := (C.base M p d).1.full
  obtain ⟨c, T, n, k, ⟨K⟩⟩ := key submonoidInProof_18 (J₁ D) C p d wt 0
  obtain ⟨m, a, ε, s, b⟩ := secEqProd K (J₁ D) n submonoidInProof_18 (J₁ D) C p d wt k
  exact ⟨T, _, m, a, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), s, fun y q i => (b y q i).trans (by
    simp [adjoinIff, mul_comm])⟩

end PureShimura.AutomorphicModel.G
