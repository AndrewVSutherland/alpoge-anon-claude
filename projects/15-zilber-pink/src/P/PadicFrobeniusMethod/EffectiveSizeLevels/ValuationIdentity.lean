import P.PadicFrobeniusMethod.EffectiveSizeLevels.S2S
import P.PureShimuraVarieties.GaloisActionOnPoints.TransitionMap2

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K PureShimura.L Filter Topology
open SubgroupZModCondition (SubfieldWittVectorCondition dNotMemAdjoin subringInProof isAlgebraicIff)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open AutomorphicForms.P (subalgebraInProof_6)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ}

open MvPolynomial hiding funext in
theorem baseMvPolynomial (cn : AutomorphicForms.BasisAevalIdentityCondition) (sl : AdelicGaloisAction.SL) (subIsSymm : HeckeWronskians.SubmoduleMvPolynomialCondition_2) (c2 : F.C2Impl) : TopMvPolynomialCondition := by
  intro D C k M κ f i _ w m h3 a y q n
  classical
  have b := (C.base M m h3).1
  obtain ⟨k', mvPolynomialInProof, w'⟩ := b.full
  obtain ⟨T, t⟩ := (addIffEqZeroOrPo D 1 M m).1
  have : ∀ z ∈ D.X, ¬ SiegelModularVarieties.IdealIndRenameBindData (C.θ M z) (C.θ M y) → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous 1 ∧ eval (C.θ M z) P = 0 ∧
      eval (C.θ M y) P ≠ 0 := fun z c d => by
    obtain ⟨l, e⟩ := Function.ne_iff.1 (b.model.ne z c)
    obtain ⟨j, e'⟩ := Function.ne_iff.1 (show C.θ M y ≠ (C.θ M y l / C.θ M z l) • C.θ M z from fun u =>
      d ⟨_, left_ne_zero_of_smul (u ▸ b.model.ne y q), u⟩)
    exact ⟨.C (C.θ M z l) * X j - .C (C.θ M z j) * X l, ((isHomogeneous_X _ j).C_mul _).sub ((isHomogeneous_X _ l).C_mul _),
      by simp [mul_comm], fun u => e' (by
        simp only [map_sub, map_mul, eval_C, eval_X] at u
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e]
        linear_combination u)⟩
  choose! P p1 p2 p3Impl using this
  obtain ⟨j, g, g1, g2, continuousLinearMapInProof⟩ : ∃ j g, D.subringInProof_4 M (k * j) g ∧ g y ≠ 0 ∧ ∀ γ ∈ D.subMembership 3, γ ∉ D.subMembership M → g (arithmeticAction γ y) = 0 := by
    have u := subringGtPow ((w' _ _).2 ⟨_, IsHomogeneous.prod (T.filter fun β => algebraicIndependentEqZero β y ∈ D.X ∧
      ¬ SiegelModularVarieties.IdealIndRenameBindData (C.θ M (algebraicIndependentEqZero β y)) (C.θ M y)) (fun β => P (algebraicIndependentEqZero β y)) (fun _ => 1) fun β c => (Finset.mem_filter.1 c).2.elim
        (p1 _), fun _ _ => rfl⟩) k
    refine ⟨_, _, mul_comm _ k ▸ u, pow_ne_zero _ ((map_prod _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun β c =>
      (Finset.mem_filter.1 c).2.elim (p3Impl _))), fun γ c d => ?_⟩
    obtain ⟨β, e, δ, e', r⟩ := t _ (subMembershipAddIff c)
    have v : arithmeticAction γ y = arithmeticAction δ (algebraicIndependentEqZero β y) := by rw [← arithmeticActionMulIdentity, r, mulIdentity_6, arithmeticActionMulIdentity]
    have v' : algebraicIndependentEqZero β y = arithmeticAction (δ⁻¹ * γ) y := by rw [AutomorphicForms.P.arithmeticActionIdentity, v, ← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel, AutomorphicForms.P.arithmeticActionEqEval]
    have x := AutomorphicForms.P.arithmeticActionMembership (subMembershipIff.1 (mul_mem (inv_mem (subMembershipLePow h3 e')) c)).1 q
    have z : algebraicIndependentEqZero β y ∈ D.X ∧ ¬ SiegelModularVarieties.IdealIndRenameBindData (C.θ M (algebraicIndependentEqZero β y)) (C.θ M y) := v' ▸ ⟨x, fun o => by
      obtain ⟨ε, o, o'⟩ := (b.sep _ x y q).1 o
      exact d ((mul_mem_cancel_left (inv_mem e')).1 ((mul_mem_cancel_left o).1 (PureShimura.GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory.vEqAlgebraicIndependent c2 (mul_mem (subMembershipLePow h3 o)
        (mul_mem (inv_mem (subMembershipLePow h3 e')) c)) q ((AutomorphicForms.P.arithmeticActionIdentity _ _ _).trans o'.symm) ▸ one_mem _)))⟩
    rw [v]
    exact ((u.2 δ e' _ z.1).trans (mul_eq_zero_of_right _ ((congrArg (· ^ k) ((map_prod _ _ _).trans
      (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨e, z⟩) (z.elim (p2 _))))).trans (zero_pow w.1.ne'))))
  have polynomialMvPolynomial := subringInProof_38 (subringGt_2 w i) h3
  have a1 := mul_add k κ j ▸ subringGtMul a (subringGtPow polynomialMvPolynomial j)
  have a2 := mul_add k κ j ▸ subringGtMul (subringGtPow polynomialMvPolynomial κ) g1
  obtain ⟨S, s1, -⟩ := subMembershipEqRestrict cn sl m a1
  have n0 := mul_ne_zero (pow_ne_zero κ n) g2
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 (S.image fun F => (F ⟨y, q⟩ - f y * C.θ 3 y i ^ j) /
    (C.θ 3 y i ^ κ * g y)))
  have grpOverEqSpan : ∀ G, D.subringInProof_4 M (k * (κ + j)) G → (∀ γ ∈ D.subMembership 3, γ ∉ D.subMembership M → sNeMass (k * (κ + j)) (algebraMapIffMul γ) G y ≠ G y) →
      ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ), (∀ x ∈ D.X, C.θ 3 x i ≠ 0 →
        P.eval₂ (eval (SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i x)) (G x / C.θ 3 x i ^ (κ + j)) = 0) ∧
      P.derivative.eval₂ (eval (SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i y)) (G y / C.θ 3 y i ^ (κ + j)) ≠ 0 := fun G a h => by
    obtain ⟨S, s1, s2, s3Impl⟩ := subMembershipEqRestrict cn sl m a
    obtain ⟨P, -, p1, p2, p3Impl⟩ := subIsSymm D 3 k _ _ _ S w s3Impl
    have e : ∀ x : D.X, C.θ 3 x i ≠ 0 → P.map (eval (SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i x)) =
        ∏ F ∈ S, (.X - .C (F x / C.θ 3 x i ^ (κ + j))) := fun x u => Polynomial.funext fun Y => by
      refine mul_left_cancel₀ (pow_ne_zero S.card (pow_ne_zero (κ + j) u)) (Eq.trans ?_ ((p3Impl x (C.θ 3 x i ^ (κ + j) * Y)).trans ?_))
      · rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, ← p1]
        refine Finset.sum_congr rfl fun l o => ?_
        rw [show eval (C.θ 3 x) (P.coeff l) = _ from (congrArg (eval · _) (funext fun c =>
          (mul_div_cancel₀ _ u).symm)).trans (mvPolynomialIdentity_38 (p2 l) (C.θ 3 x i) (SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i x)),
          ← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 o), pow_mul]
        ring
      · rw [Polynomial.eval_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun F _ => by simp [mul_sub, mul_div_cancel₀ _ (pow_ne_zero (κ + j) u)]
    refine ⟨P, fun x o u => by
      rw [← Polynomial.eval_map, e ⟨x, o⟩ u, Polynomial.eval_prod]; exact Finset.prod_eq_zero s2 (by
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_self _), ?_⟩
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e ⟨y, q⟩ n, ← Finset.mul_prod_erase S _ s2]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
    refine ((congrArg _ (mul_eq_zero_of_left (sub_self _) _)).trans (add_zero _)).trans_ne
      (Finset.prod_ne_zero_iff.2 fun F o u => ?_)
    obtain ⟨γ, c, rfl⟩ := (s1 F).1 (Finset.mem_of_mem_erase o)
    refine h γ c (fun d => Finset.ne_of_mem_erase o (funext fun x => ?_))
      ((div_left_inj' (pow_ne_zero _ n)).1 (sub_eq_zero.1 u).symm)
    show sNeMass _ _ G x = G x
    rw [sNeMass, arithmeticActionMulIdentity, a.2 γ d _ x.2, castInProof_4, mul_div_cancel_left₀ _ (pow_ne_zero _ (castInProof_4 γ ▸ (castGtDistinct_2 cn (subMembershipAddIff d) x.2).1))]
  have a3 : ∀ d : ℂ, D.subringInProof_4 M (k * (κ + j)) fun x => d * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x) := fun d =>
    ⟨(subalgebraInProof_6 D).add_mem ((subalgebraInProof_6 D).smul_mem a1.1 d) ((subalgebraInProof_6 D).smul_mem a2.1 c), fun γ o x u => by
      linear_combination d * a1.2 γ o x u + c * a2.2 γ o x u⟩
  refine ⟨j, fun b x => cond b 1 0 * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x), fun x _ => by simp, fun b =>
    ⟨a3 _, grpOverEqSpan _ (a3 _) fun γ o u z => hc ?_⟩⟩
  simp only [sNeMass, arithmeticActionMulIdentity, continuousLinearMapInProof γ o u, mul_zero, add_zero] at z
  cases b
  · exact Finset.mem_insert.2 (.inl ((mul_eq_zero.1 (by simpa only [cond, zero_mul, zero_div, zero_add] using z.symm)).resolve_right n0))
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, (s1 _).2 ⟨γ, o, rfl⟩, (div_eq_iff n0).2 ?_⟩)
    simp only [cond, one_mul, ← arithmeticActionMulIdentity] at z
    exact sub_eq_of_eq_add' z

variable [Fact p.Prime] {e : padicAlgCl D C p} {P : Pt e}
theorem coprimeOneLeftAdjoinIff_3 (h : P.a ∈ existsSingle D p 3) (M : ℕ) : subsemiringMvPolynomial M P.a P P.y P.E := ⟨h, 1, oneMemExistsSingle, 1, Nat.coprime_one_left p, 1, botLtIdentity,
  (adjoinIff _).symm, by rw [matrixIdentity_22], by rw [K.singleIdentity_4, Matrix.mul_one]⟩
theorem emptyMembershipSubtype {b γ} (h2 : 2 < p) (B : BsImpl P b γ) : KInProof P 1 := by
  obtain ⟨h, m, -, f, -, c, x, a, -⟩ := B.2.1
  obtain ⟨m', i, -⟩ := emptyMembership e.hH.1 m
  have u : ∀ {g g' : FlipCondition e.s.N e.w.V}, g.map e.w.V.subtype = g'.map e.w.V.subtype → g = g' :=
    fun h => map_injective e.w.V.subtype_injective h
  refine ⟨isUnit_one, c, _, of fun i j => ⟨_, ChevalleyGroups.aMembership_3 (e.starIdentity h2) m i j⟩, ⟨IsUnit.of_mul_eq_one (of fun i j =>
    ⟨_, ChevalleyGroups.aMembership_3 (e.starIdentity h2) m' i j⟩) (u (Matrix.map_mul.trans (((map_mul e.K.subtype.mapMatrix h h⁻¹).symm.trans (by
      rw [i, map_one])).trans (map_one e.w.V.subtype.mapMatrix).symm))), fun z => u ?_⟩, fun i j c => Subtype.ext
        ((congrArg e.K.subtype (f i j c)).trans (map_zero _)), (one_mul (h.map e.K.subtype)).symm ▸ a⟩
  rw [Matrix.map_mul, Matrix.map_mul, ← FrobeniusMatrices.algebraMapIdentity_2, ← FrobeniusMatrices.algebraMapIdentity_2, ← FrobeniusMatrices.ringHomMapMulVecEq]
  exact (FrobeniusMatrices.aevalIdentity_7 (Λ := ⊤) ⟨(intermediateFieldIff e.hH.1 _).lieInProof_4 m, fun _ _ _ => trivial⟩ e.K.subtype).1.2 _
theorem specialisesElim {j M E κ m : ℕ} {k k' : FlipCondition D.n (expAevalIdentity p)} {α β f y} (l : subringInProof p M) (a : α ∈ HsImpl D j M k) (b : β ∈ HsImpl D j M k')
    (u : k * k' = 1) (h : p ^ (j + j) ≤ E) (q : y ∈ D.X) (s : logHeightLeFinrank_2 C e.v κ f (algebraicIndependentEqZero α (algebraicIndependentEqZero β y)) ≤ p ^ ((E * κ : ℝ) - m / E)) :
    ∃ (α : FlipCondition D.n ℚ) (j : ℕ), D.Hom D α ∧ p ^ j ≤ E ∧ SubgroupZModCondition.MvPolynomialIsHomogeneousCondition_2 (p ^ j) α ∧ SubgroupZModCondition.Eqv p M α 1 ∧
      e.v.ν (f (SubgroupZModCondition.matrixInProof_4 α *ᵥ y)) ≤ dNotMemAdjoin C e.v (SubgroupZModCondition.matrixInProof_4 α *ᵥ y) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E) :=
  have c := mulApplyOfRealAdd a.1 b.1
  ⟨α * β, j + j, c.2.1, h, pow_add p j j ▸ rightNeZeroOfMulDet c, eqvInProof_5 l.1 (normIff_2.2 fun r => by
    rw [matrixIdentity_17, matrixIdentity_22, ← u]
    exact (normIff_2.1 a.2 r).coeffMemW (normIff_2.1 b.2 r) (norm_nonneg _) (existsMulIdentityExistsImp mvPolynomialIsHomogeneous a.1) ((normIff_2.1 b.2 r).symm.subAddCancelMono (normLeHouse r M)
      (existsMulIdentityExistsImp mvPolynomialIsHomogeneous b.1))), (div_le_iff₀' (pow_pos (valuePos_17 e.v (c.2.1.2 y q)).1 κ)).1 (mulIdentity_6 α β y ▸ s :)⟩

theorem valuationIdentity (alg : CharZeroFamCondition) (subringInProof_18 : CharZeroFamCondition_2) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) : SubringConditionCondition_2 := fun red supportEqUpdate _ _ colIdentity algebraMapIdentity_5 primeInProof pr pos nb primrecSucc ho valueEqZero_48 D C g selImpl => by
  obtain ⟨n₁, h, red⟩ := red D C g selImpl
  obtain ⟨n₂, -, supportEqUpdate⟩ := supportEqUpdate D C g selImpl
  obtain ⟨n₃, -, pos⟩ := pos D C g selImpl
  obtain ⟨n₄, -, nb⟩ := nb D C g selImpl
  obtain ⟨hSummableIdentity, -, primrecSucc⟩ := primrecSucc D C g selImpl
  obtain ⟨n, -, ho⟩ := ho D C g selImpl
  refine ⟨4 * D.n ^ 2 + (2 + 2 * n) + (4 + n₁ + n₂ + n₃ + n₄ + hSummableIdentity), by omega,
    fun p _ e o c c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a c0 c1 depGtSubring G A B w psImpl hb => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  have h3 : 3 < p := by omega
  obtain ⟨h, m, -, -, mk⟩ := B.2.1
  obtain ⟨wittVectorSubfield_16, d⟩ := supportEqUpdate p e o (by omega) Λ P h b 1 mk ⟨_, (emptyMembership e.hH.1 m).1, (emptyMembership e.hH.1 m).2.1.symm⟩ (one_mem _) (by
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one])
  have starIdentitySubEqAddNeg := (nb P wittVectorSubfield_16).1
  rw [d, show e.C 1 = 1 from map_one e.K.subtype.mapMatrix] at starIdentitySubEqAddNeg
  obtain ⟨v₁, u₁⟩ := starIdentitySubEqAddNeg (emptyMembershipSubtype (by omega) B)
  obtain ⟨V, V', v₂, v₃, g₃, lamSubmodule, u₃, mv, valuationLePow⟩ := depGtSubring.ofRealEqZero N P h b h₁ Q Λ wittVectorSubfield_16 Δ mk psImpl.y.1 (d.symm ▸ (bMemSubalgebra w).2) psImpl.y.2
  obtain ⟨k, hExistsCongr, g₄, u₄⟩ := psImpl.on
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 mvPolynomialIsHomogeneous.one_lt
  have p0 := one_pos.trans p1'
  have filterIdentity := pow_pos mvPolynomialIsHomogeneous.pos (N + 1) (M₀ := ℕ) (a := p)
  obtain ⟨r, tendstoGtAtTop, r1, r2, addBound⟩ : ∃ r, 0 < r ∧ c₀ * p ^ (N + 1) ≤ r ∧ c₁ ≤ r ∧ r * (a + 1) = c₀ * c₁ * (a + 1) * p ^ (N + 1) :=
    ⟨c₀ * p ^ (N + 1) * c₁, by positivity, Nat.le_mul_of_pos_right _ c1, Nat.le_mul_of_pos_left _ (by positivity), by ring⟩
  have le : ∀ s : ℝ, 0 < s → s ≤ r → (p : ℝ) ^ (-1 / s) ≤ p ^ (-1 / r : ℝ) := fun s a b => Real.rpow_le_rpow_of_exponent_le
    p1'.le (by rw [neg_div, neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le a b)
  have on : ∀ {P : Pt e} {Δ : ValuationAlgebraMapNatTraceDualData Λ P} {ρ U v g}, Δ.subringInProof_3 ρ U v g → ρ ≤ p ^ (-1 / r : ℝ) → Δ.subringInProof_3 (p ^ (-1 / r : ℝ)) U v g :=
    fun u l => ⟨u.1, u.2.1, fun i => (u.2.2.1 i).trans l, Real.rpow_lt_one_of_one_lt_of_neg p1' (div_neg_of_neg_of_pos
      neg_one_lt_zero (Nat.cast_pos.2 tendstoGtAtTop)), u.2.2.2.2⟩
  replace u₁ := on u₁ (by positivity)
  replace lamSubmodule := on lamSubmodule (le _ (by positivity) (by exact_mod_cast r1))
  replace u₃ := on u₃ (le _ (by positivity) (by exact_mod_cast r1))
  replace u₄ := on u₄ (le _ (by positivity) (by exact_mod_cast r2))
  have ρ := le 1 one_pos (Nat.one_le_cast.2 tendstoGtAtTop)
  rw [div_one, Real.rpow_neg_one] at ρ
  have a₁ := coprimeOneLeftAdjoinIff_3 (P := P) (B.1.symm ▸ oneMemExistsSingle)
  rw [B.1] at a₁
  have a₄ := coprimeOneLeftAdjoinIff_3 k
  have instIsUltrametricDistMatrix := submoduleSpanInduction G.1
  obtain ⟨x, x1, ω, β₀, b1Impl, b2Impl, b3Impl, b4Impl⟩ := valueEqZero_48 D p U t P.y (2 * N) Z.y _ k h3 G fun M l => by
    have cl := fun U y o => (subringInProof_18 D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 _).1
      (alg D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 U y o).1.1
    have constantCoeffEqAdd : ∀ S : Set (MatrixMvPolynomialCondition D.n ℝ), S ⊆ fixedFieldMemIcc (D.subMembership M) S := fun S z a => ⟨1, one_mem _, z, a, (AutomorphicForms.P.arithmeticActionEqEval z).symm⟩
    obtain ⟨x, F, a₂⟩ := (p1 M _ P _ _ l (a₁ M)).2.1 V lamSubmodule.1 lamSubmodule.2.2.2.2.2.2.1
    obtain ⟨x', F', a₃⟩ := (p1 M _ Z _ _ l (a₄ M)).2.1 V' (((red _ _).2 ((red _ _).2 u₄.1).1).2.1 _ (.inl u₃.1))
      u₃.2.2.2.2.2.2.1
    obtain ⟨α, hOneBound_38, rfl, hArbitrary⟩ := (p1 M _ V x F l a₂).2.2 _ V' _ x' F' mv a₃
    have s₂ := (p2 _ _ ((nb P wittVectorSubfield_16).2 _ V v₂ 1 lamSubmodule).1).1 M _ _ _ a₂
    have q := (primrecSucc p e o (by omega) M _ Λ P wittVectorSubfield_16 _ P v₁ 1 _ _ V v₂ 1 x F l ρ u₁ (a₁ M) lamSubmodule a₂).1 _ (cl U _ instIsUltrametricDistMatrix)
    simp only [inv_one, Matrix.one_mul, mul_one] at q s₂ hOneBound_38
    obtain ⟨δ, naturalInProof_38, derivationInProof_10⟩ := colIdentity D _ F x s₂ Λ M U _ instIsUltrametricDistMatrix (q fun Z w l d => d.2.mono fun z a =>
      constantCoeffEqAdd _ ((primeInProof D _ U t _ Λ _ (matrixAevalIdentity B G A)).1 ⟨_, rightNeZeroOfMulMatrixIff l z, a⟩))
    have s₃ := matrixInProof_273 s₂ hOneBound_38.1 hArbitrary
    obtain ⟨i1Impl, i2Impl, -⟩ := mulVecLinArithmeticAction D D _ U _ (subsemiringDep_5 (mulApplyOfRealAdd hOneBound_38.1 (subMembershipAddIff naturalInProof_38))) instIsUltrametricDistMatrix
    obtain ⟨ε, hMulLeftCancelIdentity, z, z1Impl, z2Impl⟩ := ((primrecSucc p e o (by omega) M _ Λ Q Δ _ V' v₃ g₃ _ F' Z hExistsCongr g₄ _ _ l ρ u₃ a₃ u₄ (a₄ M)).1 _ (cl _ _ i1Impl)
      (fun W w l' t => (algebraMapIdentity_5 D _ F' _ s₃ Λ _ (emptyMembership e.hH.1 u₃.2.2.2.2.1).1 (lieInProof_22 s₃ ((p2 _ _ ((nb Q Δ).2 _ V' v₃ g₃ u₃).1).1
        M _ _ _ a₃)).2 W w l' t).mono fun z ⟨W, c, d⟩ => constantCoeffEqAdd _ (i2Impl.le ((derivationInProof_10 ⟨W, c, matrixInProof_411 d (addIff hOneBound_38.1) (by
          rw [← hArbitrary, Matrix.mul_assoc, ← K.castEqMatrix, mulEqOne_3 hOneBound_38.1, K.singleIdentity_4, Matrix.mul_one])⟩).imp fun z a => ⟨a.1,
            (mulIdentity_6 _ _ z).trans (by rw [arithmeticActionMulIdentity, a.2, ← mulIdentity_6, mulEqOne_3 hOneBound_38.1, adjoinIff])⟩))) 0 (fun _ => Z.y)
      (fun _ a => (a rfl).elim) ⟨by simp [valueEqZero], .of_forall fun z => by
        rw [smul_zero]; exact (p2 _ _ ((nb Q Δ).2 _ Z hExistsCongr g₄ u₄).1).1 M _ _ _ (a₄ M)⟩).self_of_nhds
    obtain ⟨z, powMemAddSubmonoid, rfl⟩ := i2Impl.ge z1Impl
    exact ⟨z, powMemAddSubmonoid, _, hasSumGtMul mvPolynomialIsHomogeneous hOneBound_38 hMulLeftCancelIdentity naturalInProof_38, by rw [z2Impl, mul_assoc, mulIdentity_6, arithmeticActionMulIdentity]; rfl⟩
  have k1Impl := mulEqOne_5 h3 k.1
  refine ⟨x, x1, ω, _, Z.E * idealEqFinrank β₀, mulMemExistsSingle (existsSingleMembership h3 k) (matrixMemExistsSingle b1Impl.1 (eqvInProof_5 three_pos (normIff_2.2 fun q => by
    rw [matrixIdentity_22]; exact (normIff_2.1 b1Impl.2 q).trans (normIff_2.1 k.2.1 q)))), b3Impl, ⟨β₀, b1Impl.1, b2Impl, by
      rw [inv_eq_right_inv (B := matrixInProof_10 p β₀⁻¹ * Z.a) (by rw [mul_assoc, ← mul_assoc (matrixInProof_10 p β₀), matrixEqOne_13 b1Impl.1, one_mul, k1Impl]),
        ← mul_assoc, matrixEqOne_13 b1Impl.1, one_mul], rfl⟩, fun M l => ⟨(b4Impl M l).1, fun E hE => ?_⟩⟩
  obtain ⟨⟨w1Impl, -⟩, β, hAevalEqDFunLike, hCardEqPolynomialIdentity⟩ := b4Impl M l
  have x2Impl := AutomorphicForms.P.arithmeticActionMembership (subMembershipIff.1 w1Impl).1 x1.1
  generalize arithmeticAction (ω M) x = z at hCardEqPolynomialIdentity x2Impl
  rw [← addBound] at hE
  have t1 := Nat.le_mul_of_pos_right r a.succ_pos
  have t2 := (Nat.le_mul_of_pos_left _ c0).trans r1
  have t3Impl : ∀ i j, i ≤ (N + 1) * j → p ^ i ≤ (r * (a + 1)) ^ j := fun i j h =>
    (Nat.pow_le_pow_right mvPolynomialIsHomogeneous.pos h).trans ((pow_mul _ _ _).trans_le (Nat.pow_le_pow_left (t2.trans t1) j))
  have univPiFinset := fun i h => (Nat.pow_le_pow_right (i := i) (tendstoGtAtTop.trans_le t1) h).trans hE
  have e1 := (t3Impl (2 * N + 2 * N) 4 (by omega)).trans (univPiFinset 4 (by omega))
  have e2 : (2 * (a + 1) : ℝ) ≤ E := by
    exact_mod_cast (Nat.mul_le_mul_right _ ((mvPolynomialIsHomogeneous.two_le.trans (Nat.le_self_pow N.succ_ne_zero p)).trans t2)).trans
      ((pow_one _).symm.trans_le (univPiFinset 1 (by omega)))
  have e3Impl : ∀ i m : ℕ, i ≤ p ^ (2 * (2 * N) * D.n ^ 2) → (m / E * i : ℝ) ≤ m / (r ^ 2 * p ^ (n * (2 * N + 1))) := fun i m h => by
    rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_of_le_one_right m.cast_nonneg (div_le_one_of_le₀ ?_ E.cast_nonneg)
    exact_mod_cast (Nat.mul_le_mul (h.trans (t3Impl _ (4 * D.n ^ 2) (by nlinarith))) (Nat.mul_le_mul (Nat.pow_le_pow_left t1 2)
      (t3Impl _ (2 * n) (by nlinarith)))).trans (by rw [← pow_add, ← pow_add]; exact univPiFinset _ (by omega))
  have a0 := a.cast_nonneg (α := ℝ)
  refine ⟨fun κ m f F or => ?_, fun κ m f F or => ?_⟩
  · obtain ⟨α, a1, a2, a3, a4Impl⟩ := mv
    obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ P Q wittVectorSubfield_16 Δ r _ a P V V' Z v₁ v₂ v₃ hExistsCongr 1 1 g₃ g₄ _ _ _ _ l tendstoGtAtTop hb u₁ lamSubmodule u₃ u₄
      ⟨α⁻¹, addIff a1, by rw [a2, ← mulIdentity_6, mulEqOne_2 a1, adjoinIff], by rw [a3, ← mul_assoc, matrixEqOne_8 a1, one_mul], by
        rw [← a4Impl, Matrix.mul_assoc, ← K.castEqMatrix, mulEqOne_3 a1, K.singleIdentity_4, Matrix.mul_one]⟩
      (fun i j => by rw [inv_one, one_mul]; exact (valuationLePow i j).1) (a₁ M) (a₄ M) κ f m F or
    refine specialisesElim l c1 hAevalEqDFunLike (by rw [one_mul, k1Impl]) e1 x2Impl ((hCardEqPolynomialIdentity ▸ c2 :).trans (Real.rpow_le_rpow_of_exponent_le p1'.le ?_))
    have := e3Impl 1 m (pow_pos mvPolynomialIsHomogeneous.pos _)
    rw [Nat.cast_one, mul_one] at this
    nlinarith [κ.cast_nonneg (α := ℝ)]
  have hCardEqPolynomialIdentity_2 : β⁻¹ ∈ HsImpl D (2 * N) M Z.a⁻¹ := ⟨addIff hAevalEqDFunLike.1, normIff_2.2 fun q => onePosOneMul (normIff_2.1 hAevalEqDFunLike.2 q) (norm_nonneg _)
    (matrixEqOne_8 hAevalEqDFunLike.1) (mulEqOne_4 h3 k.1) (existsMulIdentityExistsImp mvPolynomialIsHomogeneous (addIff hAevalEqDFunLike.1)) (K.existsSingleNormNonneg (existsSingleMembership h3 k))⟩
  obtain ⟨i, Ψ, i0, i1Impl, natAddIdentity, natAddIdentity_2⟩ := pr D C p e.v _ a M κ f _ l hb F ⟨_, hCardEqPolynomialIdentity_2⟩
  obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ Q P Δ wittVectorSubfield_16 r _ a Z V' V P hExistsCongr v₃ v₂ v₁ g₄ g₃ 1 1 _ _ _ _ l tendstoGtAtTop hb u₄ u₃ lamSubmodule u₁ mv
    (fun i j => by rw [mul_one]; exact (valuationLePow i j).2) (a₄ M) (a₁ M) _ Ψ m natAddIdentity (((natAddIdentity_2 _ (hCardEqPolynomialIdentity ▸ hAevalEqDFunLike.1.2.1.2 z x2Impl)).1 _ hCardEqPolynomialIdentity_2).2 m (by
      rwa [hCardEqPolynomialIdentity, ← mulIdentity_6, mulEqOne_2 hAevalEqDFunLike.1, adjoinIff]))
  obtain ⟨β'', d1, d2⟩ := (natAddIdentity_2 (algebraicIndependentEqZero β' P.y) (c1.1.2.1.2 _ instIsUltrametricDistMatrix.1)).2
  refine specialisesElim l d1 c1 (by rw [inv_one, mul_one, k1Impl]) e1 instIsUltrametricDistMatrix.1 (le_of_pow_le_pow_left₀ i0.ne' (by positivity)
    ((d2.trans (mul_le_mul_of_nonneg_left c2 (by positivity))).trans ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  push_cast
  nlinarith [e3Impl i m i1Impl, mul_le_mul_of_nonneg_right e2 (mul_nonneg κ.cast_nonneg i.cast_nonneg)]

end PureShimura.PowerSeriesExpansions.Q
