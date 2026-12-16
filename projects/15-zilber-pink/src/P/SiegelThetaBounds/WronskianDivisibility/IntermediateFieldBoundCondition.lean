import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.SiegelModularVarieties.PureShimuraAssembly.SubringTotalDegree

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11.idealMvPowerSeries
open Matrix Complex MvPolynomial PureShimura PureShimura.Dt PureShimura.H PureShimura.H.PowFstPowSndTheory PureShimura.H.SubringClassBasTheory PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P ValInvImpTheory
open PureShimura.HeckeWronskians hiding IsAlgebraicSubringCondition
open PureShimura.HeckeWronskians.BallEncardCondition (aevalIdentity_45 maximalIdealIff arithmeticActionEqMul_2 maximalIdealMembership)
open PureShimuraBounds.H (Le)
open SiegelModularVarieties.IntegralClosureBounds (mvPolynomialInProof_8)
open scoped IntermediateField

theorem impOfNatLe_6 {K : Type} [CommRing K] {R R' : ℕ} {z : K} (h : PureShimuraBounds.IsAlgebraicSubringCondition R z) (e : R ≤ R') : PureShimuraBounds.IsAlgebraicSubringCondition R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans e, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 e), a.2.2.2⟩
theorem ofNatLe {α : Type} [LstSubgroupCondition ℂ α] {R R' : ℕ} {S : α → Prop} (e : R ≤ R') (h : ElimCardValuationSubringCondition R S) : ElimCardValuationSubringCondition R' S := fun w a w' a' q =>
  h w a w' a' fun P Q p p' => q P Q ⟨p.1.trans e, fun m => impOfNatLe_6 (p.2 m) e⟩ ⟨p'.1.trans e, fun m => impOfNatLe_6 (p'.2 m) e⟩
theorem ofNatLeSubgroupEquiv {D : Dt} {R R' : ℕ} (h : mvPowerSeries_3 D R) (e : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => impOfNatLe_6 (h.2.2 i) e⟩
theorem subgroupEquiv_24 {D : Dt} {R R' : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} (h : CanonicalModels.subgroupEquiv_3 D R y) (e : R ≤ R') : CanonicalModels.subgroupEquiv_3 D R' y := ⟨h.1, fun i => impOfNatLe_6 (h.2 i) e⟩
theorem intermediateFieldAdjoinLe {R R' : ℕ} (e : R ≤ R') : FractionRingMvPolynomialCarrier R ≤ FractionRingMvPolynomialCarrier R' := IntermediateField.adjoin.mono _ _ _ fun _ h => impOfNatLe_6 h e
theorem matrixInProof_917 {n : ℕ} {K K' : snocLast} {q : ℕ} {α g : FlipCondition n ℚ} (h : matrixInProof_16 K q α g) (e : K ≤ K') : matrixInProof_16 K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem mulLePow_86 {F : ℕ → ℕ} (g : submoduleCompletion F) (i : ℕ) : ∀ x, PureShimuraBounds.A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact fun _ => le_rfl
  | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← addIdentity_4]; exact (g.le _).trans (g.mono (h x))
theorem monotoneInProof_86 (j : ℕ) : Monotone (PureShimuraBounds.A j) := (ack_mono_right 6).iterate j
theorem aBound_28 {F : ℕ → ℕ} (g : submoduleCompletion F) (R a : ℕ) (h : a ≤ PureShimuraBounds.A 325 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R)))) : a ≤ casesZero F R := by
  have ilImpl : id ≤ F := fun x => (powIdentity_2 le_rfl).trans (g.le x)
  have h1 : PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R) ≤ F^[16] R :=
    (addIdentity_4 (j := 80) (k := 60) (R := R)).trans_le ((monotoneIterateOfIdLeLtAckRightLe (by decide : 80 + 60 ≤ 9 * 16)).trans (mulLePow_86 g 16 R))
  have h2 : F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R)) ≤ F^[17] R := (g.mono h1).trans_eq (Function.iterate_succ_apply' F 16 R).symm
  calc a ≤ PureShimuraBounds.A 325 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := h
    _ ≤ PureShimuraBounds.A (9 * 37) (F^[17] R) := (monotoneIterateOfIdLeLtAckRightLe (by decide)).trans (monotoneInProof_86 _ h2)
    _ ≤ F^[37] (F^[17] R) := mulLePow_86 g 37 _
    _ = F^[54] R := (Function.iterate_add_apply F 37 17 R).symm
    _ ≤ F^[99] R := Function.monotone_iterate_of_id_le ilImpl (by decide : 54 ≤ 99) R
theorem powBoundInProof_1555 {Z c1 q n : ℕ} (DerivationMvPowerSeriesCondition : 2 ≤ Z) (h : q ≤ Z ^ c1) : (3 * q ^ 3) ^ n ≤ Z ^ ((3 * c1 + 2) * n) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ n
  have : 4 ≤ Z ^ 2 := by nlinarith
  calc 3 * q ^ 3 ≤ Z ^ 2 * (Z ^ c1) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h 3)
    _ = Z ^ (3 * c1 + 2) := by ring
theorem powBoundInProof_1472 {Z c1 q c0 : ℕ} (DerivationMvPowerSeriesCondition : 2 ≤ Z) (h : q ≤ Z ^ c1) : (q + 2) ^ c0 ≤ Z ^ ((c1 + 2) * c0) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ c0
  have h1 : 1 ≤ Z ^ c1 := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ Z ^ 2 := by nlinarith
  have := Nat.mul_le_mul_left (Z ^ c1) h4
  calc q + 2 ≤ Z ^ c1 * Z ^ 2 := by linarith
    _ = Z ^ (c1 + 2) := (pow_add ..).symm

theorem intermediateFieldBoundCondition (kf : PureShimuraBounds.submoduleInProof_11.ContainsSpecialLinearIsGalois) (core : PureShimuraBounds.submoduleInProof_11.SubringPullCondition) (mulIdentityCard : PureShimuraBounds.submoduleInProof_11.SubringComapIdentityCondition) (subInProof_6 : PureShimuraBounds.submoduleInProof_11.MeasurableConditionSubsemiringDep) (cardDistinct : PureShimuraBounds.submoduleInProof_11.PlaceGenusCondition)
    (lv : PureShimura.F.CanonicalHeightsImpl) (cn : PureShimura.AutomorphicForms.BasisAevalIdentityCondition) (m0 : PureShimura.AdelicGaloisAction.modelInProof_2) (pc : PureShimura.AdelicGaloisAction.submoduleInProof_14) (hk : PureShimura.AdelicGaloisAction.YPairCondition) (cos : PureShimura.HeckeWronskians.KernelIsMarkovKernelCondition) (factorialBoundCut : PureShimura.HeckeWronskians.SubsemiringDepSubmoduleCondition)
    (lab : PureShimura.HeckeWronskians.SubmoduleCondition_38) (boundedDegreeRename_2 : PureShimura.HeckeWronskians.MeasurableCondition_2) (sep : PureShimura.HeckeWronskians.PolynomialNatDegreeCondition) : PureShimuraBounds.submoduleInProof_11.MatrixCondition_3 := by
  intro F equivFinInProof D C R ⟨sd, gen, equivFinGen, supportEqUpdate, c, k, z, y, w, sz, mvPolynomialEqEval_3, cm, pyImpl⟩
  have B : ContainsSpecialLinearImpl R := sd.1
  obtain ⟨-, -, -, ζ, hCos, hIBInProof_2, commuteInProof_58⟩ := kf R B
  have mvPolynomialInProof_7 : IsIntegralSubgroupCondition C ζ := ⟨hIBInProof_2, by rw [commuteInProof_58]; exact IntermediateField.subset_adjoin ℚ _ equivFinGen⟩
  have G := subInProof_6 D C c k w R z ζ mvPolynomialEqEval_3 mvPolynomialInProof_7 commuteInProof_58.ge
  obtain ⟨N₀, hN, Δ, inlInr_2, core⟩ := core D R y cm.1.1 sd gen cm.2
  have e1 : R ≤ PureShimuraBounds.A 60 R := powIdentity_2 le_rfl
  obtain ⟨α, ⟨q₀, hq₀, hFinCasesIdentity_2, dα⟩, hSubgroupEquivInlInr_2, hSubgroupEquivInlInr, c1, hc1, mulIdentityCard⟩ := mulIdentityCard D (PureShimuraBounds.A 60 R) y N₀ (ofNatLeSubgroupEquiv sd e1) (subgroupEquiv_24 cm e1) inlInr_2 hN
  have e2 : PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R) ≤ F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R)) := (powIdentity_2 le_rfl).trans (equivFinInProof.le _)
  have eRImpl : R ≤ F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R)) := (powIdentity_2 (powIdentity_2 le_rfl)).trans e2
  have ke : FractionRingMvPolynomialCarrier (PureShimuraBounds.A 60 R) ≤ FractionRingMvPolynomialCarrier (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := intermediateFieldAdjoinLe ((powIdentity_2 le_rfl).trans e2)
  have padicAlgCl_2 : JzImpl C c k (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) ζ z y α :=
    ⟨⟨ofNatLeSubgroupEquiv sd eRImpl, subgroupEquiv_24 cm eRImpl, fun i j => impOfNatLe_6 (hSubgroupEquivInlInr_2 i j) e2, sz.trans eRImpl⟩,
      ⟨G, mvPolynomialEqEval_3.1, fun I => (mvPolynomialEqEval_3.2 I).imp fun _ h => ⟨h.1, fun ν => impOfNatLe_6 (h.2.1 ν) eRImpl, h.2.2⟩⟩, hSubgroupEquivInlInr,
      pyImpl _ (powIdentity_2 (powIdentity_2 le_rfl)) q₀ hq₀ α hFinCasesIdentity_2 dα hSubgroupEquivInlInr_2⟩
  obtain ⟨c0, hc0, cardDistinct⟩ := cardDistinct D C c k w _ ζ z y α padicAlgCl_2 (ofNatLe eRImpl supportEqUpdate)
  have bindEqAlgebraMap : ContainsSpecialLinearImpl (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := (ofNatLeSubgroupEquiv sd eRImpl).1
  have k1Impl : c1 ≤ PureShimuraBounds.A 320 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := powIdentity_2 (hc1.trans e2)
  have topEquivFin : D.n ≤ PureShimuraBounds.A 320 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := powIdentity_2 (sd.2.1.1.trans eRImpl)
  have t1 : 3 * c1 + 2 ≤ PureShimuraBounds.A 322 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := ad bindEqAlgebraMap (evalGtIdentity bindEqAlgebraMap (coeffEqSupport bindEqAlgebraMap (by decide)) k1Impl) (coeffEqSupport bindEqAlgebraMap (by decide))
  have t2 : D.n ^ 2 ≤ PureShimuraBounds.A 321 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := finrankEqSubmodule bindEqAlgebraMap topEquivFin (coeffEqSupport bindEqAlgebraMap (by decide))
  have t3Impl : (3 * c1 + 2) * D.n ^ 2 ≤ PureShimuraBounds.A 323 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := evalGtIdentity bindEqAlgebraMap t1 (up t2)
  have univPiFinset : (c1 + 2) * c0 ≤ PureShimuraBounds.A 322 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := evalGtIdentity bindEqAlgebraMap (ad bindEqAlgebraMap k1Impl (coeffEqSupport bindEqAlgebraMap (by decide))) (up hc0)
  have ltOfLeOfNeSubAddCancel : (3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1 ≤ PureShimuraBounds.A 325 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) :=
    ad bindEqAlgebraMap (ad bindEqAlgebraMap t3Impl (up univPiFinset)) (up k1Impl)
  have spanBoundSubmodule : Fintype.card (toLexInProof C c) = C.r 3 ^ (c.N + 1) * ((c.N + 1) * C.r 3) := by simp [toLexInProof]
  have m1 : Fintype.card (toLexInProof C c) ≤ PureShimuraBounds.A 3 R := by
    have r1 : C.r 3 ≤ PureShimuraBounds.A 1 R := powIdentity_2 (by omega)
    have n1 : c.N + 1 ≤ PureShimuraBounds.A 1 R := ad B (powIdentity_2 (by omega)) (coeffEqSupport B (by decide))
    rw [spanBoundSubmodule]; exact evalGtIdentity B (finrankEqSubmodule B r1 n1) (up (evalGtIdentity B n1 r1))
  refine ⟨ζ, impOfNatLe_6 hCos (aBound_28 equivFinInProof R _ ((monotoneInProof_86 1 eRImpl).trans (monotoneIterateOfIdLeLtAckRightLe (by decide)))), mvPolynomialInProof_7, Fintype.card (toLexInProof C c),
    aBound_28 equivFinInProof R _ (m1.trans ((monotoneInProof_86 3 eRImpl).trans (monotoneIterateOfIdLeLtAckRightLe (by decide)))), _, aBound_28 equivFinInProof R _ ltOfLeOfNeSubAddCancel, fun Z N DerivationMvPowerSeriesCondition n0 hInlEqBy_3 => ?_⟩
  obtain ⟨l, q, O, lp, subringInProof_37, lamIdentity, lq, q0, hAddEqLeTrans_3, polynomialMvPolynomial_3, nIdentity_3, fl⟩ := mulIdentityCard Z N DerivationMvPowerSeriesCondition n0 hInlEqBy_3
  obtain ⟨r, p, tendstoGtAtTop, p1, p2, p3Impl⟩ := cardDistinct q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  have SubmoduleMatrixCondition_2 : 1 ≤ Z := by omega
  have b1Impl : (3 * q ^ 3) ^ D.n ^ 2 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (powBoundInProof_1555 DerivationMvPowerSeriesCondition hAddEqLeTrans_3).trans (Nat.pow_le_pow_right SubmoduleMatrixCondition_2 ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have b2Impl : (q + 2) ^ c0 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (powBoundInProof_1472 DerivationMvPowerSeriesCondition hAddEqLeTrans_3).trans (Nat.pow_le_pow_right SubmoduleMatrixCondition_2 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  have b3Impl : l ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (Nat.le_of_dvd q0 lq).trans (hAddEqLeTrans_3.trans (Nat.pow_le_pow_right SubmoduleMatrixCondition_2 (Nat.le_add_left c1 _)))
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have aevalMemSubmodule_2 : ∀ γ ∈ D.subMembership 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (arithmeticAction γ x) i = D.castGt (adjoinEqA D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have existsMatrixPts : ∀ α, D.subsemiringDep D α → ∀ γ ∈ D.subMembership 3, ∀ a, ∀ x ∈ D.X, r * (z * bbImpl C c k α a (arithmeticAction γ x)) =
      (D.castGt (adjoinEqA D γ) x ^ k) ^ j * (r * (z * bbImpl C c k (α * algebraMapIffMul γ) a x)) := fun α i γ g a x b => by
    have := (valuationSubringValuation cn (aut γ g) b).1
    rw [((boundedDegreeRename_2 D C c k w α i a).2 γ g x b).2, AutomorphicForms.idealInProof, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (FlipCondition D.n ℚ), ∀ α, α ∈ 𝒜 ↔ Dd D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (mvPolynomialInProof_8 (C.θ 3 x)) (r * (z * bbImpl C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have hSubMembershipEqCos : ∀ α ∈ 𝒜, ∀ γ ∈ D.subMembership 3, α * algebraMapIffMul γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (arithmeticActionMembership (aut γ g) b)
    rw [existsMatrixPts α ((h𝒜 α).1 h).1.1.1 γ g a x b, aevalIdentity_45 p2 (aevalMemSubmodule_2 γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (valuationSubringValuation cn (aut γ g) b).1))⟩
  refine ⟨l, lp, subringInProof_37, b3Impl, lamIdentity, lab D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * bbImpl C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, b1Impl⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (subalgebraInProof_6 D).smul_mem ((subalgebraInProof_6 D).smul_mem
      (boundedDegreeRename_2 D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨hSubMembershipEqCos α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, MonicScaleRootsIffCoeffScaleRootsTheory.natDegreeScaleRoots p1 b2Impl, fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((boundedDegreeRename_2 D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [existsMatrixPts α ((h𝒜 α).1 h).1.1.1 γ g _ x b, aevalMemSubmodule_2 γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (intermediateFieldAdjoinSimpleLeIffEq G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, prodEqZero, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, subalgebraIdentity_2, lieLeNorm⟩, -, -, totalDegreeIffEval⟩ := m0 D (AdelicGaloisAction.linExpSym C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨factorialBoundCut D C σ _ _ u _ _ v α β q mk mk' prodEqZero i d, fun a t b => ?_⟩, ⟨_, _, v, mk', prodEqZero⟩, fun i a => ?_⟩
    · have M3Impl := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (AdelicGaloisAction.linExpSym C).tot (3 * M) _ _ _ u' M3Impl (dvd_mul_right _ _) subalgebraIdentity_2 t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((totalDegreeIffEval _ _ _ M3Impl (dvd_mul_right _ _) ((lieLeNorm _ M3Impl _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (mvPolynomialInProof_8 (C.θ 3 t')) = mvPolynomialInProof_8 fun i => σ (C.θ 3 t' i) from
        RingHom.ext (aevalIdentity_56 σ.toRingHom _)] at this
      rw [s2, mul_left_comm, aevalIdentity_45 p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, aevalIdentity_45 p2 (t := C.θ 3 x) (t' := SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [tendstoGtAtTop.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := maximalIdealIff lp polynomialMvPolynomial_3
  have mvPolynomialInProof_15 := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v nIdentity_3 (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) mvPolynomialInProof_15)) (fun a i j => (lt _).2 (mvPolynomialInProof_15.trans (b a i j)))
    (fun a h i => (lt _).2 (mvPolynomialInProof_15.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, ⟨g2, explicitBounds_11⟩, continuousLinearMapInProof⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (hSubMembershipEqCos g ((h𝒜 g).2 ⟨g1, p3Impl g g1 ⟨g2, matrixInProof_917 explicitBounds_11 ke⟩⟩) _ (inv_mem δ.2))
  have zzImpl : ∀ γ, (adjoinEqA D γ).map σ = adjoinEqA D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [arithmeticActionEqMul_2 cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, zzImpl, zzImpl]
  exact maximalIdealMembership ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs continuousLinearMapInProof i j

end PureShimuraBounds.submoduleInProof_11.idealMvPowerSeries
