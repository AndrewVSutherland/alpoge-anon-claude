import P.PadicFrobeniusMethod.TorusFrobeniusComparison.CoprimeOneLeftEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.B
open Matrix Dt K
open SubgroupZModCondition (subringInProof isAlgebraicIff)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open SiegelModularVarieties (IdealIndRenameBindData)
variable {D : Dt} {p N : ℕ} {a b t t' κ γ : FlipCondition D.n (expAevalIdentity p)} [Fact p.Prime] {C : D.BaseBaseIsAlgebraicYData}

structure submoduleSubmonoidEnd (e : padicAlgCl D C p) : Prop where
  h3 : 3 < p
  refl : ∀ {P : Pt e}, P.SubringLamCondition → KillingFormToSubmoduleCondition P P
  pt : ∀ {P : Pt e}, P.SubringLamCondition → ∃ E c x, RelativeInequalityAt (⟨P.y, P.a, E⟩ : Pt e) c x 1
  free : ∀ {P : Pt e}, P.SubringLamCondition → ∀ k ∈ existsSingle D p 3, KillingFormToSubmoduleCondition P (P.existsDetNatAbs k) → k = 1
  symm : ∀ {P Q : Pt e}, KillingFormToSubmoduleCondition P Q → KillingFormToSubmoduleCondition Q P
  trans : ∀ {P Q T : Pt e}, KillingFormToSubmoduleCondition P Q → KillingFormToSubmoduleCondition Q T → KillingFormToSubmoduleCondition P T
  hk : ∀ {P Q : Pt e} {η}, η ∈ subgroupZMod D p → KillingFormToSubmoduleCondition P Q → KillingFormToSubmoduleCondition (P.existsDetNatAbs η) (Q.existsDetNatAbs η)
  isOpenMemTarget : ∀ {P : Pt e} {c x h}, RelativeInequalityAt P c x h → ∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h', ∃ Q, KillingFormToSubmoduleCondition P Q ∧ RelativeInequalityAt Q c x' h'
  cjImpl : ∀ {P : Pt e} {c x h}, RelativeInequalityAt P c x h → ∃ P', numberFieldHeight e.v.σ P P'
  matrixInProof_387 : ∀ {P P' Q Q' : Pt e}, numberFieldHeight e.v.σ P P' → numberFieldHeight e.v.σ Q Q' → KillingFormToSubmoduleCondition P Q → KillingFormToSubmoduleCondition P' Q'
variable {e : padicAlgCl D C p} {P Q P' Q' : Pt e}
def IdealMvPolynomialCondition (P : Pt e) (γ : FlipCondition D.n (expAevalIdentity p)) : Prop := ∀ P', frameInProof P P' → KillingFormToSubmoduleCondition P' (P.existsDetNatAbs γ)
theorem ratFuncEqTop : CoprimeMatrixCondition_6 P P := coprimeOneLeftAdjoinIff_2 rfl rfl
namespace submoduleSubmonoidEnd
variable (k : submoduleSubmonoidEnd e)
include k

theorem frameInProof_72 (r : KillingFormToSubmoduleCondition P Q) (h : frameInProof P P') (h' : frameInProof Q Q') : KillingFormToSubmoduleCondition P' Q' := by
  have l : ∀ P P' : Pt e, P.SubringLamCondition → frameInProof P P' → ∃ P₀ P₁, CoprimeMatrixCondition_6 P₀ P ∧ numberFieldHeight e.v.σ P₀ P₁ ∧ CoprimeMatrixCondition_6 P' P₁ := fun P P' o h => by
    obtain ⟨E, c, x, a⟩ := k.pt o
    obtain ⟨P₁, c⟩ := k.cjImpl a
    obtain ⟨_, _, _, _, -, -, -, y, u, u', E', m, l, q⟩ := id c
    exact ⟨⟨P.y, P.a, E⟩, _, coprimeOneLeftAdjoinIff_2 rfl rfl, c, (subgroupZModOneMem k.h3 h (Q' := ⟨y, u' * P.a, E'⟩) ⟨u, u', m, l, rfl⟩).trans (eq' q)⟩
  obtain ⟨_, _, a1, a2, a3⟩ := l _ _ (onePosCoprimeOneLeft r) h
  obtain ⟨_, _, b1Impl, b2Impl, b3Impl⟩ := l _ _ (onePosCoprimeOneLeft (k.symm r)) h'
  exact polynomialIdentityIffValuation a3 b3Impl (k.matrixInProof_387 a2 b2Impl (polynomialIdentityIffValuation a1 b1Impl r))

theorem existsExistsSingle_3 (u : P.a ∈ existsSingle D p 3) (v : Q.a ∈ existsSingle D p 3) (s : matrixInProof_3.submoduleAddSubmonoid e.w C 3 0 P.y Q.y) : ∃ κ ∈ existsSingle D p 3, KillingFormToSubmoduleCondition P (Q.existsDetNatAbs κ) := by
  have o : matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 e.w C P.y := s.imp fun _ h => h.1
  obtain ⟨c, m, x, E, on⟩ : ∃ c ∈ e.𝒜 3, ∃ x E, c.subringInProof_3 x P.y E := e.matrixInProof_50.cover 1 _ (Nat.coprime_one_left p) o
  obtain ⟨x', ⟨E', hcovInProof⟩, d⟩ := ((c.metricStrictBound x _ E on _).1 s).exists
  obtain ⟨Q₁, r, -, -, Q₂, q1Impl, q2Impl, E₀, q3Impl, -⟩ := k.isOpenMemTarget (P := ⟨P.y, P.a, E⟩) (h := 1) ⟨m, ⟨o, u.1⟩, ⟨P.y, P.a, E⟩,
    ⟨1, Nat.coprime_one_left p, 1, botLtIdentity, (adjoinIff _).symm, by rw [matrixIdentity_22, one_mul], by rw [singleIdentity_4, Matrix.mul_one]⟩, u, E, on,
    (Matrix.one_mul E).symm⟩ x' (fun f => (comapIffValuation_9 e.toLoc _).2 ((Valuation.map_sub_swap _ _ _).trans_lt (d f))) 1
  obtain ⟨δ, g, e1, -⟩ := ((c.fr x' _ E' hcovInProof).2.2 _ _).1 q3Impl
  have w := mulMemExistsSingle (kMemExistsSingle k.h3 (matrixMembership_2 g)) v
  refine ⟨_, mulMemExistsSingle (existsSingleMembership k.h3 w) q2Impl, polynomialIdentityIffValuation (P' := ⟨P.y, P.a, E⟩) (coprimeOneLeftAdjoinIff_2 rfl rfl) ((coprimeOneLeftEq (P := Q.existsDetNatAbs _) g e1 ?_).trans (eq' q1Impl).symm) r⟩
  show _ = _ * (_ * _)
  rw [← mul_assoc, ← mul_assoc, mulEqOne_4 k.h3 w.1, one_mul]

theorem isHomogeneousEqMatrix (o : P.SubringLamCondition) (u : P.a ∈ existsSingle D p 3) (g : γ ∈ subgroupZMod D p) (z : IdealMvPolynomialCondition P γ) (j : ℕ) : ∃ Q : Pt e, Q.a ∈ existsSingle D p 3 ∧
    KillingFormToSubmoduleCondition Q (P.existsDetNatAbs (γ ^ j)) ∧ IdealIndRenameBindData (fun i => (e.v.σ ^ j) (C.θ 3 P.y i)) (C.θ 3 Q.y) := by
  induction j with
  | zero => exact ⟨P, u, by rw [pow_zero, pIdentity_4]; exact k.refl o, 1, one_ne_zero, (one_smul _ _).symm⟩
  | succ j ih =>
    obtain ⟨Q, a, b, s, s0, c⟩ := ih
    obtain ⟨P', f, -⟩ := existsMatrixFrame k.h3 o
    obtain ⟨Q', f', a', s', s1, c'⟩ := existsMatrixFrame k.h3 (onePosCoprimeOneLeft b)
    refine ⟨Q', a' a, ?_, s' * e.v.σ s, mul_ne_zero s1 ((map_ne_zero _).2 s0), funext fun i => ?_⟩
    · rw [pow_succ', ← mulIdentity_54]
      exact k.trans (k.frameInProof_72 b f' (f.existsDetNatAbs _)) (k.hk (powMemSubgroupZMod g j) (z _ f))
    · rw [c', c, pow_succ']
      exact (congrArg (s' * ·) (map_mul e.v.σ _ _)).trans (mul_assoc _ _ _).symm

theorem isLocalRingIdentity (o : P.SubringLamCondition) (u : P.a ∈ existsSingle D p 3) (g : γ ∈ subgroupZMod D p) (z : IdealMvPolynomialCondition P γ) {f : ℕ} (g' : γ ^ f ∈ existsSingle D p 3) :
    ∃ (i : _) (x : _ → e.w.V), matrixInProof_3.HasDerivAtCondition e.w C i P.y ∧ ∀ j, (x j : ℂ) = C.θ 3 P.y j / C.θ 3 P.y i ∧
      IsLocalRing.residue _ (x j) ^ p ^ f = IsLocalRing.residue _ (x j) := by
  obtain ⟨Q, a, b, c⟩ := k.isHomogeneousEqMatrix o u g z f
  obtain ⟨i, -, ch, h⟩ := (e.oneLtLog.red _ _).1 (existsMemPts k.h3 b a (mulMemExistsSingle u g') (mulAssocMulOneMem o :))
  refine ⟨i, fun j => ⟨_, ch.2.2.1 j⟩, ch, fun j => ⟨rfl, ?_⟩⟩
  obtain ⟨m, r⟩ := isLocalRingIdentity_2 e.toLoc ⟨_, ch.2.2.1 j⟩ f
  have := h j
  rw [matrixIdentity_3 c, ← map_div₀] at this
  exact r.symm.trans ((isLocalRingIffValuation_2 _ _).2 this)

theorem specIdentity_2 (u : t ∈ subgroupZMod D p) (u' : t' ∈ subgroupZMod D p) (h : IsUnitMvPolynomialCondition N t) (h' : IsUnitMvPolynomialCondition N t')
    (c : SubfieldCoprimeCondition (3 * N ^ 2) ((N : expAevalIdentity p) • t') ((N : expAevalIdentity p) • t)) (v : κ ∈ existsSingle D p (3 * N ^ 2)) (r : KillingFormToSubmoduleCondition (P.existsDetNatAbs κ) Q)
    (a : KillingFormToSubmoduleCondition P' (P.existsDetNatAbs t)) (b : KillingFormToSubmoduleCondition Q' (Q.existsDetNatAbs t')) (r' : KillingFormToSubmoduleCondition (P'.existsDetNatAbs κ) Q') : t * κ = κ * t' := by
  have g := mulMemSubgroupZMod u v.1
  have := k.hk (mulEqSubgroupZMod k.h3 g).2 (k.trans (k.trans (k.trans (k.symm (k.hk v.1 a)) r') b) (k.symm (k.hk u' r)))
  rw [mulIdentity_54, mulIdentity_54, mulIdentity_54, mulIdentity_54, ← mul_assoc, mulEqOne_4 k.h3 g, pIdentity_4] at this
  have := k.free (onePosCoprimeOneLeft this) _ (by
    rw [Matrix.mul_inv_rev, ← mul_assoc t']
    exact mulMemExistsSingle (kMemExistsSingle_2 (dvd_mul_right _ _) v) (mulMemExistsSingle_3 k.h3 u' u h' h c (existsSingleMembership k.h3 v))) this
  rw [← one_mul (t * κ), ← this, mul_assoc, mul_assoc, mulEqOne_5 k.h3 g, mul_one]

theorem pNeNatDegree_2 (u : a ∈ subgroupZMod D p) (v : b ∈ subgroupZMod D p) (h : a⁻¹ * t * a * κ = κ * (b⁻¹ * t * b)) : a * κ * b⁻¹ * t = t * (a * κ * b⁻¹) := by
  linear_combination (norm := noncomm_ring) mulEqOne_4 k.h3 u * t * a * κ * b⁻¹ - a * h * b⁻¹ - a * κ * b⁻¹ * t * mulEqOne_4 k.h3 v

theorem norm (g : a ∈ subgroupZMod D p) (g' : t ∈ subgroupZMod D p) (z : TopIsAlgebraicCondition P γ) (r : KillingFormToSubmoduleCondition P (P.existsDetNatAbs t)) : ∃ Q : Pt e, CoprimeMatrixCondition_6 (P.existsDetNatAbs a) Q ∧ Q.SubringLamCondition ∧
    Q.a ∈ existsSingle D p 3 ∧ IdealMvPolynomialCondition Q (a⁻¹ * γ * a) ∧ KillingFormToSubmoduleCondition Q (Q.existsDetNatAbs (a⁻¹ * t * a)) := by
  have o : (P.existsDetNatAbs a).SubringLamCondition := ⟨(onePosCoprimeOneLeft r).1, mulMemSubgroupZMod (onePosCoprimeOneLeft r).2 g⟩
  obtain ⟨E, _, _, -, -, Q, q, u, -⟩ := k.pt o
  replace q : CoprimeMatrixCondition_6 (P.existsDetNatAbs a) Q := (eq' q :)
  have s : ∀ x, (P.existsDetNatAbs x).existsDetNatAbs a = (P.existsDetNatAbs a).existsDetNatAbs (a⁻¹ * x * a) := fun x => by
    rw [mulIdentity_54, mulIdentity_54, ← mul_assoc, ← mul_assoc, mulEqOne_4 k.h3 g, one_mul]
  obtain ⟨-, y, v, v', E', m, l, z⟩ := z
  replace z := k.hk g z
  replace r := k.hk g r
  rw [s] at z r
  exact ⟨Q, q, q.subalgebraSubring o, u, fun _ f => k.trans (k.frameInProof_72 (polynomialIdentityIffValuation q.symm ratFuncEqTop (k.refl o)) f (frameInProof.existsDetNatAbs (P' := ⟨y, v' * P.a, E'⟩)
    ⟨v, v', m, l, rfl⟩ a)) (polynomialIdentityIffValuation ratFuncEqTop (q.symm.existsDetNatAbs _) z), polynomialIdentityIffValuation q.symm (q.symm.existsDetNatAbs _) r⟩
end submoduleSubmonoidEnd

variable (e) in
def LtPowSelfCondition (n₀ M N B : ℕ) : Prop := ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → Pt e) (a : ι → FlipCondition D.n (expAevalIdentity p)),
  subringInProof p M → B < s.card → θ ∈ subgroupZMod D p → (∀ i ∈ s, TopIsAlgebraicCondition (P i) γ ∧ KillingFormToSubmoduleCondition (P i) ((P i).existsDetNatAbs θ) ∧ a i ∈ subgroupZMod D p ∧
    (∀ k, IsUnitMvPolynomialCondition n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ IsUnitMvPolynomialCondition N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ existsSingle D p M,
    let η := a i * κ * (a j)⁻¹
    η ∈ e.subfieldOneMem ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ KillingFormToSubmoduleCondition ((P i).existsDetNatAbs η) (P j)
variable (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : SubLieCondition) (topEquivFin : IntegralBoundCenCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) (red : SubmoduleIsHomogeneousCondition) (selGrp : RelativeInequalityAtSubringCondition)
include matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin derivationEqTop red selGrp
theorem existsPrime_3 (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (g : subgroupInProof_12 D C) (s : Top.CastAddCondition D) : ∃ (c : ℕ) (F : ℕ → ℕ), ∀ (p : ℕ) [Fact p.Prime] (e : padicAlgCl D C p),
    e.tosubgroupInProof_12 = g → c < p → ∀ n₀ M N, LtPowSelfCondition e n₀ M N ((M * N * p) ^ F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, selGrp⟩ := selGrp D C g s
  obtain ⟨N₀, -, ixImpl⟩ := comapDistinct arithmeticActionIdentity_3 topEquivFin g
  refine ⟨c₁ + c₂ + 3, fun n₀ => C.r 3 + ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial * C.r 3 + ((2 + n₀ ^ 2) * D.n * D.n +
    (3 * n₀ ^ 2 * D.n * D.n + (2 * D.n * D.n + N₀))), fun p _ e eg l n₀ M N γ θ ι S P a lv card toNNRealAlgebraMap h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  beta_reduce at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, addBound⟩ := red p e eg (by omega)
  replace selGrp := selGrp p e eg (by omega) 1
  rw [pow_one] at selGrp
  have k : submoduleSubmonoidEnd e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (addBound _ _ _ _ a).2.2.1,
    fun a => (selGrp _).1 _ _ _ a, fun a b => (((selGrp _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := mvPolynomialEqMul p
  obtain ⟨-, cl, hclImpl⟩ := ixImpl p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have inlInr_2 := (h i₀ m₀).2.2.2.2.1
  have hSubgroupEqGrp := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ subgroupZMod D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ subgroupZMod D p, (a i)⁻¹ * t * a i ∈ subgroupZMod D p := fun i t m => mulMemSubgroupZMod (mulMemSubgroupZMod (mulEqSubgroupZMod h3 (ga i)).2 m) (ga i)
  choose Q q1Impl q2Impl q3Impl q4Impl q5 using fun i : S => k.norm (ga i) toNNRealAlgebraMap (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 x2Impl powBoundInProof_2 using fun i : S => k.isLocalRingIdentity (q2Impl i) (q3Impl i) (gc i _ hSubgroupEqGrp) (q4Impl i) (factorialMemExistsSingle h3 (gc i _ hSubgroupEqGrp) fun j => by
    rw [powIdentity_30 (mulEqOne_4 h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at powBoundInProof_2
  obtain ⟨R, R1Impl, R2Impl⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have pairIdentity : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ pairIdentity (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ pairIdentity (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ existsSingle D p 3, KillingFormToSubmoduleCondition (Q i) ((Q j).existsDetNatAbs κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, R2Impl _ (powBoundInProof_2 i j)⟩), fun i j c => k.existsExistsSingle_3 (q3Impl i) (q3Impl j) ((e.oneLtLog.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (isLocalRingIffValuation_2 _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [x2Impl] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ k1Impl k2Impl using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos inlInr_2 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨hCardLeR_2, hκ⟩ := idealInclusion D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨hCommuteEqUnits, hγ⟩ := idealInclusion D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨hCoeffIdentity_6, hθ⟩ := idealInclusion D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, hCardLeR_2 (κ i),
      hCommuteEqUnits ((n₀ : expAevalIdentity p) • ((a i)⁻¹ * γ * a i)), hCoeffIdentity_6 ((N : expAevalIdentity p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have M3Impl := Nat.le_of_dvd lv.1 lv.2.1
    have w1Impl : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 inlInr_2)
    have w2Impl : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have submoduleExpSym := (Nat.mul_le_mul_right (N ^ 2) M3Impl).trans w2Impl
    have submoduleInProof_20 := R1Impl.trans (Nat.pow_le_pow_left w1Impl f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card w1Impl w2Impl submoduleExpSym submoduleInProof_20
    refine lt_of_le_of_lt ?_ card
    have hValuationEqMax : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have mvPolynomialEval := (Nat.mul_le_mul w2Impl (hValuationEqMax (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have valuationMapAddEqOfLtLeftEq := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hValuationEqMax _) (Nat.pow_le_pow_left submoduleInProof_20 _)) (Nat.mul_le_mul (valuationMapAddEqOfLtLeftEq _ _ mvPolynomialEval) (Nat.mul_le_mul
      (valuationMapAddEqOfLtLeftEq _ _ (hValuationEqMax _)) (Nat.mul_le_mul (valuationMapAddEqOfLtLeftEq _ _ submoduleExpSym) (hValuationEqMax _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, e3Impl, e4, e5⟩ := E
  have v := adjugateMatrix_2 h3 (kMemExistsSingle_2 (one_dvd _) (k1Impl i)) (kMemExistsSingle_2 (one_dvd _) (k1Impl j)) (hκ _ _ (iffSubZeroCastOne.2 fun _ => existsSingleNormNonneg (k1Impl i))
    (iffSubZeroCastOne.2 fun _ => existsSingleNormNonneg (k1Impl j)) e2)
  have r := k.hk (mulEqSubgroupZMod h3 (k1Impl j).1).2 (k.trans (k.symm (k2Impl i)) (e1 ▸ k2Impl j))
  rw [mulIdentity_54, mulIdentity_54, mulEqOne_4 h3 (k1Impl j).1, pIdentity_4] at r
  have v' := kMemExistsSingle_2 ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := existsMatrixFrame h3 (q2Impl i)
  obtain ⟨B, fb, -⟩ := existsMatrixFrame h3 (q2Impl j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, mulLePow⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, kMemExistsSingle_2 ((dvd_mul_right _ _).mul_right _) v, ?_, k.pNeNatDegree_2 (ga i) (ga j) (k.specIdentity_2 (gc i _ hSubgroupEqGrp)
    (gc j _ hSubgroupEqGrp) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 e3Impl.symm) (kMemExistsSingle_2 (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (q4Impl i _ fa) (q4Impl j _ fb)
    (k.frameInProof_72 r (fa.existsDetNatAbs _) fb)), k.pNeNatDegree_2 (ga i) (ga j) (k.specIdentity_2 (gc i _ toNNRealAlgebraMap) (gc j _ toNNRealAlgebraMap) d2 mulLePow (hθ _ _ mulLePow.2.2.1 d2.2.2.1 e4.symm) v' r
    (q5 i) (q5 j) r), ?_⟩
  · have := hclImpl _ _ (mapMatrixSubringMonomial h3 (mulMemSubgroupZMod (ga i) (k1Impl i).1)) (mapMatrixSubringMonomial h3 (mulMemSubgroupZMod (ga j) (k1Impl j).1)) e5
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (subgroupZModIff_4 h3 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin (derivationEqTop D _ s g.factorialBound).1 e q).2 ⟨mulMemSubgroupZMod (mulMemSubgroupZMod (ga i) v.1) (mulEqSubgroupZMod h3 (ga j)).2, this⟩
  · have := k.hk (mulEqSubgroupZMod h3 (ga j)).2 (polynomialIdentityIffValuation ((q1Impl i).existsDetNatAbs _) (q1Impl j) r)
    rwa [mulIdentity_54 (P j), mulEqOne_4 h3 (ga j), pIdentity_4, mulIdentity_54 (P i), mulIdentity_54] at this

theorem existsPrimeRed : SubringCardCondition_2 := fun D C g s => let ⟨c, _, h⟩ := existsPrime_3 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin derivationEqTop red selGrp D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem powGt_58 (n₀ : ℕ) : SubgroupTopCondition_2 fun {_ _ p _} e c => ∀ M N, LtPowSelfCondition e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let ⟨c, F, h⟩ := existsPrime_3 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin derivationEqTop red selGrp D C g s
  ⟨c + 1 + F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) mvPolynomialIsHomogeneous.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem logPos_2 : CardNcardCondition_2 := fun D C g s => (powGt_58 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin derivationEqTop red selGrp 1 D C g s).imp fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, powIdentityMulNonsingInv v, w⟩⟩

end PureShimura.PadicFrobenius.B
