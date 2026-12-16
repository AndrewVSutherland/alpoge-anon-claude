import P.IntegralShimuraModels.AutomorphicGradedModel.MatSec

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicModel.B
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate MvPolynomial PureShimura.MBImpl
open PureShimura.SubmoduleEqvCondition (aevalIdentity_61)
open PureShimura.distLeAdd.T (inv_mem')
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero isAlgebraicIff idealEqFinrank valuationSubringInProof HasDerivAtCondition MvPolynomialIsHomogeneousCondition_4 Bd submoduleAddSubmonoid mvPolynomialInProof_3)
variable {T : subgroupInProof} {D D' : Dt} {o : SubgroupMatRangeMatData T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.BaseBaseIsAlgebraicYData} {m : T.AlgebraicNumbersMatrixIntermediate} {x x' : T.X}
  {γ : memPts D'.n} {d M N a j p w : ℕ} {A : Subgroup T.G} {κ : Type} {v : valuationSubringInProof p} {i : Fin (C.r 3)} {y y' : MatrixMvPolynomialCondition D'.n ℝ} {F : MatrixMvPolynomialCondition D'.n ℝ → ℂ}

theorem subIffIdeal {R : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra R ℂ] [Algebra S ℂ] [IsScalarTower R S ℂ] [Finite κ]
    {P : MvPolynomial (Fin a → κ) R} (h : P.IsHomogeneous j) : ∃ Q : MvPolynomial κ S, Q.IsHomogeneous (a * j) ∧
      ∀ (θ : κ → ℂ) s ξ, (∀ I, ξ I = s * ∏ l, θ (I l)) → aeval ξ P = aeval θ Q * s ^ j :=
  ⟨_, h.aeval _ (mvPolynomialIsHomogeneous S), fun θ s ξ e => by
    rw [show ξ = _ from _root_.funext fun I => (e I).trans (mul_comm _ _), aevalIdentity_61 h]
    exact congrArg (· * _) (((comp_aeval_apply _ ((aeval θ).restrictScalars R) P).trans (by simp)).symm)⟩
theorem mvPolynomialMembership_70 (k : γ ∈ D'.subMembership (N * p ^ j)) : γ ∈ mvPolynomialInProof_3 v D' N j := ⟨AdelicGaloisAction.subMembershipLePow (Dvd.intro _ rfl) k, fun ξ q _ i => by
  choose c e using zModEqOne k i
  refine ⟨∑ l, ((N * c l : ℤ) : ℂ) * ξ l, sum_mem fun l _ => mul_mem (intCast_mem v.V _) (q l), ?_⟩
  rw [Finset.mul_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show idealEqFinrank (isAlgebraicIff γ.1 - 1) i l = (γ.1 - 1) i l by by_cases z : i = l <;> simp [z], e]; push_cast; ring⟩
theorem addEqInsert {i'} (c : HasDerivAtCondition v C i' y) (u : v.V.valuation (C.θ 3 y i / C.θ 3 y i') = 1) : HasDerivAtCondition v C i y := by
  have e := fun l => (div_div_div_cancel_right₀ c.2.1 (C.θ 3 y l) (C.θ 3 y i)).symm.trans (div_eq_mul_inv _ _)
  exact ⟨c.1, (div_ne_zero_iff.1 (valueNeZero_17 u)).1, fun l => e l ▸ mul_mem (c.2.2.1 l) (inv_mem' _ u.not_lt), c.2.2.2.imp fun _ =>
    And.imp_right fun q l r => by rw [e, map_mul, map_inv₀, q l r, u, inv_one, one_mul]⟩
theorem castMatrixLinearCombination (p0 : 0 < N) (t : 3 ∣ N) (valuationLePow : Bd v C N i F) (k : γ ∈ D'.subMembership N) (q : y ∈ D'.X) (n : C.θ 3 y i ≠ 0) : F (arithmeticAction γ y) = F y := by
  have q' : arithmeticAction γ y ∈ D'.X := arithmeticActionMulIdentity γ y ▸ (existsRatLogSubsemiringDep k).choose_spec.2.1.2 y q
  obtain ⟨s, s0, e⟩ := ((C.base N p0 t).1.sep y q _ q').2 ⟨γ, k, rfl⟩
  obtain ⟨r, tendstoGtAtTop, e'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y q _ q').2 ⟨γ, AdelicGaloisAction.subMembershipLePow t k, rfl⟩
  obtain ⟨l, P, Q, a, b, c, f⟩ := valuationLePow.2 y q n
  have := f _ q' (by simp [e', tendstoGtAtTop, n])
  rw [e, show s • C.θ N y = _ from _root_.funext fun _ => mul_comm _ _, ← aeval_eq_eval, aevalIdentity_61 a, aevalIdentity_61 b, aeval_eq_eval, ← f y q n,
    ← mul_assoc] at this
  exact mul_right_cancel₀ c (mul_right_cancel₀ (pow_ne_zero _ s0) this)
variable (o α)
theorem existsSubMembershipMat (N) : ∃ A, MatrixZModCondition o α N A := ⟨⟨⟨⟨{g | ∃ γ ∈ D'.subMembership N, α * o.mat g = isAlgebraicIff γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
  ⟨_, mul_mem a c, matEqMul_2 b d⟩⟩, 1, one_mem _, subalgebraIffAlgebraicIndependent⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, matEqMul_3 b⟩⟩, fun _ => Iff.rfl⟩
def MatIntermediateFieldCondition (S : Set (memPts D'.n)) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ S, α * o.mat g = isAlgebraicIff γ.1 * α
variable (C)
def intermediateFieldInProof : Prop := ∀ N A, 0 < N → 3 ∣ N → MatrixZModCondition o α N A → ∃ (a w : ℕ) (b : (Fin (a + 1) → Fin (C.r N)) → T.R),
  (∀ I, T.matrixInProof_16 (w + 1) (b I) ∧ b I ∈ T.aevalEqU A) ∧ (∀ x, subringInProof_9 (fun I => T.ev x (b I)) (C.θ N (mvPolynomialEqAeval o α x))) ∧
    ∀ j, ∀ f ∈ T.aevalEqU A, T.matrixInProof_16 ((w + 1) * j) f → ∃ P : MvPolynomial _ AlgebraicNumbersImpl, P.IsHomogeneous j ∧ f = aeval b P
structure subgroupEquiv_3 (m : T.AlgebraicNumbersMatrixIntermediate) (v : valuationSubringInProof p) (w : ℕ) (b : (Fin (a + 1) → Fin (C.r 3)) → T.R) : Prop where
  hk : ∃ d, DenEqvCondition D D' d α
  polynomialMvPolynomial : intermediateFieldInProof o α C
  valuationLtOne : IntegralExpansions.TwoFamGenSymData m v.V p
  dg : ∀ I, T.matrixInProof_16 (w + 1) (b I) ∧ b I ∈ m.A v.V ⊤
  vr : ∀ x, subringInProof_9 (fun I => T.ev x (b I)) (C.θ 3 (mvPolynomialEqAeval o α x))
  un : ∀ x, m.Pt v.V x → ∃ I, v.V.valuation (T.ev x (b I)) = 1
  integrableGt : ∀ x, (∃ t : ℂˣ, m.Pt v.V (t • x)) ↔ MvPolynomialIsHomogeneousCondition_4 v C (mvPolynomialEqAeval o α x)
variable {o α C}
theorem mvPolynomialInProof_388 (l : MatrixZModCondition o α N A) : MatIntermediateFieldCondition o α (mvPolynomialInProof_3 v D' N 0) A := fun g =>
  (l g).trans (exists_congr fun _ => and_congr_left' ⟨fun k => mvPolynomialMembership_70 (by rwa [pow_zero, mul_one]), And.left⟩)
section
variable (h : DenEqvCondition D D' d α) (p0 : 0 < M) (t0 : 3 ∣ M) (is : Is o α C M m)
include h p0 t0 is
theorem valueNeZero_100 (polynomialMvPolynomial : DimRangeCondition) : intermediateFieldInProof o α C := fun N A p t l => by
  obtain ⟨w, wt⟩ := (C.base N p t).1.full
  have := polynomialMvPolynomial T D D' o α C M m N w ⟨d, h⟩ p0 t0 is p t wt A l
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  obtain ⟨a, e⟩ := Nat.exists_eq_add_one.2 T.kpos
  rw [e] at this
  obtain ⟨b, s, q, r⟩ := this
  obtain ⟨l, -⟩ := Function.ne_iff.1 ((C.base N p t).1.model.ne _ AutomorphicForms.P.mvPolynomialEqSum)
  exact ⟨a, w, b, fun I => ⟨(q I).1, (q I).2.1⟩, fun x => ⟨s x, ((q fun _ => l).2.2 x).1, fun I => ((q I).2.2 x).2⟩, r⟩
theorem valuationIff_33 (V : ValuationSubring ℂ) (x : T.X) : (∃ t : ℂˣ, m.Pt V (t • x)) ↔ ∃ j, mvPolynomialEqAeval o α x ∈ D'.X ∧ C.θ M (mvPolynomialEqAeval o α x) j ≠ 0 ∧
    (∀ l, C.θ M (mvPolynomialEqAeval o α x) l / C.θ M (mvPolynomialEqAeval o α x) j ∈ V) ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, V.valuation (C.θ M (mvPolynomialEqAeval o α x) l / C.θ M (mvPolynomialEqAeval o α x) j) = 1 := by
  classical
  obtain ⟨a, e, v, cd, ch⟩ := is.aevalIdentity_18
  refine ⟨fun ⟨t, k⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩
  · rw [← depIdentityEq t x]
    obtain ⟨j, n, u⟩ := existsNeIffValuationBound V.valuation.toMonoidWithZeroHom ((C.base M p0 t0).1.model.ne _ (elimMemRange (o := o) h (t • x)))
    obtain ⟨c, q, r⟩ := (supportIff.1 k).2
    have u' := fun l => (V.valuation_le_one_iff _).1 (u l)
    refine ⟨j, elimMemRange h _, n, u', ((ch c).1 q).2.imp fun A => And.imp_right fun s l z => ?_⟩
    obtain ⟨i, s, l, rfl⟩ := s l z
    have := (subringGt_13 (v _)).eq n (e i)
    rw [e.symm_apply_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)] at this
    exact (valuationIdentity_53 (u' _) (prod_mem fun _ _ => u' _) (valuationIdentity_53 (k.1 _) (mul_mem (u' _) (prod_mem fun _ _ => u' _)) (this ▸ r i s)).2).1
  · have n' := ((subringGt_13 (v x)).evalIffFilter j).2 n
    have z : ∀ I, T.ev ((Units.mk0 _ n')⁻¹ • x) (m.z (e.symm I)) = ∏ l, C.θ M (mvPolynomialEqAeval o α x) (I l) / C.θ M (mvPolynomialEqAeval o α x) j := fun I => by
      rw [renameEqAeval, (subringGt_13 (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']; rfl
    refine ⟨_, supportIff.2 ⟨e.symm.surjective.forall.2 fun I => z I ▸ prod_mem fun _ _ => u _, ∑ l ∈ A, .single (e.symm fun _ => l) 1 +
      .single (e.symm fun _ => j) (m.e - A.card), (ch _).2 ⟨by simp [cd A k, -Finsupp.single_tsub], A, k, fun l q =>
        ⟨e.symm fun _ => l, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp⟩⟩, fun i s => ?_⟩⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
      · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, map_prod]
        exact Finset.prod_eq_one fun _ _ => b l q
      · simp [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, n]
end
theorem valuationSubringGt_2 (polynomialMvPolynomial : DimRangeCondition) (h : DenEqvCondition D D' d α) (is : Is o α C 3 m) : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → _)), ∀ p (v : valuationSubringInProof p), IntegralExpansions.TwoFamGenSymData m v.V p →
    subgroupEquiv_3 o α C m v 0 fun I => m.z (e.symm I) :=
  let ⟨a, e, q, _⟩ := is.aevalIdentity_18
  ⟨a, e, fun _ v valuationLtOne => ⟨⟨d, h⟩, valueNeZero_100 h three_pos dvd_rfl is polynomialMvPolynomial, valuationLtOne, fun _ => ⟨m.z1Impl _, m.lamMembership _ _⟩, fun x => subringGt_13 (q x),
    fun _ k => e.symm.surjective.exists.1 (valuationEqOne_33 k), valuationIff_33 h three_pos dvd_rfl is v.V⟩⟩
namespace subgroupEquiv_3
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : subgroupEquiv_3 o α C m v w b)
include c
theorem valuationEqOne_82 (k : m.Pt v.V x) (q : HasDerivAtCondition v C i (mvPolynomialEqAeval o α x)) : v.V.valuation (T.ev x (b fun _ => i)) = 1 :=
  let ⟨I, u⟩ := c.un x k
  (valuationIdentity_53 (m.vMembership k.1 _ (c.dg _).2) (prod_mem fun _ _ => q.2.2.1 _) ((congrArg _ ((c.vr x).eq q.2.1 I)).symm.trans u)).1
theorem existsIntegrableGtOneSmul (k : m.Pt v.V x) : ∃ i, HasDerivAtCondition v C i (mvPolynomialEqAeval o α x) := (c.integrableGt x).1 ⟨1, (one_smul ℂˣ x).symm ▸ k⟩
theorem mulIdentity_477 (k : m.Pt v.V x) (u : v.V.valuation (T.ev x (b fun _ => i)) = 1) : HasDerivAtCondition v C i (mvPolynomialEqAeval o α x) := by
  obtain ⟨l, q⟩ := c.existsIntegrableGtOneSmul k
  have := (congrArg _ ((c.vr x).eq q.2.1 fun _ => i)).symm.trans u
  rw [map_mul, c.valuationEqOne_82 k q, one_mul, Fin.prod_const, map_pow] at this
  exact addEqInsert q ((pow_eq_one_iff_of_nonneg zero_le a.succ_ne_zero).1 this)
theorem maxIdentity_13 (q : HasDerivAtCondition v C i y) : ∃ x, mvPolynomialEqAeval o α x = y ∧ m.Pt v.V x :=
  let ⟨x, e⟩ := yIdentity_24 c.hk.choose_spec o q.1; let ⟨t, k⟩ := (c.integrableGt x).2 ⟨i, e ▸ q⟩
  ⟨_, (depIdentityEq t x).trans e, k⟩
variable (p0 : 0 < N) (t0 : 3 ∣ N)
include p0 t0
theorem powIdentity_491 (l : MatrixZModCondition o α N A) (le : A ≤ m.Γ) {f n} (k : f ∈ m.B v.V A) (dg : T.matrixInProof_16 ((w + 1) * n) f) :
    ∃ F, Bd v C N i F ∧ ∀ x, F (mvPolynomialEqAeval o α x) = T.ev x f / T.ev x (b fun _ => i) ^ n := by
  obtain ⟨d, h⟩ := c.hk
  have e := Function.FactorsThrough.extend_apply (f := mvPolynomialEqAeval o α) (g := fun x => T.ev x f / T.ev x (b fun _ => i) ^ n) (fun x x' q => by
    obtain ⟨s, rfl⟩ := wIdentity_15 h q
    simp only [aevalEqDiagonal dg, aevalEqDiagonal (c.dg _).1, mul_pow, pow_mul]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ s.ne_zero))).symm) 0
  refine ⟨_, ⟨fun y q => ?_, fun y q z => ?_⟩, e⟩
  · obtain ⟨x, rfl, r⟩ := c.maxIdentity_13 q
    rw [e, div_eq_mul_inv, ← inv_pow]
    exact mul_mem (vMembership_2 r.1 k) (pow_mem (inv_mem' _ (c.valuationEqOne_82 r q).not_lt) n)
  obtain ⟨a', w', b', -, vr, fl⟩ := c.polynomialMvPolynomial N A p0 t0 l
  have u : b (fun _ => i) ∈ subgroupRingAut A := (m.valuationBound_12.1 (m.topBound le (c.dg _).2)).1
  obtain ⟨P, i1Impl, i2Impl⟩ := fl ((w + 1) * n) _ ((subgroupRingAut A).mul_mem (m.valuationBound_12.1 k).1 (pow_mem u (n * w'))) (by
    convert totalDegreeLeC dg (diagonalIdentity (c.dg _).1 _) using 1; ring)
  obtain ⟨Q, j1Impl, j2Impl⟩ := fl ((w + 1) * n) _ (mul_mem (pow_mem u n) (pow_mem u (n * w'))) (by
    convert totalDegreeLeC (diagonalIdentity (c.dg _).1 _) (diagonalIdentity (c.dg _).1 _) using 1; ring)
  obtain ⟨P', i3Impl, i4Impl⟩ := subIffIdeal ℂ i1Impl
  obtain ⟨Q', hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := subIffIdeal ℂ j1Impl
  have : ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → eval (C.θ N y) Q' ≠ 0 ∧ _ * eval (C.θ N y) Q' = eval (C.θ N y) P' := fun y q z => by
    obtain ⟨x, rfl⟩ := yIdentity_24 h o q
    obtain ⟨s, s0, hs⟩ := vr x
    have n0 := pow_ne_zero n (((c.vr x).evalIffFilter i).2 z)
    have powBoundInProof_12 := i4Impl _ s _ hs
    have gcdCondition_10 := hPowerSeriesGt _ s _ hs
    rw [← comp_aeval_apply, aeval_eq_eval] at powBoundInProof_12 gcdCondition_10
    rw [← i2Impl, map_mul] at powBoundInProof_12
    rw [← j2Impl, map_mul, map_pow] at gcdCondition_10
    refine ⟨left_ne_zero_of_mul (gcdCondition_10 ▸ mul_ne_zero n0 (by rw [map_pow, pow_mul]; exact pow_ne_zero _ n0)),
      (congrArg (· * _) (e x)).trans (mul_right_cancel₀ (pow_ne_zero ((w + 1) * n) s0) ?_)⟩
    rw [mul_assoc, ← powBoundInProof_12, ← gcdCondition_10, ← mul_assoc, div_mul_cancel₀ _ n0]
  exact ⟨_, P', Q', i3Impl, hValuationSubringGtPowerSeries, (this y q z).1, fun y q z => (this y q z).2⟩
theorem instMulIdentityCard (valuationLePow : Bd v C N i F) {S} (l : MatIntermediateFieldCondition o α S A) (inv : ∀ γ ∈ S, ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → F (arithmeticAction γ y) = F y) :
    submoduleInProof_4 m v.V A (b fun _ => i) fun x => F (mvPolynomialEqAeval o α x) := by
  obtain ⟨d, h⟩ := c.hk
  obtain ⟨a', -, b', -, vr, -⟩ := c.polynomialMvPolynomial N _ p0 t0 (existsSubMembershipMat o α N).choose_spec
  refine ⟨⟨(c.dg _).2, _, (c.dg _).1⟩, ⟨_, inferInstance, b', fun x z => ?_⟩, fun s x => by simp [depIdentityEq], fun g k x z =>
    let ⟨γ, q, r⟩ := (l g).1 k; (congrArg F (arithmeticActionIdentity_78 r x)).trans (inv γ q _ (elimMemRange h x) (((c.vr x).evalIffFilter i).1 z)),
    fun x k u => valuationLePow.1 _ (c.mulIdentity_477 k u)⟩
  obtain ⟨n, P, Q, i1Impl, i2Impl, i3Impl, i4Impl⟩ := valuationLePow.2 _ (elimMemRange h x) (((c.vr x).evalIffFilter i).1 z)
  obtain ⟨l, analyticAtInProof⟩ := Function.ne_iff.1 ((C.base N p0 t0).1.model.ne _ (elimMemRange (o := o) h x))
  choose s s0 hs using vr
  have e : ∀ x, ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous n → aeval (fun I => T.ev x (b' I)) (rename (Fin.cons · fun _ => l) P) =
      eval (C.θ N (mvPolynomialEqAeval o α x)) P * (s x * C.θ N (mvPolynomialEqAeval o α x) l ^ a') ^ n := fun x P k => by
    rw [aeval_rename, ← aeval_eq_eval, ← aevalIdentity_61 k]
    exact congrArg (aeval · P) (_root_.funext fun j => (hs x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm]))
  exact ⟨_, _, (e x Q i2Impl).trans_ne (mul_ne_zero i3Impl (pow_ne_zero _ (mul_ne_zero (s0 x) (pow_ne_zero _ analyticAtInProof)))), fun x z =>
    Eq.trans (by rw [e x Q i2Impl, ← mul_assoc, i4Impl _ (elimMemRange h x) (((c.vr x).evalIffFilter i).1 z)]) (e x P i1Impl).symm⟩
variable (etaleLamSubringIdentity : ValuationRationalPointCondition) (l : MatIntermediateFieldCondition o α (mvPolynomialInProof_3 v D' N j) A) (le : A ≤ m.Γ) (etaleLam : m.Et v.V A)
include l
omit t0 in
theorem intermediateFieldGt : 0 < N * p ^ j ∧ A ∈ T.Op ∧ ∃ B ≤ A, MatrixZModCondition o α (N * p ^ j) B :=
  let ⟨B, q⟩ := existsSubMembershipMat o α (N * p ^ j)
  have z := Nat.mul_pos p0 (pow_pos c.valuationLtOne.1.pos j)
  have s : B ≤ A := fun g k => (l g).2 (((q g).1 k).imp fun _ => And.imp_left mvPolynomialMembership_70)
  ⟨z, (T.up B (aMembership_30 c.hk.choose_spec z q)).1 A s, B, s, q⟩
include le
theorem expSym_12 (k : m.Pt v.V x) (k' : m.Pt v.V x') (q : submoduleAddSubmonoid v C N j (mvPolynomialEqAeval o α x) (mvPolynomialEqAeval o α x')) : ∃ s s' : ℂˣ, m.expSym v.V A (s • x) (s' • x') := by
  obtain ⟨i, c1, c2, q⟩ := q
  obtain ⟨p1, -, B, s, lb⟩ := c.intermediateFieldGt p0 l
  have r : ∀ n, ∀ f ∈ m.B v.V A, T.matrixInProof_16 ((w + 1) * n) f →
      (T.ev x f / T.ev x (b fun _ => i) ^ n, T.ev x' f / T.ev x' (b fun _ => i) ^ n) ∈ CsImpl v.V := fun n f t dg => by
    obtain ⟨F, valuationLePow, e⟩ := c.powIdentity_491 (i := i) p1 (t0.mul_right _) lb (s.trans le) (m.valuationBound_12.2 ⟨fun g a => (m.valuationBound_12.1 t).1 g (s a), (m.valuationBound_12.1 t).2⟩) dg
    rw [← e, ← e]
    refine ⟨valuationLePow.1 _ c1, valuationLePow.1 _ c2, q F valuationLePow fun γ a y z _ => ?_⟩
    obtain ⟨x, rfl⟩ := yIdentity_24 c.hk.choose_spec o z
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o a.1
    rw [← arithmeticActionIdentity_78 r, e, e, matrixMembershipAlgebraicNumbersEq (m.valuationBound_12.1 t).1 ((l g).2 ⟨γ, a, r⟩), matrixMembershipAlgebraicNumbersEq (m.fMembership_3 (c.dg _).2) (le ((l g).2 ⟨γ, a, r⟩))]
  obtain ⟨n, u⟩ := valuationEqOne_33 k
  have z := m.topBound (V := v.V) le (m.lamMembership _ n)
  have g := r 1 _ (pow_mem z (w + 1)) (mul_comm 1 _ ▸ diagonalIdentity (m.z1Impl n) _)
  have u' : v.V.valuation (T.ev x' (m.z n)) = 1 := (pow_eq_one_iff_of_nonneg zero_le w.succ_ne_zero).1 (by
    simpa [c.valuationEqOne_82 k' c2] using valuationEqOne_64 g (by simp [u, c.valuationEqOne_82 k c1]))
  refine ⟨(Units.mk0 _ (valueNeZero_17 u))⁻¹, (Units.mk0 _ (valueNeZero_17 u'))⁻¹, expSym_27 (k.mvPolynomialIdentity (by simp [u])) (k'.mvPolynomialIdentity (by simp [u'])) fun e f t dg =>
    mulMemMatrixMem (show (_ ^ e, _ ^ e) ∈ _ from pow_mem g e) (by simp [u, c.valuationEqOne_82 k c1]) ?_⟩
  have := valueNeZero_17 u
  have := valueNeZero_17 u'
  convert r e _ (mul_mem t (pow_mem z (w * e))) (by convert totalDegreeLeC dg (diagonalIdentity (m.z1Impl n) _) using 1; ring) using 2 <;>
    simp only [aevalEqDiagonal dg, map_mul, map_pow, Units.val_inv_eq_inv_val, Units.val_mk0, pow_one, div_pow, inv_pow] <;> field_simp <;> ring
include etaleLamSubringIdentity etaleLam
theorem aMemSpectrum (k : m.expSym v.V A x x') : submoduleAddSubmonoid v C N j (mvPolynomialEqAeval o α x) (mvPolynomialEqAeval o α x') :=
  let ⟨i, q⟩ := c.existsIntegrableGtOneSmul k.1; let ⟨p1, op, _⟩ := c.intermediateFieldGt p0 l
  ⟨i, q, c.mulIdentity_477 k.2.1 (valuationEqOne_64 (vMembershipMatrixMem k (m.topBound le (c.dg _).2)) (c.valuationEqOne_82 k.1 q)), fun _ valuationLePow inv =>
    (centerInvariantTopBoundMem etaleLamSubringIdentity ⟨c.valuationLtOne, op, le, etaleLam⟩ (c.instMulIdentityCard p1 (t0.mul_right _) valuationLePow l inv) k.1 (c.valuationEqOne_82 k.1 q) k).2.2⟩
theorem expSymIff_3 (x x') : submoduleAddSubmonoid v C N j (mvPolynomialEqAeval o α x) (mvPolynomialEqAeval o α x') ↔ ∃ s s' : ℂˣ, m.expSym v.V A (s • x) (s' • x') := by
  refine ⟨fun q => ?_, fun ⟨s, s', k⟩ => depIdentityEq s x ▸ depIdentityEq s' x' ▸ c.aMemSpectrum p0 t0 etaleLamSubringIdentity l le etaleLam k⟩
  obtain ⟨t, k⟩ := (c.integrableGt x).2 (q.imp fun _ => And.left)
  obtain ⟨t', k'⟩ := (c.integrableGt x').2 (q.imp fun _ r => r.2.1)
  obtain ⟨s, s', r⟩ := c.expSym_12 p0 t0 l le k k' (by rwa [depIdentityEq, depIdentityEq])
  exact ⟨_, _, mul_smul s t x ▸ mul_smul s' t' x' ▸ r⟩
end subgroupEquiv_3
theorem aBound_7 (l₀ : MatrixZModCondition o α M m.Γ) (t : M ∣ N) (l : MatIntermediateFieldCondition o α (mvPolynomialInProof_3 v D' N j) A) : A ≤ m.Γ := fun g k =>
  (l₀ g).2 (((l g).1 k).imp fun _ => And.imp_left fun q => AdelicGaloisAction.subMembershipLePow t q.1)
theorem integralBoundMembership_4 (polynomialMvPolynomial : DimRangeCondition) (etaleLamSubringIdentity : ValuationRationalPointCondition) : ValuationSubringExpSymCondition := fun _ _ _ _ _ _ _ ⟨_, h⟩ is p v _ _ valuationLtOne p0 t0 l etaleLam =>
  let ⟨_, _, c⟩ := valuationSubringGt_2 polynomialMvPolynomial h is
  (c p v valuationLtOne).expSymIff_3 p0 t0 etaleLamSubringIdentity (mvPolynomialInProof_388 l) (aBound_7 is.subMembership t0 (mvPolynomialInProof_388 (v := v) l)) etaleLam

end PureShimura.AutomorphicModel.B
