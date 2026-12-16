import P.PadicFrobeniusMethod.FrobeniusLiftConnections.TransitionMap2

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusDivisibility.N
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.PadicFrobenius.A PureShimura.PadicFrobenius.submoduleInProof_18
open matrixInProof_3 (valuationSubringInProof EtaleCoordinates DenEqvCondition algebraicIndependentEqZero idealEqFinrank isAlgebraicIff Over ReadCondition OverSpecOpensData)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : mvPolynomialInProof_2 C p} {d : ℕ} {a b : EtaleCoordinates e.v C e.s 3} {α β : FlipCondition D.n ℚ}
  {x ψ : a.R →+* e.v.V} {k : FlipCondition e.s.N e.v.V} {y y' : MatrixMvPolynomialCondition D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)}
  {f : Fin (C.r 3) → a.R} {B : Type} [CommRing B] {ι : a.R →+* B} {subringInProof_3 : (B →+* e.v.V) → MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℚ → Prop}
  {g : Fin (C.r 3) → B} {κ ε : ℕ} {x' : B →+* e.v.V}

variable (e) in
def submoduleInProof_11 : Set (FlipCondition D.n ℚ) := {β | ∃ γ ∈ D.subMembership 3, ∃ γ' ∈ D.subMembership 3, β = isAlgebraicIff γ'.1 * (e.δ * isAlgebraicIff γ.1)}
variable (a x y k β) in
def addSubgroupLam : Prop := β ∈ LieSubmoduleSubmoduleCondition_2.submoduleInProof_44 D p 3 e.δ ∧ ∃ E E', a.subringInProof_3 x y E ∧ a.subringInProof_3 (e.σ'.comp x) (algebraicIndependentEqZero β y) E' ∧
  (p : ℂ) • (E' * idealEqFinrank β) = comapIffValuation e (k.map e.σ' * e.G₀ * k⁻¹) * E
variable (e y) in
def U1Impl : Prop := ∃ γ ∈ D.subMembership 3, ∀ β ∈ LieSubmoduleSubmoduleCondition_2.submoduleInProof_44 D p 3 e.δ, LieSubmoduleSubmoduleCondition_2.ValuationValuationSubringCondition e.v C y (algebraicIndependentEqZero β y) → ∃ γ' ∈ D.subMembership 3, β = isAlgebraicIff γ'.1 * (e.δ * isAlgebraicIff γ.1)
variable (e) in
structure CardSubMembershipCondition : Prop where
  ext : ∃ h : FrobeniusLifts.PtsMatrixCondition, valuationLePow h e.tosubmoduleInProof_7 < p
  sec : FrobeniusLifts.ValuationConditionSubCondition
  etaleLamExistsMatrix : IsUnitDetCondition
  sIdentity_11 : IdealSpanCondition_7
  fixedFieldMemIcc : ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → DenEqvCondition D D d α → SubringSubmoduleCondition_7 a x α k → ∃ α' β, DenEqvCondition D D d α' ∧ β * α = α' * e.δ ∧ artinLSeriesFilter D β ∧
    addSubgroupLam a β x k (algebraicIndependentEqZero α e.c)
  weierstrassPIdentity : IsRegular e.G₀.det ∧ ∃ g, e.G₀ = derivationSubmodule p e.H e.μ _ * g
  one : ∀ a ∈ e.𝒜 3, ∀ i f, OverSpecOpensData a i f → ∃ r, ¬ (p : a.R) ∣ r ∧ ∀ x y E, a.subringInProof_3 x y E → IsUnit (x r) → U1Impl e y
  hh : submoduleInProof_11 e ⊆ LieSubmoduleSubmoduleCondition_2.submoduleInProof_44 D p 3 e.δ
theorem valueNeZero_6 (h : y ∈ D.X) : ∃ l, C.θ 3 y l ≠ 0 := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.1 y h)
theorem evalIffAeval (arithmeticActionIdentity_3 : matrixInProof_3.EvalDistinctExpSymCondition a ι subringInProof_3 g κ ε i (submoduleInProof_11 e)) (o : subringInProof_3 x' y β) : ∃ s : ℂ, ∀ l, C.θ 3 (algebraicIndependentEqZero β y) l = s * x' (g l) :=
  ⟨_ / p ^ ε, fun l => by
    rw [div_mul_eq_mul_div, mul_comm, arithmeticActionIdentity_3.2.2.2.2.2.2.1 x' y β o l, mul_div_cancel_left₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)⟩
variable (co : OverSpecOpensData a i f)
include co
theorem existsSubring_3 (m : a ∈ e.𝒜 3) (X : y ∈ D.X) {s : ℂ} (h : ∀ l, C.θ 3 y l = s * ψ (f l)) : ∃ E, a.subringInProof_3 ψ y E := by
  obtain ⟨z, F, o⟩ := e.F.all a m ψ
  obtain ⟨⟨X', n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨l, u⟩ := valueNeZero_6 (C := C) X
  obtain ⟨γ, c, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep z X' y X).1 ⟨s / C.θ 3 z i,
    div_ne_zero (left_ne_zero_of_mul (h l ▸ u)) n, funext fun j => by rw [h, t, Pi.smul_apply, smul_eq_mul]; ring⟩
  exact ⟨_, subringArithmeticAction c o⟩
theorem valuationImp (o : a.subringInProof_3 x y E) (X : y' ∈ D.X) (n : C.θ 3 y' i ≠ 0) (h : ∀ j, ∃ F : e.v.V, C.θ 3 y' j / C.θ 3 y' i = F ∧
    ¬ IsUnit (F - x (f j ^ p))) : LieSubmoduleSubmoduleCondition_2.ValuationValuationSubringCondition e.v C y y' := by
  obtain ⟨c, t⟩ := co _ _ _ o
  choose F u w using h
  have z : ∀ j, e.v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1 := fun j => by
    simpa [u, t] using isUnitIffEval.1 (w j)
  exact ⟨i, c, ⟨X, n, fun j => u j ▸ (F j).2, c.2.2.2.imp fun T s => ⟨s.1, fun j q => by
    have := congrArg (· ^ p) (s.2 j q)
    simp only [← map_pow, one_pow] at this
    exact (Valuation.map_eq_of_sub_lt _ (this ▸ z j)).trans this⟩⟩, z⟩
variable (arithmeticActionIdentity_3 : matrixInProof_3.EvalDistinctExpSymCondition a ι subringInProof_3 g κ ε i (submoduleInProof_11 e))
include arithmeticActionIdentity_3
theorem totalDegreeEqAeval (o : subringInProof_3 x' y β) (o' : a.subringInProof_3 ψ (algebraicIndependentEqZero β y) E') : x' (g i) ≠ 0 ∧ ∀ l, x' (g l) = x' (g i) * ψ (f l) := by
  obtain ⟨s, h⟩ := evalIffAeval arithmeticActionIdentity_3 o
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o'
  rw [h] at n
  have := right_ne_zero_of_mul n
  refine ⟨fun z => this (congrArg _ z), fun l => Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, t, h, h, mul_div_mul_left _ _ (left_ne_zero_of_mul n), mul_div_cancel₀ _ this]
omit co in
theorem reprIdentity_4 (o : a.subringInProof_3 (x'.comp ι) y E) : ∃ β ∈ submoduleInProof_11 e, subringInProof_3 x' y β ∧ ∀ γ ∈ D.subMembership 3, subringInProof_3 x' y (algebraMapIffMul γ * β) :=
  (arithmeticActionIdentity_3.2.2.2.2.2.1 x' y E o).imp fun β h => ⟨h.1, (h.2 β).2 ⟨1, one_mem _, ((congrArg (· * β) mulEqOne_14).trans (one_mul β)).symm⟩,
    fun γ c => (h.2 _).2 ⟨γ, c, rfl⟩⟩
theorem mvPolynomialIdentity_8 (t : CardSubMembershipCondition e) (u : U1Impl e y) (c : addSubgroupLam a β x k y) :
    β ∈ submoduleInProof_11 e ∧ ∀ x', RingHom.comp x' ι = x → (FrobeniusLifts.subgroupInProof_4 ι g i (f · ^ p) x' ↔ subringInProof_3 x' y β) := by
  obtain ⟨γ, v, u⟩ := u
  obtain ⟨h, E, E', o, o', -⟩ := c
  obtain ⟨⟨X, n, -⟩, s⟩ := co _ _ _ o'
  have z : ∀ j, ¬ IsUnit (e.σ'.comp x (f j) - x (f j ^ p)) := fun j => isUnitIffEval.2 (by simpa [e.traceEqSum.2] using e.traceEqSum.1 _ (x (f j)).2)
  obtain ⟨γ₁, v₁, rfl⟩ := u β h (valuationImp co o X n fun j => ⟨_, (s j).symm, z j⟩)
  refine ⟨⟨γ, v, γ₁, v₁, rfl⟩, ?_⟩
  rintro x' rfl
  refine ⟨fun w => ?_, fun w => (totalDegreeEqAeval co arithmeticActionIdentity_3 w o').imp_right fun q j => ⟨_, q j, z j⟩⟩
  obtain ⟨β, h₂, o₂, q⟩ := reprIdentity_4 arithmeticActionIdentity_3 o
  obtain ⟨s, r⟩ := evalIffAeval arithmeticActionIdentity_3 o₂
  have X₂ := (t.hh h₂).1.2.1.2 y (subringMatrix_2 o).choose_spec.1
  obtain ⟨l, n₂⟩ := valueNeZero_6 (C := C) X₂
  have n₃ : C.θ 3 (algebraicIndependentEqZero β y) i ≠ 0 := r i ▸ mul_ne_zero (left_ne_zero_of_mul ((r l ▸ n₂ :) : s * _ ≠ 0)) fun z => w.1 (Subtype.ext z)
  obtain ⟨γ₂, v₂, rfl⟩ := u β (t.hh h₂) (valuationImp co o X₂ n₃ fun j => (w.2 j).imp fun F c => ⟨by
    rw [div_eq_iff n₃, r, r, c.1, MulMemClass.coe_mul]; ring, c.2⟩)
  have := q _ (mul_mem v₁ (inv_mem v₂))
  rwa [← mul_assoc, ← show algebraMapIffMul _ = _ * isAlgebraicIff _ from mulIdentity_35 _ γ₂, inv_mul_cancel_right] at this
omit co arithmeticActionIdentity_3

theorem vanishingIdealIff {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [CharZero S] {η : R →+* S} (j : Function.Injective η)
    {ψ : a.R →+* S} {r} (h : matrixInProof_3.CharZeroIsAlgebraicCondition_5 a f r) (q : ∀ z ∈ Set.range f ∪ {c | ∀ i, a.d i c = 0}, FrobeniusLifts.AlgImpl η (ψ z)) : FrobeniusLifts.AlgImpl η (ψ r) := by
  letI := η.toAlgebra
  let F := FractionRing S
  have i := IsFractionRing.injective S F
  have l : Subring.closure ((algebraMap S F).comp ψ '' (Set.range f ∪ {c | ∀ i, a.d i c = 0})) ≤
      (Subalgebra.algebraicClosure R F).toSubring := Subring.closure_le.2 (by
    rintro _ ⟨z, u, rfl⟩
    exact IsAlgebraic.algebraMap (q z u))
  obtain ⟨P, n, w⟩ := h F ((algebraMap S F).comp ψ)
  have u : IsAlgebraic (Subalgebra.algebraicClosure R F) (algebraMap S F (ψ r)) := ⟨P.map (Subring.inclusion l),
    (Polynomial.map_ne_zero_iff (Subring.inclusion_injective l)).2 n, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact w⟩
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 (i.comp j)
  exact (isAlgebraic_algebraMap_iff i).1 (u.restrictScalars R)
theorem coeffEqSupport (m : a ∈ e.𝒜 3) {S : Type} [CommRing S] (c : IsRegularIsAdicCompleteCondition p S) {ξ finiteIndexInProof : a.R →+* S} (h : distLeAdd (.span {(p : S)}) ξ finiteIndexInProof) {z}
    (u : ∀ i, a.d i z = 0) : finiteIndexInProof z = ξ z := by
  obtain ⟨v, -, rfl, -⟩ := (valuationBound_17 (φ := .id _) (G := 0) m).keyImpl Fact.out (pderivEqTotalDegree (e := e) c) h
  exact (FrobeniusLifts.addSubgroupLam.xLeSubring_3 _ _ ξ v (s := ∅) u).trans (add_zero _)
theorem matrixEqOne_11 {z : FlipCondition e.s.N e.v.V} (h : L.MvPolynomialIsHomogeneousCondition e.H.L z) (n : z.det ≠ 0) : z.det * z.det = 1 := by
  have n' : (comapIffValuation e z).det ≠ 0 := (e.v.V.subtype.map_det z) ▸ fun q => n (Subtype.ext q)
  have := congrArg det (L.MvPolynomialIsHomogeneousCondition.isKillingDistinct (g := comapIffValuation e z) (fun v => by
    simpa using mulIdentity_161 e.v.V.subtype (c := 1) (fun x => (one_smul _ _).trans (h x)) v) (mul_nonsing_inv _ n'.isUnit))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, ← e.v.V.subtype.map_det, ← map_mul] at this
  exact Subtype.ext ((((e.K.valuationLtOne _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).map e.v.V.subtype).k.mul_eq_right).1 this)

variable (a ι subringInProof_3 g i f) in
def affineHeightIdeal (b : EtaleCoordinates e.v C e.s 3) (η : a.R →+* b.R) (φ : b.R →+* b.R) (G : FlipCondition e.s.N b.R) : Prop := ∃ (s : B →+* b.R) (ε n : ℕ)
  (u : Fin n → B) (w : Fin n → FlipCondition e.s.N a.R), s.comp ι = η ∧ (∀ l, s (g l) = s (g i) * φ (η (f l))) ∧
  (∃ v ∈ η.range ⊔ .closure (.range fun l => φ (η (f l))), IsRegular v ∧
    ∀ z, v * s z ∈ η.range ⊔ .closure (.range fun l => φ (η (f l)))) ∧
  (p : b.R) • ∑ k, s (u k) • (w k).map (φ.comp η) = (p : b.R) ^ ε • G ∧ ∀ x' ψ y β E E', subringInProof_3 x' y β → a.subringInProof_3 (x'.comp ι) y E →
    a.subringInProof_3 ψ (algebraicIndependentEqZero β y) E' → ((p : ℂ) ^ ε) • (E' * idealEqFinrank β) = comapIffValuation e (∑ k, x' (u k) • (w k).map ψ) * E
theorem algIdentity (t : CardSubMembershipCondition e) (m : a ∈ e.𝒜 3) (co : OverSpecOpensData a i f) (arithmeticActionIdentity_3 : matrixInProof_3.EvalDistinctExpSymCondition a ι subringInProof_3 g κ ε i (submoduleInProof_11 e)) (cg : matrixInProof_3.SubringCondition_8 a a ι subringInProof_3 g i f) :
    ∃ b ∈ e.𝒜 3, ∃ h η φ G, ¬ (p : a.R) ∣ h ∧ matrixInProof_3.IsOpenIsConnectedCondition a b h η ∧ affineHeightIdeal a i f ι subringInProof_3 g b η φ G ∧ (subMemSubmodule b φ G).SubringLamCondition p e.H e.μ ⊤ ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ G ∧
      (∀ x k, submoduleInProof_28 b x k → x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) ∧
      (∀ i, FrobeniusLifts.AlgImpl η (φ (b.t i))) ∧ ∀ i j, FrobeniusLifts.AlgImpl η (G i j) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, finrankEqProd, u1⟩ := t.one a m i f co
  obtain ⟨h₀, e1, e2⟩ := e.F.eta 3 a m i f co
  obtain ⟨J, boundRangeBound⟩ := t.sIdentity_11 p _ _ _ _ hp (coeffIffRange m) a.dt _ f h₀ e1 e2
  have key : ∀ x k, submoduleInProof_28 a x k → IsUnit (x r) → ∃ y β, addSubgroupLam a β x k y ∧ β ∈ submoduleInProof_11 e ∧
      ∀ x', RingHom.comp x' ι = x → (FrobeniusLifts.subgroupInProof_4 ι g i (f · ^ p) x' ↔ subringInProof_3 x' y β) := fun x k ⟨d, α, c, u, o⟩ n =>
    let ⟨_, β, _, _, _, w⟩ := t.fixedFieldMemIcc a m x d α k c u o; ⟨_, β, w, mvPolynomialIdentity_8 co arithmeticActionIdentity_3 t (u1 _ _ _ o.choose_spec.1 n) w⟩
  obtain ⟨h, closedBallMembership, sc⟩ := t.sec p _ _ _ ι g i (f · ^ p) e.v.V _ hp primrecEqAdd (adjoinMembership_2 m) e.v.lt arithmeticActionIdentity_3.1 arithmeticActionIdentity_3.2.1 arithmeticActionIdentity_3.2.2.1 (fun x' => by
    obtain ⟨y, E, o⟩ := e.F.all a m (x'.comp ι)
    obtain ⟨β, h, o₂, -⟩ := reprIdentity_4 arithmeticActionIdentity_3 o
    obtain ⟨s, q⟩ := evalIffAeval arithmeticActionIdentity_3 o₂
    exact (valueNeZero_6 (C := C) ((t.hh h).1.2.1.2 y (subringMatrix_2 o).choose_spec.1)).imp fun l n z => n ((q l).trans (by rw [z]; exact mul_zero s)))
    ((den m).detLog (adjoinMembership_2 m) finrankEqProd) fun x ⟨⟨k, o⟩, n⟩ => by
      obtain ⟨y, β, ⟨-, E, -, w, -⟩, c, q⟩ := key x k o n
      exact (existsUnique_congr fun x' => and_congr_right (q x')).2 (arithmeticActionIdentity_3.2.2.2.2.1 x y E w β c)
  have oneLeMulOfOneLeOfOneLe_3 := fun d => ((adjoinMembership_2 m).dvd_or_dvd d).elim closedBallMembership fun d => ((adjoinMembership_2 m).dvd_or_dvd d).elim boundRangeBound finrankEqProd
  obtain ⟨b, m', η, lc⟩ := e.F.loc 3 a m _ oneLeMulOfOneLeOfOneLe_3
  have un := lc.2.1
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at un
  have totalDegreeIffEval : ∀ x k, submoduleInProof_28 b x k → submoduleInProof_28 a (x.comp η) k := fun x k ⟨d, α, c, u, E, o, q⟩ => ⟨d, α, c, u, E, statement_eq_proof_type m' lc.1.2 o, q⟩
  obtain ⟨s, F, s1, s2, s3Impl, s4Impl⟩ := sc _ η primrecEqAdd un.1 fun z n => (den m' z n).imp fun x u => ⟨⟨u.1.imp (totalDegreeIffEval x), un.2.2.map x⟩, u.2⟩
  have := b.tendstoGtCompletion
  have idealValuationSubring := Ideal.mem_span_singleton_self (p : b.R)
  obtain ⟨etaleLam, submoduleEqM⟩ := t.etaleLamExistsMatrix p _ _ _ _ hp (coeffIffRange m') b.dt (fun j => η (f (J j))) (by
    convert un.2.1 using 1
    rw [RingHom.map_det]
    exact congrArg det (Matrix.ext fun i j => ((valuationBound_17 (φ := .id _) (G := 0) m).differentialEqAevalAeval idealValuationSubring (b.d i) _).trans (by
      simp [subMemSubmodule, fun j => (lc.1.1 j).1, b.dt])))
  obtain ⟨φ₁, l₁⟩ := evalNeZero_7 m'
  obtain ⟨φ, ⟨f1, f2⟩, -⟩ := etaleLam _ _ b.tendstoGtCompletion idealValuationSubring φ₁ (fun j => F (J j)) fun j => by
    have := sub_mem (Ideal.mem_span_singleton.2 (s2 (J j)).2) (l₁ (η (f (J j))))
    rwa [map_pow, sub_sub_sub_cancel_right] at this
  have l : Lift p φ := fun z => sub_add_sub_cancel (φ z) (φ₁ z) _ ▸ add_mem (f1 z) (l₁ z)
  have pt : ∀ x k, submoduleInProof_28 b x k → (x.comp φ = e.σ'.comp x ∧ ∀ l, x (F l) = e.σ' (x (η (f l)))) ∧ x (s (g i)) ≠ 0 ∧
      ∃ y β, addSubgroupLam a β (x.comp η) k y ∧ subringInProof_3 (x.comp s) y β := fun x k o => by
    obtain ⟨y, β, c, -, q⟩ := key _ k (totalDegreeIffEval x k o) (un.2.2.map x)
    have w := (q (x.comp s) (congrArg x.comp s1)).1 (s3Impl x ⟨⟨k, totalDegreeIffEval x k o⟩, un.2.2.map x⟩)
    obtain ⟨n, z⟩ := totalDegreeEqAeval co arithmeticActionIdentity_3 w c.2.choose_spec.choose_spec.2.1
    have z' : ∀ l, x (F l) = e.σ' (x (η (f l))) := fun l => mul_left_cancel₀ n
      (((congrArg x (s2 l).1).trans (map_mul x _ _)).symm.trans (z l))
    exact ⟨⟨submoduleEqM _ _ _ e.pad.2.toIsHausdorff (isOpenMemTarget l (subSelfZeroMem _)) fun j => (congrArg x (f2 j)).trans (z' _), z'⟩, n, y, β, c, w⟩
  obtain rfl : F = fun l => φ (η (f l)) := funext fun j => (den m').eq e.pad.1 valuationIdentity_7 primrecEqAdd fun x ⟨k, o⟩ =>
    ((pt x k o).1.2 j).trans (DFunLike.congr_fun (pt x k o).1.1 _).symm
  obtain ⟨ε', n, u, w, al, c1, c2⟩ := cg
  obtain ⟨c3Impl, ofNatCond, ofNatCond_2⟩ := c2 _ s (φ.comp η) b.aevalMemSubmodule_2 inferInstance (fun l => (s2 l).1) _ rfl
  set c := ∑ k, s (u k) • (w k).map (φ.comp η) with hc
  obtain ⟨hSubmoduleIff, g₀, q₀⟩ := t.weierstrassPIdentity
  have valuationLtOne := e.K.valuationLtOne _ _ e.pad.2 (Ideal.mem_span_singleton_self _)
  have v1 : ∀ x k, submoduleInProof_28 b x k → ((p : b.R) • c).map x = (p : e.v.V) ^ ε' • (k.map e.σ' * e.G₀ * k⁻¹) := fun x k o => by
    obtain ⟨⟨q, -⟩, -, y, β, ⟨-, E, E', o₁, o₂, z⟩, v⟩ := pt x k o
    have := c1 _ _ y β E E' v ((show (x.comp s).comp ι = x.comp η from congrArg x.comp s1).symm ▸ o₁) o₂
    rw [← RingHom.comp_assoc, ← q] at this
    have := (smul_comm _ _ _).trans (congrArg ((p : ℂ) • ·) this)
    simp only [z, ← Matrix.smul_mul] at this
    ext i j
    simpa [c, Matrix.sum_apply] using (congrFun₂ (gIdentity o₁ this) i j).symm
  have : ∀ i j, (p : b.R) ^ (ε' + (1 - e.H.wt i ⬝ᵥ e.μ).toNat) ∣ ((p : b.R) • c) i j := fun i j =>
    (den m').mulIdentity_10 e.pad.1 valuationIdentity_7 _ fun x ⟨k, o⟩ => by
      have := congrFun₂ (v1 x k o) i j
      rw [q₀, ← mul_assoc, valuationLtOne.mvPolynomialEq (kerRange (o.subgroupEquiv_2 m').2 _), mul_assoc, mul_assoc, Matrix.smul_apply, derivationSubmodule, diagonal_mul, smul_eq_mul,
        ← mul_assoc, ← pow_add] at this
      exact ⟨_, this⟩
  choose z hz using this
  have v2 : (p : b.R) • c = (p : b.R) ^ ε' • (derivationSubmodule p e.H e.μ _ * of z) := Matrix.ext fun i j => (hz i j).trans (by
    rw [Matrix.smul_apply, derivationSubmodule, diagonal_mul, smul_eq_mul, pow_add, mul_assoc]; rfl)
  set G := derivationSubmodule p e.H e.μ _ * of z with hG
  have residueEqZero := b.aevalMemSubmodule_2.pow ε'
  have v3 : ∀ x k, submoduleInProof_28 b x k → G.map x * k = k.map e.σ' * e.G₀ := fun x k o => by
    rw [gIdentity_2 (e.pad.1.pow ε') (Eq.trans (Matrix.ext fun i j => by simp : _ • G.map x = _) (v2 ▸ v1 x k o)),
      nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet (o.subgroupEquiv_2 m').1)]
  have mvPolynomialInProof_15 : L.MvPolynomialIsHomogeneousCondition e.H.L (of z) := mulAssocMulVecMulVec (submoduleInProof_18.eNNRealLeMul e.tosubmoduleInProof_7) b.aevalMemSubmodule_2 fun y => gIdentity_2 residueEqZero (gIdentity_2 residueEqZero (by
    have : (p : b.R) ^ ε' • (p : b.R) • ((p : b.R) • c * ad e.H.L _ y) = ad e.H.L _ (((p : b.R) • c) *ᵥ y) * (p : b.R) • c := by
      rw [smul_mulVec, L.matrixMapSmulEq, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, e.hH.2.1, ← ofNatCond y, smul_comm,
        smul_comm _ (p : b.R) (c * _)]
    rwa [v2, smul_mulVec, L.matrixMapSmulEq, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_comm (p : b.R)] at this))
  have morSubalgebraEndGt : ∀ (d : KillKillData b.R) (j : ℕ) (M : FlipCondition e.s.N b.R), ((p : b.R) ^ j • M).map d = (p : b.R) ^ j • M.map d := fun d j M =>
    Matrix.ext fun _ _ => by simp
  obtain ⟨-, zilberPinkConjectureEqToL, -, -, -, hInlIdentity_10⟩ := e.idealEqLog p _ _ _ hp (coeffIffRange m)
  have ijImpl := (hInlIdentity_10 _ η _ ⟨primrecEqAdd, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have autInProof := (e.idealEqLog p _ _ _ hp (coeffIffRange m')).2.1
  obtain ⟨x₁, ⟨k₁, o₁⟩, -⟩ := den m' 1 (adjoinMembership_2 m').not_dvd_one
  have := (e.v.V.subtype.comp x₁).charZero
  letI := η.toAlgebra
  have a1 : ∀ z, IsAlgebraic a.R (s z) := fun z => IsIntegral.isAlgebraic (s1 ▸ (arithmeticActionIdentity_3.1.to_isIntegral z).map s : η.IsIntegralElem _)
  obtain ⟨φ₀, l₀⟩ := evalNeZero_7 m
  have a2 := fun r h => vanishingIdealIff (ψ := φ.comp η) (r := r) ijImpl h (by
    rintro _ (⟨j, rfl⟩ | u)
    · exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (ne_zero_of_map (pt _ _ o₁).2.1)) (a1 (g i))
        ((s2 j).1 ▸ a1 (g j))
    · exact coeffEqSupport m primrecEqAdd (idealSpan_17 (x := η) l₀ l) u ▸ isAlgebraic_algebraMap _)
  refine ⟨b, m', _, η, φ, G, oneLeMulOfOneLeOfOneLe_3, lc, ⟨s, ε', n, u, w, s1, fun l => (s2 l).1, s4Impl, v2, c1⟩, logInProof_31 m' l ⟨of z, ⟨⟨(isUnit_iff_isUnit_det _).2
    (.of_mul_eq_one (of z).det ((den m').eq e.pad.1 valuationIdentity_7 primrecEqAdd fun x ⟨k, o⟩ => ?_)), mvPolynomialInProof_15⟩, fun _ _ _ => trivial⟩, rfl⟩ fun j => gIdentity_2 residueEqZero ?_,
    fun i j q => residueEqZero.left ((congrFun₂ v2 i j).symm.trans (by simp [zMembership.1 c3Impl i j q])), fun x k o => ⟨(pt x k o).1.1, v3 x k o⟩,
    fun j => (lc.1.1 j).1 ▸ a2 _ (al.2 j), fun i j => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero residueEqZero.ne_zero)
      ((isAlgebraic_nat p).pow ε') ?_⟩
  · rw [map_mul, map_one, RingHom.map_det]
    refine matrixEqOne_11 (fun v => by simpa using mulIdentity_161 x (c := 1) (fun x => (one_smul _ _).trans (mvPolynomialInProof_15 x)) v) fun q => ?_
    have := congrArg det (v3 x k o)
    rw [hG, Matrix.map_mul, det_mul, det_mul, det_mul, show det ((of z).map x) = 0 from q, mul_zero, zero_mul] at this
    exact ((analyticAtGtDet (aevalIdentity_7 (o.subgroupEquiv_2 m').1 e.σ')).isRegular.mul hSubmoduleIff).ne_zero this.symm
  · have := congrArg ((p : b.R) ^ 1 • ·) (ofNatCond_2 (b.d j))
    simp only [smul_add, ← morSubalgebraEndGt, ← smul_mul_assoc _ c, ← mul_smul_comm _ _ c, show ∀ z, s (ι z) = η z from DFunLike.congr_fun s1,
      RingHom.comp_apply, fun j => (lc.1.1 j).1, fun j => (lc.1.1 j).2, ← e.hH.2.1] at this
    rw [pow_one, v2, morSubalgebraEndGt, smul_mul_assoc, mul_smul_comm, ← smul_add] at this
    exact this
  · rw [show _ * G i j = p * c i j from (congrFun₂ v2 i j).symm, hc, Matrix.sum_apply]
    exact (isAlgebraic_nat p).mul ((Subalgebra.algebraicClosure a.R b.R).sum_mem fun k _ => (a1 (u k)).mul (a2 _ (al.1 k i j)))

end PureShimura.FrobeniusDivisibility.N
