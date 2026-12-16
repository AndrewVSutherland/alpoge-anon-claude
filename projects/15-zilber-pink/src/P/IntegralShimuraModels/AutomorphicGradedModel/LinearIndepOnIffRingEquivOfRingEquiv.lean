import P.IntegralShimuraModels.AutomorphicGradedModel.MulEqZeroIffRightCof

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AutomorphicModel.W
open Polynomial Set Function PureShimura.SubmoduleEqvCondition PureShimura.GradedRingModels
variable {a : MvPolynomialTotalDegreeCondition_5} {k j : ℕ} {h : a.H} {γ : a.G}

def aevalEqPolynomial_2 {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) : F[X] →+* M[X] :=
  (compRingHom (C u * X)).comp (mapRingHom π)
theorem coeffIdentity_132 {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (P : F[X]) (i : ℕ) :
    (aevalEqPolynomial_2 π u P).coeff i = π (P.coeff i) * u ^ i := by simp [aevalEqPolynomial_2]
theorem monomialIdentity_8 {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (x : F) (i : ℕ) :
    aevalEqPolynomial_2 π u (monomial i x) = monomial i (π x * u ^ i) := Polynomial.ext fun l => by
  rw [coeffIdentity_132, coeff_monomial, coeff_monomial]
  split_ifs with e <;> simp [e]
theorem primrecGtEncode {Q : a.H[X]} (h : ∀ y (s : ℂˣ), Q.eval₂ (a.ev y).toRingHom s = 0) : Q = 0 := Polynomial.ext fun i => evalIffAeval_2 fun y => by
  simpa using congrArg (fun p : ℂ[X] => p.coeff i) (eq_zero_of_infinite_isRoot (Q.map (a.ev y).toRingHom)
    ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s v => (eval_map _ _).trans (h y (Units.mk0 s v))))

namespace S2Impl
variable (S : S2Impl a k)
theorem algebraMapAlgebraicNumbers_3 (c : AlgebraicNumbersImpl) : S.MapMulMapPCondition (k * 0) (algebraMap AlgebraicNumbersImpl _ c) (algebraMap ℂ _ c.1) := by
  rw [MapMulMapPCondition, mul_zero, pow_zero, mul_one, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl
def R : Subalgebra AlgebraicNumbersImpl S.F[X] :=
  { (mapRingHom S.ι).range.comap (aevalEqPolynomial_2 S.ψ (S.ω ^ k)) with
    algebraMap_mem' := fun c => ⟨C (algebraMap ℂ _ c.1), (map_C _).trans ((congrArg C ((S.algebraMapAlgebraicNumbers_3 c).trans (by
      rw [pow_mul]))).trans (monomialIdentity_8 _ _ _ 0).symm)⟩ }
theorem powIdentity_87 : ∃ r : S.R →+* a.H[X], ∀ P, (r P).map S.ι = aevalEqPolynomial_2 S.ψ (S.ω ^ k) P.1 :=
  cardEqAlgebraMap (α := mapRingHom S.ι) (map_injective _ S.inj) ((aevalEqPolynomial_2 S.ψ (S.ω ^ k)).comp S.R.val.toRingHom) fun P => P.2
def r : S.R →+* a.H[X] := S.powIdentity_87.choose
variable {S} {x : S.F} {P : S.R} {π π' : S.F →+* S.F}
theorem coeffIff_2 {P : S.F[X]} : P ∈ S.R ↔ ∀ i, ∃ h, S.MapMulMapPCondition (k * i) (P.coeff i) h :=
  (lifts_iff_coeff_lifts (f := S.ι) _).trans (forall_congr' fun i => by rw [coeffIdentity_132, ← pow_mul]; rfl)
theorem coeffInProof_20 (P : S.R) (i : ℕ) : S.MapMulMapPCondition (k * i) (P.1.coeff i) ((S.r P).coeff i) := by
  rw [MapMulMapPCondition, ← coeff_map, pow_mul, ← coeffIdentity_132]; exact congrArg (·.coeff i) (S.powIdentity_87.choose_spec P)
theorem MapMulMapPCondition.co (u : S.MapMulMapPCondition (k * j) x h) (i : ℕ) : S.MapMulMapPCondition (k * i) ((monomial j x).coeff i) ((monomial j h).coeff i) := by
  rw [coeff_monomial, coeff_monomial]
  split_ifs with e
  exacts [e ▸ u, by simp [MapMulMapPCondition]]
def MapMulMapPCondition.optionEquivLeftEqZero (u : S.MapMulMapPCondition (k * j) x h) : S.R := ⟨monomial j x, coeffIff_2.2 fun i => ⟨_, u.co i⟩⟩
theorem pEqRange (P : S.R) : P = ∑ i ∈ Finset.range (P.1.natDegree + 1), (coeffInProof_20 P i).optionEquivLeftEqZero :=
  Subtype.ext (P.1.as_sum_range.trans (map_sum S.R.val (fun i => (coeffInProof_20 P i).optionEquivLeftEqZero) _).symm)
theorem isIntegralGtPow {P : S.F[X]} (h : IsIntegral S.R P) : P ∈ S.R := coeffIff_2.2 fun i => by
  let := Polynomial.algebra a.H S.M
  have := (h.map_of_comp_eq S.r (aevalEqPolynomial_2 S.ψ (S.ω ^ k)) (RingHom.ext S.powIdentity_87.choose_spec)).coeff i
  rw [coeffIdentity_132, ← pow_mul] at this
  exact IsIntegrallyClosed.isIntegral_iff.1 this
theorem mulDistinct_22 (P : S.F[X]) : ∃ g : S.R, g.1 ≠ 0 ∧ P * g ∈ S.R := by
  induction P using Polynomial.induction_on' with
  | add _ _ u v =>
    obtain ⟨g, g0Impl, u⟩ := u
    obtain ⟨f, pairIdentity, v⟩ := v
    exact ⟨g * f, mul_ne_zero g0Impl pairIdentity, by
      convert add_mem (mul_mem u f.2) (mul_mem v g.2) using 1
      rw [MulMemClass.coe_mul]; ring⟩
  | monomial j x =>
    obtain ⟨-, -, -, y, h, y0Impl, r, -⟩ := S.isUnitIffEval
    obtain ⟨i, b, b0Impl, ⟨_, u⟩, _, v⟩ := S.sumProd (x / y ^ j)
    refine ⟨u.optionEquivLeftEqZero, (monomial_eq_zero_iff _ _).not.2 b0Impl, ?_⟩
    convert mul_mem (r.pow j).optionEquivLeftEqZero.2 v.optionEquivLeftEqZero.2 using 1
    simp only [MapMulMapPCondition.optionEquivLeftEqZero, monomial_mul_monomial, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j y0Impl)]
variable (S)
def X (_ : S2Impl a k) : Type := ℂˣ × a.Y
def detNeAlgebraMap (γ : a.G) (y : a.Y) : ℂˣ := Units.mk0 _ (cardConditionCardNe S.castGtDistinct γ (γ • y)) ^ k
instance : MulAction ℂˣ S.X where
  smul s x := (s * x.1, x.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl
theorem mulIdentity_96 (γ β : a.G) (y : a.Y) : S.detNeAlgebraMap (γ * β) y = S.detNeAlgebraMap β y * S.detNeAlgebraMap γ (β • y) := Units.ext (by
  simp [detNeAlgebraMap, S.castGtDistinct.2, mul_smul, a.hEqInProof_14, mul_pow, mul_comm])
instance : MulAction a.G S.X where
  smul γ x := (x.1 / S.detNeAlgebraMap γ x.2, γ • x.2)
  one_smul _ := Prod.ext (div_eq_self.2 (Units.ext (by simp [detNeAlgebraMap, S.castGtDistinct.1]))) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext ((congrArg _ (S.mulIdentity_96 _ _ _)).trans (div_div _ _ _).symm) (mul_smul _ _ _)
variable {S}
theorem monomialIdentity_51 (u : S.MapMulMapPCondition (k * j) x h) (e : P.1 = monomial j x) : S.r P = monomial j h :=
  Polynomial.ext fun i => ((coeffInProof_20 P i).eq (u.co i)).2 (congrArg (·.coeff i) e)
def ev (y : S.X) : S.R →ₐ[AlgebraicNumbersImpl] ℂ := ⟨(eval₂RingHom (a.ev y.2).toRingHom y.1.1).comp S.r, fun c =>
  (congrArg (eval₂ _ _) (monomialIdentity_51 (S.algebraMapAlgebraicNumbers_3 c) rfl)).trans ((eval₂_C _ _).trans ((a.ev y.2).commutes _))⟩
theorem powIdentity_136 (u : S.MapMulMapPCondition (k * j) x h) (e : P.1 = monomial j x) (y : S.X) : ev y P = a.ev y.2 h * y.1.1 ^ j :=
  (congrArg (eval₂ _ _) (monomialIdentity_51 u e)).trans (eval₂_monomial _ _)
theorem ringHomEqSupport : MvPolynomialIsHomogeneousCondition j (ev · P) ↔ ∃ x h, S.MapMulMapPCondition (k * j) x h ∧ P.1 = monomial j x := by
  refine ⟨fun u => ⟨_, _, coeffInProof_20 P j, Polynomial.ext fun i => ?_⟩, fun ⟨x, h, u, e⟩ s y => ?_⟩
  · have := sub_eq_zero.1 (primrecGtEncode (Q := S.r P - monomial j ((S.r P).eval 1)) fun y s => by
      rw [eval₂_sub, eval₂_monomial, ← eval₂_at_one, mul_comm, sub_eq_zero]
      exact (congrArg (fun t : ℂˣ => eval₂ _ t.1 _) (mul_one s).symm).trans (u s (1, y)))
    rw [coeff_monomial]
    split_ifs with e
    exacts [e ▸ rfl, (coeffInProof_20 P i).z.1 (by rw [this, coeff_monomial, if_neg e])]
  · simp only [powIdentity_136 u e]
    exact (congrArg _ (mul_pow _ _ _)).trans (mul_left_comm _ _ _)
theorem adjoinEqTop (s : Set S.R) (h : LinearIndepOn AlgebraicNumbersImpl id s) : LinearIndepOn ℂ (fun f x => ev x f) s :=
  linearIndepOn_iff'.2 fun t c u e i m => (Module.forall_dual_apply_eq_zero_iff AlgebraicNumbersImpl _).1 fun Λ => by
    have := primrecGtEncode (Q := ∑ b ∈ t, C (algebraMap ℂ _ (c b)) * S.r b) fun y s => by
      rw [eval₂_finsetSum]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans ((Finset.sum_apply (show S.X from (s, y)) t _).symm.trans (congrFun e _))
      rw [eval₂_mul, eval₂_C]
      exact congrArg (· * _) ((a.ev y).commutes _)
    refine linearIndepOn_iff'.1 h t (fun b => Λ (c b)) u (Subtype.ext (Polynomial.ext fun l => ?_)) i m
    simpa using valuationLtOne_5 (fun b => coeffInProof_20 b l) (s := t) (c := c) (by
      simpa [Algebra.smul_def] using congrArg (·.coeff l) this) Λ
abbrev mapDomainEqDegree (π : S.F →+* S.F) : S.F[X] →+* S.F[X] := aevalEqPolynomial_2 π (S.arithmeticEqMvPolynomial π ^ k)
theorem addIdentity_19 {hMap_308 : S.F →+* S.F} (e : ∀ x, π (π' x) = hMap_308 x) (P : S.F[X]) : mapDomainEqDegree π (mapDomainEqDegree π' P) = mapDomainEqDegree hMap_308 P :=
  Polynomial.ext fun i => by
    rw [coeffIdentity_132, coeffIdentity_132, coeffIdentity_132, show S.arithmeticEqMvPolynomial hMap_308 = S.arithmeticEqMvPolynomial π * π (S.arithmeticEqMvPolynomial π') by simp only [arithmeticEqMvPolynomial, ← e]; exact S.ringHomMapDetEq π _, ← e]
    simp only [map_mul, map_pow]
    ring
theorem pIdentity_85 {P : S.F[X]} (e : ∀ b, π (S.t b) = S.t b) (e' : ∀ i, π (P.coeff i) = P.coeff i) : mapDomainEqDegree π P = P :=
  Polynomial.ext fun i => by simp [coeffIdentity_132, S.oneIdentity_177 e, e']
def subgroupEquiv_2 (e : ∀ x, π (π' x) = x) (e' : ∀ x, π' (π x) = x) (m : ∀ P ∈ S.R, mapDomainEqDegree π P ∈ S.R) (m' : ∀ P ∈ S.R, mapDomainEqDegree π' P ∈ S.R) :
    S.R ≃+* S.R := .ofRingHom ((mapDomainEqDegree π).restrict _ _ m) ((mapDomainEqDegree π').restrict _ _ m')
  (RingHom.ext fun P => Subtype.ext ((addIdentity_19 (hMap_308 := .id _) e P.1).trans (pIdentity_85 (fun _ => rfl) fun _ => rfl)))
  (RingHom.ext fun P => Subtype.ext ((addIdentity_19 (hMap_308 := .id _) e' P.1).trans (pIdentity_85 (fun _ => rfl) fun _ => rfl)))
theorem mulIdentity_1375 (γ β : a.G) (x : S.F) : S.π γ (S.π β x) = S.π (γ * β) x := S.ψ.injective (by simp [S.hEqInProof_29])
theorem xIdentity_171 (x : S.F) : S.π 1 x = x := S.ψ.injective (by simp [S.hEqInProof_29])
theorem algebraMapIdentity_153 (γ : a.G) (c : AlgebraicNumbersImpl) : S.π γ (algebraMap AlgebraicNumbersImpl _ c) = algebraMap AlgebraicNumbersImpl _ c := S.ψ.injective (by
  rw [S.hEqInProof_29, ← IsScalarTower.algebraMap_apply]; exact (S.ρ γ).commutes c.1)
theorem coeffIffCoeffIdentityMem (γ : a.G) : ∀ P ∈ S.R, mapDomainEqDegree (S.π γ) P ∈ S.R := fun P u => coeffIff_2.2 fun i => ⟨_, by
  rw [coeffIdentity_132, ← pow_mul]; exact (coeffInProof_20 ⟨P, u⟩ i).idealInProof γ⟩
theorem algebraMapIdentity_104 (c : AlgebraicNumbersImpl) : mapDomainEqDegree π (algebraMap AlgebraicNumbersImpl _ c) = C (π (algebraMap AlgebraicNumbersImpl _ c)) := (monomialIdentity_8 _ _ _ 0).trans (by simp)
theorem xIdentity_175 {A : Subgroup a.G} {w : ℕ} {f g : a.H} (u : a.subringInProof_4 A w f) (v : a.subringInProof_4 A w g) (n : g ≠ 0) (e : S.ψ x * S.ι g = S.ι f)
    (m : γ ∈ A) : S.π γ x = x := S.ψ.injective (mul_right_cancel₀ (S.evalIffFilter n) (by
  rw [e, ← u γ m, ← v γ m, map_mul, map_mul, ← S.hAlgebraMapIdentity_4, ← S.hAlgebraMapIdentity_4, ← e, map_mul, S.hEqInProof_29, mul_left_comm]))
variable (S)
def algebraicNumbers_3 : a.G →* (S.R ≃ₐ[AlgebraicNumbersImpl] S.R) := .mk' (fun γ => .ofRingEquiv (f := subgroupEquiv_2 (fun x => by rw [mulIdentity_1375, mul_inv_cancel, xIdentity_171])
  (fun x => by rw [mulIdentity_1375, inv_mul_cancel, xIdentity_171]) (coeffIffCoeffIdentityMem γ) (coeffIffCoeffIdentityMem γ⁻¹)) fun c => Subtype.ext ((algebraMapIdentity_104 c).trans
    (congrArg C (algebraMapIdentity_153 γ c)))) fun γ β => AlgEquiv.ext fun P => Subtype.ext (addIdentity_19 (mulIdentity_1375 γ β) P.1).symm
theorem algebraicNumbersEqMonomial (γ : a.G) (e : P.1 = monomial j x) : (S.algebraicNumbers_3 γ P).1 = monomial j (S.π γ x * S.arithmeticEqMvPolynomial (S.π γ) ^ (k * j)) :=
  (congrArg (mapDomainEqDegree (S.π γ)) e).trans (by rw [monomialIdentity_8, pow_mul])
theorem algebraicNumbersIdentity (γ : a.G) (P : S.R) (y : S.X) : ev (γ • y) (S.algebraicNumbers_3 γ P) = ev y P := by
  rw [pEqRange P, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [powIdentity_136 ((coeffInProof_20 P i).idealInProof γ) (S.algebraicNumbersEqMonomial γ rfl), powIdentity_136 (coeffInProof_20 P i) rfl]
  show a.ev (γ • y.2) _ * (y.1 / S.detNeAlgebraMap γ y.2).1 ^ i = _
  have := cardConditionCardNe S.castGtDistinct γ (γ • y.2)
  simp only [map_mul, map_pow, a.hEqInProof_14, detNeAlgebraMap, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, ← pow_mul]
  field_simp
theorem idealMembership_2 (P : S.R) : ∃ A ∈ a.Op, ∀ γ ∈ A, S.algebraicNumbers_3 γ P = P := by
  obtain ⟨A, w, g, u, h⟩ := S.den (Sum.elim S.t fun i => P.1.coeff i) (Finset.univ.disjSum P.1.support)
  have q := fun γ (m : γ ∈ A) i v => (h i v).elim fun f e => xIdentity_175 e.1.2.1 u.2.1 u.2.2 e.2 m
  refine ⟨A, u.1, fun γ m => Subtype.ext (pIdentity_85 (P := P.1) (fun b => q γ m (.inl b) (by simp)) fun i => ?_)⟩
  by_cases z : P.1.coeff i = 0
  exacts [by rw [z, map_zero], q γ m (.inr i) (by simpa using z)]
abbrev Ω := FractionRing S.F[X]
abbrev e : S.F[X] →+* S.Ω := algebraMap _ _
theorem algebraMapNeZero_2 {P : S.F[X]} (h : P ≠ 0) : S.e P ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 h
theorem mvPolynomialEqEval : IsFractionRing S.R S.Ω := .of_field _ _ fun z => by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective S.F[X] z
  obtain ⟨f, pairIdentity, u⟩ := mulDistinct_22 p
  obtain ⟨g, g0Impl, v⟩ := mulDistinct_22 q
  refine ⟨⟨_, mul_mem u g.2⟩, ⟨_, mul_mem v f.2⟩, ?_⟩
  show _ = S.e (p * f * g) / S.e (q * g * f)
  rw [mul_assoc, mul_assoc, mul_comm g.1, map_mul, map_mul _ q, mul_div_mul_right _ _ (S.algebraMapNeZero_2 (mul_ne_zero pairIdentity g0Impl))]
theorem idealEqLog : IsIntegrallyClosed S.R := by
  have := S.mvPolynomialEqEval
  refine (isIntegrallyClosed_iff S.Ω).2 fun {z} u => ?_
  obtain ⟨P, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (u.tower_top (A := S.F[X]))
  exact ⟨⟨P, isIntegralGtPow (isIntegral_algebraMap_iff.1 u)⟩, rfl⟩
theorem monomialIdentity_37 (j : ℕ) (x y : S.F) : S.e (monomial j x) / S.e (monomial j y) = (S.e.comp C) (x / y) := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul,
    mul_div_mul_right _ _ (S.algebraMapNeZero_2 (pow_ne_zero _ X_ne_zero)), map_div₀]
  rfl
theorem rangeIff (z : S.Ω) : z ∈ (S.e.comp C).range ↔ ∃ (j : ℕ) (f g : S.R), MvPolynomialIsHomogeneousCondition j (ev · f) ∧ MvPolynomialIsHomogeneousCondition j (ev · g) ∧ z = S.e f / S.e g := by
  refine ⟨?_, fun ⟨j, f, g, u, v, e⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨j, b, b0Impl, ⟨_, u⟩, _, v⟩ := S.sumProd x
    exact ⟨j, v.optionEquivLeftEqZero, u.optionEquivLeftEqZero, ringHomEqSupport.2 ⟨_, _, v, rfl⟩, ringHomEqSupport.2 ⟨_, _, u, rfl⟩, ((S.monomialIdentity_37 j _ b).trans (by
      rw [mul_div_cancel_right₀ _ b0Impl])).symm⟩
  obtain ⟨x, -, -, u⟩ := ringHomEqSupport.1 u
  obtain ⟨y, -, -, v⟩ := ringHomEqSupport.1 v
  exact ⟨x / y, by rw [e, u, v, monomialIdentity_37]⟩
theorem linearIndependentMemSubmodule : ∃ d : Module.Basis (Fin a.n) S.F (Derivation ℤ S.F S.F), ∀ p y, d p y = S.D p y := by
  let d : Fin a.n → Derivation ℤ S.F S.F := fun p => .mk' (AddMonoidHom.mk' _ (S.co.aevalEqPolynomial p).1).toIntLinearMap
    fun x y => ((S.co.aevalEqPolynomial p).2 x y).trans (congrArg _ (mul_comm _ _))
  have s : ∀ (c : Fin a.n → S.F) y, (∑ p, c p • d p) y = ∑ p, c p * S.D p y := fun c y =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun p => c p • d p) _) y).trans (Finset.sum_apply _ _ _)
  exact ⟨.mk (v := d) (Fintype.linearIndependent_iff.2 fun c e b => by simpa [e, S.co.dt] using (s c (S.t b)).symm)
    fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun b => δ (S.t b), Derivation.ext fun y => (s _ y).trans
      (S.co.differentialEqAevalAeval (i := .id _) ⟨by simp, by simp [mul_comm]⟩ injective_id y).symm⟩,
    fun p y => by rw [Module.Basis.mk_apply]; rfl⟩
theorem derivativeInProof_5 : ∃ q : S.R × S.Fˣ, MvPolynomialIsHomogeneousCondition 1 (ev · q.1) ∧ q.1.1 * C q.2.1 = .X := by
  obtain ⟨-, -, -, y, h, y0Impl, r, -⟩ := S.isUnitIffEval
  exact ⟨((r.pow 1).optionEquivLeftEqZero, (Units.mk0 y y0Impl)⁻¹), ringHomEqSupport.2 ⟨_, _, r.pow 1, rfl⟩, by simp [MapMulMapPCondition.optionEquivLeftEqZero, monomial_mul_C, y0Impl]; rfl⟩
def T : subgroupInProof where
  X := S.X
  R := S.R
  idealEqLog := S.idealEqLog
  ev := ev
  grImpl f := ⟨_, _, fun i => ringHomEqSupport.2 ⟨_, _, coeffInProof_20 f i, rfl⟩, pEqRange f⟩
  ind := adjoinEqTop
  Ω := S.Ω
  mvPolynomialEqEval := S.mvPolynomialEqEval
  F := S.F
  φ := S.e.comp C
  rangeIff := S.rangeIff
  G := a.G
  mvPolynomialNeAeval _ _ _ := Prod.ext (mul_div_assoc _ _ _) rfl
  ρ := S.algebraicNumbers_3
  algebraicNumbersIdentity := S.algebraicNumbersIdentity
  Op := a.Op
  up := a.up
  idealMembership_2 := S.idealMembership_2
  n := a.n
  k := k
  kpos := S.isUnitIffEval.1
  d := S.linearIndependentMemSubmodule.choose
  ν := S.derivativeInProof_5.choose.1
  hNeInProof_2 := ⟨fun z => X_ne_zero (S.derivativeInProof_5.choose_spec.2.symm.trans (by rw [z]; exact zero_mul _)), S.derivativeInProof_5.choose_spec.1⟩
  h := S.derivativeInProof_5.choose.2
theorem integralIdentity (y : Fin a.n → S.F) : S.T.integralIdentity y = S.e (monomial 1 (S.vandermondeGtDet y ^ k)) := by
  show S.e S.derivativeInProof_5.choose.1.1 * S.e (C (S.derivativeInProof_5.choose.2.1 * (Matrix.of fun p b => S.linearIndependentMemSubmodule.choose p (y b)).det ^ k)) = _
  rw [← map_mul, C_mul, ← mul_assoc, S.derivativeInProof_5.choose_spec.2, mul_comm, C_mul_X_eq_monomial]
  simp only [S.linearIndependentMemSubmodule.choose_spec, vandermondeGtDet]
theorem isFractionRingRingEquivOfRingEquiv {σ : ℂ ≃+* ℂ} {Φ : S.R ≃+* S.R} (h : ∀ P, (Φ P).1 = mapDomainEqDegree π P.1)
    (c : ∀ c : AlgebraicNumbersImpl, ∃ c' : AlgebraicNumbersImpl, c'.1 = σ c ∧ π (algebraMap AlgebraicNumbersImpl _ c) = algebraMap AlgebraicNumbersImpl _ c') : S.T.AlgebraicNumbersAlgebraMapCondition σ Φ := by
  have := S.mvPolynomialEqEval
  have q : ∀ P, IsFractionRing.ringEquivOfRingEquiv Φ (S.e P) = S.e (mapDomainEqDegree π P) := fun P => by
    obtain ⟨g, g0Impl, u⟩ := mulDistinct_22 P
    have i : ∀ f : S.R, IsFractionRing.ringEquivOfRingEquiv Φ (S.e f) = S.e (mapDomainEqDegree π f) := fun f =>
      (IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f).trans (congrArg S.e (h f))
    have := i ⟨_, u⟩
    rw [map_mul, map_mul, map_mul, map_mul, ← i] at this
    exact mul_right_cancel₀ ((_root_.map_ne_zero _).2 (S.algebraMapNeZero_2 g0Impl)) this
  refine ⟨fun b y => (c b).elim fun b' u => ((congrArg (ev y) (Subtype.ext ((h _).trans ((algebraMapIdentity_104 b).trans
    (congrArg C u.2))))).trans ((ev y).commutes b')).trans u.1, fun j (f : S.R) u => ?_, fun (y y' : Fin a.n → S.F) u => ?_⟩
  · obtain ⟨x, -, -, u⟩ := ringHomEqSupport.1 u
    have e := (h f).trans ((congrArg _ u).trans (monomialIdentity_8 _ _ _ _))
    exact ringHomEqSupport.2 ⟨_, _, coeffInProof_20 (Φ f) j, e.trans (congrArg _ ((congrArg (·.coeff j) e).trans (coeff_monomial_same _ _)).symm)⟩
  obtain rfl : y' = fun b => π (y b) := funext fun b => (S.e.comp C).injective ((u b).trans ((q _).trans
    (congrArg S.e ((monomialIdentity_8 _ _ _ 0).trans (by simp)))))
  refine (S.integralIdentity _).trans (Eq.trans ?_ ((congrArg _ (S.integralIdentity y)).trans (q _)).symm)
  rw [monomialIdentity_8, ringHomMapDetEq, mul_pow, map_pow, pow_one, mul_comm]
end S2Impl

end PureShimura.AutomorphicModel.W
