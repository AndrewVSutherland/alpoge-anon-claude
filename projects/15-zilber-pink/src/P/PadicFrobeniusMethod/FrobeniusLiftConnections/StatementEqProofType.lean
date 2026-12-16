import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubmoduleConditionCondition
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubmoduleSubmonoidEnd
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.YA

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusDivisibility.N
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.PadicFrobenius.A PureShimura.PadicFrobenius.submoduleInProof_18
open matrixInProof_3 (valuationSubringInProof EtaleCoordinates DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over)

section
variable {p : ℕ} {R V : Type} [CommRing R] [CommRing V] {X : Set (R →+* V)} {f g : R}
variable (p X) in
def MvPolynomialIsHomogeneousCondition_2 : Prop := ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ X, IsUnit (x f)
theorem MvPolynomialIsHomogeneousCondition_2.detLog (h : MvPolynomialIsHomogeneousCondition_2 p X) (q : Prime (p : R)) (n : ¬ (p : R) ∣ g) : MvPolynomialIsHomogeneousCondition_2 p {x ∈ X | IsUnit (x g)} := fun f c =>
  (h (f * g) fun d => (q.dvd_or_dvd d).elim c n).imp fun x u =>
    have := IsUnit.mul_iff.1 (map_mul x f g ▸ u.2); ⟨⟨u.1, this.2⟩, this.1⟩
variable (h : MvPolynomialIsHomogeneousCondition_2 p X) (r : IsRegular (p : V)) (n : ¬ IsUnit (p : V))
include h r n
theorem MvPolynomialIsHomogeneousCondition_2.mulIdentity_10 (k : ℕ) (e : ∀ x ∈ X, (p : V) ^ k ∣ x f) : (p : R) ^ k ∣ f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    obtain ⟨g, rfl⟩ : (p : R) ∣ f := by_contra fun c => (h f c).elim fun x u =>
      n (isUnit_of_dvd_unit ((dvd_pow_self _ k.succ_ne_zero).trans (e x u.1)) u.2)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih fun x u => ?_)
    obtain ⟨z, t⟩ := e x u
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact ⟨z, r.left t⟩
theorem MvPolynomialIsHomogeneousCondition_2.eq (c : IsRegularIsAdicCompleteCondition p R) (e : ∀ x ∈ X, x f = x g) : f = g := sub_eq_zero.1 (isHausdorff c.2 fun k => by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h.mulIdentity_10 r n k fun x u => by rw [map_sub, e x u, sub_self]; exact dvd_zero _)
end

def valuationLePow {Q} (h : CharZeroLieRingCondition Q) (s : submoduleInProof_7) : ℕ := @Nat.find _ (Classical.decPred _) (h _ _ s.H s.hH.1)
theorem findLeB {P : ℕ → Prop} {b : ℕ} (h : ∃ c, P c) (k : ∃ c ≤ b, P c) : @Nat.find _ (Classical.decPred _) h ≤ b :=
  let ⟨_, l, k⟩ := k; (@Nat.find_min' _ (Classical.decPred _) h _ k).trans l
theorem use {Q} (h : CharZeroLieRingCondition Q) {s : submoduleInProof_7} {p : ℕ} [Fact p.Prime] (l : valuationLePow h s < p) : Q p s.H s.μ ⊤ (valuationLePow h s) :=
  (@Nat.find_spec _ (Classical.decPred _) (h _ _ s.H s.hH.1)).2 ⊤ p _ Fact.out l (submoduleInProof_18.eNNRealLeMul s)

structure mvPolynomialInProof_2 {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (p : ℕ) [Fact p.Prime] extends submoduleInProof_7 where
  v : valuationSubringInProof p
  c : MatrixMvPolynomialCondition D.n ℝ
  𝔱 : CoeffConstantZeroCondition D.n
  δ : FlipCondition D.n ℚ
  (r m N : ℕ)
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (matrixInProof_3.DomIsDomainIsUnitSubringData C s K₁ N)
  𝒜 : ∀ M, Set (EtaleCoordinates v C s M)
  F : matrixInProof_3.IntermediateFieldAllSubringXData v C s H 𝒜 𝒢 r m c 𝔱
  isRelPrimeBind : r.Coprime p
  oneLtLog : matrixInProof_3.ArithmeticCondition v C r m c 𝔱 δ
  pad : IsRegularIsAdicCompleteCondition p v.V
  σ : ℂ ≃+* ℂ
  σ' : v.V →+* v.V
  traceEqSum : v.ValuationValuationSubringCondition σ ∧ ∀ x, (σ' x : ℂ) = σ x
  a₀ : EtaleCoordinates v C s 3
  x₀ : a₀.R →+* v.V
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  hSubringMembership : a₀ ∈ 𝒜 3 ∧ a₀.subringInProof_3 x₀ c E₀
  G₀ : FlipCondition s.N v.V
  K : submoduleSubmonoidEnd p H μ ⊤
  idealEqLog : FrobeniusLifts.PrimeIsDomainCondition
  mor : FrobeniusLifts.SubringIsUnitCondition_2
  can : FrobeniusLifts.HeightCanonCondition
  lt : valuationLePow FrobeniusLifts.starIdentity_3 tosubmoduleInProof_7 < p ∧ valuationLePow mor tosubmoduleInProof_7 < p ∧ valuationLePow can tosubmoduleInProof_7 < p
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : mvPolynomialInProof_2 C p} {M M' d d' : ℕ} {a : EtaleCoordinates e.v C e.s M} {b : EtaleCoordinates e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : FlipCondition D.n ℚ} {x : a.R →+* e.v.V} {k : FlipCondition e.s.N e.v.V} {y : MatrixMvPolynomialCondition D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R} {G : FlipCondition e.s.N a.R}
variable (e) in
abbrev comapIffValuation : FlipCondition e.s.N e.v.V →+* FlipCondition e.s.N ℂ := e.v.V.subtype.mapMatrix
theorem injectiveInProof_29 : Function.Injective (comapIffValuation e) := Matrix.map_injective Subtype.val_injective
theorem isUnitIffEval {z : e.v.V} : ¬ IsUnit z ↔ e.v.V.valuation z < 1 := (e.v.V.valuation_lt_one_iff z)
theorem valuationIdentity_7 : ¬ IsUnit (p : e.v.V) := isUnitIffEval.2 e.v.lt
variable (a φ G) in
def subMemSubmodule : HasDerivAtCondition e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, G⟩
theorem coeffIffRange (m : a ∈ e.𝒜 M) : FrobeniusLifts.subringPadicAlgCl p a.t := ⟨⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩, (e.F.dom M a m).1, a.etaleLam⟩
theorem adjoinMembership_2 (m : a ∈ e.𝒜 M) : Prime (p : a.R) := (e.idealEqLog p _ _ _ Fact.out (coeffIffRange m)).1
theorem valuationBound_17 (m : a ∈ e.𝒜 M) : FrobeniusLifts.PadEtaleLamValuationBoundLeData p e.H ⊤ (subMemSubmodule a φ G) :=
  ⟨⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩, (e.idealEqLog p _ _ _ Fact.out (coeffIffRange m)).2.2.2.1, a.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ a.evalEqZero_7⟩
theorem flipCondition : FrobeniusLifts.subringInProof_43 e.H e.μ ⊤ (subMemSubmodule a φ G) := ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => by
  have := e.hH.2.2 i
  rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
  change _ = 0 ↔ _
  omega), a.flipCondition⟩
theorem logInProof_31 (m : a ∈ e.𝒜 M) (l : Lift p φ) (w : submoduleInProof_38 p e.H e.μ ⊤ G)
    (f : ∀ i, MvPowerSeriesLiftCondition e.H (subMemSubmodule a φ G) (subMemSubmodule a φ G) (a.d i) (.id _) φ G) : (subMemSubmodule a φ G).SubringLamCondition p e.H e.μ ⊤ :=
  have o := valuationBound_17 (φ := φ) (G := G) m
  ⟨⟨o.1, l⟩, o.2, o.3, o.4, o.5, flipCondition, fun i => by simpa [MvPowerSeriesLiftCondition, subMemSubmodule, a.dt] using f i, w⟩
theorem zMembership {R : Type} [CommRing R] {G : FlipCondition e.s.N R} : matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf G ↔ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ G := forall₂_congr fun i j => by
  have := e.hH.2.2 i; have := e.hH.2.2 j
  exact imp_congr_left (by rw [Fin.lt_def]; omega)
theorem derivationSubmoduleEqSubalgebra (R : Type) [CommRing R] : diagonal (fun c => (p : R) ^ (2 - e.s.w c : ℕ)) = derivationSubmodule p e.H e.μ R :=
  congrArg diagonal (funext fun i => congrArg _ (by have := e.hH.2.2 i; omega))
theorem expLeNorm (m : a ∈ e.𝒜 M) : 3 ∣ M := let ⟨⟨k, h, _⟩, _⟩ := e.F.subMembership M a m; ⟨k, h⟩
theorem toPIdentity (m : a ∈ e.𝒜 M) (h : a.subringInProof_3 x y E) (h' : a.subringInProof_3 x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'
  have : γ.1 = 1 := Matrix.ext fun i j => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((subMembershipIff.1
    (((e.oneLtLog.towerImpl (p * ((γ.1 - 1) i j).natAbs + 1) 0 (by simp)).1 y y (matrixInProof_272 (subringMatrix_2 h))).2 γ (subMembershipLePow (expLeNorm m) g)
      (u ▸ matrixInProof_272 (subringMatrix_2 h))).1).2 i j) (by
    have := Nat.le_mul_of_pos_left ((γ.1 - 1) i j).natAbs (Fact.out : p.Prime).pos
    rw [Int.natAbs_natCast, ← Matrix.sub_apply]; omega))
  rw [this, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
theorem pMemIdeal (m : a ∈ e.𝒜 M) (o : Over a b η g α) (h : a.subringInProof_3 x y E) :
    ∃ E', b.subringInProof_3 (x.comp η) (algebraicIndependentEqZero α y) E' ∧ E' * idealEqFinrank α = comapIffValuation e (g.1.map x) * E := by
  obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [toPIdentity m u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem statement_eq_proof_type (m : a ∈ e.𝒜 M) (o : Over a b η 1 1) (h : a.subringInProof_3 x y E) : b.subringInProof_3 (x.comp η) y E := by
  obtain ⟨F, u, w⟩ := pMemIdeal m o h
  rw [singleIdentity_4, Matrix.mul_one, Units.val_one, Matrix.map_one _ (map_zero x) (map_one x), map_one, Matrix.one_mul] at w
  rwa [adjoinIff, w] at u
theorem matrixInProof_6 (o : Over a b η g α) : DerivationSubmoduleDiagonalCondition e.H ⊤ g.1 ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ g.1 ∧
    ∀ i, MvPowerSeriesLiftCondition e.H (subMemSubmodule a (.id _) 0) (subMemSubmodule b (.id _) 0) (a.d i) (RingHom.id _) η g.1 :=
  ⟨⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩, zMembership.1 o.2.1, fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q⟩

variable (a x) in
def SubringSubmoduleCondition_7 (α : FlipCondition D.n ℚ) (k : FlipCondition e.s.N e.v.V) : Prop := ∃ E, a.subringInProof_3 x (algebraicIndependentEqZero α e.c) E ∧ E * idealEqFinrank α = comapIffValuation e k * e.E₀
variable (a x k) in
def submoduleInProof_28 : Prop := ∃ d α, Nat.Coprime d p ∧ DenEqvCondition D D d α ∧ SubringSubmoduleCondition_7 a x α k
theorem lamToNNReal (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : Over a b η g β) (h : a.subringInProof_3 x (algebraicIndependentEqZero α e.c) E) :
    SubringSubmoduleCondition_7 a x α k ↔ SubringSubmoduleCondition_7 b (x.comp η) (β * α) (g.1.map x * k) := by
  obtain ⟨F, u, w⟩ := pMemIdeal m o h
  rw [← mulIdentity_6] at u
  refine ⟨fun ⟨_, t, s⟩ => ⟨F, u, ?_⟩, fun ⟨_, t, s⟩ => ⟨E, h, ?_⟩⟩
  · rw [castEqMatrix, ← Matrix.mul_assoc, w, toPIdentity m h t, Matrix.mul_assoc, s, map_mul, Matrix.mul_assoc]
  · rw [toPIdentity m' t u, castEqMatrix, ← Matrix.mul_assoc, w, map_mul, Matrix.mul_assoc, Matrix.mul_assoc] at s
    obtain ⟨z, q⟩ := ((g.isUnit.map x.mapMatrix).map (comapIffValuation e)).exists_left_inv
    have q : z * comapIffValuation e (g.1.map x) = 1 := q
    rw [← Matrix.one_mul (E * _), ← q, Matrix.mul_assoc, s, ← Matrix.mul_assoc, q, Matrix.one_mul]
theorem submoduleInProof_28.map (h : submoduleInProof_28 a x k) (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : DenEqvCondition D D d β) (o : Over a b η g β) :
    submoduleInProof_28 b (x.comp η) (g.1.map x * k) :=
  let ⟨_, _, c', u', E, t⟩ := h; ⟨_, _, c.mul_left c', mulApplyOfRealAdd u u', (lamToNNReal m m' o t.1).1 ⟨E, t⟩⟩
variable (e) in
def IsAlgebraicInlIdentityCondition (P : ∀ {M} (a : EtaleCoordinates e.v C e.s M), (a.R →+* e.v.V) → FlipCondition e.s.N e.v.V → Prop) : Prop := ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M',
  ∀ η g d α, Nat.Coprime d p → DenEqvCondition D D d α → Over a b η g α → ∀ x k, submoduleInProof_28 a x k → (P a x k ↔ P b (x.comp η) (g.1.map x * k))
variable {P : ∀ {M} (a : EtaleCoordinates e.v C e.s M), (a.R →+* e.v.V) → FlipCondition e.s.N e.v.V → Prop}
theorem polynomialIdentity_2 (i : IsAlgebraicInlIdentityCondition e P) {Q : Prop} (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : DenEqvCondition D D d β) (o : Over a b η g β)
    (u' : DenEqvCondition D D d α) (h : a.subringInProof_3 x (algebraicIndependentEqZero α e.c) E) :
    (∃ k, SubringSubmoduleCondition_7 a x α k ∧ (P a x k ↔ Q)) ↔ ∃ k, SubringSubmoduleCondition_7 b (x.comp η) (β * α) k ∧ (P b (x.comp η) k ↔ Q) := by
  have t := fun k s => i _ _ a m b m' η g d β c u o x k ⟨d, α, c, u', s⟩
  refine ⟨fun ⟨k, s, q⟩ => ⟨_, (lamToNNReal m m' o h).1 s, (t k s).symm.trans q⟩, fun ⟨k, s, q⟩ => ?_⟩
  obtain ⟨z, w⟩ := (g.isUnit.map x.mapMatrix).exists_right_inv
  rw [← one_mul k, ← w, mul_assoc] at s q
  exact ⟨_, (lamToNNReal m m' o h).2 s, (t _ ((lamToNNReal m m' o h).2 s)).trans q⟩
theorem existsSubMembershipAdjoinIff (i : IsAlgebraicInlIdentityCondition e P) (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : DenEqvCondition D D d α) (h : a.subringInProof_3 x (algebraicIndependentEqZero α e.c) E) :
    ∃ k, SubringSubmoduleCondition_7 a x α k ∧ (P a x k ↔ P e.a₀ e.x₀ 1) := by
  obtain ⟨-, b, submoduleInProof_8, j, s⟩ := e.F.subMembership M a m
  have X := (subringMatrix_2 e.hSubringMembership.2).choose_spec.1
  have u1 : DenEqvCondition D D d 1 := mulOneMatrix u.1
  have finiteIndexInProof_14 := (adjoinIff e.c).symm ▸ e.hSubringMembership.2
  obtain ⟨e₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, q₁, v₁⟩ := e.F.subringEqOver 1 d α e.c b submoduleInProof_8 _ _ (Nat.coprime_one_left p) c u X (statement_eq_proof_type m s.2 h)
  obtain ⟨e₂, m₂, x₂, η₂, g₂, ⟨E₂, o₂⟩, q₂, v₂⟩ := e.F.subringEqOver 1 d 1 e.c e.a₀ e.hSubringMembership.1 _ _ (Nat.coprime_one_left p) c u1 X finiteIndexInProof_14
  obtain ⟨e₃, m₃, ξ₁, ξ₂, f₁, f₂, x₃, w₁, w₂, rfl, rfl, E₃, curInProof⟩ := e.F.meet _ e₁ m₁ e₂ m₂ _ _ _ _ _ o₁ o₂
  rw [← adjoinIff e.c] at o₁ o₂ curInProof
  rw [polynomialIdentity_2 i m submoduleInProof_8 c u1 s.2 u h, ← q₁, one_mul, ← mul_one α, ← polynomialIdentity_2 i m₁ submoduleInProof_8 c u v₁ u1 o₁, ← mul_one (1 : FlipCondition D.n ℚ),
    ← polynomialIdentity_2 i m₃ m₁ c u1 w₁ u1 curInProof, polynomialIdentity_2 i m₃ m₂ c u1 w₂ u1 curInProof, mul_one (1 : FlipCondition D.n ℚ), polynomialIdentity_2 i m₂ e.hSubringMembership.1 c u1 v₂ u1 o₂, q₂, mul_one]
  exact ⟨1, ⟨_, finiteIndexInProof_14, by rw [singleIdentity_4, map_one, Matrix.mul_one, Matrix.one_mul]⟩, Iff.rfl⟩
theorem iffInjectiveGIdentity (i : IsAlgebraicInlIdentityCondition e P) (m : a ∈ e.𝒜 M) (h : submoduleInProof_28 a x k) : P a x k ↔ P e.a₀ e.x₀ 1 := by
  obtain ⟨d, α, c, u, E, t, s⟩ := h
  obtain ⟨k', ⟨E', t', s'⟩, q⟩ := existsSubMembershipAdjoinIff i m c u t
  rwa [injectiveInProof_29 (gIdentity e.hSubringMembership.2 (s.symm.trans (toPIdentity m t t' ▸ s')))]
theorem subalgebraConditionGt (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : DenEqvCondition D D d α) (h : a.subringInProof_3 x (algebraicIndependentEqZero α e.c) E) : ∃ k, SubringSubmoduleCondition_7 a x α k :=
  (existsSubMembershipAdjoinIff (P := fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) m c u h).imp fun _ => And.left
theorem submoduleInProof_28.subgroupEquiv_2 (h : submoduleInProof_28 a x k) (m : a ∈ e.𝒜 M) : DerivationSubmoduleDiagonalCondition e.H ⊤ k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ k :=
  (iffInjectiveGIdentity (P := fun _ _ k => DerivationSubmoduleDiagonalCondition e.H ⊤ k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ k) (fun _ _ _ _ _ _ _ g _ _ _ _ o x k _ => by
    have u := aevalIdentity_7 (matrixInProof_6 o).1 x
    have f := kerRange (matrixInProof_6 o).2.1 x
    refine ⟨fun t => ⟨addMemIsUnitNonsingInvIff u t.1, mulEqSubmodule f t.2⟩, fun t => ?_⟩
    rw [← nonsing_inv_mul_cancel_left _ k (analyticAtGtDet u)]
    exact ⟨addMemIsUnitNonsingInvIff (isAlgebraicValuation u) t.1, mulEqSubmodule (insertDistinct f (analyticAtGtDet u)) t.2⟩) m h).2 ⟨isUnitOneDiagonal, oneApplyNeAckMembership⟩
theorem submoduleSubmoduleIdentity_6 (h : y ∈ D.X) (c) : y ∈ D.submoduleSubmodule ⊤ c := ⟨h, by
  rw [pi_eq_sum_univ' (y - c)]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [isAdicCompleteIdeal, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)⟩
theorem den (m : a ∈ e.𝒜 M) : MvPolynomialIsHomogeneousCondition_2 p {x | ∃ k, submoduleInProof_28 a x k} := fun f n => by
  obtain ⟨⟨M, rfl, c⟩, -⟩ := e.F.subMembership M a m
  obtain ⟨b, submoduleInProof_8, η, l⟩ := e.F.loc _ a m f n
  obtain ⟨x, y, E, o⟩ := (e.F.dom _ b submoduleInProof_8).2
  obtain ⟨α, x', E', ⟨⟨j, u⟩, -⟩, o', t⟩ := e.F.xInProof_2 M c a m ⊤ (.inl rfl) _ y (submoduleSubmoduleIdentity_6 (subringMatrix_2 o).choose_spec.1 _) E 1 1 (fun _ => f)
    (statement_eq_proof_type submoduleInProof_8 l.1.2 o) (by simpa using l.2.1.map x)
  exact ⟨x', (subalgebraConditionGt m (e.isRelPrimeBind.pow_left j) u o').imp fun _ s => ⟨_, _, e.isRelPrimeBind.pow_left j, u, s⟩, by simpa using t⟩

end PureShimura.FrobeniusDivisibility.N
