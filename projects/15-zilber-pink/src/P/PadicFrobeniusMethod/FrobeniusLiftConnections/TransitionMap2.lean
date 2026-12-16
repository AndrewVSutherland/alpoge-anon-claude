import P.PadicFrobeniusMethod.FrobeniusLiftConnections.StatementEqProofType

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusDivisibility.N
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.PadicFrobenius.A PureShimura.PadicFrobenius.submoduleInProof_18
open matrixInProof_3 (valuationSubringInProof EtaleCoordinates DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over ReadCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : mvPolynomialInProof_2 C p} {M M' d d' : ℕ} {a : EtaleCoordinates e.v C e.s M} {b : EtaleCoordinates e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : FlipCondition D.n ℚ} {x : a.R →+* e.v.V} {k : FlipCondition e.s.N e.v.V} {y : MatrixMvPolynomialCondition D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ φ' : a.R →+* a.R} {G G' : FlipCondition e.s.N a.R} {ψ : b.R →+* b.R} {Γ : FlipCondition e.s.N b.R}

variable (a) in
abbrev TotalDegreeValuationSubringCondition {A : Type} [CommRing A] (x x' : a.R →+* A) (Y : FlipCondition e.s.N A) : Prop := PrimrecPrimrecRelCondition e.H (subMemSubmodule a (.id _) 0) (.span {(p : A)}) x x' Y
variable (a φ G) in
def elimInProof_6 (x : a.R →+* e.v.V) (k : FlipCondition e.s.N e.v.V) : Prop := ∃ Y, TotalDegreeValuationSubringCondition a (e.σ'.comp x) (x.comp φ) Y ∧ G.map x * k = Y * (k.map e.σ' * e.G₀)
variable (a φ G) in
def AlgebraicNumbersAlgebraMapCondition : Prop := (subMemSubmodule a φ G).SubringLamCondition p e.H e.μ ⊤ ∧ ∃ h, ¬ (p : a.R) ∣ h ∧ ∀ x k, submoduleInProof_28 a x k → IsUnit (x h) → elimInProof_6 a φ G x k
include e in
theorem pderivEqTotalDegree {A : Type} [CommRing A] (h : IsRegularIsAdicCompleteCondition p A) : RangeIsAlgClosedCondition p (.span {(p : A)}) p := factorialMemIdeal e.K.hp.1 e.K.hp.2 h
theorem primrecEqAdd : IsRegularIsAdicCompleteCondition p a.R := ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩
theorem instNoIndexOfNat (l : Lift p φ) (l' : Lift p φ') : distLeAdd (.span {(p : a.R)}) φ φ' := fun r =>
  sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (l' r) (l r)
theorem isOpenMemTarget (l : Lift p φ) {x' : a.R →+* e.v.V} (h : distLeAdd (.span {(p : e.v.V)}) (x.comp φ) x') (f) : ¬ IsUnit (x' f - e.σ'.comp x f) := by
  have q : Ideal.span {(p : e.v.V)} ≤ IsLocalRing.maximalIdeal _ := (Ideal.span_singleton_le_iff_mem _).2 valuationIdentity_7
  have t : e.σ' (x f) - x f ^ p ∈ IsLocalRing.maximalIdeal _ := isUnitIffEval.2 (by
    simpa [e.traceEqSum.2] using e.traceEqSum.1 _ (x f).2)
  have := sub_mem (add_mem (q (h f)) (q (idealBound_4 x (Ideal.mem_map_of_mem x (l f))))) t
  rwa [map_sub, map_pow, RingHom.comp_apply, sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
section
variable (m : a ∈ e.𝒜 M)
include m
theorem existsValuationBoundOut {A : Type} [CommRing A] (c : IsRegularIsAdicCompleteCondition p A) {x x' : a.R →+* A} (h : distLeAdd (.span {(p : A)}) x x') : ∃! Y, TotalDegreeValuationSubringCondition a x x' Y :=
  (valuationBound_17 m).existsValuationBoundX Fact.out (pderivEqTotalDegree (e := e) c) h
theorem xMemW {X} (h : MvPolynomialIsHomogeneousCondition_2 p X) (q : ∀ x ∈ X, G.map x = G'.map (x : a.R →+* e.v.V)) : G = G' :=
  Matrix.ext fun i j => h.eq e.pad.1 valuationIdentity_7 primrecEqAdd fun x u => congrFun₂ (q x u) i j
theorem elimInProof_6.lift (h : elimInProof_6 a φ G x k) {Y} (t : TotalDegreeValuationSubringCondition a φ φ' Y) : elimInProof_6 a φ' (Y * G) x k := by
  obtain ⟨Z, z, q⟩ := h
  have t' := idealSpan_5 x t (idealBound_4 x)
  exact ⟨_, (valuationBound_17 m).xInProof_3 Fact.out (pderivEqTotalDegree (e := e) e.pad) z.1 z t'.1 t', by rw [Matrix.map_mul, mul_assoc, q, mul_assoc]⟩
theorem AlgebraicNumbersAlgebraMapCondition.lift (h : AlgebraicNumbersAlgebraMapCondition a φ G) (l : Lift p φ') {Y} (t : TotalDegreeValuationSubringCondition a φ φ' Y) : AlgebraicNumbersAlgebraMapCondition a φ' (Y * G) :=
  have f := (use FrobeniusLifts.starIdentity_3 e.lt.1 _ _ _ h.1 _ φ' (.id _) primrecEqAdd l).2 (Y * G) ⟨Y, nilCons t _ _, rfl⟩
  ⟨logInProof_31 m l f.1 fun _ => f.2.1 _, h.2.imp fun _ u => ⟨u.1, fun x k o c => (u.2 x k o c).lift m t⟩⟩
theorem AlgebraicNumbersAlgebraMapCondition.toPIdentity (h : AlgebraicNumbersAlgebraMapCondition a φ G) (h' : AlgebraicNumbersAlgebraMapCondition a φ G') : G = G' := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine xMemW m (((den m).detLog (adjoinMembership_2 m) n).detLog (adjoinMembership_2 m) n') fun x ⟨⟨⟨k, o⟩, c⟩, c'⟩ => ?_
  obtain ⟨Y, t, q⟩ := u x k o c
  obtain ⟨Y', t', q'⟩ := u' x k o c'
  exact (o.subgroupEquiv_2 m).1.1.1.mul_right_cancel (q.trans ((existsValuationBoundOut m e.pad t.1).unique t t' ▸ q'.symm))
variable (m' : b ∈ e.𝒜 M') (o : Over a b η g α)
include m' o
theorem xIdentity_2 : (∀ r, (p : a.R) ∣ η r → (p : b.R) ∣ r) ∧ (∀ ψ, Lift p ψ → ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ) ∧
    ∀ x x' : a.R →+* e.v.V, (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x :=
  have h := (use e.mor e.lt.2.1 _ _ _ _ _ η (valuationBound_17 m') flipCondition (coeffIffRange m') _ (valuationBound_17 m) flipCondition (coeffIffRange m) (matrixInProof_6 o).1 (matrixInProof_6 o).2.1 (matrixInProof_6 o).2.2).2
  ⟨h.1, h.2.1, fun x x' => h.2.2 _ x x' e.pad.2.toIsHausdorff⟩
variable (c : φ.comp η = η.comp ψ)
include c
theorem triImpl (h : distLeAdd (.span {(p : e.v.V)}) (e.σ'.comp x) (x.comp φ)) : ∃ Y Y', (elimInProof_6 a φ G x k ↔ G.map x * k = Y) ∧
    (elimInProof_6 b ψ Γ (x.comp η) (g.1.map x * k) ↔ (Γ.map η * g.1).map x * k = Y') ∧ Y' = (g.1.map φ).map x * Y := by
  obtain ⟨Y, t, u⟩ := existsValuationBoundOut m e.pad h
  have q : (x.comp φ).comp η = (x.comp η).comp ψ := congrArg x.comp c
  obtain ⟨Y', t', u'⟩ := existsValuationBoundOut m' e.pad (x := e.σ'.comp (x.comp η)) (x' := (x.comp η).comp ψ) (q ▸ fun f => h (η f))
  have n := (valuationBound_17 m).mulIdentity_154 Fact.out (pderivEqTotalDegree (e := e) e.pad) h t (valuationBound_17 m') (matrixInProof_6 o).2.2 (q ▸ t')
  have z : Γ.map (x.comp η) * (g.1.map x * k) = (Γ.map η * g.1).map x * k := by rw [Matrix.map_mul, mul_assoc]; rfl
  refine ⟨_, _, ⟨fun ⟨_, s, w⟩ => u _ s ▸ w, fun w => ⟨Y, t, w⟩⟩, ⟨fun ⟨_, s, w⟩ => z ▸ u' _ s ▸ w, fun w => ⟨Y', t', z ▸ w⟩⟩, ?_⟩
  rw [Matrix.map_mul, mul_assoc, ← mul_assoc Y', ← mul_assoc _ Y]
  exact congrArg (· * _) n
theorem elimInProof_6.transitionMapImpl (n : Γ.map η * g.1 = g.1.map φ * G) (h : elimInProof_6 a φ G x k) : elimInProof_6 b ψ Γ (x.comp η) (g.1.map x * k) := by
  obtain ⟨Y, _, s, t, rfl⟩ := triImpl m m' o c (G := G) (k := k) (Γ := Γ) h.choose_spec.1.1
  rw [t, n, Matrix.map_mul, mul_assoc, s.1 h]
theorem elimInProof_6.up (u : (subMemSubmodule a φ G).SubringLamCondition p e.H e.μ ⊤) (u' : (subMemSubmodule b ψ Γ).SubringLamCondition p e.H e.μ ⊤) (n : Γ.map η * g.1 = g.1.map φ * G)
    (h : elimInProof_6 b ψ Γ (x.comp η) (g.1.map x * k)) : elimInProof_6 a φ G x k := by
  obtain ⟨x', w, q⟩ := e.K.generalTypeAdjoin_2 u (pderivEqTotalDegree (e := e) e.pad) u' (matrixInProof_6 o).1 (matrixInProof_6 o).2.1 (matrixInProof_6 o).2.2 (x.comp φ) (e.σ'.comp (x.comp η))
    ((congrArg x.comp c : (x.comp φ).comp η = (x.comp η).comp ψ) ▸ negSubNegMem h.choose_spec.1.1)
  obtain rfl := (xIdentity_2 m m' o).2.2 _ _ (isOpenMemTarget u.pad.2 w) q
  obtain ⟨Y, _, s, t, rfl⟩ := triImpl m m' o c (G := G) (k := k) (Γ := Γ) (negSubNegMem w)
  rw [t, n, Matrix.map_mul, mul_assoc] at h
  exact s.2 ((aevalIdentity_7 (aevalIdentity_7 (matrixInProof_6 o).1 φ) x).1.1.mul_left_cancel h)
theorem AlgebraicNumbersAlgebraMapCondition.contDiffAtEqFderiv_2 (w : d.Coprime p) (v : DenEqvCondition D D d α) (h : AlgebraicNumbersAlgebraMapCondition a φ G) (h' : AlgebraicNumbersAlgebraMapCondition b ψ Γ) : Γ.map η * g.1 = g.1.map φ * G := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine xMemW m (((den m).detLog (adjoinMembership_2 m) n).detLog (adjoinMembership_2 m) (mt ((xIdentity_2 m m' o).1 r') n')) fun x ⟨⟨⟨k, z⟩, i⟩, i'⟩ => ?_
  obtain ⟨Y, _, s, t, rfl⟩ := triImpl m m' o c (G := G) (k := k) (Γ := Γ) (u x k z i).choose_spec.1.1
  refine (z.subgroupEquiv_2 m).1.1.1.mul_right_cancel ((t.1 (u' _ _ (z.map m m' w v o) i')).trans ?_)
  rw [Matrix.map_mul, mul_assoc, s.1 (u x k z i)]
omit o c m m' in
theorem wittVector_7 : Γ.map η * (1 : GL _ a.R).1 = (1 : GL _ a.R).1.map φ * G ↔ Γ.map η = G := by
  rw [Units.val_one, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
omit o in
theorem AlgebraicNumbersAlgebraMapCondition.pull (s : ReadCondition a b η) (l : Lift p φ) (h : AlgebraicNumbersAlgebraMapCondition b ψ Γ) : AlgebraicNumbersAlgebraMapCondition a φ (Γ.map η) := by
  have f := (use FrobeniusLifts.starIdentity_3 e.lt.1 _ _ _ h.1 _ φ η primrecEqAdd l).2 _ ((use e.can e.lt.2.2 _ _ _ h.1 _).2.1 φ η c.symm)
  have u : (subMemSubmodule a φ (Γ.map η)).SubringLamCondition p e.H e.μ ⊤ := logInProof_31 m l f.1 fun i => by
    simpa only [MvPowerSeriesLiftCondition, subMemSubmodule, RingHom.comp_apply, RingHom.id_apply, fun j => (s.1 j).1, fun j => (s.1 j).2] using f.2.1 (a.d i)
  obtain ⟨u', r, n, t⟩ := h
  exact ⟨u, η r, mt ((xIdentity_2 m m' s.2).1 r) n, fun x k z i =>
    (t _ _ (z.map m m' (Nat.coprime_one_left p) botLtIdentity s.2) i).up m m' s.2 c u u' (wittVector_7.2 rfl)⟩
end

variable (a φ) in
def polynomialInProof_2 : FlipCondition e.s.N a.R := Classical.epsilon (AlgebraicNumbersAlgebraMapCondition a φ)
theorem liftEqEval (ι : b.R ≃+* a.R) (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) : Lift p ψ := fun f => by
  have := idealBound_4 ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l (ι f)))
  rw [← h] at this
  simpa using this
theorem existsToRingHomApplySymmApply (ι : b.R ≃+* a.R) (φ : a.R →+* a.R) : ∃ ψ : b.R →+* b.R, ∀ f, ι (ψ f) = φ (ι f) :=
  ⟨ι.symm.toRingHom.comp (φ.comp ι.toRingHom), fun _ => ι.apply_symm_apply _⟩
variable (e) in
def matrixInProof_7 : Prop := ∀ a ∈ e.𝒜 3, ∀ φ, Lift p φ → ∃ G, AlgebraicNumbersAlgebraMapCondition a φ G
variable (ex : matrixInProof_7 e) (m : a ∈ e.𝒜 M)
include ex m
theorem isFractionRingRingEquivOfRingEquiv (l : Lift p φ) : AlgebraicNumbersAlgebraMapCondition a φ (polynomialInProof_2 a φ) := by
  obtain ⟨-, b, m', j, s⟩ := e.F.subMembership M a m
  obtain ⟨ψ, h⟩ := existsToRingHomApplySymmApply j φ
  obtain ⟨Γ, u⟩ := ex b m' ψ (liftEqEval j l h)
  exact Classical.epsilon_spec ⟨_, u.pull m m' (RingHom.ext fun f => (h f).symm) s l⟩
theorem differentiableAtEqToP (l : Lift p φ) (l' : Lift p φ') : ∃ Y, TotalDegreeValuationSubringCondition a φ φ' Y ∧ polynomialInProof_2 a φ' = Y * polynomialInProof_2 a φ :=
  (existsValuationBoundOut m primrecEqAdd (instNoIndexOfNat l l')).exists.imp fun _ t => ⟨t, (isFractionRingRingEquivOfRingEquiv ex m l').toPIdentity m ((isFractionRingRingEquivOfRingEquiv ex m l).lift m l' t)⟩
theorem contDiffAtEqFderiv_2 (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : DenEqvCondition D D d α) (o : Over a b η g α) (l : Lift p ψ) :
    ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ ∧ (polynomialInProof_2 b ψ).map η * g.1 = g.1.map φ * polynomialInProof_2 a φ :=
  ((xIdentity_2 m m' o).2.1 ψ l).imp fun _ h => ⟨h.1, h.2, (isFractionRingRingEquivOfRingEquiv ex m h.1).contDiffAtEqFderiv_2 m m' o h.2 w v (isFractionRingRingEquivOfRingEquiv ex m' l)⟩
omit ex in
theorem evalNeZero_7 : ∃ φ : a.R →+* a.R, Lift p φ := (e.idealEqLog p _ _ _ Fact.out (coeffIffRange m)).2.2.2.2.1
theorem elimInProof_6.memUniv (l : Lift p φ) (l' : Lift p φ') (h : elimInProof_6 a φ (polynomialInProof_2 a φ) x k) : elimInProof_6 a φ' (polynomialInProof_2 a φ') x k :=
  let ⟨_, t, q⟩ := differentiableAtEqToP ex m l l'; q ▸ h.lift m t
theorem submoduleInProof_28.idealSpan (h : submoduleInProof_28 a x k) (l : Lift p φ) : elimInProof_6 a φ (polynomialInProof_2 a φ) x k := by
  have i : IsAlgebraicInlIdentityCondition e fun a x k => ∀ φ, Lift p φ → elimInProof_6 a φ (polynomialInProof_2 a φ) x k := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun t ψ l => let ⟨φ, l', c, n⟩ := contDiffAtEqFderiv_2 ex m m' w v o l; (t φ l').transitionMapImpl m m' o c n, fun t φ' l' =>
      let ⟨ψ, l⟩ := evalNeZero_7 m'; let ⟨_, l'', c, n⟩ := contDiffAtEqFderiv_2 ex m m' w v o l
      ((t ψ l).up m m' o c (isFractionRingRingEquivOfRingEquiv ex m l'').1 (isFractionRingRingEquivOfRingEquiv ex m' l).1 n).memUniv ex m l'' l'⟩
  obtain ⟨-, r, n, u⟩ := isFractionRingRingEquivOfRingEquiv ex m l
  obtain ⟨x', ⟨k', o⟩, c⟩ := den m r n
  exact (iffInjectiveGIdentity i m h).2 ((iffInjectiveGIdentity i m o).1 fun _ l' => (u _ _ o c).memUniv ex m l l') φ l
theorem distIdentity_6 (f₀ : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ e.G₀ ∧ IsRegular e.G₀.det) (l : Lift p φ) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (polynomialInProof_2 a φ)) (h : submoduleInProof_28 a x k) :
    x.comp φ = e.σ'.comp x ∧ (polynomialInProof_2 a φ).map x * k = k.map e.σ' * e.G₀ := by
  obtain ⟨Y, t, q⟩ := h.idealSpan ex m l
  have u := h.subgroupEquiv_2 m
  have o := (isFractionRingRingEquivOfRingEquiv ex m l).1
  have := e.K.normLePadicAlgCl o (pderivEqTotalDegree (e := e) e.pad) t.1 (nilCons t _ _) (aIdentityAddMem (mulEqSubmodule (kerRange u.2 _) f₀.1)
    (det_mul _ e.G₀ ▸ (analyticAtGtDet (aevalIdentity_7 u.1 e.σ')).isRegular.mul f₀.2) (q ▸ mulEqSubmodule (kerRange f x) u.2))
  rw [← this] at t
  rw [(existsValuationBoundOut m e.pad t.1).unique t (nilCons (e.K.ackMembership o (pderivEqTotalDegree (e := e) e.pad) _) _ _), one_mul] at q
  exact ⟨this.symm, q⟩
omit ex m in
theorem isUnitIff {z w : a.R} {u : a.Rˣ} (h : (p : a.R) ∣ z - u * w) : IsUnit (x z) ↔ IsUnit (x w) := by
  obtain ⟨t, q⟩ := h
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← IsUnit.mul_iff.trans (and_iff_right (u.isUnit.map x)),
    ← IsLocalRing.residue_ne_zero_iff_isUnit, ← map_mul, eq_add_of_sub_eq q, map_add, map_add, map_mul x, map_mul, map_natCast x,
    (IsLocalRing.residue_eq_zero_iff _).2 (valuationIdentity_7 (e := e)), zero_mul, zero_add]
theorem isUnitIff_2 (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : DenEqvCondition D D d α) (o : Over a b η g α) (l : Lift p φ) (l' : Lift p ψ) :
    IsUnit (x (coeffEqSum e.H e.μ (polynomialInProof_2 a φ))) ↔ IsUnit (x (η (coeffEqSum e.H e.μ (polynomialInProof_2 b ψ)))) := by
  obtain ⟨φ', l₁, c, n⟩ := contDiffAtEqFderiv_2 ex m m' w v o l'
  obtain ⟨Y, t, q⟩ := differentiableAtEqToP ex m l₁ l
  have c1 := use e.can e.lt.2.2 _ _ _ (isFractionRingRingEquivOfRingEquiv ex m' l').1 a.R
  obtain ⟨-, _, u⟩ := c1.2.2.1 φ' η _ _ _ primrecEqAdd l₁ (c1.2.1 φ' η c.symm) (isFractionRingRingEquivOfRingEquiv ex m l₁).1.wn (matrixInProof_6 o).1 (matrixInProof_6 o).2.1 n
  obtain ⟨-, _, u'⟩ := (use e.can e.lt.2.2 _ _ _ (isFractionRingRingEquivOfRingEquiv ex m l₁).1 a.R).2.2.1 φ (.id _) _ _ 1 primrecEqAdd l ⟨Y, nilCons t _ _, q⟩
    (isFractionRingRingEquivOfRingEquiv ex m l).1.wn isUnitOneDiagonal oneApplyNeAckMembership (by rw [CommuteIsHomogeneousCondition, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]; rfl)
  exact (isUnitIff u').trans (isUnitIff u)
omit ex m in
theorem detIdentity_7 : (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det = coeffEqSum e.H e.μ G :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    change _ = 2 ↔ _
    omega) (G.submatrix (fun i : {i // e.H.wt i ⬝ᵥ e.μ = 1} => i.1) fun i => i.1)
theorem matrixPolynomial (l : Lift p φ) : matrixInProof_3.polynomialInProof_2 a φ (polynomialInProof_2 a φ) := by
  have o := (isFractionRingRingEquivOfRingEquiv ex m l).1
  obtain ⟨g, u, q⟩ := o.wn
  replace q : polynomialInProof_2 a φ = _ := q
  refine ⟨fun i => (e.hH.2.1 ▸ o.flat i :), fun z => ?_, u.1.1.unit, derivationSubmoduleEqSubalgebra (e := e) a.R ▸ q⟩
  rw [q, ← e.hH.2.1, mul_assoc, u.1.2, ← mul_assoc, ← smul_mul_assoc,
    (e.K.valuationLtOne _ _ a.tendstoGtCompletion (Ideal.mem_span_singleton_self _)).derivationSubmoduleIdentity_3, mulVec_mulVec, mul_assoc]
theorem aevalIdentity_6 (l : Lift p φ) (l' : Lift p φ') (q : (Fin e.s.m → ℕ) → a.R)
    (h : ∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) (k : ℕ) : ∀ᶠ n in Filter.atTop,
      ∃ Q : FlipCondition e.s.N a.R, polynomialInProof_2 a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (matrixInProof_3.supportMemIdeal a (matrixInProof_3.matrixNeNatAbs I)).map φ) * polynomialInProof_2 a φ =
        p ^ k • Q := by
  obtain ⟨Y, ⟨-, q', h', t⟩, w⟩ := differentiableAtEqToP ex m l l'
  obtain rfl : q = q' := funext fun I => (FrobeniusLifts.valuationBound_13 Fact.out (pderivEqTotalDegree (e := e) primrecEqAdd)).addIdentity_21
    (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _) ((h I).trans (h' I).symm)
  have j : supportMemIdeal e.H (subMemSubmodule a (.id _) 0) = matrixInProof_3.supportMemIdeal a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [supportMemIdeal, ih, e.hH.2.1]; rfl
  refine (t k).mono fun n s => ?_
  simp only [j, ChevalleyGroups.ForAllDataStdCondition, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at s
  choose Z z using s
  refine ⟨of Z * polynomialInProof_2 a φ, ?_⟩
  rw [w, ← sub_mul, ← smul_mul_assoc]
  exact congrArg (· * _) (Matrix.ext fun i j => (z i j).trans (by simp))
theorem overEqLift (l : Lift p φ) (o : a.subringInProof_3 x y E) (h : IsUnit (x (coeffEqSum e.H e.μ (polynomialInProof_2 a φ)))) : ∃ b ∈ e.𝒜 M, ∃ η c x' φ',
    Over b a η c 1 ∧ (∃ E', b.subringInProof_3 x' y E') ∧ RingHom.comp x' η = x ∧ Lift p φ' ∧ matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf (polynomialInProof_2 b φ') := by
  obtain ⟨b, m', η, s⟩ := e.F.loc M a m _ fun u => valuationIdentity_7 (isUnit_of_dvd_unit (map_natCast x p ▸ map_dvd x u) h)
  obtain ⟨x', rfl, -⟩ := s.2.2.2.2.2 _ x e.pad.2 h
  obtain ⟨ψ, l', -, n⟩ := contDiffAtEqFderiv_2 ex m' m (Nat.coprime_one_left p) botLtIdentity s.1.2 l
  obtain ⟨ψ', ⟨l₁, _, ⟨Y, t, rfl⟩, f⟩, -⟩ := (use e.can e.lt.2.2 _ _ _ (isFractionRingRingEquivOfRingEquiv ex m' l').1 a.R).2.2.2.2 (by
    have := s.2.1
    rw [coeffEqSum, RingHom.map_det] at this
    exact show IsUnit (coeffEqSum e.H e.μ (polynomialInProof_2 b ψ)) from wittVector_7.1 n ▸ this)
  exact ⟨b, m', η, 1, x', ψ', s.1.2, ⟨E, s.2.2.2.2.1 _ _ _ o⟩, rfl, l₁,
    zMembership.2 (((isFractionRingRingEquivOfRingEquiv ex m' l').lift m' l₁ (nilCons t _ _)).toPIdentity m' (isFractionRingRingEquivOfRingEquiv ex m' l₁) ▸ f)⟩
theorem topEqAlg {b : EtaleCoordinates e.v C e.s M} {c : EtaleCoordinates e.v C e.s 3} (m' : b ∈ e.𝒜 M) (m'' : c ∈ e.𝒜 3) (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R)
    (s : ReadCondition b c j.toRingHom) (s' : ReadCondition a c (j.trans ι).toRingHom) {ψ} (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) :
    (polynomialInProof_2 b ψ).map ι = polynomialInProof_2 a φ := by
  obtain ⟨χ, u⟩ := existsToRingHomApplySymmApply j ψ
  have l' := liftEqEval ι l h
  have t := isFractionRingRingEquivOfRingEquiv ex m'' (liftEqEval j l' u)
  rw [(isFractionRingRingEquivOfRingEquiv ex m' l').toPIdentity m' (t.pull m' m'' (RingHom.ext fun f => (u f).symm) s l'),
    (isFractionRingRingEquivOfRingEquiv ex m l).toPIdentity m (t.pull m m'' (RingHom.ext fun f => ((congrArg ι (u f)).trans (h _)).symm) s' l)]
  rfl

end PureShimura.FrobeniusDivisibility.N
