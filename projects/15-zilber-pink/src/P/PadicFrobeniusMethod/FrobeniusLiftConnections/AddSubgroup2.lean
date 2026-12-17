import P.PadicFrobeniusMethod.FrobeniusLiftConnections.PadIsAlgebraicNat2

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusDivisibility.N
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.PadicFrobenius.A PureShimura.PadicFrobenius.submoduleInProof_18
open matrixInProof_3 (valuationSubringInProof EtaleCoordinates DenEqvCondition algebraicIndependentEqZero idealEqFinrank isAlgebraicIff Over ReadCondition OverSpecOpensData)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : mvPolynomialInProof_2 C p} {d M : ℕ} {a b : EtaleCoordinates e.v C e.s 3} {α β : FlipCondition D.n ℚ}
  {x : a.R →+* e.v.V} {k : FlipCondition e.s.N e.v.V} {y y' : MatrixMvPolynomialCondition D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R}
  {G : FlipCondition e.s.N a.R}

variable (a) in
def IsAlgebraicCoeffCondition {B : Type} [CommRing B] (ι : a.R →+* B) (subringInProof_3 : (B →+* e.v.V) → MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℚ → Prop) (g : Fin (C.r 3) → B) (i : Fin (C.r 3))
    (f : Fin (C.r 3) → a.R) : Prop := ∀ (s : B →+* a.R) φ x y E, ∀ γ ∈ D.subMembership 3, s.comp ι = .id _ → Lift p φ → x (s (g i)) ≠ 0 →
  (∀ l, s (g l) = s (g i) * φ (f l)) → a.subringInProof_3 x y E → subringInProof_3 (x.comp s) y (e.δ * isAlgebraicIff γ.1) → matrixInProof_3.frameInProof e.v C (e.δ * isAlgebraicIff γ.1) y
variable (e) in
def addSubgroupInProof_2 : Prop := ∀ a ∈ e.𝒜 3, ∃ i f, ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B), ∃ subringInProof_3 g κ ε, OverSpecOpensData a i f ∧
  matrixInProof_3.EvalDistinctExpSymCondition a ι subringInProof_3 g κ ε i (submoduleInProof_11 e) ∧ matrixInProof_3.SubringCondition_8 a a ι subringInProof_3 g i f ∧ IsAlgebraicCoeffCondition a ι subringInProof_3 g i f
theorem zIdentity_40 {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsIntegrallyClosed R] {η : R →+* S} (j : Function.Injective η)
    {v z : S} (r : IsRegular v) (h : v ∈ η.range) (h' : v * z ∈ η.range) (i : η.IsIntegralElem z) : ∃ y, η y = z := by
  obtain ⟨v, rfl⟩ := h
  obtain ⟨w, q⟩ := h'
  obtain ⟨P, m, u⟩ := i
  have := j.nontrivial
  have i := IsFractionRing.injective R (FractionRing R)
  have n : algebraMap R (FractionRing R) v ≠ 0 := (map_ne_zero_iff _ i).2 fun t => r.ne_zero (t ▸ map_zero η)
  have s := Polynomial.scaleRoots_eval₂_mul (p := P) η z v
  rw [u, mul_zero, ← q, Polynomial.eval₂_at_apply, map_eq_zero_iff _ j] at s
  have t := Polynomial.scaleRoots_eval₂_mul (p := P) (algebraMap R (FractionRing R)) (algebraMap _ _ w / algebraMap _ _ v) v
  rw [mul_div_cancel₀ _ n, Polynomial.eval₂_at_apply, s, map_zero] at t
  obtain ⟨y, c⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨P, m, (mul_eq_zero.1 t.symm).resolve_left (pow_ne_zero _ n)⟩
  rw [eq_div_iff n, ← map_mul, mul_comm] at c
  exact ⟨y, r.left ((map_mul η _ _).symm.trans ((congrArg η (i c)).trans q))⟩
theorem elimInProof_107 (o : (subMemSubmodule a φ G).SubringLamCondition p e.H e.μ ⊤) (h : x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) : elimInProof_6 a φ G x k :=
  ⟨1, h.1 ▸ nilCons (e.K.ackMembership o (pderivEqTotalDegree (e := e) e.pad) _) _ _, h.2.trans (one_mul _).symm⟩
theorem elimIdentity_7 {g : FlipCondition e.s.N ℂ} : (∃ g' ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), derivationSubmodule p e.H e.μ ℂ * g = (p : ℂ) • g') ↔ g ∈ ChevalleyGroups.G e.H ⊤ ⊤ := by
  have n : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t : ∀ u, e.H.finrankEqSubmodule e.μ u ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ) := fun u =>
    Submonoid.mem_sup_left (Submonoid.subset_closure ⟨_, u, trivial, trivial, rfl⟩)
  have q : derivationSubmodule p e.H e.μ ℂ = (p : ℂ) • e.H.finrankEqSubmodule e.μ (Units.mk0 _ n)⁻¹ := by
    rw [SubgroupZModCondition.SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (submoduleInProof_18.eNNRealLeMul e.tosubmoduleInProof_7 i)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ n]
    simp [div_eq_mul_inv]
  rw [q, smul_mul_assoc]
  refine ⟨fun ⟨g', u, w⟩ => ?_, fun h => ⟨_, mul_mem (t _) h, rfl⟩⟩
  have := mul_mem (t (Units.mk0 _ n)) u
  rwa [← smul_right_injective _ n w, ← mul_assoc, show e.H.finrankEqSubmodule e.μ (Units.mk0 _ n) * e.H.finrankEqSubmodule e.μ (Units.mk0 _ n)⁻¹ = 1 from
    (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun i => by
      rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, _root_.one_zpow, Units.val_one])), one_mul] at this
variable (t : CardSubMembershipCondition e) (cr : addSubgroupInProof_2 e)
include t cr
theorem existsElimAlgebraicIndependent : matrixInProof_7 e := fun a m φ l => by
  obtain ⟨i, f, B, _, ι, subringInProof_3, g, κ, ε, co, arithmeticActionIdentity_3, cg, -⟩ := cr a m
  obtain ⟨b, m', h, η, ψ, Γ, n, lc, -, o, -, u, a1, a2⟩ := algIdentity t m co arithmeticActionIdentity_3 cg
  obtain ⟨G, φ', o', l', c, Y, w, q⟩ := (use t.ext.1 t.ext.2 _ _ _ (subMemSubmodule a φ 0) _ η (valuationBound_17 m) flipCondition (coeffIffRange m) h o
    ⟨primrecEqAdd, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩ lc.1.1).2 a1 a2 φ l
  refine ⟨G, o', h, n, fun x k ⟨d, α, c₁, c₂, E, c₃, c₄⟩ v => ?_⟩
  obtain ⟨x', rfl, -⟩ := lc.2.2.2.2.2 _ x e.pad.2 v
  simpa using ((elimInProof_107 o (u x' k ⟨d, α, c₁, c₂, E, lc.2.2.2.2.1 _ _ _ c₃, c₄⟩)).lift m' (nilCons w _ _)).transitionMapImpl m' m lc.1.2 c (wittVector_7.2 q)
theorem algebraMapIdentity : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ e.G₀ ∧ ∀ M, ∀ a ∈ e.𝒜 M, ∀ x k, submoduleInProof_28 a x k → ∀ φ, Lift p φ → IsUnit (x (coeffEqSum e.H e.μ (polynomialInProof_2 a φ))) := by
  have ex := existsElimAlgebraicIndependent t cr
  obtain ⟨i, f, B, _, ι, subringInProof_3, g, κ, ε, co, arithmeticActionIdentity_3, cg, -⟩ := cr _ e.hSubringMembership.1
  obtain ⟨b, m', h, η, ψ, Γ, -, lc, -, o, fl, u, -⟩ := algIdentity t e.hSubringMembership.1 co arithmeticActionIdentity_3 cg
  obtain ⟨x, ⟨k, z⟩, -⟩ := den m' 1 (adjoinMembership_2 m').not_dvd_one
  have v := z.subgroupEquiv_2 m'
  have i : IsAlgebraicInlIdentityCondition e fun a x _ => ∀ φ, Lift p φ → IsUnit (x (coeffEqSum e.H e.μ (polynomialInProof_2 a φ))) := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun s ψ l => (evalNeZero_7 m).elim fun φ l' => (isUnitIff_2 ex m m' w v o l' l).1 (s φ l'),
      fun s φ l => (evalNeZero_7 m').elim fun ψ l' => (isUnitIff_2 ex m m' w v o l l').2 (s ψ l')⟩
  refine ⟨?_, fun M a m x' k' w => (iffInjectiveGIdentity i m w).2 ((iffInjectiveGIdentity i e.hSubringMembership.1 (z.map m' e.hSubringMembership.1 (Nat.coprime_one_left p) botLtIdentity lc.1.2)).1
    fun φ l => (isUnitIff_2 ex m' e.hSubringMembership.1 (Nat.coprime_one_left p) botLtIdentity lc.1.2 o.pad.2 l).1 (IsUnit.map x ?_))⟩
  · rw [← nonsing_inv_mul_cancel_left _ e.G₀ (analyticAtGtDet (aevalIdentity_7 v.1 e.σ')), ← (u x k z).2]
    exact mulEqSubmodule (insertDistinct (kerRange v.2 _) (analyticAtGtDet (aevalIdentity_7 v.1 e.σ'))) (mulEqSubmodule (kerRange fl x) v.2)
  · rw [(isFractionRingRingEquivOfRingEquiv ex m' o.pad.2).toPIdentity m' ⟨o, 1, (adjoinMembership_2 m').not_dvd_one, fun x k z _ => elimInProof_107 o (u x k z)⟩]
    exact (use e.can e.lt.2.2 _ _ _ o b.R).2.2.2.1 fl
variable (m : a ∈ e.𝒜 3) (l : Lift p φ)
include m l
theorem valuationIdentity (fl : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (polynomialInProof_2 a φ)) (h : a.subringInProof_3 x y E) :
    ∃ γ ∈ D.subMembership 3, matrixInProof_3.frameInProof e.v C (e.δ * isAlgebraicIff γ.1) y ∧ matrixInProof_3.ChartFrameTransition a a p φ (polynomialInProof_2 a φ) (e.δ * isAlgebraicIff γ.1) x y := by
  have ex := existsElimAlgebraicIndependent t cr
  obtain ⟨i, f, B, _, ι, subringInProof_3, g, κ, ε, co, arithmeticActionIdentity_3, cg, algebraMapIdentity_5⟩ := cr a m
  obtain ⟨b, m', r, η, ψ, Γ, -, lc, ⟨s, ε', n, u, w, s1, s2, ⟨v, v1, v2, v3⟩, s4Impl, c1⟩, o, -, z, -⟩ := algIdentity t m co arithmeticActionIdentity_3 cg
  have c : ψ.comp η = η.comp φ := RingHom.ext fun r => (den m').eq e.pad.1 valuationIdentity_7 primrecEqAdd fun x ⟨k, q⟩ =>
    (DFunLike.congr_fun (z x k q).1 _).trans (DFunLike.congr_fun (distIdentity_6 ex m ⟨(algebraMapIdentity t cr).1, t.weierstrassPIdentity.1⟩ l fl
      (q.map m' m (Nat.coprime_one_left p) botLtIdentity lc.1.2)).1 r).symm
  obtain rfl := ((isFractionRingRingEquivOfRingEquiv ex m l).pull m' m c lc.1 o.pad.2).toPIdentity m' ⟨o, 1, (adjoinMembership_2 m').not_dvd_one, fun x k q _ => elimInProof_107 o (z x k q)⟩
  obtain ⟨-, zilberPinkConjectureEqToL, isIntegrallyClosedMvPolynomial, -, -, hInlIdentity_10⟩ := e.idealEqLog p _ _ _ Fact.out (coeffIffRange m)
  have ijImpl := (hInlIdentity_10 _ η _ ⟨primrecEqAdd, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have c' : ∀ r, ψ (η r) = η (φ r) := DFunLike.congr_fun c
  rw [(sup_eq_left (a := η.range)).2 (Subring.closure_le.2 (Set.range_subset_iff.2 fun l => ⟨_, (c' (f l)).symm⟩))] at v1 v3
  choose s₀ hs using fun z => zIdentity_40 ijImpl v2 v1 (v3 z) (s1 ▸ (arithmeticActionIdentity_3.1.to_isIntegral z).map s)
  obtain ⟨s₀, rfl⟩ : ∃ s₀ : B →+* a.R, η.comp s₀ = s := ⟨⟨⟨⟨s₀, ijImpl (by simp [hs])⟩, fun _ _ => ijImpl (by simp [hs])⟩, ijImpl (by simp [hs]),
    fun _ _ => ijImpl (by simp [hs])⟩, RingHom.ext hs⟩
  replace s1 : s₀.comp ι = .id _ := RingHom.ext fun r => ijImpl (DFunLike.congr_fun s1 r)
  replace s2 : ∀ l, s₀ (g l) = s₀ (g i) * φ (f l) := fun l => ijImpl ((s2 l).trans (by rw [map_mul, c']; rfl))
  have h' : a.subringInProof_3 ((x.comp s₀).comp ι) y E := (congrArg x.comp s1).symm ▸ h
  obtain ⟨_, ⟨γ, g1, γ', g2, rfl⟩, -, q⟩ := reprIdentity_4 arithmeticActionIdentity_3 h'
  replace q := q _ (inv_mem g2)
  rw [← mul_assoc, ← show algebraMapIffMul _ = _ * isAlgebraicIff _ from mulIdentity_35 _ γ', inv_mul_cancel, mulEqOne_14, one_mul] at q
  obtain ⟨s', j⟩ := evalIffAeval arithmeticActionIdentity_3 q
  obtain ⟨E', h₂⟩ := existsSubring_3 (ψ := x.comp φ) (s := s' * x (s₀ (g i))) co m ((t.hh ⟨γ, g1, 1, one_mem _,
    ((congrArg (· * _) mulEqOne_14).trans (one_mul _)).symm⟩).1.2.1.2 y (subringMatrix_2 h).choose_spec.1) fun l => (j l).trans (by
      rw [RingHom.comp_apply, s2 l, map_mul, MulMemClass.coe_mul, mul_assoc]; rfl)
  refine ⟨γ, g1, algebraMapIdentity_5 s₀ φ x y E γ g1 s1 l (totalDegreeEqAeval co arithmeticActionIdentity_3 q h₂).1 s2 h q, E, E', h, h₂, smul_right_injective _
    (pow_ne_zero ε' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)) ?_⟩
  refine (smul_comm _ _ _).trans ?_
  simp only [c1 _ _ _ _ _ _ q h' h₂, ← Matrix.smul_mul]
  refine congrArg (· * E) (Matrix.ext fun i j => ?_)
  have : p * ∑ k, s₀ (u k) * φ (w k i j) = p ^ ε' * polynomialInProof_2 a φ i j := ijImpl (by simpa [Matrix.sum_apply, c'] using congrFun₂ s4Impl i j)
  simpa [Matrix.sum_apply] using congrArg (e.v.V.subtype.comp x) this
theorem mvPolynomialDistinct_4 (ofRealIdentity_13 : SubMembershipFrameCondition) (fderivEqAdd : artinLSeriesFilter D e.δ) (fl : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (polynomialInProof_2 a φ)) (c : d.Coprime p) (u : DenEqvCondition D D d α) (h : a.subringInProof_3 x (algebraicIndependentEqZero α e.c) E) :
    ∃ γ ∈ D.subMembership 3, ∃ β', DenEqvCondition D D d β' ∧ e.δ * isAlgebraicIff γ.1 * α = β' * e.δ ∧ matrixInProof_3.ChartFrameTransition a a p φ (polynomialInProof_2 a φ) (e.δ * isAlgebraicIff γ.1) x (algebraicIndependentEqZero α e.c) := by
  obtain ⟨k, o⟩ := subalgebraConditionGt m c u h
  have o' : submoduleInProof_28 a x k := ⟨d, α, c, u, o⟩
  obtain ⟨α', β, a1, a2, a3, a4Impl, E₁, E', o₁, o₂, q⟩ := t.fixedFieldMemIcc a m x d α k c u o
  obtain ⟨r1, r2⟩ := distIdentity_6 (existsElimAlgebraicIndependent t cr) m ⟨(algebraMapIdentity t cr).1, t.weierstrassPIdentity.1⟩ l fl o'
  obtain ⟨γ, g, -, E₂, E₂', curInProof, hVariableChangeA, q'⟩ := valuationIdentity t cr m l fl h
  obtain ⟨γ₂, g₂, -, rfl⟩ := ((a.fr _ _ _ (r1 ▸ o₂)).2.2 _ _).1 hVariableChangeA
  rw [← r2, mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet (o'.subgroupEquiv_2 m).1), toPIdentity m o₁ curInProof, ← castInProof_4, Matrix.mul_assoc, ← castEqMatrix] at q
  have tm : ∀ {α β}, artinLSeriesFilter D α → artinLSeriesFilter D β → artinLSeriesFilter D (α * β) := fun s s' z w => by rw [← mulVec_mulVec, s' z w, s z w]
  have := (ofRealIdentity_13 D C).2 _ _ _ _ _ _ _ (a.fr _ _ _ hVariableChangeA).2.1 (mulApplyOfRealAdd (subMembershipAddIff g₂) a4Impl.1) (t.hh ⟨γ, g, 1, one_mem _,
    ((congrArg (· * _) mulEqOne_14).trans (one_mul _)).symm⟩).1 (tm ((ofRealIdentity_13 D C).1 _ g₂) a3) (tm fderivEqAdd ((ofRealIdentity_13 D C).1 _ g))
    (smul_right_injective _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0) (q.trans q'.symm))
  exact ⟨γ, g, algebraMapIffMul γ₂ * α', one_mul d ▸ mulApplyOfRealAdd (subMembershipAddIff g₂) a1, by rw [← this, mul_assoc, a2, mul_assoc], E₂, E₂', curInProof, hVariableChangeA, q'⟩
theorem fromColsGt_2 (ind : BallAlgebraicIndependentCondition) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k') g,
    IsRegularIsAdicCompleteCondition p R → Lie.IsUnitCondition e.H.L g → g.map x ∈ ChevalleyGroups.G e.H ⊤ ⊤ → g.map x' ∈ ChevalleyGroups.G e.H ⊤ ⊤) :
    ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), comapIffValuation e ((polynomialInProof_2 a φ).map x) = (p : ℂ) • g := by
  have ex := existsElimAlgebraicIndependent t cr
  obtain ⟨g, u, q⟩ := (isFractionRingRingEquivOfRingEquiv ex m l).1.wn
  have z : ∀ x : a.R →+* e.v.V, comapIffValuation e ((polynomialInProof_2 a φ).map x) = derivationSubmodule p e.H e.μ ℂ * g.map (e.v.V.subtype.comp x) := fun x =>
    (congrArg (Matrix.map · (e.v.V.subtype.comp x)) q).trans (Matrix.map_mul.trans (by rw [derivationSubmoduleIdentity]))
  obtain ⟨x', ⟨k, o⟩, -⟩ := den m 1 (adjoinMembership_2 m).not_dvd_one
  have := (e.idealEqLog p _ _ _ Fact.out (coeffIffRange m)).2.1
  refine z x ▸ elimIdentity_7.2 (inc _ _ _ (e.v.V.subtype.comp x') _ g primrecEqAdd u.1 (elimIdentity_7.1 (z x' ▸ ?_)))
  obtain ⟨Y, w, s⟩ := o.idealSpan ex m l
  have v := (valuationBound_17 m).subalgebraIdeal Fact.out (pderivEqTotalDegree (e := e) e.pad) w.1 w
  have y := inc _ _ _ (IsLocalRing.residue _) e.v.V.subtype Y e.pad v.1.1 (by
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 ((congrArg _ (map_one (IsLocalRing.residue _).mapMatrix).symm).trans ((map_sub (RingHom.mapMatrix _) Y 1).symm.trans ?_))) (one_mem _)
    exact Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 fun n => valuationIdentity_7 (isUnit_of_dvd_unit (v.2 i j) n))
  have r := analyticAtGtDet (o.subgroupEquiv_2 m).1
  obtain ⟨d, α, c, u, o⟩ := o
  obtain ⟨-, β, -, -, -, a4Impl, E, E', o₁, o₂, q⟩ := t.fixedFieldMemIcc a m x' d α k c u o
  obtain ⟨g₁, i₁, rfl⟩ := e.F.withLpEqStar _ _ a m a m _ _ _ _ _ _ o₁ o₂
  obtain ⟨g₂, i₂, q₂⟩ := ind D _ _ e.H p 1 β _ E e.hH.2.1.symm e.hH.1 Fact.out e.K.hp.2 ((pow_one p).symm ▸ a4Impl.1) a4Impl.2.1
    (a.fr _ _ _ o₁).2.1
  rw [Matrix.mul_assoc, show E * idealEqFinrank β = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  refine ⟨_, mul_mem y (mul_mem i₁ i₂), ?_⟩
  rw [← mul_smul_comm, gIdentity o₁ q, ← mul_nonsing_inv_cancel_right k ((polynomialInProof_2 a φ).map x') r, s, mul_assoc Y, map_mul]
  rfl
omit m l
theorem valuationBound_3 (ofRealIdentity_13 : SubMembershipFrameCondition) (fderivEqAdd : artinLSeriesFilter D e.δ) (ind : BallAlgebraicIndependentCondition) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k']
    (x : R →+* k) (x' : R →+* k') g, IsRegularIsAdicCompleteCondition p R → Lie.IsUnitCondition e.H.L g → g.map x ∈ ChevalleyGroups.G e.H ⊤ ⊤ → g.map x' ∈ ChevalleyGroups.G e.H ⊤ ⊤) :
    matrixInProof_3.BoundMaxOfFnData e.v C e.s e.H e.𝒜 polynomialInProof_2 e.c e.δ :=
  have ex := existsElimAlgebraicIndependent t cr
  { matrixPolynomial := fun _ _ m _ => matrixPolynomial ex m
    iso := fun _ _ m _ m' _ m'' ι j s s' _ _ => topEqAlg ex m m' m'' ι j s s'
    nat := fun _ _ _ m _ m' _ _ _ _ w v o _ => contDiffAtEqFderiv_2 ex m m' w v o
    ord := fun _ m _ l f _ _ _ => valuationIdentity t cr m l (zMembership.1 f)
    can := fun _ _ m _ _ _ _ l o h => overEqLift ex m l o (detIdentity_7 (e := e) ▸ h)
    aevalIdentity_6 := fun _ _ m _ _ => aevalIdentity_6 ex m
    hs := fun _ _ m φ _ _ _ _ l c u o => (subalgebraConditionGt m c u o).elim fun _ z => detIdentity_7 (e := e) ▸ (algebraMapIdentity t cr).2 _ _ m _ _ ⟨_, _, c, u, z⟩ φ l
    mvPolynomialDistinct_4 := fun _ m _ _ _ _ _ l f => mvPolynomialDistinct_4 t cr m l ofRealIdentity_13 fderivEqAdd (zMembership.1 f)
    inr := fun M a m φ x l => by
      obtain ⟨-, b, m', j, s⟩ := e.F.subMembership M a m
      obtain ⟨ψ, h⟩ := existsToRingHomApplySymmApply j φ
      have l' := liftEqEval j l h
      change ∃ g ∈ _, comapIffValuation e ((polynomialInProof_2 a φ).map x) = _
      rw [(isFractionRingRingEquivOfRingEquiv ex m l).toPIdentity m ((isFractionRingRingEquivOfRingEquiv ex m' l').pull m m' (RingHom.ext fun f => (h f).symm) s l)]
      exact fromColsGt_2 t cr m' l' (x := x.comp j.toRingHom) ind inc }

end PureShimura.FrobeniusDivisibility.N
