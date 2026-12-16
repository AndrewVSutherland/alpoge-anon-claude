import P.PadicFrobeniusMethod.FrobeniusLiftConnections.YA

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Dt K
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank submoduleAddSubmonoid MvPolynomialIsHomogeneousCondition_4 EtaleCoordinates)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P Q T : Pt e} {y y' : MatrixMvPolynomialCondition D.n ℝ} {α : FlipCondition D.n ℚ}
  {a a' η : FlipCondition D.n (expAevalIdentity p)} {c c' : EtaleCoordinates e.w C e.s 3} {h h' : FlipCondition e.s.N ℂ}
theorem coprimeMatrix (u : Eq P Q) : SubmoduleSubalgebraMonoConditionData P.y P.a Q.y Q.a := let ⟨d, c, α, a, b, b', _⟩ := u; ⟨d, α, c, a, b, b'⟩
theorem finitePlaceMaximalIdealInjEq (P : Pt e) (c : d.Coprime p) (u : DenEqvCondition D D d α) : Eq P ⟨algebraicIndependentEqZero α P.y, matrixInProof_10 p α * P.a, P.E * idealEqFinrank α⁻¹⟩ :=
  ⟨d, c, α, u, rfl, rfl, by rw [Matrix.mul_assoc, mulEqOne_15 u, Matrix.mul_one]⟩
theorem aevalIdentity_288 (u : SubmoduleSubalgebraMonoConditionData P.y P.a y a) : ∃ E, Eq P ⟨y, a, E⟩ := by
  obtain ⟨d, α, c, u, rfl, rfl⟩ := u
  exact ⟨_, finitePlaceMaximalIdealInjEq P c u⟩
theorem existsCoprimeOneLeftAdjoinIff (u : SubmoduleSubalgebraMonoConditionData y a P.y P.a) : ∃ E, Eq ⟨y, a, E⟩ P := let ⟨d, α, c, u, a, b⟩ := u; ⟨_, d, c, α, u, a, b, rfl⟩
theorem coprimeOneLeftAdjoinIff : Eq P P := ⟨1, Nat.coprime_one_left p, 1, botLtIdentity, (adjoinIff _).symm, by rw [matrixIdentity_22, one_mul],
  by rw [singleIdentity_4, Matrix.mul_one]⟩
theorem mulIdentityAdjoinIff (u : Eq P Q) : Eq Q P := by
  obtain ⟨d, c, α, u, a, b, b'⟩ := u
  exact ⟨d, c, α⁻¹, addIff u, by rw [a, ← mulIdentity_6, mulEqOne_2 u, adjoinIff], by rw [b, ← mul_assoc, matrixEqOne_8 u, one_mul],
    by rw [← b', Matrix.mul_assoc, mulEqOne_7 u, Matrix.mul_one]⟩
theorem mulLeftMulIdentity (u : Eq P Q) (u' : Eq Q T) : Eq P T := by
  obtain ⟨d, c, α, u, a, b, f⟩ := u
  obtain ⟨d', c', β, u', a', b', f'⟩ := u'
  exact ⟨_, c'.mul_left c, _, mulApplyOfRealAdd u' u, by rw [a', a, mulIdentity_6], by rw [b', b, matrixIdentity_17, mul_assoc],
    by rw [castEqMatrix, ← Matrix.mul_assoc, f', f]⟩
theorem mulAssocFinrankIdentity (u : Eq P Q) (η) : Eq (P.existsDetNatAbs η) (Q.existsDetNatAbs η) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, (congrArg (· * η) b).trans (mul_assoc _ _ _), f⟩
theorem finrankIdentity_5 (u : Eq P Q) (g) : Eq (P.finrankIdentity g) (Q.finrankIdentity g) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, b, (Matrix.mul_assoc _ _ _).trans (congrArg (_ * ·) f)⟩
theorem coprimeOneLeftCoprimeMatrix {γ : memPts D.n} (g : γ ∈ D.subMembership 3) (u : Q.y = arithmeticAction γ P.y) (v : Q.a = matrixInProof_10 p (algebraMapIffMul γ) * P.a) (w : Q.E * idealEqFinrank (algebraMapIffMul γ) = P.E) :
    Eq P Q := ⟨1, Nat.coprime_one_left p, _, subMembershipAddIff g, u.trans (arithmeticActionMulIdentity _ _).symm, v, w⟩
theorem coprimeMatrixIntegrableGt (u : Eq P Q) (o : P.SubringLamCondition) : Q.SubringLamCondition := ⟨(coprimeMatrix u).integrableGt o.1, (coprimeMatrix u).adjugateEqDet o.2⟩
theorem relativeInequalityAt {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (k : a ∈ existsSingle D p 3) (o : c.subringInProof_3 x y E) : RelativeInequalityAt P c x h :=
  ⟨m, coprimeMatrixIntegrableGt (mulIdentityAdjoinIff u) ⟨subringMatrix_2 o, k.1⟩, _, u, k, E, o, rfl⟩
theorem mulMemExistsSingle_2 {x} (u : RelativeInequalityAt P c x h) : ∃ y a E, Eq P ⟨y, a, h * E⟩ ∧ a ∈ existsSingle D p 3 ∧ c.subringInProof_3 x y E := by
  obtain ⟨-, -, ⟨y, a, F⟩, u, k, E, o, rfl⟩ := u
  exact ⟨y, a, E, u, k, o⟩
theorem relativeInequalityAtIff {x} (u : RelativeInequalityAt P c x h) (v : Eq P Q) : RelativeInequalityAt Q c x h :=
  let ⟨_, _, _, w, k, o⟩ := mulMemExistsSingle_2 u; relativeInequalityAt u.1 (mulLeftMulIdentity (mulIdentityAdjoinIff v) w) k o
theorem polynomialIdentityEqIdeal (u : SubmoduleSubalgebraMonoConditionData P.y P.a y a) (v : SubmoduleSubalgebraMonoConditionData Q.y Q.a y' a') (k : a ∈ existsSingle D p 3) (r : intermediateFieldFrame e y a y' a') : KillingFormToSubmoduleCondition P Q :=
  let ⟨_, u⟩ := aevalIdentity_288 u; let ⟨_, v⟩ := aevalIdentity_288 v; ⟨_, _, u, v, k, r⟩
theorem subIff_9 {R : Type} [CommRing R] {x x' : R →+* e.w.V} : (∀ f, e.v.ν (x' f - x f).1 < 1) ↔ rangeIoiDivisorsImage_2 x x' :=
  forall_congr' fun f => e.toLoc.valuationStrictBound_2.symm.trans (by rw [Valuation.map_sub_swap]; rfl)
variable (D p) in
def modularFormCard : Prop := ∀ a ∈ subgroupZMod D p, ∀ y, ∃ y' a', SubmoduleSubalgebraMonoConditionData y a y' a' ∧ a' ∈ existsSingle D p 3
theorem subringCover (g : ∀ a ∈ subgroupZMod D p, (∃ N, IsUnitMvPolynomialCondition N a) ∧ ∃ d α, Nat.Coprime d p ∧ DenEqvCondition D D d α ∧ (matrixInProof_10 p α)⁻¹ * a ∈ existsSingle D p 3) : modularFormCard D p :=
  fun a u _ => let ⟨d, _, c, v, w⟩ := (g a u).2; ⟨_, _, ⟨d, _, c, addIff v, rfl, rfl⟩, matrixIdentity_45 (p := p) v ▸ w⟩
theorem evalEqFderiv (i : MvPolynomialIsHomogeneousCondition_4 e.w C y) : ∃ c ∈ e.𝒜 3, ∃ x E, c.subringInProof_3 x y E := e.matrixInProof_50.cover 1 y (Nat.coprime_one_left p) i
variable (h3 : 3 < p)
include h3
theorem mulOneCoprimeMatrix (r : KillingFormToSubmoduleCondition P Q) (u : SubmoduleSubalgebraMonoConditionData P.y P.a y a) (v : SubmoduleSubalgebraMonoConditionData Q.y Q.a y' a') (k : a ∈ existsSingle D p 3) (k' : a' ∈ existsSingle D p 3) :
    intermediateFieldFrame e y a y' a' := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  exact intermediateFieldFrame.existsDetNatAbs h3 (η := 1) r j (by rw [mul_one]; exact (coprimeMatrix s).symm.trans u) (by rw [mul_one]; exact (coprimeMatrix t).symm.trans v) k k'
theorem powBoundCoprimeMatrix (r : KillingFormToSubmoduleCondition P Q) : KillingFormToSubmoduleCondition Q P := let ⟨_, _, s, t, j, r⟩ := r; ⟨_, _, t, s, intermediateFieldFrame.isNonarchimedeanFactorial h3 r j, intermediateFieldFrame.symm r⟩
theorem powBoundInProof_82 (r : KillingFormToSubmoduleCondition P Q) (r' : KillingFormToSubmoduleCondition Q T) : KillingFormToSubmoduleCondition P T := by
  obtain ⟨_, _, s, t, j, w⟩ := r'
  obtain ⟨_, _, s', -, j', -⟩ := id r
  exact ⟨_, _, s', t, j', (mulOneCoprimeMatrix h3 r (coprimeMatrix s') (coprimeMatrix s) j' j).trans w⟩
theorem coprimeMatrix_3 (n : modularFormCard D p) (r : KillingFormToSubmoduleCondition P Q) (g : η ∈ subgroupZMod D p) : KillingFormToSubmoduleCondition (P.existsDetNatAbs η) (Q.existsDetNatAbs η) := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  obtain ⟨_, _, u, k⟩ := n _ (mulMemSubgroupZMod j.1 g) P'.y
  obtain ⟨_, _, v, k'⟩ := n _ (mulMemSubgroupZMod (intermediateFieldFrame.isNonarchimedeanFactorial h3 r j).1 g) Q'.y
  exact polynomialIdentityEqIdeal (((coprimeMatrix s).existsDetNatAbs η).trans u) (((coprimeMatrix t).existsDetNatAbs η).trans v) k (intermediateFieldFrame.existsDetNatAbs h3 r j u v k k')
theorem existsRelativeInequalityAt_3 (n : modularFormCard D p) {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (g : a ∈ subgroupZMod D p) (o : c.subringInProof_3 x y E) :
    ∃ c' x' h', RelativeInequalityAt P c' x' h' := by
  obtain ⟨_, _, ⟨d, α, cd, v, rfl, rfl⟩, k⟩ := n a g y
  obtain ⟨c', m', x', E', o'⟩ := evalEqFderiv (e.valuationLePow d α y v (subringMatrix_2 o))
  obtain ⟨j, -, -, w⟩ := (yMembershipSubringMatrix h3 m m' cd v o o').symm
  exact ⟨c', x', h * j.map _, relativeInequalityAt m' (mulLeftMulIdentity u ⟨d, cd, α, v, rfl, rfl, by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w]⟩) k o'⟩
theorem existsRelativeInequalityAt_2 {x x'} (u : RelativeInequalityAt P c x h) (n : rangeIoiDivisorsImage_2 x x') (h') : ∃ Q, KillingFormToSubmoduleCondition P Q ∧ RelativeInequalityAt Q c x' h' := by
  obtain ⟨y, a, E, w, k, o⟩ := mulMemExistsSingle_2 u
  obtain ⟨y', E', o'⟩ := e.matrixInProof_50.all c u.1 x'
  obtain ⟨a', r⟩ := existsCoprimeTower h3 (aMemSpectrum o o' n) k
  exact ⟨⟨y', a', h' * E'⟩, polynomialIdentityEqIdeal (coprimeMatrix w) SubmoduleSubalgebraMonoConditionData.reflImpl k r, relativeInequalityAt u.1 coprimeOneLeftAdjoinIff (r.isNonarchimedeanFactorial h3 k) o'⟩
theorem existsXH {x x'} (u : RelativeInequalityAt P c x h) (r : KillingFormToSubmoduleCondition P Q) (v : RelativeInequalityAt Q c' x' h') : ∃ x'' h'', RelativeInequalityAt Q c x'' h'' ∧ rangeIoiDivisorsImage_2 x x'' := by
  obtain ⟨y, a, E, w, k, o⟩ := mulMemExistsSingle_2 u
  obtain ⟨y', a', E', w', k', o'⟩ := mulMemExistsSingle_2 v
  obtain ⟨γ, g, s, -⟩ := mulOneCoprimeMatrix h3 r (coprimeMatrix w) (coprimeMatrix w') k k' 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨x'', E'', finiteIndexInProof_20, n⟩ := existsSubring_2 (subringArithmeticAction g o) s
  obtain ⟨j, -, rfl⟩ := e.matrixInProof_50.withLpEqStar 3 3 c u.1 c' v.1 _ _ _ _ _ _ finiteIndexInProof_20 o'
  exact ⟨x'', h' * j, relativeInequalityAt u.1 (by rwa [Matrix.mul_assoc]) k' finiteIndexInProof_20, n⟩
theorem coprimeMatrix_2 {x} (u : RelativeInequalityAt P c x h) (r : KillingFormToSubmoduleCondition P Q) (v : RelativeInequalityAt Q c x h) : Eq P Q := by
  obtain ⟨y, a, E, w, k, o⟩ := mulMemExistsSingle_2 u
  obtain ⟨y', a', E', w', k', o'⟩ := mulMemExistsSingle_2 v
  obtain ⟨γ, g, rfl, rfl⟩ := ((c.fr _ _ _ o).2.2 _ _).1 o'
  refine mulLeftMulIdentity w (mulLeftMulIdentity (coprimeOneLeftCoprimeMatrix g rfl (aEqB_24 h3 fun M m c => ?_) ?_) (mulIdentityAdjoinIff w'))
  · obtain ⟨γ', g', s, t⟩ := mulOneCoprimeMatrix h3 r (coprimeMatrix w) (coprimeMatrix w') k k' M m c
    exact expSym_2 (isSymmInProof t) (expSym_7 (fun _ => existsSingleNormNonneg k) (powDvdIdeal e c g' g s))
  · rw [castInProof_4]; exact Matrix.mul_assoc _ _ _
theorem oneIdentity_163 (n : modularFormCard D p) (o : P.SubringLamCondition) (g : η ∈ existsSingle D p 3) (r : KillingFormToSubmoduleCondition P (P.existsDetNatAbs η)) : η = 1 := by
  obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
  refine aEqB_24 h3 fun M m c => ?_
  obtain ⟨γ, g', s, t⟩ := mulOneCoprimeMatrix h3 r u (u.existsDetNatAbs η) k (mulMemExistsSingle k g) M m c
  have := mulSubZeroLeOne (iffSubZeroCastOne.1 k.2.2) (expSym_2 (isSymmInProof t) (expSym_7 (fun _ => existsSingleNormNonneg k)
    (powDvdIdeal e c g' (one_mem _) (by rw [arithmeticActionEqEval]; exact s))))
  rwa [mulEqOne_14, matrixIdentity_22, one_mul, ← mul_assoc, mulEqOne_5 h3 k.1, one_mul] at this
omit h3
theorem existsValuationBoundElimBound (elimBound : SubringCountableCondition) (valuationEqMinpoly : CoprimeSubalgebraConditionCondition) (e : Loc p) {m : ℕ} {R : Type} [CommRing R] (t : Fin m → R) (pad : IsRegularIsAdicCompleteCondition p R)
    (etaleLam : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
      ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) (x : R →+* e.w.V) : ∃ x' : R →+* e.W, rangeIoiDivisorsImage_2 x (e.ι.comp x') := by
  obtain ⟨⟨-, hϖ, valuationBound⟩, finrankEqSubmodule, -, -, -, -, surjectiveMulVec, -⟩ := elimBound.2 p e
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have z : ∀ a b : e.w.V, IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ e.w.V.valuation (a - b : ℂ) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; rfl
  have s : Function.Surjective ρ := fun r => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨a, u⟩ := surjectiveMulVec r
    exact ⟨a, ((z _ _).2 (e.valuationStrictBound_2.2 u)).symm⟩
  have k : RingHom.ker ρ = Ideal.span {(p : e.W)} := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ s), valuationBound]
    exact congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))
  let ι := RingHom.quotientKerEquivOfSurjective s
  let ξ := ι.symm.toRingHom.comp ((IsLocalRing.residue _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (ξ (t i))
  obtain ⟨x', ⟨u, -⟩, -⟩ := valuationEqMinpoly p m R t pad etaleLam e.W _ (k ▸ finrankEqSubmodule.2) (k ▸ Ideal.mem_span_singleton_self _) ξ τ hτ
  exact ⟨x', fun f => (z _ _).1 (ι.symm_apply_eq.1 (RingHom.congr_fun u f).symm)⟩
omit [Fact p.Prime] in
theorem eNNRealLeMul (s : submoduleInProof_7) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
omit [Fact p.Prime] in
theorem subalgebraToSubring (e : Loc p) {c : ℕ} (l : c < p) : ChevalleyGroups.SubringLamCondition c e.w.V.toSubring := by
  have n : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c.factorial_ne_zero
  obtain ⟨a, b, u⟩ := Nat.isCoprime_iff_coprime.2 (e.v.hp.1.coprime_iff_not_dvd.2 fun t => l.not_ge (e.v.hp.1.dvd_factorial.1 t))
  refine ⟨_, (e.w.V.valuation_le_one_iff _).1 ?_, inv_mul_cancel₀ n⟩
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n), ← not_lt]
  intro t
  have i : ∀ (a : ℤ) (z : ℂ), e.w.V.valuation z < 1 → e.w.V.valuation (a * z) < 1 := fun a z w => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((e.w.V.valuation_le_one_iff _).2 (intCast_mem _ a)) zero_le' w
  have := Valuation.map_add_lt _ (i a _ e.w.lt) (i b _ t)
  rw [show (a * p + b * c.factorial : ℂ) = 1 by exact_mod_cast u, map_one] at this
  exact lt_irrefl _ this
theorem polynomialIdentity (grp : AddSubgroupMatrixCondition) (subringEqMul_4 : MatrixExistsSingleCondition) (elimBound : SubringCountableCondition) (valuationEqMinpoly : CoprimeSubalgebraConditionCondition) (subfieldNat : MatrixLiftCondition_2) (fb : MvPolynomialSubringCondition_2) (matrixEqSubmodule : ChevalleyGroups.ForAllDataValuationSubringCondition_2) : SubmoduleIsHomogeneousCondition := fun D C g selImpl => by
  obtain ⟨c1, -, grp⟩ := grp D C g selImpl
  obtain ⟨c2, -, subringEqMul_4⟩ := subringEqMul_4 D C g selImpl
  obtain ⟨c3Impl, -, subfieldNat⟩ := subfieldNat D C g selImpl
  obtain ⟨ofNatCond, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨ofNatCond_2, -, matrixEqSubmodule⟩ := matrixEqSubmodule _ _ g.H g.hH.1
  refine ⟨c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨submonoidInProof, G2, MvPolynomialIdealCondition, -⟩ := grp p e he (by omega)
  replace subringEqMul_4 := subringEqMul_4 p e he (by omega)
  replace subfieldNat := subfieldNat p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := subringCover MvPolynomialIdealCondition
  refine ⟨fun P o => ?_, fun P Q => ⟨mulIdentityAdjoinIff, fun r => ⟨powBoundCoprimeMatrix h3 r, fun T t => t.elim (powBoundInProof_82 h3 r) fun t => ?_,
    fun η => coprimeMatrix_3 h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => existsRelativeInequalityAt_2 h3 u (subIff_9.1 t),
      fun Q => coprimeMatrix_2 h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := evalEqFderiv (u.integrableGt o.1)
    obtain ⟨F, v⟩ := existsCoprimeOneLeftAdjoinIff (P := (⟨y, a, (1 : FlipCondition e.s.N ℂ) * E⟩ : Pt e)) u
    have t := relativeInequalityAt m v k w
    refine ⟨polynomialIdentityEqIdeal u u k (intermediateFieldFrame.reflImpl (u.integrableGt o.1)), ⟨F, c, x, t⟩, ?_, fun η => oneIdentity_163 h3 n o⟩
    obtain ⟨x', casesZero⟩ := existsValuationBoundElimBound elimBound valuationEqMinpoly e.toLoc c.t ⟨c.aevalMemSubmodule_2, c.tendstoGtCompletion⟩ c.etaleLam x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := existsRelativeInequalityAt_2 h3 t casesZero ((1 : FlipCondition e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := subfieldNat 3 c m
    obtain ⟨-, finrankEqSubmodule, -, natDegreeEqQ, -⟩ := elimBound.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul _) _ _ _ (ok φ l).1 _ e.toRingHomSubtype x' finrankEqSubmodule natDegreeEqQ
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((derivationSubmodule p e.H e.μ e.W * g).map e.W.subtype)⁻¹, polynomialIdentityEqIdeal (coprimeMatrix s :) (coprimeMatrix s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, derivationSubmodule, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, mulLeftMulIdentity (mulIdentityAdjoinIff t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := mulMemExistsSingle_2 u
    exact existsRelativeInequalityAt_3 h3 n u.1 (mulAssocFinrankIdentity w η) (mulMemSubgroupZMod k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := existsXH h3 u r v
    exact ⟨x'', h'', s, subIff_9.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := mulMemExistsSingle_2 u
  obtain ⟨y', a', E', w', k', o'⟩ := mulMemExistsSingle_2 v
  obtain ⟨d, cd, α, hk, (rfl : y' = algebraicIndependentEqZero α y), (rfl : a' = matrixInProof_10 p α * (a * η)), f⟩ := mulLeftMulIdentity (mulIdentityAdjoinIff (mulAssocFinrankIdentity w η)) w'
  obtain ⟨j, -, fl, t⟩ := yMembershipSubringMatrix h3 u.1 v.1 cd hk o o'
  have condInrFilterGt : ∀ k ∈ existsSingle D p 3, k ∈ e.subfieldOneMem := fun k u => ⟨1, 1, k, u, botLtIdentity, by rw [matrixIdentity_22, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [singleIdentity_4, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (submonoidInProof e.subfieldOneMem (.inl (.inr rfl))).2
  have s := (I _ (condInrFilterGt a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, withLpEqStar⟩ := (I _ (condInrFilterGt _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, mulEqOne_4 h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := withLpEqStar c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := subringEqMul_4 _ _ (mulApplyOfRealAdd (addIff hk₀) hk) (by rwa [matrixIdentity_17, f₀, ← mul_assoc, matrixEqOne_8 hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.matrixInProof_50.withLpEqStar 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (matrixEqSubmodule ⊤ ℂ e.w.V (subalgebraToSubring e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    gIdentity o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [gIdentity o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← castEqMatrix,
        ← mul_assoc, mulEqOne_3 hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)

end PureShimura.PadicFrobenius.A
