import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ValuationEqMinpoly
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubmoduleSystem

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.submoduleInProof_18
open Matrix FrobeniusMatrices Filter
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l m m' p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : HasDerivAtCondition n m R} {a' : HasDerivAtCondition n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : FlipCondition n A} {π : A}

theorem subSelfZeroMem (x : R →+* A) : distLeAdd I x x := fun _ => (sub_self (x _)).symm ▸ I.zero_mem
theorem negSubNegMem (h : distLeAdd I x x') : distLeAdd I x' x := fun f => neg_sub (x' f) _ ▸ I.neg_mem (h f)
theorem matrixInProof_85 (h : distLeAdd I x x') (k : distLeAdd I x' x'') : distLeAdd I x x'' := fun f => sub_add_sub_cancel (x'' f) (x' f) _ ▸ I.add_mem (k f) (h f)
theorem impMono_3 (h : PrimrecPrimrecRelCondition H a I x x' Y) (m : distLeAdd J x x') {k : ℕ} (e : I ^ k ≤ J) : PrimrecPrimrecRelCondition H a J x x' Y :=
  ⟨m, h.2.imp fun _ c => ⟨c.1, fun j => (c.2 (k * j)).mono fun _ c i i' => Ideal.pow_right_mono e j (pow_mul I k j ▸ c i i')⟩⟩
theorem idealSpan_5 {J : Ideal B} (τ : A →+* B) (h : PrimrecPrimrecRelCondition H a I x x' Y) (e : I.map τ ≤ J) : PrimrecPrimrecRelCondition H a J (τ.comp x) (τ.comp x') (Y.map τ) := by
  obtain ⟨h, q, c, d⟩ := h
  refine ⟨fun f => e (map_sub τ (x' f) _ ▸ Ideal.mem_map_of_mem τ (h f) :), τ ∘ q, fun K => by simpa using congrArg τ (c K),
    fun k => (d k).mono fun N c i j => ?_⟩
  have := Ideal.pow_right_mono e k (Ideal.map_pow τ I k ▸ Ideal.mem_map_of_mem τ (c i j))
  simpa [Matrix.sum_apply] using this
theorem idealBound_4 (τ : A →+* B) : (Ideal.span {(p : A)}).map τ ≤ Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
theorem nilCons (h : PrimrecPrimrecRelCondition H a I x x' Y) (φ G) : PrimrecPrimrecRelCondition H ⟨a.t, a.d, a.A, φ, G⟩ I x x' Y := by
  have : supportMemIdeal H ⟨a.t, a.d, a.A, φ, G⟩ = supportMemIdeal H a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [supportMemIdeal, ih]
  unfold PrimrecPrimrecRelCondition
  rw [this]
  exact h
theorem isAdicCompleteInProof_2 (h : IsAdicComplete J A) (l : J ≤ I) {k : ℕ} (e : I ^ k ≤ J) : IsAdicComplete I A := by
  have e' : ∀ j, I ^ ((k + 1) * j) ≤ J ^ j := fun j => pow_mul I _ j ▸ Ideal.pow_right_mono
    ((Ideal.pow_le_pow_right k.le_succ).trans e) j
  have : IsHausdorff I A := ⟨fun x c => h.haus x fun j => (c _).mono (Submodule.smul_mono_left (e' j))⟩
  have : IsPrecomplete I A := ⟨fun f c => (h.prec (f := fun j => f ((k + 1) * j)) fun u =>
    (c (Nat.mul_le_mul_left _ u)).mono (Submodule.smul_mono_left (e' _))).imp fun L u j =>
      (c (Nat.le_mul_of_pos_left j k.succ_pos)).trans ((u j).mono (Submodule.smul_mono_left (Ideal.pow_right_mono l j)))⟩
  constructor
theorem isHausdorff (h : IsAdicComplete I A) {z : A} (e : ∀ k, z ∈ I ^ k) : z = 0 := h.haus z fun k => by simpa [SModEq.zero] using e k
theorem matrixBound_22 (h : IsAdicComplete I A) {z : A} (e : z - 1 ∈ I) : IsUnit z := by
  simpa using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I e) 1
theorem factorialLeOfLtSucc (hp : p.Prime) (r : IsRegular (p : A)) (r' : IsRegular π) (h : IsAdicComplete I A) (m : (p : A) ∈ I) (m' : π ∈ I)
    (e : ∀ j v, (p - 1) * v ≤ j → ∃ c ∈ I ^ ((j + 1) / 2), π ^ j = p ^ v * c) : RangeIsAlgClosedCondition p I π := by
  have : ∀ j, ∃ q ∈ I ^ ((j + 1) / 2), (j + 1).factorial • q = π ^ j := fun j => by
    have := Fact.mk hp
    obtain ⟨c, c1, c2⟩ := e j _ (Nat.le_of_lt_succ (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p j.succ_ne_zero))
    obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (Nat.coprime_ordCompl hp (Nat.factorial_ne_zero (j + 1)))).intCast (R := A)
    obtain ⟨u, hu⟩ := (isUnit_of_mul_isUnit_right (matrixBound_22 h (z := t * _) (by
      rw [← st, sub_add_cancel_right, Int.cast_natCast]; exact I.neg_mem (I.mul_mem_left s m)))).exists_right_inv
    refine ⟨u * c, Ideal.mul_mem_left _ u c1, ?_⟩
    rw [c2, nsmul_eq_mul, ← Nat.factorization_def _ hp]
    nth_rw 1 [← Nat.ordProj_mul_ordCompl_eq_self (j + 1).factorial p]
    rw [Int.cast_natCast] at hu
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc _ u, hu, one_mul]
  choose q h1 h2 using this
  exact ⟨r, r', h, m, m', q, h2, fun j => Ideal.pow_le_self (by omega) (h1 _), fun k => eventually_atTop.2 ⟨2 * k, fun j e =>
    Ideal.pow_le_pow_right (by omega) (h1 j)⟩⟩
theorem factorialMemIdeal (hp : p.Prime) (h3 : 3 < p) (h : IsRegularIsAdicCompleteCondition p A) : RangeIsAlgClosedCondition p (Ideal.span {(p : A)}) p :=
  have m := Ideal.mem_span_singleton_self (p : A)
  factorialLeOfLtSucc hp h.1 h.1 h.2 m m fun j v e => have : 2 * v ≤ j := (Nat.mul_le_mul_right v (by omega)).trans e
    ⟨p ^ (j - v), Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow m _), by rw [← pow_add, Nat.add_sub_cancel' (by omega)]⟩
theorem idealSpan_17 {φ : R →+* R} {ψ : A →+* A} (h : Lift p φ) (k : Lift p ψ) : distLeAdd (Ideal.span {(p : A)}) (x.comp φ) (ψ.comp x) := fun f => by
  have := sub_mem (k (x f)) (idealBound_4 x (Ideal.mem_map_of_mem x (h f)))
  rwa [map_sub, map_pow, sub_sub_sub_cancel_right] at this
theorem arrGt (o : a.SubringLamCondition p H μ Λ) (m : (p : A) ∈ I) (h : distLeAdd I x x') {k : ℕ} (e : I ^ k ≤ Ideal.span {π ^ 2})
    (d : ∀ i, π ∣ x' (a.t i) - x (a.t i)) (f : R) : π ^ 2 ∣ x' f - (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i))) := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ 2})
  let y : R →+* A ⧸ Ideal.span {π ^ 2} :=
    { toFun f := q (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i)))
      map_one' := by simp
      map_zero' := by simp
      map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' f g := (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by
        convert sq π ▸ mul_dvd_mul (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i f)))
          (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i g))) using 1
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring))).symm }
  have c : ∀ z ∈ I, q z ∈ I.map q := fun _ => Ideal.mem_map_of_mem q
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun ((o.etaleLam _ (I.map q) (isAdicCompleteInProof_2 (J := ⊥) (k := k)
    inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (e.trans Ideal.mk_ker.ge)))
    (map_natCast q p ▸ c _ m) (q.comp x) (fun i => q (x' (a.t i))) fun i => c _ (h _)).unique (y₁ := q.comp x') (y₂ := y)
      ⟨fun f => c _ (h f), fun _ => rfl⟩ ⟨fun f => c (x f + _ - x f) (by
        rw [add_sub_cancel_left]; exact I.sum_mem fun i _ => I.mul_mem_left _ (h _)), fun j => congrArg q (by simp [o.dt])⟩) f))

variable (p H μ Λ) in
structure submoduleSubmonoidEnd : Prop where
  hp : p.Prime ∧ 3 < p
  valuationLtOne : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TwoFamGenSymData H μ A
  ty : ∀ m (R : Type) [CommRing R] (a : HasDerivAtCondition n m R), a.SubringLamCondition p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x x', RangeIsAlgClosedCondition p I π →
    distLeAdd (Ideal.span {π}) x x' → (∃! Y, PrimrecPrimrecRelCondition H a I x x' Y) ∧ ∀ Y, PrimrecPrimrecRelCondition H a I x x' Y → DerivationSubmoduleDiagonalCondition H Λ Y ∧ ChevalleyGroups.ForAllDataStdCondition (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', DerivationSubmoduleDiagonalCondition H Λ Y' ∧ Y * derivationSubmodule p H μ A = derivationSubmodule p H μ A * Y') ∧
    ∀ x'' Y', distLeAdd (Ideal.span {π}) x' x'' → PrimrecPrimrecRelCondition H a I x' x'' Y' → PrimrecPrimrecRelCondition H a I x x'' (Y' * Y)
  nat : ∀ m (R : Type) [CommRing R] (a : HasDerivAtCondition n m R), a.SubringLamCondition p H μ Λ → ∀ (A : Type) [CommRing A] m' (R' : Type) [CommRing R']
    (a' : HasDerivAtCondition _ m' R') Λ' (η : R' →+* R) Γ, a'.SubringLamCondition p H μ Λ' → (∀ i, MvPowerSeriesLiftCondition H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y',
    RangeIsAlgClosedCondition p I π → distLeAdd (Ideal.span {π}) x x' → PrimrecPrimrecRelCondition H a I x x' Y → PrimrecPrimrecRelCondition H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
  idealIdentity : ∀ m (R : Type) [CommRing R] (a : HasDerivAtCondition n m R), a.SubringLamCondition p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x, RangeIsAlgClosedCondition p I π →
    (∀ Z, SubmoduleCondition H μ Λ Z → ∃! x', distLeAdd (Ideal.span {π}) x x' ∧ ∃ Y, PrimrecPrimrecRelCondition H a I x x' Y ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * ex H (π • Z))) ∧
    ∀ g : FlipCondition _ A, DerivationSubmoduleDiagonalCondition H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) → ∃! Z, SubmoduleCondition H μ Λ Z ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g * ex H (π • Z))
theorem subfieldInProof_5 (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) : CharZeroLieRingCondition fun p _ _ H μ Λ _ => submoduleSubmonoidEnd p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := algebIdentity s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨c3Impl, -, h3⟩ := idealIdentity n l H s
  exact ⟨c0 + c1 + c2 + c3Impl, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩

theorem oneApplyNeAckMembership : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (1 : FlipCondition n A) := fun _ _ h => one_apply_ne fun e => h.ne (by rw [e])
variable (K : submoduleSubmonoidEnd p H μ Λ) (o : a.SubringLamCondition p H μ Λ) (d : RangeIsAlgClosedCondition p I π)
include K o d
theorem submoduleSubmonoidEnd.ackMembership (x : R →+* A) : PrimrecPrimrecRelCondition H a I x x 1 := by
  obtain ⟨⟨Y, h, u⟩, c⟩ := K.ty _ _ a o A I π x x d (subSelfZeroMem x)
  rwa [(c Y h).1.1.1.mul_right_cancel ((u _ ((c Y h).2.2.2 x Y (subSelfZeroMem x) h)).trans (one_mul Y).symm)] at h
theorem submoduleSubmonoidEnd.normLePadicAlgCl (m : distLeAdd (Ideal.span {π}) x x') (h : PrimrecPrimrecRelCondition H a I x x' Y) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ Y) : x = x' := by
  have := (K.idealIdentity _ _ a o A I π x d).1 0 fun i e => (e rfl).elim
  rw [smul_zero, show ex H (0 : MatrixMvPolynomialCondition n A) = 1 by simp [ex, L.valueEqZero]] at this
  simp only [mul_one] at this
  exact this.unique ⟨subSelfZeroMem x, 1, K.ackMembership o d x, oneApplyNeAckMembership⟩ ⟨m, Y, h, f⟩
theorem submoduleSubmonoidEnd.generalTypeAdjoin_2 {η : R' →+* R} {Γ : FlipCondition n R} (o' : a'.SubringLamCondition p H μ Λ) (u : DerivationSubmoduleDiagonalCondition H Λ Γ) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ Γ)
    (fl : ∀ i, MvPowerSeriesLiftCondition H a a' (a.d i) (RingHom.id R) η Γ) (x : R →+* A) (y : R' →+* A) (m : distLeAdd (Ideal.span {π}) (x.comp η) y) :
    ∃ x', distLeAdd (Ideal.span {π}) x x' ∧ x'.comp η = y := by
  obtain ⟨⟨Y, h, -⟩, c⟩ := K.ty _ _ a' o' A I π _ y d m
  obtain ⟨c1, c2, -, c3Impl⟩ := c Y h
  have u' := addMemIsUnitNonsingInvIff c1 (aevalIdentity_7 u x)
  obtain ⟨Z, ⟨z1Impl, z2Impl⟩, -⟩ := (K.idealIdentity _ _ a o A I π x d).2 _ u' fun i j e => by
    rw [← sub_add_cancel Y 1, add_mul, one_mul, Matrix.add_apply, kerRange f x i j e, add_zero, mul_apply]
    exact Finset.dvd_sum fun k _ => (Ideal.mem_span_singleton.1 (c2 i k)).mul_right _
  obtain ⟨x', ⟨m', Y₁, h₁, f₁⟩, -⟩ := (K.idealIdentity _ _ a o A I π x d).1 Z z1Impl
  have prodEqMul : distLeAdd _ y (x'.comp η) := matrixInProof_85 (negSubNegMem m) fun f => m' (η f)
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ a' o' A I π _ _ d prodEqMul
  refine ⟨x', m', (K.normLePadicAlgCl o' d prodEqMul t (aIdentityAddMem z2Impl (analyticAtGtDet (addMemIsUnitNonsingInvIff u' ((K.valuationLtOne A I d.2.2.1 d.2.2.2.1).submoduleIsUnitIffIsUnitDet fun i e =>
    z1Impl i (right_ne_zero_of_mul e)))).isRegular ?_)).symm⟩
  rw [← mul_assoc, ← mul_assoc, K.nat _ _ a o A _ _ a' Λ η Γ o' fl I π x x' _ _ d m' h₁ (c3Impl _ T prodEqMul t), mul_assoc]
  exact mulEqSubmodule (kerRange f x') f₁
omit K o d in
theorem generalTypeAdjoin_2 : SubalgebraDerivationCondition_4 := fun _ _ ty nat idealIdentity n l H s => (subfieldInProof_5 ty nat idealIdentity n l H s).imp fun _ h => ⟨h.1,
  fun Λ p μ hp c w _ _ _ _ o _ _ _ _ _ _ _ _ o' u f fl _ _ x y d => (h.2 Λ p μ hp c w).generalTypeAdjoin_2 o d o' u f fl x y⟩

omit K o d
theorem eNNRealLeMul (s : submoduleInProof_7) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem mulAssocMulVecMulVec (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) {g : FlipCondition n A}
    (h : ∀ v, (p : A) • (derivationSubmodule p H μ A * g * ad H.L A v) = ad H.L A ((derivationSubmodule p H μ A * g) *ᵥ v) * (derivationSubmodule p H μ A * g)) : L.MvPolynomialIsHomogeneousCondition H.L g := fun v => by
  refine gIdentity_3 (H := H) (μ := μ) r (gIdentity_2 r ?_)
  rw [← mul_assoc, h, ← mulVec_mulVec, ← mul_assoc, derivationSubmodule, ← matrixMembership (μ := μ) (fun i => (p : A) * p ^ (1 - H.wt i ⬝ᵥ μ).toNat) _ _ fun q i j e => by
    have := abs_le.1 (w q); have := abs_le.1 (w i); have := abs_le.1 (w j)
    rw [← pow_succ', ← pow_add]; congr 1; omega, ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← diagonal_smul]
  rfl
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] (e : padicAlgCl D C p) {M : ℕ} {c : matrixInProof_3.EtaleCoordinates e.w C e.s M}
theorem phiReplace (h : c ∈ e.𝒜 M) {φ} (f : matrixInProof_3.Lift c φ) : (e.subMemSubmodule c φ).SubringLamCondition p e.H e.μ ⊤ := by
  obtain ⟨f1, f2, g, f3Impl⟩ := (e.matrixInProof_50.phi M c h).2.2 φ f
  have w := e.hH.2.2
  replace f3Impl : e.Φ c φ = derivationSubmodule p e.H e.μ c.R * g := f3Impl.trans (congrArg (diagonal · * _) (funext fun i => congrArg _ (by
    have := w i; omega)))
  refine ⟨⟨⟨c.aevalMemSubmodule_2, c.tendstoGtCompletion⟩, f⟩, fun B _ I spanBoundSubmodule m x τ t => (existsUnique_congr fun y => and_congr_left' (show
    (Ideal.Quotient.mk I).comp y = _ ↔ distLeAdd I x y from DFunLike.ext_iff.trans (forall_congr' fun r => Ideal.Quotient.eq))).1 (EqLiftRingHomFactorPowTheory.valuationEqMinpoly p _ _ c.t ⟨c.aevalMemSubmodule_2, c.tendstoGtCompletion⟩ c.etaleLam B I spanBoundSubmodule m ((Ideal.Quotient.mk I).comp x) τ
      fun i => Ideal.Quotient.eq.2 (t i)), c.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ c.evalEqZero_7,
    ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => ?_), c.flipCondition⟩, e.hH.2.1 ▸ f1, g, ⟨⟨g.isUnit, mulAssocMulVecMulVec (eNNRealLeMul e.tosubmoduleInProof_7) c.aevalMemSubmodule_2 ?_⟩,
      fun _ _ _ => trivial⟩, f3Impl⟩
  · have := w i
    rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
    change _ = 0 ↔ _
    omega
  · rw [← f3Impl, e.hH.2.1]
    exact f2
theorem existsMatrixLift (h : c ∈ e.𝒜 M) : ∃ φ, matrixInProof_3.Lift c φ := by
  have := (e.matrixInProof_50.phi M c h).1
  have m := Ideal.mem_span_singleton_self (p : c.R)
  have : CharP (c.R ⧸ Ideal.span {(p : c.R)}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
  exact (EqLiftRingHomFactorPowTheory.valuationEqMinpoly p _ _ c.t ⟨c.aevalMemSubmodule_2, c.tendstoGtCompletion⟩ c.etaleLam _ _ c.tendstoGtCompletion m ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => c.t i ^ p)
    fun i => rfl).exists.imp fun φ h f => Ideal.Quotient.eq.1 (DFunLike.congr_fun h.1 f)
theorem phiReplacePad (K : submoduleSubmonoidEnd p e.H e.μ ⊤) (h : c ∈ e.𝒜 M) {φ φ'} (f : matrixInProof_3.Lift c φ) (f' : matrixInProof_3.Lift c φ') {ψ : A →+* A} {x G} (d : IsRegularIsAdicCompleteCondition p A)
    (k : Lift p ψ) (b : repEqZero p e.H (e.subMemSubmodule c φ) ψ x G) : repEqZero p e.H (e.subMemSubmodule c φ') ψ x G := by
  obtain ⟨Y, y, rfl⟩ := b
  have o := phiReplace e h f
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ _ o _ _ _ φ φ' (factorialMemIdeal K.hp.1 K.hp.2 o.pad.1) fun r =>
    sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (f' r) (f r)
  have j : supportMemIdeal e.H (e.subMemSubmodule c φ) = matrixInProof_3.supportMemIdeal c := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [supportMemIdeal, ih, e.hH.2.1]; rfl
  have z' : e.Φ c φ' = Z * e.Φ c φ := sub_eq_zero.1 (Matrix.ext fun i i' => isHausdorff c.tendstoGtCompletion fun k => by
    obtain ⟨-, q, q1Impl, q2Impl⟩ := z
    obtain ⟨N, ⟨Q, n1⟩, n2Impl⟩ := ((e.matrixInProof_50.aevalIdentity_6 M c h φ φ' f f' q q1Impl k).and (q2Impl k)).exists
    rw [j] at n2Impl
    rw [← sub_sub_sub_cancel_right _ _ (_ * e.Φ c φ), n1, ← sub_mul, Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow,
      mul_apply]
    exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k))
      (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (n2Impl i l)))
  have d' := factorialMemIdeal K.hp.1 K.hp.2 d
  have m := idealSpan_17 (x := x) f' k
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d' m
  have inlEqPow := idealSpan_5 x z (idealBound_4 x)
  exact ⟨T, nilCons t _ _, by
    rw [(K.ty _ _ _ o _ _ _ _ _ d' y.1).1.unique y (((K.ty _ _ _ o _ _ _ _ _ d' inlEqPow.1).2 _ inlEqPow).2.2.2 _ T m t), mul_assoc,
      ← Matrix.map_mul]
    exact congrArg (T * Matrix.map · x) z'.symm⟩
omit e in
theorem subfieldNat (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) : MatrixLiftCondition_2 := fun D C g _ => (subfieldInProof_5 ty nat idealIdentity _ _ g.H g.hH.1).imp fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨existsMatrixLift e m, fun φ f => ⟨phiReplace e m f, fun φ' f' A _ ψ x G => phiReplacePad e (h.2 ⊤ p _ Fact.out c (eNNRealLeMul e.tosubmoduleInProof_7)) m f f'⟩⟩⟩

end PureShimura.PadicFrobenius.submoduleInProof_18
