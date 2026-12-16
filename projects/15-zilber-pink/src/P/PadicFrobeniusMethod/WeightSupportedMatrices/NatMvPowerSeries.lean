import P.PadicFrobeniusMethod.WeightSupportedMatrices.DualNumberTrivSqZeroExt
import P.PadicFrobeniusMethod.WeightSupportedMatrices.Trans
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.T
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices submoduleInProof_18 K A MvPowerSeries
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates)
open SubgroupZModCondition (subringInProof SubfieldWittVectorCondition isAlgebraicIff)

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d M M' B : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P Q Q' : Pt e} {y y' : MatrixMvPolynomialCondition D.n ℝ} {F F' : subringInProof_4 e}
  {a a' k k' : FlipCondition D.n (expAevalIdentity p)} {α : FlipCondition D.n ℚ} {c c' : EtaleCoordinates e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : FlipCondition e.s.N ℂ}
  {j Y : FlipCondition e.s.N e.w.V} {Z : MatrixMvPolynomialCondition e.s.N e.w.V} {z : MatrixMvPolynomialCondition e.s.N ℂ}
theorem addIffPosOfMulPosLeft {i : ℕ} (u : DenEqvCondition D D (d * p ^ i) α) (cd : d.Coprime p) (m : matrixInProof_10 p α ∈ existsSingle D p 3) : DenEqvCondition D D (p ^ i) α := by
  have k : ∀ α : FlipCondition D.n ℚ, (∃ A, isAlgebraicIff A = ((d * p ^ i : ℕ) : ℚ) • α) → (∀ q, PosLinMonLinData q 1 (matrixInProof_10 p α)) → ∃ A, isAlgebraicIff A = ((p ^ i : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ t => isIntegralIffPolynomial.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · have e' : (p ^ i : ℕ) * α a b = Rat.divInt (A a b) d := by
          rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast left_ne_zero_of_mul u.1.ne'), mul_comm, Int.cast_natCast, ← mul_assoc,
            ← Nat.cast_mul]
          exact (congrFun₂ e a b).symm
        exact pl.ne_one (Nat.eq_one_of_dvd_coprimes cd (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
      · exact denDivisibility (q := ⟨⟨l, pl⟩, z⟩) (t _ a b) (by simpa only [Rat.den_natCast, one_mul] using ld.trans (Rat.mul_den_dvd _ _))
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := addIff_2.1 u
  exact addIff_2.2 ⟨pow_pos mvPolynomialIsHomogeneous.pos i, h1, h2, h3, k α h4 fun _ => existsSingleNormNonneg m, k _ h5 fun q => matrixIdentity_45 (p := p) u ▸ iffSubZeroCastOne.1 m.2.2 q⟩
theorem kMemSubmonoid (l : 3 ∣ M) (m : a ∈ existsSingle D p M) : a ∈ existsSingle D p 3 := ⟨m.1, monoOneDivisibility l m.2.1, m.2.2⟩
theorem arithmeticActionEqPow_2 {v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p} {n : ℕ} {f γ} (l : 3 ∣ M) (u : SubfieldWittVectorCondition C v M n f) (g : γ ∈ D.subMembership M) (m : y ∈ D.X) (i) :
    f (arithmeticAction γ y) / C.θ 3 (arithmeticAction γ y) i ^ n = f y / C.θ 3 y i ^ n := by
  obtain ⟨s, s0, t⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y m _ (arithmeticActionMulIdentity γ y ▸ (subMembershipAddIff g).2.1.2 y m)).2 ⟨γ, subMembershipLePow l g, rfl⟩
  rw [u.2.2 γ g y m s t, t, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
section
variable (h3 : 3 < p)
include h3
theorem existsSingleIff (u : a ∈ existsSingle D p M) (u' : a' ∈ existsSingle D p M) (m : k ∈ existsSingle D p 3) (m' : k' ∈ existsSingle D p 3) {b} (i : b ∈ existsSingle D p 3)
    (t : SubfieldCoprimeCondition M (b * (a * k)) (a' * k')) : SubfieldCoprimeCondition M b (k' * k⁻¹) := by
  have := expSym_7 (iffSubZeroCastOne.1 m.2.2) (expSym_2 (isSymmInProof (mulSubZeroLeOne (fun _ => existsSingleNormNonneg i) (expSym_7 (fun _ => existsSingleNormNonneg m) u.2.1)))
    (expSym_2 t (expSym_7 (fun _ => existsSingleNormNonneg m') u'.2.1)))
  rwa [one_mul, one_mul, mul_assoc, mulEqOne_4 h3 m.1, mul_one] at this
theorem subMembershipIff_4 (L : subringInProof p M) (r : subsemiringMvPolynomial M k P y F) : subsemiringMvPolynomial M k P y' F' ↔ ∃ γ ∈ D.subMembership M, y' = arithmeticAction γ y ∧ F' * idealEqFinrank (algebraMapIffMul γ) = F := by
  obtain ⟨m, a, u, w⟩ := r
  refine ⟨fun ⟨_, a', u', w'⟩ => ?_, fun ⟨γ, g, s, t⟩ => ?_⟩
  · obtain ⟨d, cd, α, hk, t1, (t2 : a' * k = _ * (a * k)), t3Impl⟩ := mulLeftMulIdentity (mulIdentityAdjoinIff w) w'
    have i := bMemExistsSingle h3 (mulMemExistsSingle (kMemSubmonoid L.2.1 u) m) (t2 ▸ mulMemExistsSingle (kMemSubmonoid L.2.1 u') m)
    obtain ⟨γ, g, rfl⟩ := ratLog hk cd L.1 L.2.2 ⟨i.1, mulEqOne_4 h3 m.1 ▸ existsSingleIff h3 u u' m m i (t2 ▸ expSym_3), i.2.2⟩
    exact ⟨γ, g, t1.trans (arithmeticActionMulIdentity _ _), t3Impl⟩
  · have i := kMemExistsSingle h3 (matrixMembership_2 (subMembershipLePow L.2.1 g))
    exact ⟨m, _, mulMemExistsSingle ⟨i.1, matrixInProof_200 g mvPolynomialIsHomogeneous, i.2.2⟩ u, mulLeftMulIdentity w (coprimeOneLeftCoprimeMatrix (subMembershipLePow L.2.1 g) s (mul_assoc _ _ _) t)⟩
theorem existsMatrix_30 (L : subringInProof p M) (r : subsemiringMvPolynomial M k P y F) (s : KillingFormToSubmoduleCondition P Q) (m0 : 0 < M') (matrixInProof_8 : M'.Coprime p) (l : M ∣ 3 * M') :
    ∃ y' F', subsemiringMvPolynomial M k Q y' F' ∧ matrixInProof_3.submoduleAddSubmonoid e.w C (3 * M') 0 y' y := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨Q', -, t, -, i, -⟩ := powBoundCoprimeMatrix h3 s
  obtain ⟨γ, g, sp, cg⟩ := mulOneCoprimeMatrix h3 (powBoundCoprimeMatrix h3 s) (coprimeMatrix t) (coprimeMatrix w) i (mulMemExistsSingle (kMemSubmonoid L.2.1 u) m) M' m0 matrixInProof_8
  have i' := mulMemExistsSingle (mulMemExistsSingle (kMemExistsSingle h3 (matrixMembership_2 g)) i) (existsSingleMembership h3 m)
  have q : matrixInProof_10 p (algebraMapIffMul γ) * Q'.a * k⁻¹ * k = matrixInProof_10 p (algebraMapIffMul γ) * Q'.a := by rw [mul_assoc, mulEqOne_5 h3 m.1, mul_one]
  have v := finitePlaceMaximalIdealInjEq Q' (Nat.coprime_one_left p) (subMembershipAddIff g)
  rw [← q, arithmeticActionMulIdentity] at v
  exact ⟨_, _, ⟨m, _, ⟨i'.1, mulEqOne_4 h3 m.1 ▸ existsSingleIff h3 oneMemExistsSingle u m m i' (by rw [one_mul, q]; exact monoOneDivisibility l cg), i'.2.2⟩,
    mulLeftMulIdentity t v⟩, sp⟩
theorem existsExistsMatrixDvdMulLeft (L : subringInProof p M) (r : subsemiringMvPolynomial M k P y F) (s : KillingFormToSubmoduleCondition P Q) : ∃ y' F', subsemiringMvPolynomial M k Q y' F' :=
  (existsMatrix_30 h3 L r s L.1 L.2.2 (dvd_mul_left _ _)).imp fun _ a => a.imp fun _ a => a.1
theorem mulIdentity_733 {i : ℕ} (l : 3 ∣ M) (r : subsemiringMvPolynomial M k P y F) (v : SubgroupEquivSubmoduleCondition (p ^ i) P Q) (r' : subsemiringMvPolynomial M k' Q y' F') :
    ∃ α ∈ HsImpl D i M (k' * k⁻¹), y' = algebraicIndependentEqZero α y ∧ F' * idealEqFinrank α = F := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨m', a', u', d', c', β', k3, (t1 : y' = _), (t2 : a' * k' = _), (t3Impl : F' * _ = _)⟩ := r'
  obtain ⟨d, c, β, k1Impl, (s1 : _ = algebraicIndependentEqZero β y), (s2 : _ = _ * (a * k)), (s3Impl : _ = F)⟩ := mulIdentityAdjoinIff w
  obtain ⟨α, k2Impl, r1, r2, addBound⟩ := v
  have q : matrixInProof_10 p (β' * α * β) * (a * k) = a' * k' := by rw [t2, r2, s2, matrixIdentity_17, matrixIdentity_17, mul_assoc, mul_assoc]
  have i := bMemExistsSingle h3 (mulMemExistsSingle (kMemSubmonoid l u) m) (q ▸ mulMemExistsSingle (kMemSubmonoid l u') m')
  exact ⟨β' * α * β, ⟨addIffPosOfMulPosLeft (mul_right_comm d' _ d ▸ mulApplyOfRealAdd (mulApplyOfRealAdd k3 k2Impl) k1Impl) (c'.mul_left c) i, existsSingleIff h3 u u' m m' i (q ▸ expSym_3)⟩,
    by rw [mulIdentity_6, mulIdentity_6, t1, r1, s1], by rw [castEqMatrix, castEqMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, t3Impl, addBound, s3Impl]⟩
theorem subringEqMul_5 (l : 3 ∣ M) (r : subsemiringMvPolynomial M k P y F) (u : RelativeInequalityAt P c x h) : ∃ F₀, c.subringInProof_3 x y F₀ ∧ F = h * F₀ := by
  obtain ⟨m, a, v, w⟩ := r
  obtain ⟨y₀, a₀, F₀, w', v', o⟩ := mulMemExistsSingle_2 u
  obtain ⟨γ, g, rfl, t⟩ := (subMembershipIff_4 h3 (k := 1) ⟨three_pos, dvd_rfl, c3Impl h3⟩ ⟨oneMemExistsSingle, _, mulMemExistsSingle (kMemSubmonoid l v) m, by rwa [mul_one]⟩).1
    ⟨oneMemExistsSingle, _, v', by rw [mul_one]; exact w'⟩
  exact ⟨_, subringInProof_75 g o, by rw [← t, Matrix.mul_assoc]⟩
end

variable (e) in
abbrev morGt (Z : MatrixMvPolynomialCondition e.s.N e.w.V) : MatrixMvPolynomialCondition e.s.N ℂ := e.w.V.subtype ∘ Z
theorem matrixIff_9 {s : submoduleInProof_7} {F : frameInProof s D} {z} : matrixInProof_9 s (ex s.H (-z) * F) 0 y ↔ matrixInProof_9 s F z y := by rw [matrixInProof_9, neg_zero, TwoFamGenSymData.oneIdentity, Matrix.one_mul, matrixInProof_9]
theorem matrixInProof_502 (lx : MatrixLieCondition_2) {s : submoduleInProof_7} {F : frameInProof s D} {q : FlipCondition s.s.N ℂ} (h : matrixInProof_9 s F 0 y) (a : Lie.IsUnitCondition s.H.L q) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q) :
    matrixInProof_9 s (q * F) 0 y := (lx D _ _ _ h).2.1 q a f
theorem mulIdentity_384 (lx : MatrixLieCondition_2) {s : submoduleInProof_7} {F F' : frameInProof s D} (h : matrixInProof_9 s F 0 y) (h' : matrixInProof_9 s F' 0 y) : ∃ q : FlipCondition s.s.N ℂ, AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q ∧ F' = q * F :=
  ((lx D _ _ _ h).2.2.1 F' h').imp fun _ a => a.2
theorem matrixInProof_451 (o : c.subringInProof_3 x y F) : matrixInProof_9 e.tosubmoduleInProof_7 F 0 y :=
  ⟨yMembership_3 (subringMatrix_2 o), by rw [neg_zero, TwoFamGenSymData.oneIdentity, Matrix.one_mul]; exact (c.fr _ _ _ o).2.1⟩
theorem matrixIff_21 (lx : MatrixLieCondition_2) (u : RelativeInequalityAt P c x h) (q : g * h = κ) (t : Lie.IsUnitCondition e.H.L κ) : matrixInProof_9 e.tosubmoduleInProof_7 (g * P.E) 0 P.y ↔ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ κ := by
  obtain ⟨y, a, F, w, -, o⟩ := mulMemExistsSingle_2 u
  refine ⟨fun s => ?_, fun f => ?_⟩
  · obtain ⟨d, -, α, hk, (rfl : y = _), -, (r : h * F * _ = _)⟩ := w
    obtain ⟨κ', f, v⟩ := mulIdentity_384 lx (F' := κ * F) (matrixInProof_451 o) ((lx D _ _ _ s).2.2.2.1 d α _ hk (by
      rw [← q, ← r, Matrix.mul_assoc g, Matrix.mul_assoc g]))
    rwa [gIdentity o v]
  · obtain ⟨d, -, α, hk, (s : _ = algebraicIndependentEqZero α y), -, (r : _ = h * F)⟩ := mulIdentityAdjoinIff w
    exact s ▸ (lx D _ _ _ (matrixInProof_502 lx (matrixInProof_451 o) t f)).2.2.2.1 d α _ hk (by rw [Matrix.mul_assoc, r, ← q, Matrix.mul_assoc])
theorem iffSubtypeKerRange : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (comapIffValuation e j) ↔ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ j := ⟨fun f a b l => Subtype.ext (f a b l), fun f => kerRange f _⟩
theorem powIdentity_168 (B : ℕ) : e.v.ν ((p : e.w.V) ^ B : e.w.V) = (p : ℝ)⁻¹ ^ B := (map_pow e.v.ν _ B).trans (congrArg (· ^ B) valuationLePow_4)
theorem evalEqZero_16 (s : subringInProof_5 e B z) : ∃ Z, z = morGt e ((p : e.w.V) ^ B • Z) ∧ ad e.H.L _ Z ^ 3 = 0 := by
  choose Z hZImpl using fun i => (rootsIffNatDegree (e := e.toLoc) (t := ⟨z i, (e.valuationLePow_2 _).2 ((s.2 i).trans (pow_le_one₀ (by positivity)
    (valuationEqOne_3 (e := e.toLoc)).le))⟩)).2 ((s.2 i).trans (powIdentity_168 B).ge)
  obtain rfl : z = morGt e ((p : e.w.V) ^ B • Z) := funext fun i => congrArg Subtype.val (hZImpl i)
  have := Matrix.map_injective Subtype.val_injective (((powIdentity_102 e.w.V.subtype).symm.trans s.1).trans (map_zero (comapIffValuation e)).symm)
  rw [L.matrixMapSmulEq, smul_pow] at this
  exact ⟨Z, rfl, (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ valuationBound_7))⟩
theorem subringTotalDegree (t : ad e.H.L _ Z ^ 3 = 0) : subringInProof_5 e B (morGt e ((p : e.w.V) ^ B • Z)) :=
  ⟨(powIdentity_102 _).trans ((congrArg (comapIffValuation e) (contDiffAtGtFderiv t _)).trans (map_zero _)), fun i => (rootsIffNatDegree.1 (dvd_mul_right _ (Z i))).trans_eq (powIdentity_168 B)⟩
theorem toRingHomConstantCoeff {R σ : Type} [CommRing R] (ψ : R →+* MvPowerSeries σ e.w.V) (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) :
    rangeIoiDivisorsImage_2 (ev.toRingHom.comp ψ) (constantCoeff.comp ψ) := fun f => (e.w.V.valuation_lt_one_iff _).1 (notIsUnitConstantCoeff ev (ψ f))
variable (e) in
structure NormedAddCommGroupNormedSpaceAddData : Prop extends ackIterateSuccApply e where
  lx : MatrixLieCondition_2
  finrankEqProd : ∀ {P Q : Pt e}, subringInProof_13 P Q → subringInProof_13 Q P ∧ ∀ c x h c' x' h', RelativeInequalityAt P c x h → RelativeInequalityAt Q c' x' h' → IsUnit h → AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (h⁻¹ * h') → PadicFrobenius.Eq P Q
namespace NormedAddCommGroupNormedSpaceAddData
variable (E : NormedAddCommGroupNormedSpaceAddData e)
include E
theorem valuationLtOne : TwoFamGenSymData e.H e.μ e.w.V := (E.K ⊤).valuationLtOne _ _ E.v.2 (Ideal.mem_span_singleton_self _)
theorem idealSpan : RangeIsAlgClosedCondition p (Ideal.span {(p : e.w.V)}) p := factorialMemIdeal mvPolynomialIsHomogeneous E.submoduleSubgroup E.v
theorem aevalIdentity_5 {x'} (u : RelativeInequalityAt P c x h) (v : RelativeInequalityAt P c' x' h') : ∃ j, DerivationSubmoduleDiagonalCondition e.H ⊤ j ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ j ∧ h = h' * comapIffValuation e j := by
  obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := (E.hk P c _ _ u 1 oneMembership_2).2 _ _ _ ((hk1Impl P).symm ▸ v)
  obtain ⟨_, a, t⟩ := E.G
  obtain ⟨j, j0Impl, rfl⟩ := (ChevalleyGroups.subringIdentity_2 (H := e.H) e.w.V.toSubring (a.two (R := e.w.V) (map_natCast e.ι _ ▸ t.map e.ι)) ⊤).ge j1Impl
  exact ⟨j, (E.subgroupEquiv_2 e.ι j0Impl).1, iffSubtypeKerRange.1 j2Impl, hValuationSubringGtPowerSeries⟩
theorem psImpl (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : DerivationSubmoduleDiagonalCondition e.H ⊤ j) (u : RelativeInequalityAt Q c x (h * comapIffValuation e j)) :
    matrixInProof_9 e.tosubmoduleInProof_7 (h⁻¹ * Q.E) (morGt e Z) Q.y ↔ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H (-Z) * j) := by
  rw [← matrixIff_9, ← Matrix.mul_assoc, ← iffSubtypeKerRange]
  exact matrixIff_21 E.lx u (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), map_mul]
    exact congrArg (· * _) (E.valuationLtOne.expIdentity_6 e.w.V.subtype (-Z)).symm) (aevalIdentity_7 (addMemIsUnitNonsingInvIff (isUnitIffIsUnitDetIsUnitDetOfLeft (Λ := ⊤) E.valuationLtOne (powEqZero_4 t) fun _ _ => trivial) a) _).1
theorem eq (n : subringInProof_13 P Q) (l : KInProof P h) (l' : KInProof Q h) : PadicFrobenius.Eq P Q := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨-, c', x', j', a', f', u'⟩ := l'
  have t := a.1.map (comapIffValuation e)
  refine (E.finrankEqProd n).2 _ _ _ _ _ _ u u' (i.mul t) ?_
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i)]
  exact mulEqSubmodule (insertDistinct (kerRange f _) ((isUnit_iff_isUnit_det _).1 t)) (kerRange f' _)
theorem natDegreeEqQ (t : ad e.H.L _ Z ^ 3 = 0) (l : KInProof P h) (s : ElimInrCondition_2 P h (morGt e Z) Q) : KInProof Q (h * ex e.H (morGt e Z)) := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨c', z, z', g, Y, v, v', y⟩ := existsRelativeInequalityAtToLoc s.1
  obtain ⟨r, r1, r2, addBound⟩ := E.aevalIdentity_5 v u
  have w := addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ r1) (isAlgebraicValuation (y.subgroupEquiv_2 E.v (E.K ⊤) (subalgebraSubring v.1)).1)
  obtain rfl : g = h * comapIffValuation e (j * r * Y⁻¹) := by
    rw [← (E.mulIdentity_493 (k := g) (subalgebraSubring v.1) y).2, addBound, map_mul, map_mul, ← mul_assoc, ← mul_assoc]; rfl
  rw [← E.valuationLtOne.expIdentity_6]
  refine ⟨i.mul (aevalIdentity_7 (isUnitIffIsUnitDetIsUnitDetOfLeft (Λ := ⊤) E.valuationLtOne t fun _ _ => trivial) _).1.1, c', z', _,
    (addMemIsUnitNonsingInvIff (isUnitIffIsUnitDetIsUnitDetOfLeft (Λ := ⊤) E.valuationLtOne (powEqZero_4 t) fun _ _ => trivial) w).1, (E.psImpl t i w v').1 s.2, ?_⟩
  rwa [mul_assoc h, ← Matrix.map_mul, ← mul_assoc, mul_eq_one_comm.1 (existsElimAlgebraicIndependent E.valuationLtOne t), one_mul]
theorem toPIdentity (t : ad e.H.L _ Z ^ 3 = 0) (l : KInProof P h) (s : ElimInrCondition_2 P h (morGt e Z) Q) (s' : ElimInrCondition_2 P h (morGt e Z) Q') : PadicFrobenius.Eq Q Q' :=
  E.eq (E.trans (E.finrankEqProd s.1).1 s'.1) (E.natDegreeEqQ t l s) (E.natDegreeEqQ t l s')
theorem mk' (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : DerivationSubmoduleDiagonalCondition e.H ⊤ j) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ j) (u : RelativeInequalityAt P c x (h * comapIffValuation e j))
    (y : PrimrecPrimrecRelCondition e.H (subMemSubmodule c) (Ideal.span {(p : e.w.V)}) x x' Y) (f' : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H (-Z) * j * Y⁻¹)) :
    (∃ Q, ElimInrCondition_2 P h (morGt e Z) Q) ∧ ∀ Q, ElimInrCondition_2 P h (morGt e Z) Q → RelativeInequalityAt Q c x' (h * comapIffValuation e (j * Y⁻¹)) := by
  have y : T e.toLoc (subMemSubmodule c) x x' Y := ⟨p, subringInProof_131 E.submoduleSubgroup, y⟩
  obtain ⟨Q, r, v⟩ := existsRelativeInequalityAt_2 E.submoduleSubgroup u (subIff_9.1 y.valuationStrictBound_2) (h * comapIffValuation e (j * Y⁻¹))
  have s : ElimInrCondition_2 P h (morGt e Z) Q := ⟨resInProof_10 r (by rwa [map_mul, ← mul_assoc, (E.mulIdentity_493 (subalgebraSubring u.1) y).1]) v y,
    (E.psImpl t i (addMemIsUnitNonsingInvIff a (isAlgebraicValuation (y.subgroupEquiv_2 E.v (E.K ⊤) (subalgebraSubring u.1)).1)) v).2 (mul_assoc _ j _ ▸ f')⟩
  exact ⟨⟨Q, s⟩, fun Q' s' => relativeInequalityAtIff v (E.toPIdentity t ⟨i, c, x, j, a.1, f, u⟩ s s')⟩
theorem powerSeriesEqTeichmuller (uniformPoints_7 : MvPolynomialTotalDegreeCondition_11) {σ : Type} [Finite σ] {ψ : c.R →+* MvPowerSeries σ e.w.V} (L : subringInProof p M) (u : RelativeInequalityAt P c (constantCoeff.comp ψ) h)
    {i f₀} (co : matrixInProof_3.OverSpecOpensData c i f₀) {n f} (isHomogeneousIdentity : SubfieldWittVectorCondition C e.v M n f) : ∃ G, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y F,
      KillingFormToSubmoduleCondition P Q → RelativeInequalityAt Q c (ev.toRingHom.comp ψ) h' → subsemiringMvPolynomial M k Q y F → matrixInProof_3.HasDerivAtCondition e.w C i y ∧ f y / C.θ 3 y i ^ n = (ev G).1 := by
  have h3 := E.submoduleSubgroup
  have c1 := Nat.coprime_one_left p
  have := Fintype.ofFinite σ
  by_cases r : ∃ y F, subsemiringMvPolynomial M k P y F
  swap
  · exact ⟨0, fun _ Q _ y F s _ v => (r (existsExistsMatrixDvdMulLeft h3 L v (powBoundCoprimeMatrix h3 s))).elim⟩
  obtain ⟨y₀, F₀, r⟩ := r
  obtain ⟨F₁, o, -⟩ := subringEqMul_5 h3 L.2.1 r u
  obtain ⟨a, measureInProof_2, ξ, η, g, ⟨F₂, s⟩, hξ, v⟩ := e.matrixInProof_50.subringEqOver 1 M 1 y₀ c u.1 _ F₁ c1 L.2.2 (mulOneMatrix L.1) (yMembership_3 (subringMatrix_2 o)) ((adjoinIff y₀).symm ▸ o)
  have l : M ∣ 3 * M ^ 2 := ⟨3 * M, by ring⟩
  have O := E.pMemIdeal measureInProof_2 u.1 (L.2.1.trans l) c1 botLtIdentity v
  have iffIdealMemSpanSingleton : ∀ G : MvPowerSeries σ e.w.V, G ∈ (Ideal.span {(p : e.w.V)}).map MvPowerSeries.C ⊔ MvPowerSeriesSliceCondition.idealMvPowerSeries_5 σ _ ↔
      G.constantCoeff ∈ Ideal.span {(p : e.w.V)} := fun G => by
    rw [← pow_one (_ ⊔ _), MvPowerSeriesSliceCondition.aevalMemSubmodule_3]
    refine ⟨fun a => by simpa using a 0, fun a d => ?_⟩
    by_cases z : d = 0
    · simpa [z] using a
    · simp [Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff d).1 z))]
  obtain ⟨χ, x1, rfl⟩ := lift ⟨mvPolynomialIsHomogeneous, h3⟩ (subalgebraSubring measureInProof_2) (subalgebraSubring u.1) O.ul (MvPowerSeriesSliceCondition.isAdicCompleteMvPowerSeries E.v.2) ((iffIdealMemSpanSingleton _).2 (by simp)) (MvPowerSeries.C.comp ξ) ψ
    fun r => (iffIdealMemSpanSingleton _).2 (by simp [show ξ (η r) = _ from DFunLike.congr_fun hξ r])
  have n0 : rangeIoiDivisorsImage_2 ξ (constantCoeff.comp χ) := subIff_9.1 (subLtOne (subringInProof_131 h3).valuationStrictBound_2 fun r => by simpa using (iffIdealMemSpanSingleton _).1 (x1 r))
  obtain ⟨i', f', optionEquivLeftCoeff, -, fn⟩ := e.matrixInProof_50.fn _ a measureInProof_2
  obtain ⟨w, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨m, b, r', hr⟩ := fn _ ((uniformPoints_7 D C p e.v w (3 * M ^ 2) wt (mul_pos three_pos (pow_pos L.1 2)) (L.2.1.trans l)).2.2.2 e.w n f i' e.valuationLePow_2
    ⟨isHomogeneousIdentity.1, isHomogeneousIdentity.2.1, fun γ g => isHomogeneousIdentity.2.2 γ (subMembershipLePow l g)⟩)
  refine ⟨(∑ l, b l • χ (r' l)) * χ (η (f₀ i')) ^ n, fun ev Q h' y F R v' r₁ => ?_⟩
  obtain ⟨y₂, F₃, r₂, sp⟩ := existsMatrix_30 h3 L r R (pow_pos L.1 2) (L.2.2.pow_left 2) l
  obtain ⟨F₄, o₂, -⟩ := subringEqMul_5 h3 L.2.1 r₂ v'
  obtain ⟨naturalInProof_67, o₁, -⟩ := subringEqMul_5 h3 L.2.1 r₁ v'
  obtain ⟨γ, g, rfl, -⟩ := (subMembershipIff_4 h3 L r₂).1 r₁
  obtain ⟨finiteIndexInProof, naturalInProof_61, s', n'⟩ := existsSubring_2 s (matrixInProof_187 sp)
  obtain ⟨naturalInProof_64, s₂, -⟩ := O.on finiteIndexInProof _ _ s'
  rw [adjoinIff] at s₂
  have n₂ := n'.euclideanSpace_2 ((n0.euclideanSpace_2 rangeIoiDivisorsImage_2.reflImpl).euclideanSpace_2 ((toRingHomConstantCoeff χ ev).euclideanSpace_2 rangeIoiDivisorsImage_2.reflImpl))
  obtain rfl := E.inj measureInProof_2 u.1 O n₂ (wittVectorIdentity s₂ o₂ fun f => n₂ _)
  refine ⟨(co _ _ _ o₁).1, ?_⟩
  have q : f y₂ / C.θ 3 y₂ i' ^ n = (∑ l, b l * ev (χ (r' l)) : e.w.V) := hr _ _ _ s'
  rw [arithmeticActionEqPow_2 L.2.1 isHomogeneousIdentity g (yMembership_3 (subringMatrix_2 o₂)), map_mul, map_pow, map_sum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    show (ev (χ (η (f₀ i'))) : ℂ) = _ from (co _ _ _ o₂).2 i']
  simp only [map_smul, smul_eq_mul]
  rw [← q, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (optionEquivLeftCoeff _ _ _ s').1.2.1)]
end NormedAddCommGroupNormedSpaceAddData

variable (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (fb : MvPolynomialSubringCondition_2) (auImpl : ChevalleyGroups.SubfieldCountableCondition) (elimBound : SubringCountableCondition) (red : PadicFrobenius.SubmoduleIsHomogeneousCondition) (lx : MatrixLieCondition_2)
include ty nat idealIdentity fb auImpl elimBound red lx
theorem idealInProof_2 : SubgroupTopCondition_2 fun e _ => NormedAddCommGroupNormedSpaceAddData e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := algebraMapIdentity_6 ty nat idealIdentity fb auImpl elimBound red D C g s
  obtain ⟨c2, -, h2⟩ := natIdealIdentity ty nat idealIdentity fb auImpl elimBound red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem powerSeriesEqTeichmuller (uniformPoints_7 : MvPolynomialTotalDegreeCondition_11) : OneCardCondition_2 := fun D C g s => (idealInProof_2 ty nat idealIdentity fb auImpl elimBound red lx D C g s).imp fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).powerSeriesEqTeichmuller uniformPoints_7 L u co⟩
theorem aIdentity : MatrixPosDefCondition_3 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := idealInProof_2 ty nat idealIdentity fb auImpl elimBound red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => subMembershipIff_4 E.submoduleSubgroup L r, fun Q s _ => existsExistsMatrixDvdMulLeft E.submoduleSubgroup L r s,
    fun _ _ _ _ _ => mulIdentity_733 E.submoduleSubgroup L.2.1 r⟩, fun P h natDegreeEqQ => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, oneMemExistsSingle, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id natDegreeEqQ
  have a : DerivationSubmoduleDiagonalCondition e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (matrixIff_21 lx (relativeInequalityAtIff u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (aevalIdentity_7 a _).1).2 (kerRange f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := evalEqZero_16 s
  rw [pow_one]
  have t := contDiffAtGtFderiv t p
  obtain ⟨x', Y, -, y, -, f'⟩ := subgroupEquivEval (E.K ⊤) (subalgebraSubring u.1) E.idealSpan x (addMemIsUnitNonsingInvIff (isUnitIffIsUnitDetIsUnitDetOfLeft E.valuationLtOne (powEqZero_4 t) fun _ _ => trivial) a) (mulDivisibility_2 f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.natDegreeEqQ t natDegreeEqQ s, fun _ => E.toPIdentity t natDegreeEqQ s⟩⟩

end PureShimura.PowerSeriesExpansions.T
