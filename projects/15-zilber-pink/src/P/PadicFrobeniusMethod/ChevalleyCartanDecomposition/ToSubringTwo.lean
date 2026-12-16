import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.LeftInvEqRightInvToSubring
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.TwoValMulTheory
open Matrix PureShimura.L Decompositions IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open PadicFrobenius (matrixInProof_24 colIdentityMemValuationSubring)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ Λ' : LtImpl l} {ν μ ρ q : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {M M' N N' : FlipCondition n R} {v : Rˣ}
def subringInProof_86 (A : Subring R) : Subring (FlipCondition n R) := (A.subtype.mapMatrix : FlipCondition n A →+* FlipCondition n R).range
theorem subringIff_6 : M ∈ subringInProof_86 A ↔ ∀ i j, M i j ∈ A :=
  ⟨fun ⟨M', e⟩ i j => e ▸ (M' i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem leAntisymmSubmoduleSystemEq {a : R} (h : a ∈ A) (k : M ∈ subringInProof_86 A) : a • M ∈ subringInProof_86 A := subringIff_6.2 fun i j => mul_mem h (subringIff_6.1 k i j)
theorem mMemSubring (γ : TopSubringTopEquivLeftInvEqRightData H A) (h : M ∈ G H Λ A) : M ∈ subringInProof_86 A := subringIff_6.2 (Decompositions.aMembership_3 γ.d.two h)
variable (A v) in
def submonoidEnd_2 (M N : FlipCondition n R) : Prop := v⁻¹.1 • (M - N) ∈ subringInProof_86 A
theorem submonoidEnd_2.rfl : submonoidEnd_2 A v M M := by rw [submonoidEnd_2, sub_self, smul_zero]; exact zero_mem _
theorem submonoidEnd_2.mul (h : submonoidEnd_2 A v M N) (h' : submonoidEnd_2 A v M' N') (a : M' ∈ subringInProof_86 A) (b : N ∈ subringInProof_86 A) : submonoidEnd_2 A v (M * M') (N * N') := by
  convert add_mem (mul_mem h a) (mul_mem b h') using 1
  rw [submonoidEnd_2, smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, sub_add_sub_cancel]
theorem submonoidEnd_2.integrableGtNorm (h : submonoidEnd_2 A v M N) (a : v.1 ∈ A) (b : N ∈ subringInProof_86 A) : M ∈ subringInProof_86 A := by
  simpa [smul_smul] using add_mem (leAntisymmSubmoduleSystemEq a h) b
theorem submonoidEnd_2.cjImpl (h : submonoidEnd_2 A v M N) {k k' : FlipCondition n R} (a : k ∈ subringInProof_86 A) (b : k' ∈ subringInProof_86 A) : submonoidEnd_2 A v (k * M * k') (k * N * k') := by
  convert mul_mem (mul_mem a h) b using 1
  rw [submonoidEnd_2, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
theorem valuationIffCoeff {e : Rˣ} (h : e ∈ A.toSubmonoid.units) {x : R} : x * e ∈ A ↔ x ∈ A :=
  ⟨fun k => Units.mul_inv_cancel_right x e ▸ mul_mem k h.2, fun k => mul_mem k h.1⟩
theorem mulIdentity_669 (γ : TopSubringTopEquivLeftInvEqRightData H A) {i j} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ c ∈ A, ∀ a : Rˣ,
    ∃ s ∈ rangeFilter H Λ ⊤, x H i a.1 = x H j (c * a⁻¹.1) * s * x H j (c * a⁻¹.1) := by
  have δ := (γ.map A.subtype).d.toTwoFamGenSymData
  have hj := valueNeZero_30 e hi
  obtain ⟨m, ν, c, hm⟩ := γ.d.arithmeticActionIdentity_3 j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := mulMemOfReal γ.d.toTwoFamGenSymData hm
  obtain ⟨r, r1, r2⟩ := mulEqOne_25 up
  replace hp := congrArg A.subtype hp
  rw [map_mul, map_ofNat, map_intCast] at hp
  refine ⟨r, r1, fun a => ⟨_, ⟨mulMemTop_5 c (topMemRangeBound_2 e h) (-(r * a⁻¹.1)) a.1, _, twoInProof_4 δ c hp (by
    rw [mul_neg, ← mul_assoc, show A.subtype p * r = 1 from r2, one_mul, neg_mul, a.inv_mul]), _, tailIdentityMembership c (topMemRangeBound_2 e h),
      fun _ => _root_.rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, mul_eq_one_comm.1 (mulEqOne_27 δ hj _), mul_one, ← mul_assoc, mulEqOne_27 δ hj, one_mul]
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring F} {v : Fˣ} {g : FlipCondition n F}
instance : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
theorem submonoidEndIff : colIdentityMemValuationSubring O v g ↔ submonoidEnd_2 O.toSubring v g 1 := by
  simp only [colIdentityMemValuationSubring, submonoidEnd_2, subringIff_6, div_eq_inv_mul, Units.val_inv_eq_inv_val]
  rfl
theorem isLocalRingIffValuation (d : IsNoetherianRingMaximalIdeal O v) (a : O) : a ∈ maximalIdeal O ↔ v⁻¹.1 * a.1 ∈ O := by
  obtain ⟨-, h, e⟩ := d
  rw [e, Ideal.mem_span_singleton]
  exact ⟨fun ⟨b, f⟩ => f ▸ (v.inv_mul_cancel_left b.1).symm ▸ b.2, fun k => ⟨⟨_, k⟩, Subtype.ext (v.mul_inv_cancel_left _).symm⟩⟩
theorem residueIffSubmonoidEnd (d : IsNoetherianRingMaximalIdeal O v) {M : FlipCondition n O.toSubring} :
    (residue O.toSubring).mapMatrix M = 1 ↔ submonoidEnd_2 O.toSubring v (O.toSubring.subtype.mapMatrix M) 1 := by
  rw [submonoidEnd_2, ← map_one (residue O.toSubring).mapMatrix, ← map_one O.toSubring.subtype.mapMatrix, ← sub_eq_zero, ← map_sub,
    ← map_sub, subringIff_6, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (residue_eq_zero_iff _).trans (isLocalRingIffValuation d _)
theorem toSubringEqSubmonoidEnd (γ : TopSubringTopEquivLeftInvEqRightData H O.toSubring) (d : IsNoetherianRingMaximalIdeal O v) (h : g ∈ G H Λ ⊤) (c : submonoidEnd_2 O.toSubring v g 1) :
    ∃ a ∈ mvPolynomialInProof_6 H Λ ⊤ (-1), ∃ t ∈ T H O.toSubring, ∃ a' ∈ mvPolynomialInProof_6 H Λ ⊤ 1, g = a * t * a' ∧ submonoidEnd_2 O.toSubring v a 1 ∧
      submonoidEnd_2 O.toSubring v a' 1 := by
  obtain ⟨M, m, rfl⟩ := Decompositions.gEqSubtype γ.d.two (γ.d.int h (subringIff_6.1 (c.integrableGtNorm (isUnitMemMaximalIdeal d).mem (one_mem _))))
  obtain ⟨M', m', e⟩ := mulEqOne γ.d.toTwoFamGenSymData m
  rw [← residueIffSubmonoidEnd d] at c
  obtain ⟨a, a1, t, t1, a', a2, rfl⟩ := γ.x.oneLeValuation γ.d (residue _) (fun a b => baseElim (Λ := ⊤) γ.d.hasFDerivAtIdentity a b trivial)
    (logBoundDiagonal γ.d.toTwoFamGenSymData m) e (gMemSubmodule m) (gMemSubmodule m') c
  rw [map_mul, map_mul] at c ⊢
  obtain ⟨f, -, f'⟩ := toPIdentity (γ.map (residue _)).d (one_mem _) submonoidDepCondition (by rw [one_mul, mul_one, diagonalFMembershipIdentity]) (one_mem _)
    (topMembership_2 _ γ.d.two a1) (maxBoundComapMem _ (fun _ _ => trivial) t1) (topMembership_2 _ γ.d.two a2) (by rw [one_mul, one_mul]; exact c.symm)
  exact ⟨_, topMembership_2 _ γ.d.two a1, _, maxBoundComapMem _ (fun a _ => a.2) t1, _, topMembership_2 _ γ.d.two a2, rfl, (residueIffSubmonoidEnd d).1 f.symm, (residueIffSubmonoidEnd d).1 f'.symm⟩
end
variable (E : matrixInProof_24 p ε K F) {a : K} {r : ℤ} {g g' : FlipCondition n K}
def jW : E.W.toSubring →+* E.O.toSubring := (E.ι.comp E.W.toSubring.subtype).codRestrict _ fun a => (E.int a).2 a.2
include E in
theorem toAffinePoint_6 : (0 : ℤ) < ε := Int.natCast_pos.2 E.isDiscreteValuationRingNeTop.2.2.2.2.2
theorem valuationLePow_4 : Units.map E.ι E.ϖ = E.v ^ (ε : ℤ) := Units.ext (by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, E.isDiscreteValuationRingNeTop.2.2.2.1, ← map_natCast E.ι, ← E.isDiscreteValuationRingNeTop.2.2.1]; rfl)
theorem powIdentity_97 (s : ℤ) : E.ι (E.ϖ ^ s).1 = (E.v ^ (ε * s)).1 := by
  rw [_root_.zpow_mul, ← valuationLePow_4, ← map_zpow]; rfl
theorem smulIdentityFacEq (q) : (H.finrankEqSubmodule q E.ϖ).map E.ι = H.finrankEqSubmodule ((ε : ℤ) • q) E.v := (mapMatrixEqUnits E.ι q _).trans (by rw [valuationLePow_4, smulIdentity])
theorem val (h : a ≠ 0) : ∃ s : ℤ, (a ∈ E.W ↔ 0 ≤ s) ∧ ∀ r : ℤ, E.ι a * (E.v ^ r).1 ∈ E.O ↔ 0 ≤ ε * s + r := by
  obtain ⟨s, e, b, f⟩ := (isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.1).fac (Units.mk0 a h)
  obtain rfl : a = (E.ϖ ^ s).1 * e := congrArg Units.val f
  refine ⟨s, (valuationIffCoeff b).trans ((isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.1).pow s), fun r => ?_⟩
  rw [map_mul, mul_right_comm, powIdentity_97, ← Units.val_mul, ← _root_.zpow_add]
  refine Iff.trans ⟨fun k => ?_, fun k => mul_mem k ((E.int e.1).2 b.1)⟩ ((isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.2.1).pow _)
  have := mul_mem k ((E.int e⁻¹.1).2 b.2)
  rwa [mul_assoc, ← map_mul, e.mul_inv, map_one, mul_one] at this
theorem addBoundZMod (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : r < ε) : a ∈ E.W := (eq_or_ne a 0).elim (· ▸ zero_mem _) fun z =>
  let ⟨_, b, c⟩ := val E z; b.2 (by_contra fun f => by nlinarith [(c r).1 h, toAffinePoint_6 E])
theorem denDivisibility_2 (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : ¬(ε : ℤ) ∣ r) : E.ι a * (E.v ^ (r - 1)).1 ∈ E.O := by
  obtain rfl | z := eq_or_ne a 0
  · simp
  obtain ⟨s, -, c⟩ := val E z
  have : ε * s + r ≠ 0 := fun f => k ⟨-s, by linarith⟩
  exact (c _).2 (by have := (c r).1 h; omega)
theorem subringIff_23 : g.map E.ι ∈ subringInProof_86 E.O.toSubring ↔ g ∈ subringInProof_86 E.W.toSubring := by
  rw [subringIff_6, subringIff_6]
  exact forall₂_congr fun i j => E.int _
variable (H ν) in
def mapDomainEqDegree : FlipCondition n K →* FlipCondition n F where
  toFun g := H.finrankEqSubmodule (-ν) E.v * g.map E.ι * H.finrankEqSubmodule ν E.v
  map_one' := by rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, mulEqOne_24]
  map_mul' a b := by simp only [Matrix.map_mul, mul_assoc, ← mul_assoc (H.finrankEqSubmodule ν E.v), powIdentity_13, one_mul]
theorem tailIdentity : mapDomainEqDegree H ν E g = H.finrankEqSubmodule (-ν) E.v * g.map E.ι * H.finrankEqSubmodule ν E.v := rfl
theorem powIdentity_889 (i j) : mapDomainEqDegree H ν E g i j = E.ι (g i j) * (E.v ^ (H.wt i ⬝ᵥ -ν + H.wt j ⬝ᵥ ν)).1 := mulEqPow_8 _ _ _ i j
variable (γ : TopSubringTopEquivLeftInvEqRightData H E.W.toSubring)
include γ
theorem dotProductInProof : TopSubringTopEquivLeftInvEqRightData H K := γ.map E.W.toSubring.subtype
theorem toSubringInProof_2 : TopSubringTopEquivLeftInvEqRightData H E.O.toSubring := γ.map (jW E)
theorem equivFinInProof : TopSubringTopEquivLeftInvEqRightData H F := (dotProductInProof E γ).map E.ι
theorem topMembership_5 (h : g ∈ G H Λ ⊤) : g.map E.ι ∈ G H Λ ⊤ := supLeMaxBoundMem _ (dotProductInProof E γ).d.two (fun _ _ => trivial) h
theorem toSubringMembership_2 (h : g ∈ G H Λ E.W.toSubring) : g.map E.ι ∈ G H Λ E.O.toSubring := supLeMaxBoundMem _ (dotProductInProof E γ).d.two (fun a => (E.int a).2) h
theorem topMembership_11 (h : g ∈ G H Λ ⊤) : mapDomainEqDegree H ν E g ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (Decompositions.gMembership (subringMembership_5 _ _)) (topMembership_5 E γ h)) (Decompositions.gMembership (subringMembership_5 _ _))
theorem topMembership_12 {Ψ} (h : g ∈ U H ⊤ Ψ) : mapDomainEqDegree H ν E g ∈ U H ⊤ Ψ := mulMemTop_3 (topMembership_2 _ (dotProductInProof E γ).d.two h)
theorem powIdentity_651 (i) : mapDomainEqDegree H ν E (x H i a) = x H i (E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) := by
  rw [tailIdentity, show (x H i a).map E.ι = _ from mapMatrixIdentity_3 E.ι (dotProductInProof E γ).d.two i a, mulEqPow_4, mul_assoc, mulEqOne_24, mul_one, mul_comm]
variable (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε)
include hν
theorem xGtFromCols (h : g ∈ G H Λ ⊤) (c : submonoidEnd_2 E.O.toSubring E.v (mapDomainEqDegree H ν E g) 1) : g ∈ G H Λ E.W.toSubring := by
  have r : subringPadicAlgCl H Λ 1 := baseElim γ.d.hasFDerivAtIdentity
  obtain ⟨a, a1, t, t1, a', a2, e, c1, c2⟩ := toSubringEqSubmonoidEnd (toSubringInProof_2 E γ) E.isDiscreteValuationRingNeTop.2.1 (topMembership_11 E γ h) c
  refine γ.d.int h (subringIff_6 (A := E.W.toSubring).1 ?_)
  obtain ⟨u, b, s, ⟨s1, w, s2, -⟩, u', b', rfl⟩ := (dotProductInProof E γ).d.rangeFilterEqMul r.existsCharZeroIsAlgClosed r h
  rw [map_mul, map_mul] at e
  obtain ⟨rfl, f, rfl⟩ := toPIdentity (equivFinInProof E γ).d (topMembership_12 E γ b) (logBoundDiagonal (equivFinInProof E γ).d.toTwoFamGenSymData (topMembership_11 E γ s1)) (by
    have := ProjectiveVarietiesCondition.aevalIff_3 (w := w) (g := mapDomainEqDegree H ν E s) (fun i j f => by rw [powIdentity_889, s2 i j f, map_zero, zero_mul]) 0
    rwa [map_zero] at this) (topMembership_12 E γ b') a1 (gMemTop_4 t1) a2 e
  have k : ∀ {ρ u}, u ∈ mvPolynomialInProof_6 H Λ ⊤ ρ → submonoidEnd_2 E.O.toSubring E.v (mapDomainEqDegree H ν E u) 1 → u ∈ subringInProof_86 E.W.toSubring := fun b c =>
    subringIff_6.2 (γ.d.aMembership_37 b fun i j z => by
      obtain rfl | d := eq_or_ne i j
      · exact (oneIdentity_67 (dotProductInProof E γ).d.toTwoFamGenSymData b i).symm ▸ one_mem _
      have := subringIff_6.1 c i j
      rw [Matrix.smul_apply, Matrix.sub_apply, one_apply_ne d, sub_zero, powIdentity_889, smul_eq_mul, mul_comm, mul_assoc,
        ← Units.val_mul, ← _root_.zpow_sub_one] at this
      exact addBoundZMod E this (by rw [z, zero_dotProduct, dotProduct_neg]; have := abs_le.1 (hν i); omega))
  refine mul_mem (mul_mem (k b c1) ((subringIff_23 E).1 ?_)) (k b' c2)
  rw [show s.map E.ι = t by
    rw [← mul_one t, ← powIdentity_13 ν E.v, ← mul_assoc, mulIdentity_144 (gMemTop_4 t1) (subringMembership_5 _ _), ← f, tailIdentity]
    simp only [mul_assoc, powIdentity_13, mul_one]
    rw [← mul_assoc, powIdentity_13, one_mul]]
  exact mMemSubring (toSubringInProof_2 E γ) (Decompositions.gMembership (Λ := Λ) t1)
theorem evalIffAeval (L : ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν) (h : submoduleSubmonoidEnd H Λ E.W.toSubring E.ϖ g 0)
    (c : mapDomainEqDegree H ν E g ∈ subringInProof_86 E.O.toSubring) : ∃ k ∈ G H Λ' E.W.toSubring, submonoidEnd_2 E.O.toSubring E.v (mapDomainEqDegree H ν E g) (k.map E.ι) := by
  have σ := γ.d.hasFDerivAtIdentity
  have hBsInProof := (dotProductInProof E γ).d.toTwoFamGenSymData
  have finiteIndexInProof_23 := (equivFinInProof E γ).d.toTwoFamGenSymData
  have φ := isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.2.1
  have ci : ∀ {k}, k ∈ G H Λ' E.W.toSubring → k.map E.ι ∈ subringInProof_86 E.O.toSubring := fun a => (subringIff_23 E).2 (mMemSubring γ a)
  let J : Submonoid (FlipCondition n K) :=
    { carrier := {g | ∃ k ∈ G H Λ' E.W.toSubring, submonoidEnd_2 E.O.toSubring E.v (mapDomainEqDegree H ν E g) (k.map E.ι)}
      one_mem' := ⟨1, one_mem _, by rw [map_one, Matrix.map_one _ E.ι.map_zero E.ι.map_one]; exact .rfl⟩
      mul_mem' := fun ⟨k, a, b⟩ ⟨k', a', b'⟩ => ⟨_, mul_mem a a', by
        rw [map_mul, Matrix.map_mul]
        exact b.mul b' (b'.integrableGtNorm φ.mem (ci a')) (ci a)⟩ }
  have hLeTransIdentity_7 : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1 ∈ E.O → x H i a ∈ J := fun i a i0 i1Impl b => by
    by_cases d : (ε : ℤ) ∣ H.wt i ⬝ᵥ -ν
    · obtain ⟨s, e⟩ := id d
      rw [e, ← powIdentity_97, ← map_mul] at b
      refine ⟨_, Decompositions.leSupRightMvPolynomialMem i0 ((L _).2 ⟨i1Impl, by rwa [dotProduct_neg, dvd_neg] at d⟩) ((E.int _).1 b), ?_⟩
      rw [powIdentity_651 E γ, e, ← powIdentity_97, ← map_mul, ← mapMatrixIdentity_3 E.ι hBsInProof.two]
      exact .rfl
    refine ⟨1, one_mem _, ?_⟩
    rw [powIdentity_651 E γ, Matrix.map_one _ E.ι.map_zero E.ι.map_one]
    refine mapMatrixIdentity_3 E.O.toSubring.subtype (toSubringInProof_2 E γ).d.two i ⟨_, b⟩ ▸ (residueIffSubmonoidEnd E.isDiscreteValuationRingNeTop.2.1).1 ?_
    rw [mapMatrixIdentity_3 _ (toSubringInProof_2 E γ).d.two, (residue_eq_zero_iff (R := E.O.toSubring) _).2 ((isLocalRingIffValuation E.isDiscreteValuationRingNeTop.2.1 _).2 (by
      have := denDivisibility_2 E b d
      rwa [_root_.zpow_sub_one, Units.val_mul, ← mul_assoc, mul_comm] at this)), oneIdentity_9]
  obtain ⟨u, u1, _, ⟨s, s0, j, j1Impl, j2Impl, rfl⟩, rfl⟩ := valuationIdentity_6 hBsInProof σ (Z := {z | ∃ s ∈ rangeFilter H Λ ⊤, ∃ j ∈ J, j ∈ U H ⊤ Λ ∧ z = s * j}) (by
    rintro i j hi k1Impl e a _ ⟨s, ⟨s1, w, s2⟩, y, y1Impl, y2, rfl⟩
    obtain ⟨i', c, e1, p1, p2, p3Impl⟩ := s2.1.pass hBsInProof s1 hi k1Impl
    obtain ⟨j', -, e2, q1Impl, q2Impl, -⟩ := s2.1.pass hBsInProof s1 (valueNeZero_30 e hi) (topMemRangeBound_2 e k1Impl)
    have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
    rw [← mul_assoc, p3Impl]
    generalize c * a = a
    by_cases f : E.ι a * (E.v ^ (H.wt i' ⬝ᵥ -ν)).1 ∈ E.O
    · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, mul_mem (hLeTransIdentity_7 _ _ p1 p2 f) y1Impl, mul_mem (Decompositions.submonoidSubsetClosureMem_2 p1 p2 trivial) y2, rfl⟩, by
        rw [oneIdentity_9, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => f (by simp [z])
    obtain ⟨c, c1, c2⟩ := mulIdentity_669 γ p1 p2 e'
    obtain ⟨s', r1, r2⟩ := c2 a
    refine ⟨s j j' * (c * a⁻¹.1), _, ⟨_, rangeFilter.mul ⟨s1, w, s2⟩ r1, _, mul_mem (hLeTransIdentity_7 j' (c * a⁻¹.1) q1Impl q2Impl ?_) y1Impl,
      mul_mem (Decompositions.submonoidSubsetClosureMem_2 q1Impl q2Impl trivial) y2, rfl⟩, ?_⟩
    · rw [map_mul, mul_assoc, eqNegOfAddEqZeroRightNegDotProductEq e', _root_.zpow_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀,
        ← mul_inv]
      exact mul_mem ((E.int c).2 c1) ((E.O.mem_or_inv_mem _).resolve_left f)
    · rw [r2]
      simp only [← mul_assoc, s2.1.conj (logBoundDiagonal hBsInProof s1) q1Impl (show H.wt j = w (H.wt j') by rw [e2, w.apply_symm_apply])])
    (baseElim σ) ⟨1, rangeFilter.tor (one_mem _), 1, one_mem _, one_mem _, (one_mul _).symm⟩ (by
      rintro t _ ⟨s, a, u, b, c, rfl⟩
      exact ⟨_, rangeFilter.mul (rangeFilter.tor (logBoundMemSubring t)) a, u, b, c, (mul_assoc _ _ _).symm⟩) h.zModIff
  obtain ⟨q, s, s1, w, s2, rfl⟩ := toSubringEqMul (isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.1) γ s0
  obtain ⟨μ, hμ⟩ := evalIdentity_3 w ν
  have hq := subMemAddSubgroup (isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.1) γ ((submoduleSubmonoidEnd.mvPolynomialInProof_6 u1).subalgebraGtMul (((submoduleSubmonoidEnd.finrankEqSubmodule q).addZeroSubmoduleMatrix (.G s1)).addZeroSubmoduleMatrix (.U j2Impl))) h
  have e1 : mapDomainEqDegree H ν E (H.finrankEqSubmodule q E.ϖ * s) = H.finrankEqSubmodule (-ν + (ε : ℤ) • q + μ) E.v * s.map E.ι := by
    rw [tailIdentity, Matrix.map_mul, smulIdentityFacEq, ← mul_assoc, singleEqMul, mul_assoc, ProjectiveVarietiesCondition.finrankEqSubmodule (w := w) (g := s.map E.ι)
      (fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero) hμ, ← mul_assoc, singleEqMul]
  obtain ⟨y, y1Impl, y2⟩ := mulEqOne finiteIndexInProof_23 (mul_mem (toSubringMembership_2 E γ s1) ((toSubringInProof_2 E γ).d.int (topMembership_11 (ν := ν) E γ (leSupRightGMembershipLe j2Impl))
    (subringIff_6.1 (j1Impl.elim fun _ a => a.2.integrableGtNorm φ.mem (ci a.1)))))
  obtain ⟨b1Impl, b2Impl⟩ := (toSubringInProof_2 E γ).d.uMemMvPolynomial (topMembership_12 (ν := ν) E γ u1) (subringMembership_5 (-ν + (ε : ℤ) • q + μ) E.v) (subringIff_6.1 (by
    have := mul_mem c (mMemSubring (toSubringInProof_2 E γ) y1Impl)
    rwa [map_mul, map_mul, e1, mul_assoc (H.finrankEqSubmodule _ _), ← mul_assoc, mul_assoc _ _ y, y2, mul_one] at this))
  have e2 := mvPolynomialIdentity_48 φ σ fun i => by
    have := Decompositions.aMembership_3 (toSubringInProof_2 E γ).d.two (Decompositions.gMembership (Λ := Λ) b2Impl) i i
    rwa [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_apply_eq] at this
  obtain ⟨s', s3Impl, s4Impl⟩ := mulEqOne hBsInProof s1
  obtain ⟨ω, oneMemPow, powBoundInProof⟩ := existsCardStrongInductionOn (Λ' := Λ') σ (toAffinePoint_6 E) (sub_zero q ▸ hq) (fun i a => ⟨hν i, fun b => (L _).2 ⟨a, b⟩⟩) (μ := μ) (fun i _ => by
    obtain ⟨i', e, -⟩ := (s2.fderivIdentity s4Impl).ex hBsInProof s3Impl i
    rw [← w.apply_symm_apply (H.wt i), hμ, ← e]
    exact hν i') (by rw [eq_neg_of_add_eq_zero_right e2]; abel)
  obtain ⟨k, k1Impl, w', k2Impl, k3⟩ := existsExistsSubringTwo γ.x oneMemPow
  obtain ⟨k', k4, k5⟩ := mulEqOne hBsInProof k1Impl
  refine (mul_mem ?_ (mul_mem ⟨s, ?_, by rw [e1, e2, oneIdentity_29, one_mul]; exact .rfl⟩ j1Impl) : _ ∈ J)
  · obtain ⟨s, nd, -, hs⟩ := mvPolynomialEqRange (H := H) (mvPolynomialInProof_3 Λ 1 0)
    obtain ⟨a, ⟨a0, rfl⟩, -⟩ := hBsInProof.centerInvariant (addMemMvPolynomialMem Λ) nd hs ((mvPolynomialIffSubmodule hBsInProof).1 u1)
    refine lamMemPow fun i c => hLeTransIdentity_7 i _ (vNeZero ((hs i).1 c)) ((hs i).1 c).1 (aMembership_20 finiteIndexInProof_23 (toSubringInProof_2 E γ).d.toTwoFamGenSymData nd hs
      (a := fun i => E.ι (a i) * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) (fun i c => by rw [a0 i c, map_zero, zero_mul]) ?_ i)
    have := Decompositions.aMembership_3 (toSubringInProof_2 E γ).d.two (Decompositions.gMembership_2 b1Impl)
    simpa only [ChevalleyGroups.F, map_list_prod, List.map_map, Function.comp_def, powIdentity_651 E γ] using this
  · rw [← one_mul s, ← mul_eq_one_comm.1 k5, mul_assoc]
    exact mul_mem k4 (gMembership_10 (fderivInProof γ.x γ.d (ν := ν) (mul_mem (gMembership_10 k1Impl fun i a => ((L _).1 a).1) s1) fun a b f =>
      k2Impl.mul s2 a b fun z => f (by rw [z, AddEquiv.trans_apply, k3, powBoundInProof, hμ])) fun i a =>
        (L _).2 ⟨a.1, (subalgebraIff.1 a).2 ▸ dvd_zero _⟩)
end PureShimura.ChevalleyGroups.TwoValMulTheory
