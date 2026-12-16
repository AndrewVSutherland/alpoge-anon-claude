module
public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisResidueFamilies.DepthFamilyDistances.SpanIdentity
public import P.GaloisResidueFamilies.DepthFamilyDistances.PowGtDist
public import P.GaloisResidueFamilies.DepthFamilyDistances.SpanIdentity2
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ModulusChanges.FoldrLeAdd

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SumToFinsetLeDivSelfTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem distLeAdd_64 (hω : w.subalgebraInProof sc.ω) (hcTImpl : w.algebraMapInProof ≤ sc.T) {x x' : w.W.M.F} {R' B' e' η ε : ℝ}
    (hx : w.IsHomogeneousSubalgebraCondition x sc.G sc.G (sc.e / sc.T ^ 2)) (hx' : w.IsHomogeneousSubalgebraCondition x' R' B' e') (hR' : R' ≤ 5 * sc.G)
    (hB' : B' ≤ 100 * sc.G ^ 5 / sc.e) (heImpl : e' ≤ sc.e / sc.T) (hε : ε ≤ 1 / 2)
    (h : sc.ω.EvalGtNcardCondition ε fun P => dist (w.polynomialIdentity P x) (w.polynomialIdentity P x') ≤ η) :
    dist x x' ≤ η + 10 * sc.e := by
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he0 := sc.valuePos
  have hG : 100 ≤ sc.G := hT.trans hIndepGt
  have he1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hK : 0 < sc.e ^ 2 / (8 * (6 * sc.G)) := by positivity
  have branchInProof_26 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e := le_div_self (by positivity) he0 (by linarith)
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have hSmoothHypersurfacesEqIdx := SysPowLeOneTheory.expLePow (d := (Fintype.card w.D : ℝ)) (cl := w.algebraMapInProof) (B₁ := sc.G) (B₂ := B')
    (Λ := sc.ω.Λ) hG he0 he1 (by linarith) (by linarith) (by linarith) branchInProof_26 hB' sc.hPowBound
  have hε' : ε + (Fintype.card w.D : ℝ) * (sc.G + B' + w.algebraMapInProof * (6 * sc.G) * (2 * (6 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (8 * (6 * sc.G)) * sc.ω.Λ) < 1 := by linarith
  have hd := w.distLeSqrt hx hx' he0 (by linarith) (by linarith) hK sc.ω hω h hε'
  have hsq : Real.sqrt (8 * (6 * sc.G) * (sc.e ^ 2 / (8 * (6 * sc.G)))) = sc.e := by
    rw [mul_div_cancel₀ _ (by positivity : (8 * (6 * sc.G) : ℝ) ≠ 0)]
    exact Real.sqrt_sq he0.le
  rw [hsq] at hd
  have coefficientNormInProof : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) hT
  have hT2Impl : sc.e / sc.T ^ 2 ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) (by nlinarith)
  linarith

theorem measurableCondition_72 {m : ℕ} {a : MeasurableBddAboveCarrier L} (ha : lamInProof w sc c B m a) : ∀ τ, MeasurableCondition m (a τ) := by
  obtain ⟨-, -, g, -, -, hdiscInProof_2⟩ := ha
  exact fun τ => (hdiscInProof_2 τ).1

theorem submoduleCondition_12 {P : Nat.Primes} {n : ℕ} {E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    {V : Unit → MixedSampleSpace → 𝓞 L} (h : w.ScCondition P n (sc.τ / 4) E V) : w.ScCondition P n sc.τ E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith [sc.valuePos_2])⟩

open Classical in
theorem distLeMul_91 {m q : ℕ} [NeZero q] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a)
    (ha' : lamInProof w sc c B m a') (haaImpl : lamInProof w sc c B m (a + a')) (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q}
    (hX : IsUniformLocal X) : dist (R.fractionRingAlgebraMap (a + a') q X) (R.fractionRingAlgebraMap a q X ⊞₂ R.fractionRingAlgebraMap a' q X) ≤ 15 * sc.e := by
  obtain ⟨hcTImpl, hIn, hn⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  obtain ⟨-, -, M0⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R haaImpl hq hX
  obtain ⟨hy0, -, M1Impl⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha hq hX
  obtain ⟨hSubtypeDistinct_2, -, M2⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha' hq hX
  rw [hn] at M0 M1Impl M2
  obtain ⟨hA, hC⟩ := LeDivSelfDivDivEqMulDivTheory.powGtDist sc hIn hcTImpl hy0 hSubtypeDistinct_2 (R.approx X ha hq hX) (R.approx X ha' hq hX)
  have he0 := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω M0 M1Impl) M2) hC
  have hkeyImpl : sc.ω.EvalGtNcardCondition (1 / 10 + 1 / 10 + 1 / 10 + sc.e) fun P =>
      dist (w.polynomialIdentity P (R.fractionRingAlgebraMap (a + a') q X)) (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X ⊞₂ R.fractionRingAlgebraMap a' q X)) ≤ 5 * sc.e := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨⟨⟨d0, d1⟩, d2⟩, d3⟩
    obtain ⟨E, hE⟩ := ToListSingletonFoldrNilTheory.zModLePow_3 hc haaImpl hq hX P hP
    have hEImpl := submoduleCondition_12 (sc := sc) hE
    have e0 : dist (w.polynomialIdentity P (R.fractionRingAlgebraMap (a + a') q X))
        (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m ((a + a') p.2) (E p)) ≤ sc.e := d0 E hEImpl
    have e1 : dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X))
        (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a p.2) (E p)) ≤ sc.e := d1 E hEImpl
    have e2 : dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a' q X))
        (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a' p.2) (E p)) ≤ sc.e := d2 E hEImpl
    have hCA := SysDifNegTheory.spanIdentity_111 (w := w) P (measurableCondition_72 ha) (measurableCondition_72 ha') E (by convert hE.1)
    replace e0 : dist (w.polynomialIdentity P (R.fractionRingAlgebraMap (a + a') q X))
        ((boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a p.2) (E p)) ⊞₂
          (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a' p.2) (E p))) ≤ sc.e :=
      (congrArg (dist (w.polynomialIdentity P (R.fractionRingAlgebraMap (a + a') q X))) hCA.symm).trans_le e0
    have e12Impl := distBound (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) (w.polynomialIdentity P (R.fractionRingAlgebraMap a' q X))
      (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a p.2) (E p))
      (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a' p.2) (E p))
    have t1 := dist_triangle (w.polynomialIdentity P (R.fractionRingAlgebraMap (a + a') q X))
      ((boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a p.2) (E p)) ⊞₂
        (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a' p.2) (E p)))
      (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X) ⊞₂ w.polynomialIdentity P (R.fractionRingAlgebraMap a' q X))
    have t2 := dist_triangle (w.polynomialIdentity P (R.fractionRingAlgebraMap (a + a') q X)) (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X) ⊞₂ w.polynomialIdentity P (R.fractionRingAlgebraMap a' q X))
      (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X ⊞₂ R.fractionRingAlgebraMap a' q X))
    rw [dist_comm] at e12Impl d3
    linarith
  have := distLeAdd_64 hIn hcTImpl (R.approx X haaImpl hq hX) hA le_rfl le_rfl le_rfl (by linarith) hkeyImpl
  linarith

open Classical in
theorem distLeMul_90 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c)
    (ha : lamInProof w sc c B m a) (hLtInProof_12 : lamInProof w sc c B m (κ • a)) (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q}
    (hX : IsUniformLocal X) : dist (R.fractionRingAlgebraMap (κ • a) q X) (κ • R.fractionRingAlgebraMap a q X) ≤ 12 * sc.e := by
  obtain ⟨hcTImpl, hIn, hn⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  obtain ⟨-, -, M0⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R hLtInProof_12 hq hX
  obtain ⟨-, -, M1Impl⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha hq hX
  rw [hn] at M0 M1Impl
  have hT := sc.tEqLeSelfPowLe
  have he0 := sc.valuePos
  have hG : 100 ≤ sc.G := hT.trans sc.maxBound
  have hA := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.valueNonnegFin w (R.approx X ha hq hX) hκ (by linarith)
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω M0 M1Impl
  have hkeyImpl : sc.ω.EvalGtNcardCondition (1 / 10 + 1 / 10) fun P =>
      dist (w.polynomialIdentity P (R.fractionRingAlgebraMap (κ • a) q X)) (w.polynomialIdentity P (κ • R.fractionRingAlgebraMap a q X)) ≤ 2 * sc.e := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨d0, d1⟩
    obtain ⟨E, hE⟩ := ToListSingletonFoldrNilTheory.zModLePow_3 hc ha hq hX P hP
    have hEImpl := submoduleCondition_12 (sc := sc) hE
    have e0 : dist (w.polynomialIdentity P (R.fractionRingAlgebraMap (κ • a) q X))
        (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m ((κ • a) p.2) (E p)) ≤ sc.e := d0 E hEImpl
    have e1 : dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X))
        (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a p.2) (E p)) ≤ sc.e := d1 E hEImpl
    have hCS := SysPowLeOneTheory.spanIdentity_133 w P (measurableCondition_72 ha) κ E (by convert hE.1)
    replace e0 : dist (w.polynomialIdentity P (R.fractionRingAlgebraMap (κ • a) q X))
        (κ • boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a p.2) (E p)) ≤ sc.e :=
      (congrArg (dist (w.polynomialIdentity P (R.fractionRingAlgebraMap (κ • a) q X))) hCS.symm).trans_le e0
    rw [ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.polynomialIdentityEqResidue]
    have e1' : dist (κ • w.polynomialIdentity P (R.fractionRingAlgebraMap a q X))
        (κ • boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a p.2) (E p)) ≤ sc.e := by
      refine (le_of_eq (ArithmeticProofFramework.RadialMetricAction.distIdentity κ _ _)).trans ?_
      have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
      exact (mul_le_of_le_one_left dist_nonneg hκ').trans e1
    exact (dist_triangle _ (κ • boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a p.2) (E p))
      _).trans ((add_le_add e0 ((dist_comm _ _).trans_le e1')).trans (by linarith))
  have hTe : sc.e / sc.T ^ 2 ≤ sc.e / sc.T := div_le_div_of_nonneg_left he0.le (by linarith) (by nlinarith)
  have branchInProof_26 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e :=
      le_div_self (by positivity) he0 (sc.addLeLog.trans (by rw [div_le_one (by linarith)]; linarith))
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have := distLeAdd_64 hIn hcTImpl (R.approx X hLtInProof_12 hq hX) hA (by linarith) branchInProof_26 hTe (by norm_num) hkeyImpl
  linarith

theorem distLeMul_89 {ν : Type} [DecidableEq ν] {m q : ℕ} [NeZero q] {a : ν → MeasurableBddAboveCarrier L} (hc : 1 ≤ c)
    (ha : ∀ i, lamInProof w sc c B m (a i)) (nonnegativeLeMax : ∀ s : Finset ν, lamInProof w sc c B m (∑ i ∈ s, a i))
    (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (l : List ν) (hl : l.Nodup) :
    dist (R.fractionRingAlgebraMap (l.map a).sum q X) ((l.map fun i => R.fractionRingAlgebraMap (a i) q X).foldr (· ⊞₂ ·) 0) ≤
      15 * sc.e * l.length := by
  induction l with
  | nil => simp [R.zero q X]
  | cons i l ih =>
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    have hS : lamInProof w sc c B m (l.map a).sum := by
      have h := nonnegativeLeMax l.toFinset
      rwa [List.sum_toFinset _ hl'] at h
    have hiS : lamInProof w sc c B m (a i + (l.map a).sum) := by
      have h := nonnegativeLeMax (i :: l).toFinset
      rwa [List.sum_toFinset _ hl, List.map_cons, List.sum_cons] at h
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
    have h1 := distLeMul_91 R hc (ha i) hS hiS hq hX
    have h2 := distBound (R.fractionRingAlgebraMap (a i) q X) (R.fractionRingAlgebraMap (l.map a).sum q X) (R.fractionRingAlgebraMap (a i) q X)
      ((l.map fun i => R.fractionRingAlgebraMap (a i) q X).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at h2
    have h3 := dist_triangle (R.fractionRingAlgebraMap (a i + (l.map a).sum) q X) (R.fractionRingAlgebraMap (a i) q X ⊞₂ R.fractionRingAlgebraMap (l.map a).sum q X)
      (R.fractionRingAlgebraMap (a i) q X ⊞₂ (l.map fun i => R.fractionRingAlgebraMap (a i) q X).foldr (· ⊞₂ ·) 0)
    have ih' := ih hl'
    push_cast
    linarith

theorem distLePow_4 {m q : ℕ} [NeZero q] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (ha' : lamInProof w sc c B m a')
    (haaImpl : lamInProof w sc c B m (a + a')) (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    dist (R.fractionRingAlgebraMap (a + a') q X) (R.fractionRingAlgebraMap a q X ⊞₂ R.fractionRingAlgebraMap a' q X) ≤ sc.e * sc.T ^ 2 := by
  have h := distLeMul_91 R hc ha ha' haaImpl hq hX
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have hT2Impl : (15 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem distBound_54 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : lamInProof w sc c B m a)
    (hLtInProof_12 : lamInProof w sc c B m (κ • a)) (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    dist (R.fractionRingAlgebraMap (κ • a) q X) (κ • R.fractionRingAlgebraMap a q X) ≤ sc.e * sc.T ^ 2 := by
  have h := distLeMul_90 R hκ hc ha hLtInProof_12 hq hX
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have hT2Impl : (12 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem distLePow_50 {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → MeasurableBddAboveCarrier L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, lamInProof w sc c B m (a i)) (hs : lamInProof w sc c B m (∑ i, a i))
    (nonnegativeLeMax : ∀ s : Finset ν, lamInProof w sc c B m (∑ i ∈ s, a i))
    (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    dist (R.fractionRingAlgebraMap (∑ i, a i) q X) (boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have h := distLeMul_89 R hc ha nonnegativeLeMax hq hX (Finset.univ : Finset ν).toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList, Finset.length_toList, Finset.card_univ] at h
  have hb : (boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) q X) =
      (((Finset.univ : Finset ν).toList.map fun i => R.fractionRingAlgebraMap (a i) q X).foldr (· ⊞₂ ·) 0) := rfl
  rw [hb]
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have h1 : 15 * sc.e * (Fintype.card ν : ℝ) ≤ 15 * sc.e * sc.T := mul_le_mul_of_nonneg_left hν (by positivity)
  have hp : 0 ≤ sc.e * sc.T := by positivity
  have h2 : 15 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show (15 : ℝ) ≤ sc.T by linarith) hp
    nlinarith
  refine h.trans ?_
  linarith

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SumToFinsetLeDivSelfTheory
