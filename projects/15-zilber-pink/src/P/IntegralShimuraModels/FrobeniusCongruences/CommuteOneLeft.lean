import P.IntegralShimuraModels.HeckeFrobenius.AIdentityImp

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.X
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.IntegralExpansions NumberField
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial isAlgebraicIff idealEqFinrank)
variable {n N : ℕ} {L : LieLattice n} {A : Type} [CommRing A]

theorem sMemEval {G : Set (FlipCondition n A)} {c t : A} {u u' Δ Δ' π : FlipCondition n A} (hc : ∀ W, (∀ g ∈ G, Commute W g) → ∀ x, Commute W (c • ad L A x))
    (i : u * u' = 1) (a : MvPolynomialIsHomogeneousCondition L u) (j : Δ * Δ' = t ^ 2 • 1) (j' : Δ' * Δ = t ^ 2 • 1) (b : ∀ x, t • (Δ' * ad L A x) = ad L A (Δ' *ᵥ x) * Δ')
    (p1 : ∀ v, Commute π (ad L A v)) (p2 : Commute π u) (p3Impl : Commute π Δ')
    (h : ∀ g ∈ G, Commute π g ∧ ∃ d d', d * π = g * π ∧ d' * Δ = Δ * d ∧ u * d * π = d' * u * π) :
    ((isKillingDistinct L A).det * c * t ^ 5) • ((t • u - Δ) * π) = 0 := by
  have q := (p3Impl.mul_right p2).eq
  have s : Δ' * u * π * u' * Δ = t ^ 2 • π := by rw [← q, mul_assoc π, mul_assoc Δ', i, mul_one, mul_assoc, j', mul_smul_comm, mul_one]
  have k := hc (t ^ 2 • (Δ' * u * π)) fun g m => by
    obtain ⟨c, d, d', e1, e2, e3Impl⟩ := h g m
    change _ = _
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul]; module))
      t ^ 2 • (Δ' * u * c.eq) - t ^ 2 • (Δ' * u * e1) + t ^ 2 • (Δ' * e3Impl) - Δ' * d' * j * u * π + Δ' * e2 * Δ' * u * π +
        j' * d * Δ' * u * π - t ^ 2 • (d * q) + t ^ 2 • (e1 * Δ' * u) + t ^ 2 • (g * q)
  have : (isKillingDistinct L A).det • (c * t ^ 4) • (π * (Δ' * u - t • 1)) = 0 := mulVec_injective (funext fun x => by
    have : ad L A ((c * t ^ 4) • π *ᵥ (Δ' *ᵥ u *ᵥ x - t • x)) = 0 := by
      rw [matrixMapSmulEq, show ∀ v, ad L A (π *ᵥ v) = ad L A v * π from fun v => mulVec_injective (funext fun z => by
        rw [mulVecDotProductEq, mulVec_mulVec, ← (p1 _).eq, ← mulVec_mulVec, mulVecDotProductEq z, mulVec_neg, neg_neg, mulVec_mulVec, (p1 _).eq]), subIdentity, matrixMapSmulEq]
      linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul]; module))
        t • ((k x).eq * u' * Δ) - (c * t ^ 2) • (ad L A (Δ' *ᵥ u *ᵥ x) * s) - (c * t ^ 2) • (b (u *ᵥ x) * u * π * u' * Δ) -
          (c * t ^ 3) • (Δ' * a x * π * u' * Δ) - (c * t ^ 3) • (Δ' * u * (p1 x).eq * u' * Δ) + (c * t ^ 3) • (ad L A x * s)
    have := congrArg ((isKillingDistinct L A).adjugate *ᵥ ·) (dotProduct_eq_zero _ fun y => (dotProduct_comm _ y).trans ((traceIdentity y _).trans
      (by rw [this, mul_zero, trace_zero])))
    simp only [mulVec_mulVec _ _ (isKillingDistinct L A), adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
    simpa only [smul_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec] using this)
  linear_combination (norm := (simp only [mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_zero]; module))
    Δ * this - ((isKillingDistinct L A).det * c * t ^ 4) • (Δ * q + j * u * π)
variable (A) in
abbrev onePointSubfield : FlipCondition n ℤ →+* FlipCondition n A := (Int.castRingHom A).mapMatrix
theorem injectiveInProof_5 : Function.Injective (onePointSubfield ℚ : FlipCondition n ℤ → _) := map_injective Int.cast_injective
theorem matrixSubEqZeroEq_4 (z : (N : A) = 0) {B B' : FlipCondition n ℤ} (h : expSym N B B') : onePointSubfield A B = onePointSubfield A B' := Matrix.ext fun i j => sub_eq_zero.1 (by
  obtain ⟨s, e⟩ := h i j
  simpa [z] using congrArg (Int.cast : ℤ → A) e)
theorem linearIndependentMemSubmodule {B : FlipCondition n ℤ} {t : ℕ} (h : ∀ x, onePointSubfield A (t • (B * ad L ℤ x)) = onePointSubfield A (ad L ℤ (B *ᵥ x) * B)) (x) :
    (t : A) • (onePointSubfield A B * ad L A x) = ad L A (onePointSubfield A B *ᵥ x) * onePointSubfield A B := by
  rw [pi_eq_sum_univ' x]
  simp only [sumIdentity_2, matrixMapSmulEq, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum,
    smul_comm (t : A)]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have := h (Pi.single i 1)
  rw [map_nsmul, map_mul, map_mul, ← Nat.cast_smul_eq_nsmul A] at this
  rwa [show Pi.single i 1 = Int.castRingHom A ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply], RingHom.mapMatrix_apply,
    valuationStrictBound, subIff_2, subIff_2]
variable {D : Dt}
theorem mulEqOne_79 {u u'} (w : AdelicGaloisAction.Wf D u u') (p : 0 < N) (z : (N : A) = 0) : MvPolynomialIsHomogeneousCondition D.L (onePointSubfield A (u N)) ∧ onePointSubfield A (u N) * onePointSubfield A (u' N) = 1 :=
  ⟨fun x => by simpa using linearIndependentMemSubmodule (t := 1) (fun x => by simpa using matrixSubEqZeroEq_4 z (w.colIdentity N p x).1) x,
    by rw [← map_mul, matrixSubEqZeroEq_4 z (w.inv N p).2, map_one]⟩
theorem proj (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (D : Dt) : ∃ (N : ℕ) (ι : Type) (_ : Fintype ι) (β : ι → ℂ) (z : ι → FlipCondition D.n ℤ), 0 < N ∧
    (∀ k, IsIntegral ℤ (β k) ∧ ∀ x, z k * ad D.L ℤ x = ad D.L ℤ x * z k) ∧ ∀ π, π = ∑ k, β k • onePointSubfield ℂ (z k) →
    (∀ g g', g * g' = 1 → D.Hom D g → Commute π (idealEqFinrank g)) ∧ (∀ y ∈ D.X, D.ofRealIdentity_2 y * π = 0) ∧ ∀ x, (∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0) → π *ᵥ x = N • x := by
  obtain ⟨e, h, al, aevalMemSubmodule, -⟩ := epImpl D
  obtain ⟨K, N, _, inlInr_2, k⟩ := den (x := fun i : _ × _ => (e i.1 i.2 : ℂ)) fun i => mem_algebraicClosure_iff.2
    ((al _ _).algHom Complex.ofRealHom.toRatAlgHom)
  haveI : NumberField K := {}
  let ι := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have inj : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨P, hP⟩ : ∃ P : FlipCondition D.n (𝓞 K), ι.mapMatrix P = Complex.ofRealHom.mapMatrix (N • (1 - e)) := ⟨N • 1 - of fun i j => ⟨⟨_, mul_mem
    (natCast_mem K N) (k (i, j)).1⟩, (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom Subtype.val_injective).1 (k (i, j)).2⟩, by
      rw [smul_sub, map_sub, map_sub, map_nsmul, map_nsmul, map_nsmul, map_one, map_one]
      exact congrArg _ (Matrix.ext fun i j => (nsmul_eq_mul _ _).symm)⟩
  have c : ∀ g, g * e = e * g → Commute (ι.mapMatrix P) (Complex.ofRealHom.mapMatrix g) := fun g q =>
    hP ▸ (((Commute.one_left g).sub_left q.symm).smul_left N).map _
  let b := RingOfIntegers.basis K
  refine ⟨N, _, inferInstance, fun k => ι (b k), fun k => P.map (b.coord k), inlInr_2, fun k => ⟨map_isIntegral_int ι (RingOfIntegers.isIntegral _),
    fun x => Matrix.ext fun i j => ?_⟩, fun π q => ?_⟩
  · have := (c _ (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ofRealIdentity_6 h (Int.castRingHom ℝ ∘ x))).eq
    rw [subIff_2, show Complex.ofRealHom.mapMatrix _ = ι.mapMatrix (onePointSubfield _ (ad D.L ℤ x)) from Matrix.ext fun _ _ => by simp, ← map_mul, ← map_mul] at this
    have := congrArg (b.coord k) (inj (padicIntIffValuation this i j))
    simpa only [mul_apply, map_sum, RingHom.mapMatrix_apply, map_apply, eq_intCast, mul_comm (P _ _), ← zsmul_eq_mul, map_zsmul, smul_eq_mul,
      mul_comm (b.coord k _)] using this
  obtain rfl : π = ι.mapMatrix P := q.trans (Matrix.ext fun i j => by
    simpa [Matrix.sum_apply, mul_comm, -Module.Basis.sum_repr] using congrArg ι (b.sum_repr (P i j)))
  refine ⟨fun g g' i a => ?_, fun y m => ?_, fun x m => ?_⟩
  · exact c (matrixInProof_4 g) (aevalMemSubmodule _ ⟨⟨isUnit_det_of_right_inverse ((mulIdentity_4 g g').symm.trans ((congrArg matrixInProof_4 i).trans matrixEqOne)),
      SubmoduleMatrixCondition_3.basisFunMatrix (Rat.castHom ℝ) a.1⟩, a.2⟩)
  · rw [hP, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom]
    refine (map_mul Complex.ofRealHom.mapMatrix _ _).symm.trans ?_
    rw [mul_smul_comm, show _ * (1 - e) = 0 from mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, (h.2 v).2 y m, zero_mulVec]), smul_zero, map_zero]
  have l : ∀ (l : ℂ →ₗ[ℝ] ℝ) (B : FlipCondition D.n ℝ) i, l ((B.map Complex.ofReal *ᵥ x) i) = (B *ᵥ (l ∘ x)) i := fun l B i => by
    simp only [mulVec, dotProduct, map_sum, map_apply, ← Complex.real_smul, map_smul, smul_eq_mul, Function.comp_apply]
  have : ∀ l : ℂ →ₗ[ℝ] ℝ, e *ᵥ (l ∘ x) = 0 := fun f => GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.val h (zero_mem _) fun y a => funext fun i => by
    rw [sub_zero, ← l, ← comapIdentityEqOfRealHom, show ad D.L ℂ (comapIdentity y) *ᵥ x = 0 from m y a]; exact map_zero f
  rw [hP, map_nsmul, map_sub, map_one, smul_mulVec, sub_mulVec, one_mulVec, show Complex.ofRealHom.mapMatrix e *ᵥ x = 0 from funext fun i => Complex.ext
    ((l Complex.reLm e i).trans (congrFun (this _) i)) ((l Complex.imLm e i).trans (congrFun (this _) i)), sub_zero]

theorem commuteInProof_4 (topSubmodule : ValuationPrimesSubmoduleCondition) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) : SubringValuationPrimesCondition := by
  intro D M e M0 M3Impl e0 tiImpl
  have lv := fun N => (canonicalHeights D N).1
  let G := (fun γ : memPts D.n => γ.1 ^ e) '' D.subMembership M
  choose c hc using fun i => multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ (Submonoid.closure (onePointSubfield ℚ '' G))
    (ad D.L ℚ (Pi.single i 1)) ((Algebra.adjoin_eq_span ℚ (onePointSubfield ℚ '' G)).le ((Submodule.span_le (p := (Algebra.adjoin ℚ (onePointSubfield ℚ '' G)).toSubmodule)).2 (by
      rintro _ ⟨γ, m, rfl⟩
      exact Algebra.adjoin_mono (t := onePointSubfield ℚ '' G) (Set.singleton_subset_iff.2 ⟨_, ⟨γ, m, rfl⟩, map_pow _ _ _⟩) (GaloisActionOnPoints.IsEpiEqMk'IffMulEqTheory.pow _ γ e e0 fun i j =>
        (Int.natCast_dvd_natCast.2 M3Impl).trans (((lv M γ).1 m).2 i j))) (topSubmodule D M M0 M3Impl tiImpl _)))
  replace hc : ∀ (A : Type) [CommRing A] W, (∀ g ∈ onePointSubfield A '' G, Commute W g) → ∀ x, Commute W ((((∏ i, c i).1 : ℤ) : A) • ad D.L A x) := fun A _ W h x => by
    rw [ad, Finset.smul_sum]
    refine .sum_right _ _ _ fun i _ => ?_
    obtain ⟨B, m, q⟩ := (Submodule.span_le (p := ((Subring.closure G).map (onePointSubfield ℚ)).toAddSubgroup.toIntSubmodule)).2
      ((Submonoid.closure_le (S := ((Subring.closure G).map (onePointSubfield ℚ)).toSubmonoid)).2 (Set.image_mono Subring.subset_closure)) (hc i)
    obtain rfl : B = (c i).1 • D.L.c i := injectiveInProof_5 (q.trans (by rw [map_zsmul]; exact congrArg (fun B : FlipCondition D.n ℚ => (c i).1 • B) (show ad _ _ _ = onePointSubfield ℚ _ by simp [ad, Pi.single_apply])))
    have : Commute W _ := (Subring.closure_le (t := (Subring.centralizer {W}).comap (onePointSubfield A))).2 (fun g m _ r => r ▸ h _ ⟨g, m, rfl⟩) m W rfl
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), smul_comm, Submonoid.coe_mul, Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul A (c i)]
    rw [map_zsmul] at this
    exact (this.smul_right _).smul_right _
  have c0 := nonZeroDivisors.coe_ne_zero (∏ i, c i)
  generalize (∏ i, c i).1 = c at hc c0
  have κ : ∀ (A : Type) [CommRing A], (isKillingDistinct D.L A).det = ((isKillingDistinct D.L ℤ).det : ℤ) := fun A _ => ((Int.castRingHom A).map_det (isKillingDistinct D.L ℤ)).symm
  replace c0 : (isKillingDistinct D.L ℤ).det * c ≠ 0 := mul_ne_zero (fun z => detNeZero (R := ℚ) D.mem (by simp [κ ℚ, z])) c0
  refine ⟨_, Int.natAbs_pos.2 c0, fun p v a N₁ i δ u u' hp e1 ⟨t0, _, β, hβ, b, b', totalDegreeIffEval⟩ _ _ w zeroLocusGt => ?_⟩
  obtain ⟨Δ, d1⟩ : ∃ Δ, onePointSubfield ℚ Δ = p ^ i • δ := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (totalDegreeIffEval a b).1).trans (nsmul_eq_mul _ _).symm⟩
  obtain ⟨Δ', d2⟩ : ∃ Δ, onePointSubfield ℚ Δ = p ^ i • β := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (totalDegreeIffEval b a).2).trans (nsmul_eq_mul _ _).symm⟩
  have k : ∀ (A : Type) [CommRing A] (N : ℕ) (π : FlipCondition D.n A), 0 < N → (N : A) = 0 → (∀ v, Commute π (ad D.L A v)) → Commute π (onePointSubfield A (u N)) →
      Commute π (onePointSubfield A Δ') → (∀ γ ∈ D.subMembership M, Commute π (onePointSubfield A γ.1) ∧ ∃ d d' : memPts D.n, onePointSubfield A ((d⁻¹ * γ ^ e).1 - 1) * π = 0 ∧ algebraMapIffMul d' * δ = δ * algebraMapIffMul d ∧
        onePointSubfield A (u N * d.1 - d'.1 * u N) * π = 0) → onePointSubfield A (((isKillingDistinct D.L ℤ).det * c * (p ^ i) ^ 5) • (p ^ i • u N - Δ)) * π = 0 := fun A _ N π inlInr_2 z p1 p2 p3Impl h => by
    have j : ∀ {Δ Δ' δ β}, onePointSubfield ℚ Δ = p ^ i • δ → onePointSubfield ℚ Δ' = p ^ i • β → δ * β = (1 : FlipCondition D.n ℚ) → onePointSubfield A Δ * onePointSubfield A Δ' = ((p ^ i : ℕ) : A) ^ 2 • 1 :=
      fun {Δ Δ' _ _} a b c => by
        rw [← map_mul, show Δ * Δ' = (p ^ i) ^ 2 • 1 from injectiveInProof_5 (by rw [map_mul, a, b, smul_mul_smul_comm, c, map_nsmul, map_one, sq]),
          map_nsmul, map_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    have := sMemEval (hc A) (mulEqOne_79 w inlInr_2 z).2 (mulEqOne_79 w inlInr_2 z).1 (j d1 d2 b') (j d2 d1 b) (linearIndependentMemSubmodule fun x => congrArg _ (injectiveInProof_5 (by
      rw [map_nsmul, map_mul, map_mul, RingHom.mapMatrix_apply _ (ad _ _ _), RingHom.mapMatrix_apply _ (ad _ _ _), ← subIff_2, ← subIff_2, ← valuationStrictBound,
        ← RingHom.mapMatrix_apply, d2, smul_mul_assoc, hβ.1, smul_mulVec, matrixIdentity_13 (_ • _), map_nsmul, smul_mul_smul_comm, smul_smul]; rfl)))
      p1 p2 p3Impl (by
        rintro _ ⟨_, ⟨γ, m, rfl⟩, rfl⟩
        obtain ⟨c, d, d', e1, e2, e3Impl⟩ := h γ m
        refine ⟨map_pow (onePointSubfield A) _ _ ▸ c.pow_right e, onePointSubfield A d.1, onePointSubfield A d'.1, ?_, ?_, by rwa [map_sub, map_mul, map_mul, sub_mul, sub_eq_zero] at e3Impl⟩
        · have := congrArg (onePointSubfield A d.1 * ·) e1
          simp only [← mul_assoc, ← map_mul, mul_sub, Units.val_mul, Units.mul_inv, one_mul, mul_one, mul_zero] at this
          rwa [map_sub, sub_mul, sub_eq_zero, eq_comm] at this
        · rw [← map_mul, ← map_mul, show d'.1 * Δ = Δ * d.1 from injectiveInProof_5 (by
            rw [map_mul, map_mul, d1, mul_smul_comm, smul_mul_assoc]; exact congrArg _ e2)])
    rw [map_zsmul, map_sub, map_nsmul, smul_mul_assoc, ← Int.cast_smul_eq_zsmul A, ← Nat.cast_smul_eq_nsmul A, ← this, κ A]
    congr 1; simp
  refine ⟨fun N inlInr_2 h => ?_, fun h j x x1 x2Impl l => ?_⟩
  · have n1 : N₁ ≠ 0 := fun z => c0 (by simpa [z] using e1)
    have n0 := mul_pos inlInr_2 (Nat.pos_of_ne_zero n1)
    obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.one_lt.ne'
    have z : ((N * N₁ : ℕ) : ZMod N') = 0 := by simp [r]
    have := k _ _ 1 n0 z (fun _ => .one_left _) (.one_left _) (.one_left _) fun γ m => ⟨.one_left _, by
      obtain ⟨d, d', e1, e2, ⟨k, Z, e3Impl⟩, -⟩ := h γ m
      refine ⟨d, d', by rw [map_sub, matrixSubEqZeroEq_4 z ((lv _ _).1 e1.1).2, sub_self, zero_mul], e2, ?_⟩
      rw [pow_zero, mul_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at e3Impl
      have := congrArg (onePointSubfield (ZMod N')) (injectiveInProof_5 (a₁ := p ^ k • (u _ * d.1 - d'.1 * u _)) (a₂ := (N * N₁) • Z) (by
        rw [map_nsmul, map_nsmul, map_sub, map_mul, map_mul]; exact e3Impl))
      rwa [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N'), ← Nat.cast_smul_eq_nsmul (ZMod N'), z, zero_smul,
        ((ZMod.isUnit_iff_coprime _ _).2 ((hp.coprime_iff_not_dvd.2 q).pow_left k)).smul_eq_zero, ← mul_one (onePointSubfield _ _)] at this⟩
    rw [mul_one] at this
    choose Z hZImpl using fun x y => show (N : ℤ) ∣ p ^ s * p ^ a * (p ^ i) ^ 5 * (Δ x y - p ^ i * u N x y) by
      have t := mul_dvd_mul_left ((p : ℤ) ^ s) (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (padicIntIffValuation this x y)).trans
        (mul_dvd_mul_right (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _) _))
      rw [← Nat.cast_pow, ← Nat.cast_mul, ← r, e1, Nat.cast_mul] at t
      refine (mul_dvd_mul_iff_right (Nat.cast_ne_zero.2 n1)).1 ?_
      convert ((mul_dvd_mul_right ((w.zModIdentity N _ n0 (dvd_mul_right _ _)).1 x y) N₁).mul_left (-(p ^ s * p ^ a * (p ^ i) ^ 6))).sub t using 1
      simp only [Matrix.sub_apply, Matrix.smul_apply]; simp; ring
    refine ⟨s + a + i * 6, of Z, Matrix.ext fun x y => ?_⟩
    have a1 := congrArg (Int.cast : ℤ → ℚ) (hZImpl x y)
    have a2 := padicIntIffValuation d1 x y
    simp at a1 a2 ⊢
    rw [← a1, a2]; ring
  obtain ⟨N, ι, _, y, z, inlInr_2, h1, h2⟩ := proj epImpl D
  obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero (Int.natAbs_ne_zero.2 c0) inlInr_2.ne') p hp.one_lt.ne'
  obtain ⟨J, hJImpl⟩ : ∃ J, J = j + (s + i * 6) := ⟨_, rfl⟩
  let π : FlipCondition D.n v.V := ∑ k, (⟨_, SubmoduleMatrixCondition_3.monicEqZero_2 v.V (h1 k).1⟩ : v.V) • onePointSubfield _ (z k)
  let f := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ J})
  have m : ∀ {A : Type} [CommRing A] (g : v.V →+* A), (∀ B, g.mapMatrix (onePointSubfield _ B : FlipCondition D.n _) = onePointSubfield A B) ∧
      g.mapMatrix π = ∑ k, g ⟨_, SubmoduleMatrixCondition_3.monicEqZero_2 v.V (h1 k).1⟩ • onePointSubfield A (z k) := fun g =>
    ⟨fun B => Matrix.ext fun _ _ => by simp, Matrix.ext fun _ _ => by simp [π, Matrix.sum_apply]⟩
  obtain ⟨h2, h3, h4⟩ := h2 _ (m v.V.subtype).2
  have z0 : ((p ^ J : ℕ) : _ ⧸ Ideal.span {(p : v.V) ^ J}) = 0 := by
    rw [← map_natCast f, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have cm : ∀ B, Commute (v.V.subtype.mapMatrix π) (idealEqFinrank (onePointSubfield ℚ B)) → Commute (f.mapMatrix π) (onePointSubfield _ B) := fun B c => (m f).1 B ▸ Commute.map
    (map_injective Subtype.val_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by
      rw [map_mul, map_mul, (m _).1]; convert c.eq <;> (ext; simp))) _
  have off : ∀ α β B, subalgebraMvPolynomial v D J α β → onePointSubfield ℚ B = α - β → onePointSubfield _ B * f.mapMatrix π = 0 := fun α β B o e => Matrix.ext fun a b => by
    obtain ⟨t, t1, t2⟩ := o ((v.V.subtype.mapMatrix π).col b) (fun a => (π a b).2) (fun y m => funext fun a => padicIntIffValuation (h3 y m) a b) a
    rw [← (m f).1, ← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨⟨t, t1⟩, Subtype.ext ?_⟩)
    simpa [← e, mulVec, dotProduct, mul_apply] using t2
  have := k _ _ (f.mapMatrix π) (pow_pos hp.pos J) z0 (fun x => (m f).2 ▸ .sum_left _ _ _ fun k _ => (commuteCast (h1 k).2 x).smul_left _)
    ((m f).2 ▸ .sum_left _ _ _ fun k _ => Commute.smul_left (show _ = _ by
      rw [← map_mul, ← map_mul, matrixSubEqZeroEq_4 z0 (zeroLocusGt _ (h1 k).2 _ (pow_pos hp.pos J))]) _)
    (cm _ (by rw [d2, show idealEqFinrank (p ^ i • β) = p ^ i • idealEqFinrank β from map_nsmul (Rat.castHom ℂ).mapMatrix _ β]; exact (h2 _ _ b hβ).smul_right _)) fun γ a =>
      ⟨cm _ (h2 _ _ (idealIdentityIdentity γ).1 ((canonicalHeights D M).2 γ ((lv _ _).1 a).1).2.2), by
        obtain ⟨d, d', e1, e2, -, e3Impl⟩ := h J γ a
        rw [one_mul] at e3Impl
        exact ⟨d, d', off _ _ _ e1.2 (by rw [map_sub, map_one]; rfl), e2, off _ _ _ e3Impl (by rw [map_sub, map_mul, map_mul]; rfl)⟩⟩
  rw [← (m f).1, ← map_mul] at this
  choose t ht using fun a b => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (padicIntIffValuation this a b))
  choose Z hZImpl using (w.zModIdentity (p ^ j) _ (pow_pos hp.pos J) (pow_dvd_pow p (hJImpl ▸ le_self_add))).1
  have a1 := congrFun (congrArg (fun B => v.V.subtype.mapMatrix B *ᵥ x) (Matrix.ext ht : _ = (p : v.V) ^ J • of t)) l
  rw [map_mul, (m _).1, ← mulVec_mulVec, h4 x x2Impl] at a1
  have a2 : ∀ b, (Δ l b : ℂ) = p ^ i * δ l b := fun b => by simpa using congrArg (Rat.cast : ℚ → ℂ) (padicIntIffValuation d1 l b)
  have a3 : ∀ b, (u (p ^ j) l b : ℂ) = p ^ j * Z l b + u (p ^ J) l b := fun b => by
    simpa [sub_eq_iff_eq_add] using congrArg (Int.cast : ℤ → ℂ) (hZImpl l b)
  obtain ⟨ε, a4Impl⟩ := Int.dvd_natAbs.2 (dvd_refl ((isKillingDistinct D.L ℤ).det * c))
  have ackBound_2 := congrArg (fun a : ℕ => ((a : ℤ) : ℂ)) r
  simp only [Nat.cast_mul, a4Impl] at ackBound_2
  have n0 : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun z => q (z ▸ dvd_zero p)
  refine ⟨∑ b, -(ε * (N' : ℂ)⁻¹ * t l b + Z l b) * x b, sum_mem fun b _ => mul_mem (neg_mem (add_mem (mul_mem (mul_mem (intCast_mem _ _)
    (distLeAdd.T.inv_mem' _ (isUnitIffEval hp v.lt q).not_lt)) (t l b).2) (intCast_mem _ _))) (x1 b), mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (s + i * 6)
      (Nat.cast_ne_zero.2 hp.ne_zero)) n0) ?_⟩
  rw [← sub_eq_zero, ← mul_zero (-ε : ℂ), ← sub_eq_zero.2 a1]
  simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp [a2, a3] at ackBound_2 ⊢
  rw [show (p : ℂ) ^ J = p ^ j * p ^ (s + i * 6) by rw [hJImpl, pow_add]]
  linear_combination (p ^ i) ^ 6 * (u (p ^ J) l b - δ l b) * x b * ackBound_2 + p ^ (s + i * 6) * p ^ j * ε * t l b * x b * mul_inv_cancel₀ n0

end PureShimura.HeckeFrobenius.X
