import P.ArithmeticHyperbolicity.ModelsAndBlowups.DirectSumLof

noncomputable section

open DirectSum HomogeneousLocalization Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.HomogeneousLocalizationDirectSumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : Model k K)

lemma isUnitValue {f : SubmoduleCarrier Y} (h0 : valueImpl Y f ≠ 0) (s : Submonoid.powers f) :
    IsUnit ((valueImpl Y).toRingHom s) := by
  obtain ⟨_, n, rfl⟩ := s
  simpa using ((IsUnit.mk0 _ h0).pow n)

def mvPolynomialFractionRing {f : SubmoduleCarrier Y} (h0 : valueImpl Y f ≠ 0) : Away (addLeSubmodule Y) f →+* K :=
  (IsLocalization.lift (M := Submonoid.powers f) (S := Localization.Away f)
    (isUnitValue Y h0)).comp (algebraMap (Away (addLeSubmodule Y) f) (Localization.Away f))

lemma idealEqAeval {f : SubmoduleCarrier Y} {m : ℕ} (hf : f ∈ addLeSubmodule Y m) (h0 : valueImpl Y f ≠ 0) (n : ℕ) (a : SubmoduleCarrier Y)
    (ha : a ∈ addLeSubmodule Y (n • m)) :
    mvPolynomialFractionRing Y h0 (Away.mk (addLeSubmodule Y) hf n a ha) = valueImpl Y a / valueImpl Y f ^ n := by
  rw [eq_div_iff (pow_ne_zero _ h0)]
  have e : (algebraMap (Away (addLeSubmodule Y) f) (Localization.Away f)) (Away.mk (addLeSubmodule Y) hf n a ha) =
      IsLocalization.mk' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
    rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  have h := (IsLocalization.lift_mk'_spec (S := Localization.Away f) (isUnitValue Y h0) a
    (mvPolynomialFractionRing Y h0 (Away.mk (addLeSubmodule Y) hf n a ha)) ⟨f ^ n, n, rfl⟩).mp
      (by rw [mvPolynomialFractionRing, RingHom.comp_apply, e])
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow] at h
  rw [h, mul_comm]

lemma injectiveInProof_49 {f : SubmoduleCarrier Y} {m : ℕ} (hf : f ∈ addLeSubmodule Y m) (h0 : valueImpl Y f ≠ 0) :
    Function.Injective (mvPolynomialFractionRing Y h0) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (addLeSubmodule Y) hf y
  rw [idealEqAeval, div_eq_zero_iff, or_iff_left (pow_ne_zero _ h0)] at hy
  have : a = 0 := aEqZero_21 Y ha hy
  subst this
  ext
  simp [Localization.mk_zero]

lemma awayMapIdentity {f g x : SubmoduleCarrier Y} {m m' : ℕ} (hf : f ∈ addLeSubmodule Y m) (hg : g ∈ addLeSubmodule Y m')
    (hx : x = f * g) (h0 : valueImpl Y f ≠ 0) (hx0 : valueImpl Y x ≠ 0) :
    (mvPolynomialFractionRing Y hx0).comp (awayMap (addLeSubmodule Y) hg hx) = mvPolynomialFractionRing Y h0 := by
  have hg0 : valueImpl Y g ≠ 0 := by
    rw [hx, map_mul] at hx0
    exact right_ne_zero_of_mul hx0
  ext y
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (addLeSubmodule Y) hf y
  rw [RingHom.comp_apply, awayMap_mk, idealEqAeval, idealEqAeval, hx]
  simp only [map_mul, map_pow]
  field_simp
  ring

lemma chartMembership (b : Fin (Y.M + 1)) {v : K} (hvImpl : v ∈ submoduleInProof_337 Y) : v / Y.x b ∈ Y.chartImpl b := by
  induction hvImpl using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | smul c _ _ h =>
    rw [smul_div_assoc]
    exact Subalgebra.smul_mem _ h c

lemma aevalMemChart (b : Fin (Y.M + 1)) {n : ℕ} {v : K} (hvImpl : v ∈ submoduleInProof_337 Y ^ n) :
    v / Y.x b ^ n ∈ Y.chartImpl b := by
  induction hvImpl using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add _ _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | mem_mul w hw i v _ h =>
    rw [pow_succ', mul_div_mul_comm]
    exact mul_mem (chartMembership Y b hw) h

lemma valueNeZero_203 (b : Fin (Y.M + 1)) : valueImpl Y (coordImpl Y b) ≠ 0 := by
  rw [valueIdentity_33]
  exact Y.x_ne b

abbrev awayMvPolynomial (b : Fin (Y.M + 1)) : Away (addLeSubmodule Y) (coordImpl Y b) →+* K :=
  mvPolynomialFractionRing Y (valueNeZero_203 Y b)

lemma chartMembership_16 (b : Fin (Y.M + 1)) (y : Away (addLeSubmodule Y) (coordImpl Y b)) :
    awayMvPolynomial Y b y ∈ Y.chartImpl b := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (addLeSubmodule Y) (coord_mem Y b) y
  rw [idealEqAeval, valueIdentity_33]
  obtain ⟨v, rfl⟩ := aEqDirectSum Y (show a ∈ addLeSubmodule Y n by simpa using ha)
  rw [valueEqV]
  exact aevalMemChart Y b v.2

lemma awayIdentity_4 (b i : Fin (Y.M + 1)) :
    awayMvPolynomial Y b (Away.mk (addLeSubmodule Y) (coord_mem Y b) 1 (coordImpl Y i) (by simpa using coord_mem Y i)) =
      Y.x i / Y.x b := by
  rw [idealEqAeval, valueIdentity_33, valueIdentity_33, pow_one]

lemma zIdentity_58 (b : Fin (Y.M + 1)) {z : K} (hz : z ∈ Y.chartImpl b) :
    ∃ y, awayMvPolynomial Y b y = z := by
  induction hz using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, awayIdentity_4 Y b i⟩
  | algebraMap r =>
    have hr : algebraMap k (SubmoduleCarrier Y) r ∈ addLeSubmodule Y (0 • 1) := by
      rw [DirectSum.algebraMap_apply, zero_smul]
      exact directSumMembership Y 0 _
    refine ⟨Away.mk (addLeSubmodule Y) (coord_mem Y b) 0 _ hr, ?_⟩
    rw [idealEqAeval, AlgHom.commutes, pow_zero, div_one]
  | add _ _ _ _ h1 h2 =>
    obtain ⟨y1Impl, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨y1Impl + y2, map_add _ _ _⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨y1Impl, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨y1Impl * y2, map_mul _ _ _⟩

def awayCoordGenEquivMvPolynomial (b : Fin (Y.M + 1)) : Away (addLeSubmodule Y) (coordImpl Y b) ≃+* Y.chartImpl b :=
  RingEquiv.ofBijective ((awayMvPolynomial Y b).codRestrict (Y.chartImpl b) (chartMembership_16 Y b))
    ⟨fun _ _ h => injectiveInProof_49 Y (coord_mem Y b) _ (congrArg Subtype.val h),
      fun z => (zIdentity_58 Y b z.2).imp fun _ h => Subtype.ext h⟩

@[simp] lemma awayCoordGenEquivMvPolynomial_2 (b : Fin (Y.M + 1)) (y : Away (addLeSubmodule Y) (coordImpl Y b)) :
    (awayCoordGenEquivMvPolynomial Y b y : K) = awayMvPolynomial Y b y := rfl

end Arithmetic.Hyperbolic.HomogeneousLocalizationDirectSumTheory
