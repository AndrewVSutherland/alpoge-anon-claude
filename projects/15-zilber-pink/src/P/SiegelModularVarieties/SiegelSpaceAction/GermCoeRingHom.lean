import Mathlib
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.BinaryPolynomialImpl.ProjectiveVarietiesImpl
open Filter Topology MvPolynomial

variable {n : ℕ} (K : Subfield ℂ) (a : Fin n → ℂ)

abbrev frameInProof (n : ℕ) (K : Subfield ℂ) := FractionRing (MvPolynomial (Fin n) K)

def efImpl (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : ℂ := eval₂ K.subtype (fun i => a i + w i) p

def mvPolynomialInProof_956 (w : Fin n → ℂ) : MvPolynomial (Fin n) K →+* ℂ := eval₂Hom K.subtype (fun i => a i + w i)

theorem mvPolynomialIdentity_544 (w : Fin n → ℂ) (p : MvPolynomial (Fin n) K) : mvPolynomialInProof_956 K a w p = efImpl K a p w := rfl

theorem aevalIdentity_701 (p : MvPolynomial (Fin n) K) : efImpl K a p 0 = aeval a p := by
  show eval₂ K.subtype (fun i => a i + 0) p = eval₂ (algebraMap K ℂ) a p
  simp only [add_zero]; rfl

theorem continuousInProof_88 (p : MvPolynomial (Fin n) K) : Continuous (efImpl K a p) := by
  have e : efImpl K a p = (fun v => eval v (map K.subtype p)) ∘ (fun w => a + w) := by
    funext w; simp only [Function.comp, eval_map]; rfl
  rw [e]; exact (continuous_eval _).comp (continuous_const.add continuous_id)

theorem analyticAtInProof_69 (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : AnalyticAt ℂ (efImpl K a p) w := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e : efImpl K a (C c) = fun _ => (c : ℂ) := funext fun w => by simp [efImpl]
    rw [e]; exact analyticAt_const
  | add p q hp hq =>
    have e : efImpl K a (p + q) = fun w => efImpl K a p w + efImpl K a q w := funext fun w => by simp [efImpl]
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have e : efImpl K a (p * X i) = fun w => efImpl K a p w * (a i + w i) := funext fun w => by simp [efImpl]
    rw [e]
    exact hp.mul (analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt w))

def mvPolynomialGerm : MvPolynomial (Fin n) K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => mvPolynomialInProof_956 K a w)

theorem germInProof_13 (p : MvPolynomial (Fin n) K) : mvPolynomialGerm K a p = ((efImpl K a p : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) := rfl

variable {K a}

theorem valueNeZero_396 (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : efImpl K a p 0 ≠ 0 := by
  rw [aevalIdentity_701]; intro h; exact hp (hind (by rw [h, map_zero]))

theorem isUnitInProof_101 (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : IsUnit (mvPolynomialGerm K a p) := by
  have logHeightLeFinrank : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), efImpl K a p w ≠ 0 := (continuousInProof_88 K a p).continuousAt.eventually_ne (valueNeZero_396 hind hp)
  refine isUnit_iff_exists_inv.2 ⟨((fun w => (efImpl K a p w)⁻¹ : (Fin n → ℂ) → ℂ) : Germ _ ℂ), ?_⟩
  rw [germInProof_13, ← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  filter_upwards [logHeightLeFinrank] with w hw
  simp [hw]

def spec (hind : AlgebraicIndependent K a) : frameInProof n K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) K)) (g := mvPolynomialGerm K a)
    fun y => isUnitInProof_101 hind (nonZeroDivisors.ne_zero y.2)

theorem specIdentity_38 (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    spec hind (algebraMap _ _ p) = mvPolynomialGerm K a p := IsLocalization.lift_eq _ _

def maxLeRange (hind : AlgebraicIndependent K a) : frameInProof n K →+* ℂ :=
  (IntermediateField.val _).toRingHom.comp hind.aevalEquivField.toRingEquiv.toRingHom

theorem algebraMapEqAeval_14 (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    maxLeRange hind (algebraMap _ _ p) = aeval a p := hind.aevalEquivField_algebraMap_apply_coe p

theorem rep (hind : AlgebraicIndependent K a) (t : frameInProof n K) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = maxLeRange hind t ∧ spec hind t = ↑f := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) t
  have hs : (s : MvPolynomial (Fin n) K) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have h0 := valueNeZero_396 hind hs
  have logHeightLeFinrank := (continuousInProof_88 K a s).continuousAt.eventually_ne h0
  have key := IsLocalization.mk'_spec (frameInProof n K) p s
  refine ⟨fun w => efImpl K a p w / efImpl K a s w, (analyticAtInProof_69 K a p 0).div (analyticAtInProof_69 K a s 0) h0, ?_, ?_⟩
  · have h1 := congrArg (maxLeRange hind) key
    rw [map_mul, algebraMapEqAeval_14, algebraMapEqAeval_14] at h1
    show efImpl K a p 0 / efImpl K a s 0 = _
    rw [aevalIdentity_701] at h0 ⊢; rw [aevalIdentity_701]
    exact (eq_div_of_mul_eq h0 h1).symm
  · have h1 := congrArg (spec hind) key
    rw [map_mul, specIdentity_38, specIdentity_38] at h1
    have h2 : ((fun w => efImpl K a p w / efImpl K a s w : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) * mvPolynomialGerm K a s = mvPolynomialGerm K a p := by
      rw [germInProof_13, germInProof_13, ← Germ.coe_mul, Germ.coe_eq]
      filter_upwards [logHeightLeFinrank] with w hw
      simp [hw]
    exact (isUnitInProof_101 hind hs).mul_left_inj.1 (h1.trans h2.symm)

theorem specIdentity_6 (hind : AlgebraicIndependent K a) :
    (spec hind).comp (algebraMap (MvPolynomial (Fin n) K) (frameInProof n K)) = mvPolynomialGerm K a := IsLocalization.lift_comp _

variable (K a) in
def polynomialMvPolynomial_31 (y : (Fin n → ℂ) → ℂ) : Polynomial (MvPolynomial (Fin n) K) →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => (Polynomial.evalRingHom (y w)).comp (Polynomial.mapRingHom (mvPolynomialInProof_956 K a w)))

theorem polynomialEval_18 (y : (Fin n → ℂ) → ℂ) :
    Polynomial.eval₂RingHom (mvPolynomialGerm K a) (y : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = polynomialMvPolynomial_31 K a y := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    show ((fun w => mvPolynomialInProof_956 K a w c : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (mvPolynomialInProof_956 K a w) (Polynomial.C c)) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    show ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (mvPolynomialInProof_956 K a w) Polynomial.X) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp

theorem evalEqZero_82 (hC0Impl : SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine) {κ : Type} [Fintype κ] (x : κ → ℂ) (j : Fin n → κ) (ha : ∀ i, x (j i) = a i)
    (hind : AlgebraicIndependent K a)
    (halg : ∀ k, ∃ P : Polynomial (frameInProof n K), P ≠ 0 ∧ P.eval₂ (maxLeRange hind) (x k) = 0) :
    ∃ Y : (Fin n → ℂ) → κ → ℂ, (∀ k, AnalyticAt ℂ (fun w => Y w k) 0) ∧ Y 0 = x ∧
      (∀ i, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), Y w (j i) = x (j i) + w i) ∧
      ∀ P : MvPolynomial κ K, eval₂ K.subtype x P = 0 →
        ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), eval₂ K.subtype (Y w) P = 0 := by
  classical
  letI : Algebra (frameInProof n K) ℂ := (maxLeRange hind).toAlgebra
  have hAlgebraMapIdentity_281 : algebraMap (frameInProof n K) ℂ = maxLeRange hind := rfl
  haveI : CharZero (frameInProof n K) := RingHom.charZero (maxLeRange hind)
  have hint : ∀ k, IsIntegral (frameInProof n K) (x k) := fun k => by
    obtain ⟨P, hP, h⟩ := halg k
    exact IsAlgebraic.isIntegral (show IsAlgebraic (frameInProof n K) (x k) from ⟨P, hP, by rw [Polynomial.aeval_def]; exact h⟩)
  set E := IntermediateField.adjoin (frameInProof n K) (Set.range x) with hE
  haveI : FiniteDimensional (frameInProof n K) E :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨k, rfl⟩; exact hint k)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (frameInProof n K) E
  set α' : ℂ := (α : ℂ) with hα'
  have hIsIntegralIdentity_21 : IsIntegral (frameInProof n K) α := IsIntegral.of_finite (frameInProof n K) α
  have hIsIntegralIdentity_6 : IsIntegral (frameInProof n K) α' := hIsIntegralIdentity_21.map (IntermediateField.val E)
  have hR : ∀ k, ∃ CardMonoCondition : Polynomial (frameInProof n K), Polynomial.aeval α' CardMonoCondition = x k := by
    intro k
    have hk : (⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ : E) ∈
        IntermediateField.adjoin (frameInProof n K) ({α} : Set E) := by rw [hα]; trivial
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      hIsIntegralIdentity_21.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hk
    obtain ⟨CardMonoCondition, aevalCoeff_5⟩ := hk
    refine ⟨CardMonoCondition, ?_⟩
    have h2 := congrArg (fun z : E => (z : ℂ)) aevalCoeff_5
    simp only at h2
    rw [← h2]
    exact Polynomial.aeval_algHom_apply (IntermediateField.val E) α CardMonoCondition
  choose R hR using hR
  set m := minpoly (frameInProof n K) α' with hm
  have hsep : m.Separable := (minpoly.irreducible hIsIntegralIdentity_6).separable
  have hHouseEqBy_2 : Polynomial.aeval α' m = 0 := minpoly.aeval _ _
  have hdm : Polynomial.aeval α' (Polynomial.derivative m) ≠ 0 := hsep.aeval_derivative_ne_zero hHouseEqBy_2
  obtain ⟨b, hbMImpl, hbmImpl⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin n) K)) m
  set matrixInProof_60 := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin n) K)) m with hMultiplicityEqBy
  have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hbMImpl
  have hBijOnGt : matrixInProof_60.map (algebraMap _ (frameInProof n K)) = Polynomial.C (algebraMap _ (frameInProof n K) b) * m := by
    rw [hbmImpl, ← algebraMap_smul (frameInProof n K) b m, Polynomial.smul_eq_C_mul]
  let sh : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) ℂ :=
    eval₂Hom (MvPolynomial.C.comp K.subtype) fun i => MvPolynomial.C (a i) + MvPolynomial.X i
  have hsh : ∀ w, (MvPolynomial.eval w).comp sh = mvPolynomialInProof_956 K a w := by
    intro w
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [sh, mvPolynomialInProof_956]
    · simp [sh, mvPolynomialInProof_956]
  set mt := matrixInProof_60.map sh with hmt
  have logHeightLeFinrank : ∀ w y, SiegelModularVarieties.SequenceOfBlowupsCondition.subInProof_4 mt w y = (matrixInProof_60.map (mvPolynomialInProof_956 K a w)).eval y := by
    intro w y; simp only [SiegelModularVarieties.SequenceOfBlowupsCondition.subInProof_4, hmt, Polynomial.map_map, hsh]
  have h00Impl : mvPolynomialInProof_956 K a 0 = (maxLeRange hind).comp (algebraMap (MvPolynomial (Fin n) K) (frameInProof n K)) := by
    refine RingHom.ext fun p => ?_
    rw [mvPolynomialIdentity_544, aevalIdentity_701, RingHom.comp_apply, algebraMapEqAeval_14]
  have hMinpolyNePolynomial : matrixInProof_60.map (mvPolynomialInProof_956 K a 0) = Polynomial.C (maxLeRange hind (algebraMap _ _ b)) * m.map (maxLeRange hind) := by
    rw [h00Impl, ← Polynomial.map_map, hBijOnGt, Polynomial.map_mul, Polynomial.map_C]
  have hAlgebraMapDistinct_22 : maxLeRange hind (algebraMap _ (frameInProof n K) b) ≠ 0 := by
    rw [algebraMapEqAeval_14]; intro h; exact hb0Impl (hind (by rw [h, map_zero]))
  have hCone_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.subInProof_4 mt 0 α' = 0 := by
    rw [logHeightLeFinrank, hMinpolyNePolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← hAlgebraMapIdentity_281,
      ← Polynomial.aeval_def, hHouseEqBy_2, mul_zero]
  have hPolynomialDistinct_21 : SiegelModularVarieties.SequenceOfBlowupsCondition.subInProof_4 (Polynomial.derivative mt) 0 α' ≠ 0 := by
    have e : SiegelModularVarieties.SequenceOfBlowupsCondition.subInProof_4 (Polynomial.derivative mt) 0 α' = (Polynomial.derivative (matrixInProof_60.map (mvPolynomialInProof_956 K a 0))).eval α' := by
      simp only [SiegelModularVarieties.SequenceOfBlowupsCondition.subInProof_4, hmt, Polynomial.derivative_map, Polynomial.map_map, hsh]
    rw [e, hMinpolyNePolynomial, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.derivative_map, Polynomial.eval_map, ← hAlgebraMapIdentity_281, ← Polynomial.aeval_def]
    exact mul_ne_zero hAlgebraMapDistinct_22 hdm
  obtain ⟨y, analyticAtPiIff, hy0, complexInProof_25, -⟩ := hC0Impl (Fin n) mt 0 α' hCone_8 hPolynomialDistinct_21
  set arithmeticActionSubring := Polynomial.eval₂RingHom (spec hind) ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) with hSP
  have hGerm_3 : arithmeticActionSubring m = 0 := by
    have h1 : arithmeticActionSubring (matrixInProof_60.map (algebraMap _ (frameInProof n K))) = polynomialMvPolynomial_31 K a y matrixInProof_60 := by
      rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, specIdentity_6, ← Polynomial.coe_eval₂RingHom,
        polynomialEval_18]
    have h2 : polynomialMvPolynomial_31 K a y matrixInProof_60 = 0 := by
      show ((fun w => (matrixInProof_60.map (mvPolynomialInProof_956 K a w)).eval (y w) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = 0
      rw [← Germ.coe_zero, Germ.coe_eq]
      filter_upwards [complexInProof_25] with w hw
      rw [logHeightLeFinrank] at hw; simpa using hw
    have h4 : arithmeticActionSubring (Polynomial.C (algebraMap _ (frameInProof n K) b)) * arithmeticActionSubring m = 0 := by rw [← map_mul, ← hBijOnGt, h1, h2]
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, specIdentity_38, ← Polynomial.coe_eval₂RingHom, ← hSP] at h4
    exact (isUnitInProof_101 hind hb0Impl).mul_right_eq_zero.1 h4
  have key : ∀ G : Polynomial (frameInProof n K), Polynomial.aeval α' G = 0 → arithmeticActionSubring G = 0 := by
    intro G hG
    obtain ⟨H, rfl⟩ := minpoly.dvd (frameInProof n K) α' hG
    rw [map_mul, hGerm_3, zero_mul]
  choose f hAnalyticOnNhdEqHdiff rEqZero hfsImpl using rep hind
  let Y : (Fin n → ℂ) → κ → ℂ := fun w k =>
    ∑ i ∈ Finset.range ((R k).natDegree + 1), f ((R k).coeff i) w * y w ^ i
  have hAnalyticAtEqAnalyticAtId : ∀ k, AnalyticAt ℂ (fun w => Y w k) 0 := fun k => by
    have h := Finset.analyticAt_sum (Finset.range ((R k).natDegree + 1))
      (fun i _ => (hAnalyticOnNhdEqHdiff ((R k).coeff i)).mul (analyticAtPiIff.pow i))
    convert h using 1
    funext w
    simp [Y, Finset.sum_apply]
  have hY0Impl : Y 0 = x := by
    funext k
    simp only [Y, rEqZero, hy0]
    rw [← hR k, Polynomial.aeval_def, hAlgebraMapIdentity_281, Polynomial.eval₂_eq_sum_range]
  have hGerm : ∀ k, ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = arithmeticActionSubring (R k) := by
    intro k
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    have e : (fun w => Y w k) = ∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i) := by
      funext w; simp [Y, Finset.sum_apply]
    calc ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i)) := by
          rw [e]; rfl
      _ = ∑ i ∈ Finset.range ((R k).natDegree + 1), Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (f ((R k).coeff i)) *
            Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) y ^ i := by simp only [map_sum, map_mul, map_pow]
      _ = _ := by simp only [hfsImpl]; rfl
  have hfunImpl : ∀ P : MvPolynomial κ K, (fun w => eval₂ K.subtype (Y w) P) =
      eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) (fun k w => Y w k) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => funext w; simp
    | add p q hp hq => rw [eval₂_add, ← hp, ← hq]; funext w; simp [eval₂_add]
    | mul_X p k hp => rw [eval₂_mul, eval₂_X, ← hp]; funext w; simp [eval₂_mul]
  set φ : K →+* Polynomial (frameInProof n K) :=
    (Polynomial.C).comp ((algebraMap (MvPolynomial (Fin n) K) (frameInProof n K)).comp MvPolynomial.C) with hφ
  have hrel : ∀ P : MvPolynomial κ K, ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) :
      Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = arithmeticActionSubring (eval₂ φ R P) := by
    intro P
    have e1 : (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))).comp ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) =
        arithmeticActionSubring.comp φ := by
      ext1 c
      show ((fun _ => (c : ℂ) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = arithmeticActionSubring (φ c)
      rw [hφ, hSP]
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, specIdentity_38, germInProof_13]
      congr 1
      funext w
      simp [efImpl]
    have e2 : (⇑(Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) ∘ fun k w => Y w k) = ⇑arithmeticActionSubring ∘ R := funext hGerm
    calc ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype)
            (fun k w => Y w k) P) := by rw [← hfunImpl]; rfl
      _ = _ := by rw [MvPolynomial.eval₂_comp_left, e1, e2, ← MvPolynomial.eval₂_comp_left]
  refine ⟨Y, hAnalyticAtEqAnalyticAtId, hY0Impl, fun i => ?_, fun P hP => ?_⟩
  · have hG : Polynomial.aeval α' (R (j i) - Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (frameInProof n K) (MvPolynomial.X i))) = 0 := by
      rw [map_sub, hR, Polynomial.aeval_C, hAlgebraMapIdentity_281, algebraMapEqAeval_14, aeval_X, ha, sub_self]
    have h1 := key _ hG
    rw [map_sub, sub_eq_zero, ← hGerm, hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, specIdentity_38, germInProof_13,
      Germ.coe_eq] at h1
    filter_upwards [h1] with w hw
    rw [hw]; simp [efImpl, ha]
  · have hG : Polynomial.aeval α' (eval₂ φ R P) = 0 := by
      have e := MvPolynomial.eval₂_comp_left (Polynomial.aeval α').toRingHom φ R P
      have e1 : (Polynomial.aeval α').toRingHom.comp φ = K.subtype := by
        ext1 c
        show Polynomial.aeval α' (φ c) = (c : ℂ)
        rw [hφ, RingHom.comp_apply, RingHom.comp_apply, Polynomial.aeval_C, hAlgebraMapIdentity_281, algebraMapEqAeval_14, MvPolynomial.aeval_C]
        rfl
      have e2 : (⇑(Polynomial.aeval α').toRingHom ∘ R) = x := funext hR
      rw [e1, e2] at e
      exact e.trans hP
    have h1 := key _ hG
    rw [← hrel, ← Germ.coe_zero, Germ.coe_eq] at h1
    exact h1

end OptimalSubvarieties.BinaryPolynomialImpl.ProjectiveVarietiesImpl
