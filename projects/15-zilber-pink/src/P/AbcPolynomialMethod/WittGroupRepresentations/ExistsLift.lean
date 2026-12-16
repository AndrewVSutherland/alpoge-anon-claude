module
public import P.AbcPolynomialMethod.WittGroupRepresentations.AevalEqPolynomial
public import P.AbcPolynomialMethod.WittGroupRepresentations.AffineHeight

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem pEqQ_14 [Infinite K] {P Q : idealMvPowerSeries K dep} (h : ∀ y : Pt p ι K, ev K dep y P = ev K dep y Q) :
    P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : Pt p ι K := fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0
  have hx : (fun v : elimInr dep => (y v.1.1).coeff v.1.2) = x := funext fun v => by
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have hy := h y
  rw [ev, hx] at hy
  exact hy

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : ProjectiveVarietiesCondition dep →₀ E}

def mNePolynomial (t : ProjectiveVarietiesCondition dep →₀ E) (φ : Module.Dual K E) : idealMvPowerSeries K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem coeffEqGetD (φ : Module.Dual K E) (I : ProjectiveVarietiesCondition dep) : (mNePolynomial t φ).coeff I = φ (t I) := by
  classical
  rw [mNePolynomial, coeff_sum, Finset.sum_eq_single I (fun J _ hJImpl => by rw [coeff_monomial, if_neg hJImpl])
    fun hI => by rw [coeff_monomial, if_pos rfl, Finsupp.notMem_support_iff.mp hI, map_zero],
    coeff_monomial, if_pos rfl]

theorem supportInclusion_2 (φ : Module.Dual K E) : (mNePolynomial t φ).support ⊆ t.support := fun I hI => by
  by_contra h
  rw [mem_support_iff, coeffEqGetD, Finsupp.notMem_support_iff.mp h, map_zero] at hI
  exact hI rfl

omit [Fact p.Prime] in
theorem algebraMapIdentity_50 (φ : Module.Dual K E) (y : Pt p ι K) : ev K dep y (mNePolynomial t φ) = φ (val t y) := by
  rw [mNePolynomial, map_sum, val, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : monomial I (φ (t I)) = φ (t I) • monomial I (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem algebraMapEqY_3 (y : Pt p ι K) : Pt.map (algebraMap K K) y = y := by
  funext l
  simp only [Pt.map, Algebra.algebraMap_self, WittVector.map_id, RingHom.id_apply]

theorem exists_liftImpl {A : Type} [CommRing A] (t : ProjectiveVarietiesCondition dep →₀ E) (f : A →+* E)
    (hf : Function.Injective f) (h : ∀ I, ∃ a, f a = t I) :
    ∃ T : idealMvPowerSeries A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  refine ⟨∑ L ∈ t.support, monomial L (a L), support_sum.trans (Finset.biUnion_subset.mpr
    fun L hL => support_monomial_subset.trans (Finset.singleton_subset_iff.mpr hL)), fun I => ?_⟩
  rw [coeff_sum, Finset.sum_eq_single I (fun J _ hJImpl => by rw [coeff_monomial, if_neg hJImpl])
    fun hI => by rw [coeff_monomial, if_pos rfl]; exact hf (by
      rw [ha, map_zero, Finsupp.notMem_support_iff.mp hI]), coeff_monomial, if_pos rfl, ha]

variable [Infinite K]

theorem depEqLinearMap (h : SubmoduleFinrankBoundCondition p K t) (φ : Module.Dual K E) (y : Pt p ι K) :
    algebraicIndependentEqZero dep K y (mNePolynomial t φ) = mNePolynomial t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  pEqQ_14 (p := p) fun x => by
    simp only [depIdentity_13, algebraMapEqY_3, algebraMapIdentity_50, h.add, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]

theorem linearMapIdentity_27 (h : SubmoduleFinrankBoundCondition p K t) (φ : Module.Dual K E) (J : ProjectiveVarietiesCondition dep) :
    D p K J (mNePolynomial t φ) = mNePolynomial t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  pEqQ_14 (p := p) fun y => by
    simp only [← depIdentity_14, depEqLinearMap h, coeffEqGetD, algebraMapIdentity_50, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

theorem mulEqSupport (h : SubmoduleFinrankBoundCondition p K t) (I J : ProjectiveVarietiesCondition dep) :
    t I * t J = ∑ L ∈ t.support, aevalEqPolynomial_2 p I J L • t L := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_)
  have hc := coeffIdentity_32 (p := p) I J (mNePolynomial t φ) (supportInclusion_2 φ)
  simp only [linearMapIdentity_27 h, coeffEqGetD, LinearMap.comp_apply, LinearMap.mulRight_apply] at hc
  rw [map_sub, hc, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun L _ => (map_zsmul φ _ _).symm

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem depMembership_28 {γ : ℝ} {Q : idealMvPowerSeries K dep} (I : ProjectiveVarietiesCondition dep) (h : Q ∈ submoduleDep_6 p dep K 1 γ) :
    D p K I Q ∈ submoduleDep_6 p dep K 1 (γ - asIdealEqP p 1 I) := depIffSupport_4.mpr fun a ha => by
  obtain ⟨b, hb, hw⟩ := addIdentity_12 ha
  have hd : asIdealEqP p 1 b = asIdealEqP p 1 a + asIdealEqP p 1 I := by
    rw [depIdentity, depIdentity, depIdentity, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hw, Pi.add_apply, Nat.cast_add]
    ring
  linarith [depIffSupport_4.mp h b hb]

theorem depMembership_34 {N : ℝ} (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) (h : Q ∈ submoduleDep_5 p dep K N) :
    D p K I Q ∈ submoduleDep_5 p dep K N := depIffSupport_4.mpr fun a ha =>
  (depIffSupport_4.mp (depMembership_28 I h) a ha).trans_le (sub_le_self _ (degreeNonneg (fun _ => zero_le_one) I))

theorem valueEqZero_780 {N : ℝ} {I : ProjectiveVarietiesCondition dep} (hI : N < asIdealEqP p 1 I) {Q : idealMvPowerSeries K dep}
    (h : Q ∈ submoduleDep_5 p dep K N) : D p K I Q = 0 := by
  by_contra hNeInProof
  obtain ⟨a, ha⟩ := ne_zero_iff.mp hNeInProof
  have h1 := depIffSupport_4.mp (depMembership_28 I h) a (mem_support_iff.mpr ha)
  linarith [degreeNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a]

variable (p dep K) in
def idealMemAdjoin (N : ℝ) : ProjectiveVarietiesCondition dep →₀ Module.End K (submoduleDep_5 p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (depMembership_34 I)) <|
    (depBound_4 (p := p) N).subset fun I hI => not_lt.mp fun hlt =>
      hI (LinearMap.ext fun Q => Subtype.ext (valueEqZero_780 hlt Q.2))

theorem depIdentity_39 {N : ℝ} (I : ProjectiveVarietiesCondition dep) (Q : submoduleDep_5 p dep K N) :
    (idealMemAdjoin p dep K N I Q : idealMvPowerSeries K dep) = D p K I Q := rfl

theorem depEqPow {N : ℝ} (I : ProjectiveVarietiesCondition dep) (k : ℕ) (Q : submoduleDep_5 p dep K N) :
    ((idealMemAdjoin p dep K N I ^ k) Q : idealMvPowerSeries K dep) = (D p K I ^ k) Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, depIdentity_39]

theorem depIdentity_46 {N : ℝ} (y : Pt p ι K) (Q : submoduleDep_5 p dep K N) :
    (val (idealMemAdjoin p dep K N) y Q : idealMvPowerSeries K dep) = algebraicIndependentEqZero dep K y Q := by
  have hs : (isRelPrimeBind p dep K (Q : idealMvPowerSeries K dep)).support ⊆ (idealMemAdjoin p dep K N).support := fun I hI =>
    Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (by
      rw [← pderivIdentity_2, ← depIdentity_39, h0]
      rfl)
  rw [algebraicIndependentEqZero, add_comm, aevalIdentity_10 _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, depIdentity_39, Algebra.smul_def, depEqQ,
    ← algebraMap_eq, depEqAlgebraMap, mul_comm]

theorem depInProof_56 (N : ℝ) : SubmoduleFinrankBoundCondition p K (idealMemAdjoin p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext ((depIdentity_39 0 Q).trans (by rw [depEqOne]; rfl))
  add y y' := LinearMap.ext fun Q => Subtype.ext (by
    simp only [Module.End.mul_apply, depIdentity_46, trdegIdentity_2])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem qMemDep_8 (Q : idealMvPowerSeries K dep) : ∃ N : ℝ, Q ∈ submoduleDep_5 p dep K N := by
  exact ⟨∑ a ∈ Q.support, |asIdealEqP p 1 a| + 1, fun a ha => show asIdealEqP p 1 a < _ by
    linarith [Finset.single_le_sum (s := Q.support) (f := (|asIdealEqP p 1 ·|))
      (fun b _ => abs_nonneg _) ha, le_abs_self (asIdealEqP p 1 a)]⟩

end regular

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
