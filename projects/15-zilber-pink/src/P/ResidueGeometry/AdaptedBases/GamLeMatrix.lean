module
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FlatGram

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {X Y : MixedSampleSpace → ZMod (p ^ (m + 1))}
  (hE : IsUniformLocal (pairVariables X Y))
include hE

theorem zModIdentity_189 {x x' y y' : PrimePowerFiltrationRule W (m + 1)} (hx : ∀ E, IsUniformLocal E → x E = x' E)
    (hy : ∀ E, IsUniformLocal E → y E = y' E) : onePointSubfield_7 x y X Y = onePointSubfield_7 x' y' X Y ∧
      onePointSubfield_6 x y X Y = onePointSubfield_6 x' y' X Y ∧ ∀ s, zMod_38 x y X Y s = zMod_38 x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := indepIff.1 hE
  simp [onePointSubfield_7, onePointSubfield_6, zMod_38, hx X hX, hx Y hY, hx _ (indepIff.1 (addGt_2 hE)).1, hy Y hY,
    fun c => hx _ (indepIff.1 (IsDenseHjTheory.addGt_4 hE c)).1]

variable [W.IsDense] (S : PrimePowerFiltrationSystem D) {η l : ℝ}

theorem onePointIdentity_17 (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) :
    submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S (tendstoGtElimDistinct η l) X Y) = submoduleInProof_34 p (onePointZMod_3 p) (onePoint_3 S (tendstoGtElimDistinct η l) X Y) ∧
      ∀ s : ZMod p, dist (frobeniusLimit p (onePointZMod_3 p) (onePointSubfield S (tendstoGtElimDistinct η l) X Y) (onePointEmbedding p s))
        (zMod_25 S (tendstoGtElimDistinct η l) X Y s) ^ 2 ≤ 2 * (η * l) ^ 2 * windowMass η := by
  obtain ⟨L⟩ := strictMonoEqUniv (D := D) h
  have G := fun j (hj : j ≤ m + 1) E (hEImpl : IsUniformLocal E) =>
    (S.powIdentity_10 (filterIndicatorBase hI) (lo η l).toNNReal hj hEImpl).trans
    (congrArg _ (S.link η l h hI L j _ (hEImpl.comp (polynomialIdentityZMod hj))))
  obtain ⟨a, b, c⟩ := zModIdentity_189 hE (fun E hEImpl => (G _ le_rfl E hEImpl).trans (by
    rw [show lowDigits p (m + 1) ∘ E = E from funext fun _ => polynomialIdentityEqX _])) (G m m.le_succ)
  simpa only [onePointSubfield, onePoint_3, zMod_25, a, b, c] using toNNRealZMod h L m hE

variable {ξ : MonotoneCharZeroCondition p W.M} (s : ZMod p)

theorem addLeMatrix_8 (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) {t : ℝ} (ht : 0 < t)
    (ht1Impl : t ≤ 1) (hη : η ≤ t ^ 2) (test : radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S (tendstoGtElimDistinct η l) X Y)) ^ 2 ≤
      conePairing (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S (tendstoGtElimDistinct η l) X Y)) ξ) :
    (8 * m + 5 - (12 * radius ξ + 8) * t) * weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l) ≤
      conePairing (ξ.ringHomBound (onePointEmbedding p s)) (zMod_25 S (tendstoGtElimDistinct η l) X Y s) := by
  have n := (onePointIdentity_17 hE S h hI).2 s
  have e := powBoundInProof_115 h ht ht1Impl hη
  have k := powLeMatrix_6 (u := ξ.ringHomBound (onePointEmbedding p s)) (by
    rw [← submoduleIdentity_2, BinaryForms.submonoidEnd.matrixIdentityMatrixEq]; exact test.trans (BinaryForms.submonoidEnd.matrixBound_5 _ _ _))
    ((le_abs_self _).trans (Real.abs_le_sqrt n))
  rw [BinaryForms.submonoidEnd.matrixIdentityMatrixEq, zModEqAdd S hE ((filterIndicatorBase hI).smul _), Real.sq_sqrt ((sq_nonneg _).trans n)] at k
  nlinarith [mul_le_mul_of_nonneg_left e.1 (valueNonneg ξ), e.2]

theorem gamLeMatrix_2 {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ windowRange p)
    (test : ∀ η l, ResidueGeometry.IsAdmissibleWindow p η l → window η l ⊆ U → radius (submoduleInProof_34 p (onePointZMod_3 p)
      (onePointSubfield S (tendstoGtElimDistinct η l) X Y)) ^ 2 ≤ conePairing (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S (tendstoGtElimDistinct η l) X Y)) ξ) :
    (8 * m + 5) * weightInner p (gam U) (gam U) ≤ conePairing (ξ.ringHomBound (onePointEmbedding p s)) (zMod_25 S (gam U) X Y s) := by
  have subringInProof_22 := filterGam hU.measurableSet hI
  have hm : (1 : ℝ) ≤ 8 * m + 5 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have c1 : 1 ≤ 12 * radius ξ + 8 := by linarith [valueNonneg ξ]
  rw [← zModEqAdd S hE subringInProof_22 s]
  refine powLeMatrix_9 (12 * radius ξ + 8) fun t ht ht1Impl => ?_
  obtain ⟨η, Λ, e, hΛ, hW, hd⟩ := gamStrictBound S.seven_le hU hI (ε := t ^ 2 / (8 * m + 5)) (by positivity)
  have hI' := fun l hl => (hW l hl).trans hI
  have pf : ∀ l ∈ Λ, IsWindowRangeWeight p (tendstoGtElimDistinct η l) := fun l hl => (filterIndicatorBase (hI' l hl)).smul _
  refine ⟨zMod_25 S (∑ l ∈ Λ, tendstoGtElimDistinct η l) X Y s,
    (lt_of_pow_lt_pow_left₀ 2 ht.le ?_).le.trans (le_mul_of_one_le_left ht.le c1), ?_⟩
  · rw [dist_comm, distEqAdd_2 S hE subringInProof_22 (IsWindowRangeWeight.mprInProof pf) s]
    exact (mul_lt_mul_of_pos_left hd (by positivity)).trans_eq (by field_simp)
  · rw [zModEqAdd S hE (IsWindowRangeWeight.mprInProof pf), sumIdentity_51 hΛ hI']
    have sum := (Finset.sum_le_sum fun l hl => addLeMatrix_8 hE S s (hΛ.par l hl) (hI' l hl) ht ht1Impl
      (e.le.trans (div_le_self (sq_nonneg t) hm)) (test η l (hΛ.par l hl) (hW l hl))).trans
      (matrixBound_35 S hE pf s _)
    rw [← Finset.mul_sum] at sum
    have P0 : 0 ≤ ∑ l ∈ Λ, weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l) :=
      Finset.sum_nonneg fun l _ => MeasureTheory.integral_nonneg fun _ => by positivity
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans c1) ht.le) P0]

end ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
