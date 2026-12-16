module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableMeasurableEquiv

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace OfLeAddMulLipschitzWithTheory

theorem submonoidEndEqZero (s : OnePoint K) (z : M.F) : submonoidEnd_2.isIntegralToSubring s z (⊥ : submonoidEnd_2 Λ M) = 0 := by
  rw [← submonoidEnd_2.subEqBot_7, submonoidEnd_2.matrixIdentity_50, L2Filtration.botEqZero, matrixEqZero_2]
theorem submonoidEndIdentity_2 (s : OnePoint K) (z : M.F) : submonoidEnd_2.isIntegralToSubring s z (⊤ : submonoidEnd_2 Λ M) = z.firstMoment := by
  rw [← submonoidEnd_2.subEqTop_4, submonoidEnd_2.matrixIdentity_50, L2Filtration.topEqConst, L2Filtration.matrixEqMul, one_mul]
theorem submonoidEndIdentity (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) : submonoidEnd.isIntegralToSubring s z (L2Filtration.ofLatticeElement x) = submonoidEnd_2.isIntegralToSubring s z x :=
  L2Filtration.stepIocEq (submonoidEndEqZero s z) x
theorem mulIdentity_37 (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : submonoidEnd Λ M) :
    submonoidEnd.isIntegralToSubring s z (a • ξ) = a * submonoidEnd.isIntegralToSubring s z ξ :=
  L2Filtration.mulIdentity_265 (submonoidEndEqZero s z) a ξ

omit [Infinite K] in
def stepFin (c : SaturatedFiltration M) (a : ℝ) (ha : 0 < a) : SaturatedFiltration M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun b => ⟨b / a, rfl⟩)
  deg _ := c.deg _
  anti _ _ h := c.anti ((div_le_div_iff_of_pos_right ha).2 h)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, (div_le_div_iff_of_pos_right ha).2 ht.2⟩⟩
    rw [show b / a - ε = (b - ε * a) / a by field_simp]
    exact (div_lt_div_iff_of_pos_right ha).2 ht.1
  low := by
    obtain ⟨b, hb⟩ := c.low
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩
  high := by
    obtain ⟨b, hb⟩ := c.high
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩

theorem stepFinIdentity (c : SaturatedFiltration M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (stepFin c a ha).submonoidEnd_3 Λ f = a • c.submonoidEnd_3 Λ f :=
  L2Filtration.ext (funext fun b => by
    simp only [SaturatedFiltration.submonoidEnd_3, IsL2Filtration.stepEqApp, L2Filtration.stepBoundInProof ha.ne']
    rfl)

omit [Infinite K] in
def stepConst (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : SaturatedFiltration M where
  step a := if a ≤ 0 then SaturatedFamily.const ⊤ else if a ≤ 1 then 𝔟 else SaturatedFamily.const ⊥
  fin := (toFinite ({SaturatedFamily.const (⊤ : M.Sub Unit), 𝔟, SaturatedFamily.const ⊥} : Set (SaturatedFamily M))).subset
    (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by
    split_ifs
    exacts [(SaturatedFamily.constEqZero _).1, h, (SaturatedFamily.constEqZero _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : SaturatedFamily M, 𝔠 ≤ SaturatedFamily.const (⊤ : M.Sub Unit) := fun 𝔠 => SaturatedFamily.iffIffConst.2 fun e => by
      rw [SaturatedFamily.constEqTop]
      exact le_top
    have bot : ∀ 𝔠 : SaturatedFamily M, SaturatedFamily.const (⊥ : M.Sub Unit) ≤ 𝔠 := fun 𝔠 => SaturatedFamily.iffIffConst.2 fun e => by
      rw [SaturatedFamily.constEqBot_2]
      exact bot_le
    beta_reduce
    split_ifs <;> first | exact le_rfl | exact top _ | exact bot _ | (exfalso; linarith)
  left a := by
    refine ⟨if a ≤ 0 then 1 else if a ≤ 1 then a else a - 1, by split_ifs <;> linarith,
      fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := ht
    split_ifs at h₁ ⊢ <;> first | rfl | (exfalso; linarith)
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

omit [Infinite K] in
private theorem genEqAdjoin {f : ℕ} {𝔟 limInProof_3 : SaturatedFamily M} (e : 𝔟 = limInProof_3) (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    submonoidEnd_2.gen Λ f 𝔟 h = submonoidEnd_2.gen Λ f limInProof_3 h' := by subst e; rfl

theorem stepConstEqSubmonoidEnd (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) (f : ℕ) :
    (stepConst 𝔟 h).submonoidEnd_3 Λ f = L2Filtration.ofLatticeElement (submonoidEnd_2.gen Λ f 𝔟 h) := by
  have coeffEqSupport : ∀ (S : M.Sub Unit) (hS : (SaturatedFamily.const S).HasFiniteDegree),
      submonoidEnd_2.gen Λ f (SaturatedFamily.const S) hS = submonoidEnd_2.coeffEqSupport Λ S :=
    fun S _ => submonoidEnd_2.ext fun _ => SaturatedFamily.constEqS S _
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [SaturatedFiltration.submonoidEnd_3, IsL2Filtration.stepEqApp, L2Filtration.stepEqBot_2]
  split_ifs with h₀ h₁
  · rw [← submonoidEnd_2.subEqTop_4, ← coeffEqSupport _ (SaturatedFamily.constEqZero _).1]
    exact genEqAdjoin (ite_eq_left h₀) _ _
  · exact genEqAdjoin ((ite_eq_right h₀).trans (ite_eq_left h₁)) _ _
  · rw [← submonoidEnd_2.subEqBot_7, ← coeffEqSupport _ (SaturatedFamily.constEqZero _).1]
    exact genEqAdjoin ((ite_eq_right h₀).trans (ite_eq_right h₁)) _ _

variable (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem matrixNeZero_3 (t : OnePoint K) : (toZeroMatrix t).det ≠ 0 := by
  rw [matrixEqOne_2]
  exact one_ne_zero

omit [Infinite K] in
private theorem nNRealCoePosLt : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.starPos f)

private theorem subIdentity_13 (c : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    c.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) = Λ.Q f * submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) := by
  rw [SaturatedFiltration.constSubmonoidEndEq, mul_div_cancel₀ _ (nNRealCoePosLt f).ne']

private theorem matrixIdentitySqrtSqEq (c : SaturatedFiltration M) (f : ℕ) : √(c.limUnderCofinite c) = radius (c.submonoidEnd_3 Λ f) := by
  rw [← SaturatedFiltration.matrixIdentity_123 c c f, RadialMetricAction.matrixEqPow, Real.sqrt_sq (valueNonneg _)]

private theorem distIdentity_122 : c.matrixStep c' = dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) := by
  rw [SaturatedFiltration.matrixStep, ← SaturatedFiltration.matrixIdentity_123 (Λ := Λ) c c f, ← SaturatedFiltration.matrixIdentity_123 (Λ := Λ) c' c' f,
    ← SaturatedFiltration.matrixIdentity_123 (Λ := Λ) c c' f, RadialMetricAction.matrixEqPow, RadialMetricAction.matrixEqPow, ← RadialMetricAction.integrableOnEqIoi,
    Real.sqrt_sq dist_nonneg]

private theorem negOneSmulNegNeZeroEq : c.fiber (onePointMatrix (toZeroMatrix (Λ.down f s))) = (c.submonoidEnd_3 Λ f).ringHomBound s := by
  rw [SaturatedFiltration.matrixTendstoNhdsUniqueEq]
  rcases onePointAddNegEqZeroEq (Λ.down f s) with e | e
  · rw [e]
  · rw [e]
    refine L2Filtration.ext (funext fun a => ?_)
    simp only [SaturatedFiltration.fiber, IsL2Filtration.stepEqApp]
    rw [← neg_one_smul K (homogeneousCoords _)]
    exact (c.step a).matrixMatrixIdentityEq _ (neg_ne_zero.2 one_ne_zero)

private theorem tendstoGtMatrix_22 :
    Tendsto (fun v : OnePoint K => conePairing z (c.fiber (homogeneousCoords v))) cofinite
      (𝓝 (conePairing (submonoidEnd.coeffEqSupport Λ z) (c.submonoidEnd_3 Λ f))) := by
  have lim : Tendsto (fun v => conePairing z (c.fiber (homogeneousCoords (Λ.down f v)))) cofinite
      (𝓝 (conePairing (submonoidEnd.coeffEqSupport Λ z) (c.submonoidEnd_3 Λ f))) :=
    (submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport Λ z) (c.submonoidEnd_3 Λ f)).congr fun v => by
      rw [submonoidEnd.zIdentity_3, SaturatedFiltration.matrixTendstoNhdsUniqueEq]
  have ne : (cofinite : Filter (OnePoint K)).NeBot :=
    @cofinite_neBot _ (Infinite.of_injective ((↑) : K → OnePoint K) OnePoint.coe_injective)
  have inj : Function.Injective (Λ.down f) :=
    Function.LeftInverse.injective (g := Λ.up f) (Λ.sIdentity_5 f)
  obtain ⟨r, hr⟩ := c.tendstoGtMatrix_15 z
  rwa [tendsto_nhds_unique' ne (hr.comp inj.tendsto_cofinite) lim] at hr

theorem piFiniteIccLe :
    submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) + conePairing (submonoidEnd.coeffEqSupport Λ z') (c.submonoidEnd_3 Λ f) ≤
      submonoidEnd.isIntegralToSubring s (z ⊞₂ z') (c.submonoidEnd_3 Λ f) := by
  have hr : Tendsto (fun v => conePairing (Λ.Q f • z') (c.fiber (homogeneousCoords v))) cofinite
      (𝓝 (Λ.Q f * conePairing (submonoidEnd.coeffEqSupport Λ z') (c.submonoidEnd_3 Λ f))) := by
    simpa only [RadialMetricAction.matrixIdentity_4] using (tendstoGtMatrix_22 c f z').const_mul (Λ.Q f : ℝ)
  have h := SaturatedFiltration.addBound_8 (matrixNeZero_3 (Λ.down f s)) c (Λ.Q f • z) (Λ.Q f • z') hr
  rw [← RadialMetricAction.boxIdentity, subIdentity_13, subIdentity_13, ← mul_add] at h
  exact le_of_mul_le_mul_left h (nNRealCoePosLt f)

theorem matrixBound_46 : submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) ≤ conePairing z ((c.submonoidEnd_3 Λ f).ringHomBound s) := by
  have h := SaturatedFiltration.matrixBound_3 (matrixNeZero_3 (Λ.down f s)) c (Λ.Q f • z)
  rw [subIdentity_13, negOneSmulNegNeZeroEq, RadialMetricAction.matrixIdentity_4] at h
  exact le_of_mul_le_mul_left h (nNRealCoePosLt f)

theorem subLeDist_14 : (submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z' (c.submonoidEnd_3 Λ f)) -
    (submonoidEnd.isIntegralToSubring s z (c'.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z' (c'.submonoidEnd_3 Λ f)) ≤
      dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) := by
  have h := SaturatedFiltration.subLeDist_7 (matrixNeZero_3 (Λ.down f s)) c c' (Λ.Q f • z) (Λ.Q f • z')
  rw [subIdentity_13, subIdentity_13, subIdentity_13, subIdentity_13, RadialMetricAction.distIdentity, distIdentity_122] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (nNRealCoePosLt f)

theorem subLeDist_17 :
    submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z' (c.submonoidEnd_3 Λ f) ≤ dist z z' * radius (c.submonoidEnd_3 Λ f) := by
  have h := SaturatedFiltration.subLeDist (matrixNeZero_3 (Λ.down f s)) c (Λ.Q f • z) (Λ.Q f • z')
  rw [subIdentity_13, subIdentity_13, RadialMetricAction.distIdentity, matrixIdentitySqrtSqEq] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (nNRealCoePosLt f)

theorem subIdentityMulLeftCommGt : IsGeodesicallyConcave fun z => submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) := by
  intro x y t ht
  beta_reduce
  have h := SaturatedFiltration.leOfTendstoOfTendstoConstMul (matrixNeZero_3 (Λ.down f s)) c (Λ.Q f • x) (Λ.Q f • y) t ht
  rw [← RadialMetricAction.isometrySmulClosureEq _ _ _ ht, subIdentity_13, subIdentity_13, subIdentity_13] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (nNRealCoePosLt f)

theorem matrixLeSub_3 : conePairing (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) - √(dist z z' ^ 2 + radius (c.submonoidEnd_3 Λ f) ^ 2 -
    2 * (submonoidEnd.isIntegralToSubring s z' (c.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f))) * radius (c'.submonoidEnd_3 Λ f) ≤
      submonoidEnd.isIntegralToSubring s z' (c'.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z (c'.submonoidEnd_3 Λ f) := by
  have hQ := nNRealCoePosLt (Λ := Λ) f
  have h := SaturatedFiltration.matrixLeGam (matrixNeZero_3 (Λ.down f s)) (stepFin c _ hQ) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [← SaturatedFiltration.matrixIdentity_123 (Λ := Λ) _ _ f, ← SaturatedFiltration.matrixIdentity_123 (Λ := Λ) _ _ f,
    subIdentity_13, subIdentity_13, subIdentity_13, subIdentity_13, stepFinIdentity c (Λ.starPos f), RadialMetricAction.matrixIdentity_4,
    RadialMetricAction.matrixEqPow, RadialMetricAction.valuationIdentity_3, RadialMetricAction.distIdentity, mulIdentity_37, mulIdentity_37, matrixIdentitySqrtSqEq c' f,
    show ∀ q d n a b : ℝ, (q * d) ^ 2 + (q * n) ^ 2 - 2 * (q * (q * a) - q * (q * b)) =
      q ^ 2 * (d ^ 2 + n ^ 2 - 2 * (a - b)) from fun _ _ _ _ _ => by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ.le] at h
  exact le_of_mul_le_mul_left (by linear_combination h) hQ

end OfLeAddMulLipschitzWithTheory
end BinaryForms
end ArithmeticProofFramework
