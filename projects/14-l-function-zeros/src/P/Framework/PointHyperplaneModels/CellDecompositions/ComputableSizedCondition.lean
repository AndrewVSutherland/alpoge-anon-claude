module

public import P.Framework.PointHyperplaneModels.CellDecompositions.AddIdentity
public import P.Framework.PointHyperplaneModels.CellDecompositions.AdjoinIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
open PointHyperplaneModel
namespace PerfectRingInftyTheory
section General
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem distLeMul_62 (d : FiniteMassSubmoduleSystem.LaxHom M N) (x y : M.F) :
    dist (d.mapFiltration (x ⊞₂ y)) (d.mapFiltration x ⊞₂ d.mapFiltration y) ^ 2 ≤ 2 * (conePairing (d.mapFiltration x) (d.mapFiltration y) - conePairing x y) := by
  simp only [integrableOnEqIoi, FiniteMassSubmoduleSystem.LaxHom.matrixIdentityEq_3, powEqMatrix]
  linarith [matrixBound (d.mapFiltration (x ⊞₂ y)) (d.mapFiltration x) (d.mapFiltration y), d.matrixNonpos (x ⊞₂ y) x, d.matrixNonpos (x ⊞₂ y) y,
    matrixBound x x y, matrixBound y x y, matrixEqPow x, matrixEqPow y, matrixIdentity x (x ⊞₂ y), matrixIdentity y (x ⊞₂ y),
    matrixIdentity x y]
variable (c : TopIntSmulSubData M) {x x' : M.F} (hx : L2Filtration.PairingsCancelOnSteps c.z c.z' x) (hx' : L2Filtration.PairingsCancelOnSteps c.z c.z' x')
  (y : M.F)
include hx
theorem hxTopLe : conePairing y x ≤ conePairing (c.valueNonnegPolynomialLe.mapFiltration y) x := by
  simpa only [yIdentity_11 c hx] using c.valueNonnegPolynomialLe.matrixNonpos y x
include hx'
theorem hxTopLe_2 : polynomialMvPolynomial_2 x x' (c.valueNonnegPolynomialLe.mapFiltration y) ≤ polynomialMvPolynomial_2 x x' y := by
  unfold polynomialMvPolynomial_2; linarith [hxTopLe c hx y, hxTopLe c hx' y]
omit hx in
theorem addBound_265 (topInProof : L2Filtration.IsOpposite x x') : conePairing (c.valueNonnegPolynomialLe.mapFiltration y) x ≤ conePairing y x + polynomialMvPolynomial_2 x x' y := by
  unfold polynomialMvPolynomial_2; linarith [hxTopLe c hx' y, matrixNonpos_2 topInProof (c.valueNonnegPolynomialLe.mapFiltration y)]
end General
structure ComputableSizedCondition (X : PointHyperplaneModel a) (c : TopIntSmulSubData M) : Prop where
  inv : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) c.z = c.z ∧ a.smul (valuationEqOne_7 p succSuccInjective g) c.z' = c.z'
  comapBound : ∀ i ≤ 1, L2Filtration.PairingsCancelOnSteps c.z c.z' (X.f i) ∧ L2Filtration.PairingsCancelOnSteps c.z c.z' (X.h i)
namespace ComputableSizedCondition
variable {X : PointHyperplaneModel a} {c : TopIntSmulSubData M} (h : ComputableSizedCondition X c) {η : ℝ} (Φ : ZModTailDistSigData X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem infiniteCharPEq (g : eventuallyFixingGL p) (y : M.F) :
    a.smul (valuationEqOne_7 p succSuccInjective g) (c.valueNonnegPolynomialLe.mapFiltration y) = c.valueNonnegPolynomialLe.mapFiltration (a.smul (valuationEqOne_7 p succSuccInjective g) y) :=
  appHz_4 c (a.hom _) (a.rank_hom_app _ Unit) c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem ltOrEqComapBound (i : ℕ) (hi : i ≤ 2) :
    L2Filtration.PairingsCancelOnSteps c.z c.z' (X.f i) ∧ L2Filtration.PairingsCancelOnSteps c.z c.z' (X.h i) := by
  interval_cases i
  · exact h.comapBound 0 (by norm_num)
  · exact h.comapBound 1 le_rfl
  have hz := h.inv (subgroupZMod_5 p 0 1)
  rw [subgroupZModIdentity, addIdentity_72, addIdentity_72] at hz
  have k := h.comapBound 1 le_rfl
  rw [← Equiv.swap_apply_left 1 2, ← equivIdentity_2, ← equivIdentity_3, ← hz.1, ← hz.2]
  exact ⟨(coneInProof_4 _ _).2 k.1, (coneInProof_4 _ _).2 k.2⟩
theorem comapBoundZeroLeOneLe (i : ℕ) (hi : i ≤ 2) : polynomialMvPolynomial_2 (X.f i) (X.h i) (c.valueNonnegPolynomialLe.mapFiltration Φ.H₀) ≤ η :=
  (hxTopLe_2 c (h.ltOrEqComapBound i hi).1 (h.ltOrEqComapBound i hi).2 Φ.H₀).trans (Φ.comapBoundZeroLeOneLe i hi)
theorem powLeMul_7 :
    |conePairing (c.valueNonnegPolynomialLe.mapFiltration Φ.H₀) (X.f 0) + conePairing (c.valueNonnegPolynomialLe.mapFiltration Φ.H₀) (X.f 1) - (p + 1) * radius (X.f 0) ^ 2| ≤
      3 * η := by
  have mvPolynomialInProof := h.comapBound 0 (by norm_num)
  have k1Impl := h.comapBound 1 le_rfl
  have oneMemPow : L2Filtration.IsOpposite (X.f 1) (X.h 1) := by
    rw [← Equiv.swap_apply_left 0 1, ← equivIdentity_2, ← equivIdentity_3]
    exact (coneInProof_5 _ _).2 X.antipodal
  have := abs_le.1 Φ.hMatrixBound_5; rw [abs_le]
  constructor <;> linarith [hxTopLe c mvPolynomialInProof.1 Φ.H₀, hxTopLe c k1Impl.1 Φ.H₀,
    addBound_265 c mvPolynomialInProof.2 Φ.H₀ X.antipodal, addBound_265 c k1Impl.2 Φ.H₀ oneMemPow, Φ.comapBoundZeroLeOneLe 0 (by norm_num),
    Φ.comapBoundZeroLeOneLe 1 (by norm_num), (abs_nonneg _).trans Φ.hMatrixBound_5]
omit h in
theorem addBound_335 (s) :
    polynomialMvPolynomial_2 (X.f 0) (X.h 0) (Φ.H (pointVector s)) ≤ η ∧ radius (Φ.H (pointVector s)) ≤ radius X.onePointInfty_3 + η := by
  obtain ⟨g, hg⟩ := existsInftyUIdentity s
  rw [← hg, ← Φ.hToLinearMapIdentity g _ (valueNeZero_3 0)]
  have e : ∀ u w, conePairing (a.smul (valuationEqOne_7 p succSuccInjective g) u) (a.smul (valuationEqOne_7 p succSuccInjective g) w) = conePairing u w :=
    fun u w => matrixIdentity_20 _ _ u w
  have n : radius (a.smul (valuationEqOne_7 p succSuccInjective g) Φ.H₀) = radius Φ.H₀ := coneIdentity_4 _ _ _
  refine ⟨?_, n ▸ by linarith [(abs_le.1 Φ.norm).2]⟩
  conv_lhs => rw [← equivSwapEq X g, ← equivSwapEq_2 X g]
  simpa only [polynomialMvPolynomial_2, e] using Φ.comapBoundZeroLeOneLe 0 (by norm_num)
theorem distLeMul_77 {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.valueNonnegPolynomialLe.mapFiltration (Φ.H (pointVector s) ⊞₂ t • X.h 0)) (c.valueNonnegPolynomialLe.mapFiltration (Φ.H (pointVector s)) ⊞₂ t • X.h 0) ≤
      √(2 * η) := by
  have mvPolynomialInProof := h.comapBound 0 (by norm_num)
  have key := distLeMul_62 c.valueNonnegPolynomialLe (Φ.H (pointVector s)) (t • X.h 0)
  rw [FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq_2, yIdentity_11 c mvPolynomialInProof.2, matrixIdentity_2, matrixIdentity_2] at key
  have up := addBound_265 c mvPolynomialInProof.1 (Φ.H (pointVector s)) ((boxMidIdentityEq _ _).trans X.antipodal)
  have hd := (addBound_335 Φ s).1
  unfold polynomialMvPolynomial_2 at up hd
  have m := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ 1 from ht)
    (sub_nonneg.2 (hxTopLe c mvPolynomialInProof.2 (Φ.H (pointVector s))))
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
variable [IsAlgClosed K]
theorem finsuppEqAdd (hM : M.mass = 1) : (p ^ 2 + p + 1) * (X.aevalIdentity_4 - p * radius (X.f 0) ^ 2) ≤
    matrixInProof_54 (fun s => c.valueNonnegPolynomialLe.mapFiltration (Φ.H (pointVector s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (radius X.onePointInfty_3 + η + radius (X.f 0)))) := by
  have hP := Φ.finsuppEqAdd
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have boxLePow : ∀ u v : M.F, radius (u ⊞₂ v) ≤ radius u + radius v := fun u v => by
    simpa only [radius, boxEqTop] using distBound u v 0 0
  have nb : ∀ s, radius (Φ.H (pointVector s)) + radius (t • X.h 0) ≤ radius X.onePointInfty_3 + η + radius (X.f 0) :=
    fun s => by
    rw [valuationIdentity_3, (matrixIdentity_21 X.antipodal).1]
    nlinarith [(addBound_335 Φ s).2, valueNonneg (X.f 0), (show (t : ℝ) ≤ 1 from ht)]
  set F := fun s => Φ.H (pointVector s) ⊞₂ t • X.h 0
  set G := fun s => c.valueNonnegPolynomialLe.mapFiltration (Φ.H (pointVector s)) ⊞₂ t • X.h 0
  have hA := (matrixBound_16 hM c.valueNonnegPolynomialLe F).trans ((matrixBound_36 _ G).trans
    (add_le_add le_rfl ((Finset.sum_le_sum fun s _ => distLeMul_77 h Φ ht s).trans
      (onePointEqAdd _).le)))
  have hAC := (matrixLeSum_2 F).trans ((Finset.sum_le_sum fun s _ => (boxLePow _ _).trans (nb s)).trans
    (onePointEqAdd _).le)
  have hBC := (matrixLeSum_2 G).trans ((Finset.sum_le_sum fun s _ => (boxLePow _ _).trans
    (by rw [FiniteMassSubmoduleSystem.LaxHom.matrixIdentityEq_3]; exact nb s)).trans (onePointEqAdd _).le)
  have hA0Impl : 0 ≤ matrixInProof_54 F := valueNonneg _
  have hB0 : 0 ≤ matrixInProof_54 G := valueNonneg _
  have hδ : 0 ≤ ((p : ℝ) + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hA (add_nonneg hA0Impl hB0), mul_le_mul_of_nonneg_left hAC hδ,
    mul_le_mul_of_nonneg_left hBC hδ]
end ComputableSizedCondition
theorem appHz_3 (c : TopIntSmulSubData M) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) {n n' : N.F}
    (hn : L2Filtration.IsOpposite n n')
    (hk : ∀ x, L2Filtration.PairingsCancelOnSteps n n' (FiniteMassSubmoduleSystem.mapFiltration φ hφ x)) (y : M.F) :
    conePairing (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) n ≤ conePairing (FiniteMassSubmoduleSystem.mapFiltration φ hφ (c.valueNonnegPolynomialLe.mapFiltration y)) n := by
  obtain ⟨c', hz, hz'⟩ := appTopInProof c φ hφ
  rw [appHz_4 c φ hφ c' hz hz' y]
  exact hxTopLe c' (matrixNonposMatrixIdentity c'.topInProof hn (by rw [hz]; exact hk c.z)
    (by rw [hz']; exact hk c.z')).1 _
theorem toSubmoduleBound_3 {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε := by
  have : Tendsto E (𝓝 0) (𝓝 0) := by simpa [h0] using hE.tendsto 0
  exact nhdsWithin_le_nhds (this.eventually (eventually_le_nhds hε))
end PerfectRingInftyTheory
end ArithmeticProofFramework.ResidueGeometry
