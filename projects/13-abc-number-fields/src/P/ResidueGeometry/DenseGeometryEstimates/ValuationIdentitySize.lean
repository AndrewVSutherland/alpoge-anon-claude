import P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LabDist
import P.Framework.PrimePowerFiltrations.EquivariantRules.Trans
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps

section

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : MixedSampleSpace → ZMod Q} {a : W.M.F} {y : PrimePowerFiltrationRule W j}

private theorem powBoundInProof_384 (hJImpl : 0 < J) (hQ : m * J ^ 5 ≤ Q) : m / Q ≤ J⁻¹ ^ 5 := by
  have hAevalGtElim : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ hAevalGtElim, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ

private theorem powBoundInProof_513 (hJImpl : 16 ≤ J) : J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJImpl
  have : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]

omit [Fact p.Prime] in
private theorem zModLePow_7 {Δ : Type} {Z : MixedSampleSpace → Δ} (hX : IsUniformLocal X) (hi : Indep X Z) (hJImpl : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E ∧ Indep E Z ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJImpl)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, hEi, hpr⟩ := AbsSubLeExpectEqSumDivCardTheory.subgroupEquivEqApp (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, hEi, le_trans (le_of_eq (ENNRealIsDenseTheory.propextSubmoduleEq fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [submoduleInProof_2, lieLeNorm]
  · push_cast
    exact powBoundInProof_384 (by linarith) hpn

private theorem zModLeDist {Γ : Type} {T : MixedSampleSpace → Γ} {S : Γ → ℤ} (hX : IsUniformLocal X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (hJImpl : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (isOpenMemTarget : ∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, LocSubmoduleCondition_2 X id J T S g ∧ ∃ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => lowDigits p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have hNormLeT := hT.symm
  obtain ⟨g, hSubmoduleSubfieldIdentity_2, hgT⟩ := addIdentity_34 (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX hNormLeT
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, distInProof_12, hWrap_2, hSubmoduleEqBy_2⟩ := zModLePow_7 hX hNormLeT (by linarith) hm hQ
  have isCMCondition_4 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := powBoundInProof_513 hJImpl
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have hIndepEqLoc : Indep (moveVar g E₀) T := hgT ▸ hWrap_2.locInProof g
  obtain ⟨hCoeffMemExpBound, hIndepGtZMod_2⟩ := ENNRealIsDenseTheory.indepGt_6 (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n)))
      (distInProof_12.locInProof g) hIndepEqLoc
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨hgT, ?_⟩, _, hCoeffMemExpBound, hIndepGtZMod_2, isOpenMemTarget _ hCoeffMemExpBound ?_, ?_⟩
  · rw [ENNRealIsDenseTheory.valueEqZero_28 fun ω h => h (congrFun hSubmoduleSubfieldIdentity_2 ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω :=
      AbsSubLeExpectEqSumDivCardTheory.locGt distInProof_12.1 (hX.1.rootSharpMordellConjecture fun ω ω' h => by simp [submoduleInProof_2, lieLeNorm, h]) fun u v => u ≠ v
    have existsMatrixFull := locIdentity_2 g hloc
    have wrap := submoduleZModLePow (V := fun ω => S (T ω)) hX
      (ENNRealIsDenseTheory.indepInProof_2 hNormLeT fun ω ω' h => by simp only [h]) hS
    refine (ENNRealIsDenseTheory.addBound_5 (existsMatrixFull.trans_le hSubmoduleEqBy_2)
      (wrap.trans (powBoundInProof_384 (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (powBoundInProof_513 hJImpl)
    simp only [not_not, moveVar, Function.comp_apply] at h₁ h₂ ⊢
    have hx : X (g.1.symm ω) = X ω + ((S (T ω) : ℤ) : ZMod Q) := congrFun hSubmoduleSubfieldIdentity_2 ω
    simp only [submoduleInProof_2, lieLeNorm] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω + ((S (T ω) : ℤ) : ZMod Q)).val : ℕ) : ℤ) = ((X ω).val : ℤ) + S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := isOpenMemTarget E₀ distInProof_12 (hSubmoduleEqBy_2.trans isCMCondition_4)
    have hred : (fun ω => lowDigits p j ((fun ω => moveVar g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = moveVar g (lowDigits p j ∘ E₀) := funext fun ω => by
      simp only [polynomialIdentityEqZMod hjn, map_sub, map_intCast, sub_add_cancel, moveVar, Function.comp_apply]
    rw [hred, ← hy g _ (distInProof_12.comp (polynomialIdentityZMod hjn)), _root_.dist_smul]
    exact h₀

private theorem insertName (ρ : ℝ≥0) (hX : IsUniformLocal X) (hjn : j ≤ n) (hJImpl : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (isOpenMemTarget : ∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    PderivGtCondition X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := zModLeDist hX hT (fun ω => (hS ω).1) hjn hJImpl hm hQ hy isOpenMemTarget
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => lowDigits p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = lowDigits p j ∘ E :=
      funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [sMulCommClassGe W g ρ a, dist_smul_eq_mul]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem addGt_45 (ρ : ℝ≥0) (hX : IsUniformLocal X) (hjn : j ≤ n) (hJImpl : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (isOpenMemTarget : ∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : PrimePowerFiltrationRule W j} {b : ℝ} (hq : DistSubmoduleCondition b y q) :
    SubmoduleIndepCondition X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, hEi, h₁, h₂⟩ := zModLeDist hX hT hS hjn hJImpl hm hQ hy isOpenMemTarget
  refine ⟨g, hg, ?_⟩
  have hind : Indep (lowDigits p j ∘ E) (submoduleInProof_2 (p ^ j) (S ∘ T)) :=
    ENNRealIsDenseTheory.indepInProof_3 (ENNRealIsDenseTheory.indepInProof_2 hEi fun ω ω' h => by simp [submoduleInProof_2, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (ENNRealIsDenseTheory.finTwoArrowEquivLinearIndependent (hE.comp (polynomialIdentityZMod hjn)) hB hind)
  rw [sMulCommClassGe W g ρ a, ← boxIdentity, ← boxIdentity, dist_smul_eq_mul]
  gcongr
  set B := submoduleInProof_2 (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (lowDigits p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (lowDigits p j ∘ E) ω + B ω) ⊞₂ q B) (y (lowDigits p j ∘ E) ⊞₂ q B) +
        dist (y (lowDigits p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((distBound_17 _ _ _).trans h₂) hle)
          ((distBound_17 _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem insertGtMul (resInProof_21 : SubmoduleIndepCondition_2) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ}
    (hN : NumberFieldLogHeightCondition p n l θ R t J)
    (hX : IsUniformLocal X) (hjn : j ≤ n) (hJImpl : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (isOpenMemTarget : ∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : PrimePowerFiltrationRule W j} {c : ℝ} (hr : Eqv r) (hGt_12 : Le r fun E => l • entropyFiltration W E)
    (hc : DistSubmoduleCondition c r fun E => ρ • y E) : idealMvPolynomial_2 X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE hEX
  obtain ⟨E₁, hCoeffMemExpBound, -, hWrap_3⟩ := zModLePow_7 hX hEX.symm (by linarith) hm hQ
  obtain ⟨h, hAddIdentity_31, hind⟩ := resInProof_21 (T := X) (Z := E) (E := E₁) hEX.symm hCoeffMemExpBound.1
  set E₀ := moveVar h E₁ with locInProof_72
  have distInProof_12 : IsUniformLocal E₀ := hCoeffMemExpBound.locInProof h
  have hSubmoduleEqBy_2 : eventProbability (fun ω => E₀ ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω :=
      AbsSubLeExpectEqSumDivCardTheory.locGt hCoeffMemExpBound.1 (hX.1.rootSharpMordellConjecture fun ω ω' h => by simp [submoduleInProof_2, lieLeNorm, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((locIdentity_2 h hloc).trans_le hWrap_3)
    refine ENNRealIsDenseTheory.propextSubmoduleEq fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun hAddIdentity_31 ω
    simp only [locInProof_72, moveVar, Function.comp_apply, submoduleInProof_2, lieLeNorm, hx]
  have isCMCondition_4 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := powBoundInProof_513 hJImpl
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := lowDigits p j ∘ E₀
  have hD : IsUniformLocal D := distInProof_12.comp (polynomialIdentityZMod hjn)
  have hEi : Indep E (pairVariables E₀ X) := hind.symm
  have hSumMemSupport := ENNRealIsDenseTheory.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE hEi
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have boundedDegree_140 := ENNRealIsDenseTheory.shift (f := D) hE hEi fun ω ω' h => by
    simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have pairInProof_27 : IsUniformLocal (pairVariables E D) :=
    ENNRealIsDenseTheory.finTwoArrowEquivLinearIndependent hE hD (ENNRealIsDenseTheory.indepInProof_2 hEi fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJImpl
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have differentiableOnEqExp : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨hNormLeX, -, hJt⟩ := hN.existsNeZeroInjective
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := hNormLeX.trans hJt
  have hCardEqBy : BinEntropyLogCondition (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have hagreeImpl : eventProbability (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤
      2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ submoduleInProof_2 _ (lieLeNorm X) ω := by
      intro ω hNeInProof heq
      refine hNeInProof ?_
      simp only [D, Function.comp_apply, heq, submoduleInProof_2, lieLeNorm, polynomialIdentityEqZMod hjn, map_intCast, id]
      push_cast
      rfl
    refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe pt).trans (hSubmoduleEqBy_2.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJImpl
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := hCardEqBy.distLeMul_2 hr hGt_12 hSumMemSupport.1 boundedDegree_140.1 hagreeImpl
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.binEntropyBound
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [dist_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (isOpenMemTarget E₀ distInProof_12 (hSubmoduleEqBy_2.trans isCMCondition_4)) ρ.2
  have hComputableGt := hc E D pairInProof_27
  calc dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • a)
      ≤ dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D) +
        dist (r E ⊞₂ ρ • y D) (r E ⊞₂ ρ • a) := by
        linarith [dist_triangle4 (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D),
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
              (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((distBound_18 _ _ _).trans ha)
          ((distBound_17 _ _ _).trans (hF.trans hl))) hComputableGt)
          ((distBound_18 _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem valuationIdentitySize (resInProof_21 : SubmoduleIndepCondition_2) : PrimeNeZeroCondition_23 := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn wrapInProof_2 hy hpmImpl isOpenMemTarget
  have hJImpl : 16 ≤ J := by obtain ⟨-, h4, hJImpl⟩ := hN.existsNeZeroInjective; nlinarith
  have hX : IsUniformLocal X := wrapInProof_2.valuationIdentity_2
  obtain ⟨-, hQ, -⟩ := wrapInProof_2.size
  exact ⟨insertName ρ hX hjn hJImpl hpmImpl hQ hy isOpenMemTarget, fun r c hr hGt_12 hc =>
      insertGtMul resInProof_21 hN hX hjn hJImpl hpmImpl hQ isOpenMemTarget hr hGt_12 hc,
    fun q b hq => addGt_45 ρ hX hjn hJImpl hpmImpl hQ hy isOpenMemTarget hq⟩

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_19
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η : ℝ}
  {l : ℝ≥0} {n : ℕ}

theorem zModGtSub (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) (i : Fin n) :
    IsCenteredEquivariant (fun A : MixedSampleSpace → ZMod (p ^ n) => toNNRealSubmodule_2 η l • (L.G (n - i)).up n A) ∧
      Le (fun A : MixedSampleSpace → ZMod (p ^ n) => toNNRealSubmodule_2 η l • (L.G (n - i)).up n A) fun A =>
          toNNRealSubmodule_2 η l • entropyFiltration W A := by
  obtain ⟨eqvRefl, -, le, -⟩ := IsGoodRule.matrixGtIndicatorBase h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, eqvRefl.eqv g E hE], fun E hE => (eqvRefl.isCentered E hE).smul _⟩,
      le.smul _⟩

theorem eqvUniv (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) : Eqv (univInProof L n) :=
  fun g E hE => by
  rw [univInProof, univInProof, spanIdentity_2]
  exact spanIdentity fun i _ => (zModGtSub h L i).1.eqv g _
      (((iffCardSubmoduleIndep (E := fun i ω => E ω i)).1 hE).1 i)

theorem univBound_3 (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) : Le (univInProof L n) fun E =>
    toNNRealSubmodule_2 η l • entropyFiltration W E :=
    fun E E' hE => by
  have mvPolynomialLeCard : IsUniformLocal fun ω (i : Fin n) => (E ω i, E' ω i) :=
    ExportDependsOnTheory.submoduleIndep hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨valuationIdentity_2, ind⟩ := (iffCardSubmoduleIndep (E := fun i ω => (E ω i, E' ω i))).1 mvPolynomialLeCard
  have one := fun i => indepIff.1 (valuationIdentity_2 i)
  have existsMatrixFull := fun i => ENNRealIsDenseTheory.shift (one i).1 (one i).2.2
      (ENNRealIsDenseTheory.submoduleInjectiveSubmodule (fun ω => E' ω i))
  beta_reduce
  rw [spanIdentity_18 (W := W) (e := fun i ω => E' ω i) (indepIff.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : MixedSampleSpace → Fin n → ZMod (p ^ n),
      (∀ i, IsUniformLocal (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      IsDeterminedBy (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      univInProof L n A ⊞₂ toNNRealSubmodule_2 η l • boxSum Finset.univ (fun i => entropyFiltration W fun ω => E' ω i) =
        boxSum Finset.univ fun i : Fin n =>
            toNNRealSubmodule_2 η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ toNNRealSubmodule_2 η l • entropyFiltration W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (zModGtSub h L i).1.eqv.aevalEqU (hA i).1
    have hV := fun i => submoduleMatrix_3 (W := W) (one i).2.1.1
    refine spanIdentity_41 ind (fun i => ⟨(zModGtSub h L i).1.isCentered _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨matrixCondition (one i).2.1.1, (hV i).mono (ENNRealIsDenseTheory.submoduleInjective_2 _ _)⟩) (fun i => ?_) _
    exact (polynomialIffMatrixCondition (hA i).2.1 ((zModGtSub h L i).1.isCentered _ (hA i).1) (hx i) (hV i)).2
        (matrixCondition (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(existsMatrixFull i).1, (existsMatrixFull i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, ENNRealIsDenseTheory.submoduleInjective _ _⟩]
  exact spanIdentity fun i _ => addIdentity_10 (zModGtSub h L i).1.eqv (zModGtSub h L i).2 (one i).1
      (one i).2.2 id

end PrimeNeZeroCondition_19

theorem namesSubmoduleSize : PrimeNeZeroCondition_19 := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : IsDeterminedBy (fun ω (i : Fin n) => ch.X i ω) (submoduleSize I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact addIdentity_10 (PrimeNeZeroCondition_19.eqvUniv h L) (PrimeNeZeroCondition_19.univBound_3 h L) hE
      (hind.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

theorem spanIdentityNotMemErase : PrimeNeZeroCondition_6 := by
  intro p _ _ W _ σ Γ _ _ Z x s i hZImpl hx hi
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hZImpl hx
  rw [← spanIdentity_4 spanInProof_19 (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

theorem hcInjective : PrimeNeZeroCondition_33 := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have hEImpl : IsUniformLocal (lowDigits p j ∘ E) := hE.comp (polynomialIdentityZMod hj)
  have hi' : Indep (lowDigits p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (lowDigits p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := hEImpl.rangeIdentity hi'
  have hG := L.good j
  have eqvRefl : IsCenteredEquivariant (offWindowDigitFiltration D η l j) := spanRange_5 fun _ =>
      (IsBoundedWeight.const 1).intermediateFieldGt (indicatorBase_2 (p := p) η l).1
  obtain ⟨topInProof, topInProof_2, on, -⟩ := aevalIdentity_5 ⟨hG.isCenteredEquivariant.isCentered _ hEImpl, (hG.isCenteredEquivariant.eqv.aevalEqU hEImpl).on hB.ge⟩
    ⟨eqvRefl.isCentered _ hEImpl, (eqvRefl.eqv.aevalEqU hEImpl).on hB.ge⟩ ((hG.injectiveNotMemRange h hEImpl).1.trans hB.top.symm)
  have keep := mulIdentity_245 p hc' topInProof (fun v =>
      (matrixIdentity_58 topInProof ⟨hG.isCenteredEquivariant.isCentered _ hEImpl, (hG.isCenteredEquivariant.eqv.aevalEqU hEImpl).on hB.ge⟩
    ⟨topInProof_2, on⟩ ((hy v).existsMvPolynomialAeval hZ')).1) α s
  simp only [PrimePowerFiltrationRule.up, boxMidIdentityEq (α • _), boxMidIdentityEq (((k : ℝ≥0) * α) • _)]
  exact keep

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3 RadialMetricAction

theorem hGStep : PrimeNeZeroCondition_34 := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have hAddEqLeSucc_2 : ((L.G j).up (j + 1)).up n = (L.G j).up n := addIdentity_22 j.le_succ hj' _
  have shift : OnePointCondition (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G (j + 1)).up n))
      (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G j).up n)) := by
    refine OnePointCondition.smul (fun L₁ L₂ hL => ?_) _
    rw [← hAddEqLeSucc_2]
    exact addIdentity_77 hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, lab (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G (j + 1)).up n))
      (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G j).up n)) E₁ E₂
      (existsIdealMvPolynomial p t) = x t := fun t => (shift.labIdentity_2 hE t).trans (hx t).symm
  have subMembership : lab (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G (j + 1)).up n)) (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G j).up n)) E₁ E₂ =
      lab (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) (L.G (j + 1))) (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G j).up (j + 1)))
        (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂) := by
    rw [← labIdentity_4 hj', ← hAddEqLeSucc_2]
  have u := polynomialIdentity_8 hj' hj' hE
  have low : IsDeterminedBy (pairVariables (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂)) (pairVariables E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (lowDigits p (j + 1) a.1, lowDigits p (j + 1) a.2)) e
  have ext := (injectiveGtOnePoint hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (toNNRealSubmodule_2 η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [univIdentity_3 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      univIdentity_3 fun v => label (c v), univIdentity_3 ext, subMembership]
    refine hq.labIdentity h hG u _ (hi.mono low fun _ _ e => e) _ (fun v hvImpl => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, existsIdealMvPolynomial p (c i) = v := by simpa [rangeBound] using hvImpl
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (windowMass η) ≤ ((rangeBound p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.expBound_2.2.2
      have e4 := h.eta_lt
      have k3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [onePointIdentity hc, NNReal.coe_one, mul_one]
      linarith
    have normLeBoundedContinuousFunction := (hG'.toNNRealLabGe h hG u (rangeBound p c) le_rfl hk' (existsIdealMvPolynomial p s)).2.1
    have statement_eq_proof_type : (fun v => (lo η l).toNNReal • lab (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (lowDigits p (j + 1) ∘ E₁)
            (lowDigits p (j + 1) ∘ E₂) v) =
        lab (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) (L.G (j + 1))) (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G j).up (j + 1)))
          (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂) := funext fun v => by
      simp only [lab, tsub_self, RadialMetricAction.valueEqZero_3, xIdentity, one_smul, boxIdentity, toNNRealSubmodule_2]
    rw [univIdentity_3 fun v => label (c v), ← label s, subMembership, ← statement_eq_proof_type]
    rw [onePointIdentity hc] at normLeBoundedContinuousFunction
    exact normLeBoundedContinuousFunction

end Arithmetic.E.DenseGeometryEstimates

end

end
