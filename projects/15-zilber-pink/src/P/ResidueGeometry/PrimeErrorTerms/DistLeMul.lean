module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.Trans
import P.Framework.PrimePowerFiltrations.EquivariantRules.Right
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanGtIndicatorIdentity

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData
open RadialMetricAction DependsOnIndATheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ} {η l : ℝ}

theorem toNNRealIdentity_4 (x y : PrimePowerFiltrationRule W n) {α : ℝ} (hα : 0 ≤ α) (E : MixedSampleSpace → ZMod (p ^ n)) :
    toNNRealInProof_10 α (x E) (y E) = normLeBoundedContinuousFunction x y α.toNNReal E := by
  rw [toNNRealInProof_10, normLeBoundedContinuousFunction, NNReal.sub_def, NNReal.coe_one, Real.coe_toNNReal _ hα]

theorem yIdentity (x y : PrimePowerFiltrationRule W n) : normLeBoundedContinuousFunction x y 1 = y := funext fun E => by simp [normLeBoundedContinuousFunction]

theorem algebraMapEqMatrixDependent {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    ∃ E' : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (pairVariables E E') := by
  obtain ⟨E', hEImpl, hind⟩ := isRatLeSqrt (ZMod (p ^ n)) hE.1
  exact ⟨E', indepIff.2 ⟨hE, hEImpl, hind.symm⟩⟩

variable [W.IsDense] {D : PrimeDigitModel W}

theorem finsuppIdentityEmpty (D : PrimeDigitModel W) (hp : 3 ≤ p) : IntegrableDoubleFactorialCondition (0 : W.M.F) := by
  simpa using D.spanGtIndicatorIdentity hp
    (coordGt (Fact.out : p.Prime).two_le (σ := Empty) Function.Embedding.ofIsEmpty) 0 (·.elim)

theorem powEqMatrixIdentity {x y : PrimePowerFiltrationRule W n} (hx : IsCenteredEquivariant x) (hy : Eqv y) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : ℤ) :
    radius (x (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ y E₂) ^ 2 = radius (x E₁) ^ 2 + radius (y E₂) ^ 2 := by
  obtain ⟨hL, h₂, hind⟩ := indepIff.1 (shiftZMod hE s)
  have key := (distIdentity_2 hind (hx.isCentered _ hL) (fun q _ => (matrixEqZero_2 q).le)
    (by simpa using hx.isCentered _ hL) (hx.eqv.aevalEqU hL) (submoduleMatrixIsClosed _).1.zero (hy.aevalEqU h₂)
    (submoduleMatrixIsClosed _).1.zero).1
  have e := conjHEEq hx.eqv hL (indepIff.1 hE).1
  simp only [boxEqTop, radius] at key e ⊢; rw [key, e]

variable (T : SubReadSurjReadData D n η l) {j : ℕ}

theorem hELeRfl (hp : 3 ≤ p) (hj : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    IntegrableDoubleFactorialCondition (T.G j E) := by
  obtain ⟨E', hEImpl⟩ := algebraMapEqMatrixDependent hE
  rcases hj.lt_or_eq with h | rfl
  · simpa [normLeBoundedContinuousFunction] using (T.spanGtIndicatorIdentity j h 0 zero_le_one E E' hEImpl).1
  · cases j with
    | zero => rw [T.valueEqZero_21]; exact finsuppIdentityEmpty D hp
    | succ m => simpa [yIdentity] using (T.spanGtIndicatorIdentity m m.lt_succ_self 1 le_rfl E E' hEImpl).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem toNNRealEqPow (h : IsAdmissibleWindow p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal E) : IntegrableDoubleFactorialCondition (toNNRealInProof_10 α (T.G j E) (T.G (j + 1) E)) ∧
      radius (toNNRealInProof_10 α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * windowMass η ∧
      dist (toNNRealInProof_10 α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * windowMass η := by
  have ha := Real.toNNReal_le_one.2 hα.2
  have m := T.matrixEqAdd_6 j hj _ ha _ ha E hE
  have m1 := T.matrixEqAdd_6 j hj _ ha 1 le_rfl E hE
  have o := T.matrixEqAdd_6 j hj 1 le_rfl 1 le_rfl E hE
  rw [yIdentity] at m1 o
  rw [toNNRealIdentity_4 _ _ hα.1, integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, m, m1, o, Real.coe_toNNReal _ hα.1]
  refine ⟨(T.spanGtIndicatorIdentity j hj _ ha E _ (algebraMapEqMatrixDependent hE).choose_spec).1, ?_, by push_cast; ring⟩
  have finsuppStrictBound : 0 ≤ windowMass η := by linarith [h.expBound_2.1, h.eta_pos]
  nlinarith [mul_nonneg (mul_nonneg hα.1 (sub_nonneg.2 hα.2)) finsuppStrictBound, mul_nonneg (sub_nonneg.2 hα.2) finsuppStrictBound]

variable {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
include hE

omit [W.IsDense] in
theorem toNNRealSubmodule_4 (hp : 7 ≤ p) {r : PrimePowerFiltrationRule W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) x 6
    IsPolarToInvariants u ∧ aevalEqRange W (toNNRealSubmodule_3 η l) u = T.q j (isHomogeneousMemAlgebraMap E₁ E₂ 6) ⊞₂ hiN η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : MixedSampleSpace → Δ) (y : Fin 3 → W.M.F), Indep (pairVariables E₁ E₂) Z → (∀ v, IsFixedByStabilizer Z (y v)) →
      hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) y 6 := by
  intro x u
  have powEqDet : existsIdealMvPolynomial p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [existsIdealMvPolynomial]
  have submoduleInProof_42 : OnePointCondition r (T.G j) := by
    rcases hr with rfl | rfl; exacts [T.addIdentity_44 j hj, T.hLtInProof_4 j hj]
  have hSubmoduleIdentity_48 := (submoduleInProof_42.smul l.toNNReal).labIdentity_2 hE
  have hu : u = fibZMod p (onePointZMod_5 p) (lab (PrimePowerFiltrationRule.mul l.toNNReal r) (PrimePowerFiltrationRule.mul l.toNNReal (T.G j)) E₁ E₂)
      (6 : ZMod p) := by rw [← powEqDet, ← rangeBoundIdentity]; exact univIdentity_3 (fun i => hSubmoduleIdentity_48 _) 6
  obtain ⟨split, topInProof_2, hCutEqMin⟩ := T.labToNNReal j hj r hr E₁ E₂ hE
  have hLabIdentityIdentity := (show OnePointCondition (T.q j) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (T.G j)) from T.hLtInProof_3 j hj).labIdentity_2 hE 6
  rw [powEqDet] at hLabIdentityIdentity
  refine ⟨hu ▸ topInProof_2, by rw [hu]; exact hCutEqMin.trans hLabIdentityIdentity, fun {Δ} Z y hZImpl hy => ?_⟩
  have inj := injectiveGtOnePoint (injectiveGtZMod_3 (p := p) hp)
  let w := Function.extend (fun i => existsIdealMvPolynomial p (toNNRealSubmodule i : ℤ)) y 0
  have fix : ∀ t ∈ onePointZMod_5 p, IsFixedByStabilizer Z (w t) := fun t _ => by
    classical
    simp only [w, Function.extend_def]
    split_ifs
    exacts [hy _, (submoduleMatrixIsClosed Z).1.zero]
  rw [univIdentity_3 (w := fun t => lab (PrimePowerFiltrationRule.mul l.toNNReal r) (PrimePowerFiltrationRule.mul l.toNNReal (T.G j)) E₁ E₂ t ⊞₂ w t)
      (fun i => congrArg₂ (· ⊞₂ ·) (hSubmoduleIdentity_48 _) (inj.extend_apply y 0 i)),
    univIdentity_3 (w := w) (fun i => inj.extend_apply y 0 i), rangeBoundIdentity, powEqDet, split Z w _ _ hZImpl fix, hu]

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem toNNRealDist (h : IsAdmissibleWindow p η l) {α : ℝ} (hα : 2 * Real.exp (windowMass η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      toNNRealSubmodule_2 η l • (toNNRealInProof_10 α (T.G j (isHomogeneousMemAlgebraMap E₁ E₂ (c v))) (T.G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * radius (x v)) ^ 2 - radius (hZImpl p c x s) ^ 2 ≤ 2 * k * lo η l * (hiEnd η l - lo η l)) ∧
    dist (((k : ℝ≥0) * toNNRealSubmodule_2 η l)⁻¹ • hZImpl p c x s)
      (toNNRealInProof_10 (α - 1 / k) (T.G j (isHomogeneousMemAlgebraMap E₁ E₂ s)) (T.G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ s)) ⊞₂
        toNNRealInProof_10 (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * windowMass η) / k := by
  intro x
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hMulLeMulIdentity : 1 / (k : ℝ) ≤ α :=
    (div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (windowMass η), h.expBound_2.1, h.eta_pos])
      kpos.le).trans hα
  have α0 : 0 ≤ α := (one_div_pos.2 kpos).le.trans hMulLeMulIdentity
  have hCoeToNNRealIdentity_6 := Real.coe_toNNReal _ α0
  have ha := Real.toNNReal_le_one.2 hα₁
  have card := onePointIdentity hc
  obtain ⟨n1, -, d1⟩ := T.zeroGe j hj _ ha (rangeBound p c) E₁ E₂ (existsIdealMvPolynomial p s) hE
    (by rw [card, hCoeToNNRealIdentity_6]; exact (div_le_iff₀' kpos).1 hα)
  have sh : OnePointCondition (normLeBoundedContinuousFunction (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) := T.addIdentity_101 j hj _ ha
  have nodeInProof : ∀ i, toNNRealSubmodule_2 η l • lab (normLeBoundedContinuousFunction (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ (existsIdealMvPolynomial p (c i)) =
      x i := fun i => by rw [sh.labIdentity_2 hE, ← toNNRealIdentity_4 _ _ α0]
  have m1 := (T.zModGt_2 j hj _ ha).1
  have hKposInProof_2 := T.eqvReflSubmoduleMatrix j hj.le
  rw [univIdentity_3
    (w := fun t => toNNRealSubmodule_2 η l • lab (normLeBoundedContinuousFunction (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ t) nodeInProof]
  rw [card] at n1 d1
  refine ⟨fun v => ?_, ?_⟩
  · dsimp only at n1; simp only [toNNRealSubmodule_2] at *
    rw [n1, ← nodeInProof v, valuationIdentity_3, valuationIdentity_3, mul_pow, mul_pow, mul_pow, sh.labIdentity_2 hE, sh.labIdentity_2 hE,
      powEqMatrixIdentity m1 hKposInProof_2.eqv hE, powEqMatrixIdentity m1 hKposInProof_2.eqv hE, hCoeToNNRealIdentity_6]
    have b : 0 ≤ lo η l ∧ lo η l ≤ hiEnd η l := by
      unfold lo hiEnd; constructor <;> nlinarith [h.two_le_l, h.eta_pos, h.eta_lt]
    have : 0 ≤ lo η l * (hiEnd η l - lo η l) := mul_nonneg b.1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hα₁ (mul_nonneg kpos.le this)]
  · have sub : α.toNNReal - (k : ℝ≥0)⁻¹ = (α - 1 / k).toNNReal := by
      rw [NNReal.sub_def, NNReal.coe_inv, NNReal.coe_natCast, hCoeToNNRealIdentity_6, one_div]
    have inv : (k : ℝ≥0)⁻¹ = (1 / (k : ℝ)).toNNReal := by
      rw [one_div, ← NNReal.coe_natCast, ← NNReal.coe_inv, Real.toNNReal_coe]
    have hsub : α.toNNReal - (k : ℝ≥0)⁻¹ ≤ 1 := tsub_le_self.trans ha
    have prodEqMul := T.zModGt_2 j hj (k : ℝ≥0)⁻¹
      (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega)))
    have mulMemSubmodule_3 := OnePointCondition.trans (fun L L' => T.addIdentity_101 j hj _ hsub L L')
      (T.zModGt_2 j hj _ hsub).1.eqv hKposInProof_2 prodEqMul.1.eqv prodEqMul.2.2
    rwa [mulMemSubmodule_3.labIdentity_2 hE, sub, inv, ← toNNRealIdentity_4 _ _ (sub_nonneg.2 hMulLeMulIdentity),
      ← toNNRealIdentity_4 _ _ (by positivity)] at d1

omit [W.IsDense] in
theorem distLeMul_6 (s : ℤ) :
    dist (hZImpl p c (fun v => T.q j (isHomogeneousMemAlgebraMap E₁ E₂ (c v)) ⊞₂ hiN η l • T.G j E₂) s)
      ((k : ℝ≥0) • (T.q j (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ hiN η l • T.G j E₂)) ≤ 7 * l * √(windowMass η) := by
  have sh : OnePointCondition (T.q j) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (T.G j)) := T.hLtInProof_3 j hj
  have card := onePointIdentity hc
  have key := T.labDist j hj (rangeBound p c) E₁ E₂ (existsIdealMvPolynomial p s) hE (by rw [card]; exact hk)
  dsimp only at key
  rw [card, sh.labIdentity_2 hE] at key
  rwa [univIdentity_3 (w := lab (T.q j) (PrimePowerFiltrationRule.mul (hiEndNNReal η l) (T.G j)) E₁ E₂)
    (z := fun v => T.q j (isHomogeneousMemAlgebraMap E₁ E₂ (c v)) ⊞₂ hiN η l • T.G j E₂) (fun i => sh.labIdentity_2 hE (c i)) s]

end ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData
