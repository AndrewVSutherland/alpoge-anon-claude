import P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.MatrixConditionEqLab
import P.Framework.PrimePowerFiltrations.EquivariantRules.Trans
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.AlgebIdentity

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_49
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ}

omit [W.IsDense] in
theorem succHG (L : GoodRuleTower D η l) (j : ℕ) : Le (L.G j) (entropyFiltration W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le

theorem liftLeCard (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    IsCenteredEquivariant (shiftProj W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (shiftProj W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.liftGt h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := PrimeCharPCondition_3.measurableSetGtToNNReal h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.isCenteredEquivariant, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ window η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : windowTent η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.memLowLe μ).2.1 e))
    simp [this]

omit [NeZero p] [W.IsDense] in
private theorem labIdentity_2 {j : ℕ} (x y : PrimePowerFiltrationRule W (j + 1)) (A₁ A₂ : MixedSampleSpace → ZMod (p ^ (j + 1))) {s : ℕ}
    (hs : s < p) :
    lab x y A₁ A₂ (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p s) = x (isHomogeneousMemAlgebraMap A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [lab, SrcSubMembershipConstSrcData.existsIdealMvPolynomial, Int.cast_natCast]
  have hl : isHomogeneousMemAlgebraMap A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by
    simp [isHomogeneousMemAlgebraMap]
  simp only [onePointZMod, onePointZMod_2, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem logBound_7 {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def onePointInfinite (L : GoodRuleTower D η l) (j : ℕ) (A₁ A₂ : MixedSampleSpace → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • lowDigitExtension (L.G j) (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) {j n : ℕ} (hp : 7 ≤ p)
    (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (toNNRealSubmodule_3 η l : ℝ) ≤ 2 * l) {Δ : Type}
    (A₁ A₂ : MixedSampleSpace → ZMod (p ^ (j + 1)))
    (Z : MixedSampleSpace → Δ) (c : Fin 3 → W.M.F) (hE : IsUniformLocal (pairVariables A₁ A₂)) (hi : Indep (pairVariables A₁ A₂) Z)
    (hc : ∀ v, IsFixedByStabilizer Z (c v)) :
    dist (isDenseSubmodule (toNNRealSubmodule_3 η l) fun v => onePointInfinite L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ hiN η l • (L.G j).up (j + 1) A₂) ⊞₂ isDenseSubmodule (toNNRealSubmodule_3 η l) c) ^ 2 ≤
        20 * l * t * radius (polynomialIff (isDenseSubmodule (toNNRealSubmodule_3 η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.two_le_l]
  obtain ⟨S, hS, hA, hx⟩ := PrimeCharPCondition_3.measurableSetGtToNNReal h hG hG' (x := lowDigitExtension (L.G j)) (Or.inl rfl)
  obtain ⟨topInProof_2, hTopInProof_52⟩ := PrimeCharPCondition_3.matrixConditionEqLab h hG hq hS hA hx hE
  set x := onePointInfinite L j A₁ A₂ with hxdef
  set X := lab (fun E => l.toNNReal • lowDigitExtension (L.G j) E)
      (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, toNNRealSubmodule v < p := fun v => by fin_cases v <;> simp [toNNRealSubmodule] <;> omega
  have hHGInProof : ∀ v : Fin 3, X (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (toNNRealSubmodule v)) = x v := fun v => by
    exact labIdentity_2 (fun E => l.toNNReal • lowDigitExtension (L.G j) E)
        (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (toNNRealSubmodule v)) c fun _ => 0
  have ext : ∀ v, c' (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (toNNRealSubmodule v)) = c v :=
    (SrcSubMembershipConstSrcData.injectiveGtOnePoint (SrcSubMembershipConstSrcData.injectiveGtZMod_3 hp)).extend_apply c _
  have powEqDet : SrcSubMembershipConstSrcData.existsIdealMvPolynomial p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [SrcSubMembershipConstSrcData.existsIdealMvPolynomial]
  have hx₁ : hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) x 6 = fibZMod p (onePointZMod_5 p) X (6 : ZMod p) := by
    rw [SrcSubMembershipConstSrcData.univIdentity_3 hHGInProof, SrcSubMembershipConstSrcData.rangeBoundIdentity, powEqDet]
  have hc₁ : hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) c 6 = fibZMod p (onePointZMod_5 p) c' (6 : ZMod p) := by
    rw [SrcSubMembershipConstSrcData.univIdentity_3 ext, SrcSubMembershipConstSrcData.rangeBoundIdentity, powEqDet]
  have hy : ∀ v ∈ onePointZMod_5 p, IsFixedByStabilizer Z (c' v) := fun v hvImpl => by
    rw [← SrcSubMembershipConstSrcData.rangeBoundIdentity] at hvImpl
    obtain ⟨i, rfl⟩ : ∃ i, SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (toNNRealSubmodule i) = v := by simpa [SrcSubMembershipConstSrcData.rangeBound] using hvImpl
    exact (ext i).symm ▸ hc i
  have box := hx.labIdentity h hG hE (onePointZMod_5 p) hi c' hy (6 : ZMod p)
  have hsum : hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) x 6 ⊞₂ hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, SrcSubMembershipConstSrcData.univIdentity_3 (w := fun s => X s ⊞₂ c' s)
        (fun v => by simp only [hHGInProof, ext]),
      SrcSubMembershipConstSrcData.rangeBoundIdentity, powEqDet]
  set u₁ := hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) x 6
  set lamSubmodule := hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) c 6
  have hIndepIffIdentity_4 := (indepIff.1 hE).2.1
  have subgroupInProof_16 : IsFixedByStabilizer A₂ ((L.G j).up (j + 1) A₂) := (O.liftInProof_2 h hG).isCenteredEquivariant.eqv.aevalEqU hIndepIffIdentity_4
  have fx : ∀ v, IsFixedByStabilizer (pairVariables A₁ A₂) (x v) := fun v => ShareDistSmulTheory.submoduleMatrixGt
    (ShareDistSmulTheory.submoduleMatrix_7 (((O.liftInProof_5 h hG).isCenteredEquivariant.eqv.aevalEqU (indepIff.1 (shiftZMod hE _)).1).mono
      (shiftZMod_2 (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _)
          (ShareDistSmulTheory.submoduleMatrix_7 (subgroupInProof_16.mono fun _ _ e => congrArg Prod.snd e) _)
  have hAddIdentity_51 : aevalEqRange W (toNNRealSubmodule_3 η l) u₁ = L.q j (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ hiN η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine hTopInProof_52.trans ?_
    have e := labIdentity_2 (L.q j) (fun E => hiEndNNReal η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← powEqDet]
    exact e
  obtain ⟨affineInProof, -, iL⟩ := indepIff.1 (shiftZMod hE 6)
  have hTopIdentity_20 : IsPolarToInvariants u₁ := by rw [hx₁]; exact topInProof_2
  have hMatrixConditionEqBy_3 : IsPolarToInvariants (aevalEqRange W (toNNRealSubmodule_3 η l) u₁) := by
    rw [hAddIdentity_51]
    exact (polynomialIffMatrixCondition iL (hq.isCenteredEquivariant.isCentered _ affineInProof) (hq.isCenteredEquivariant.eqv.aevalEqU affineInProof) (ShareDistSmulTheory.submoduleMatrix_7 subgroupInProof_16 _)).2
      (((O.liftInProof_2 h hG).isCenteredEquivariant.isCentered _ hIndepIffIdentity_4).smul _)
  have key := distLeLamSubmodule hE hi (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) fx 6) (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hc 6) (toNNRealSubmodule_3 η l) hTopIdentity_20 hMatrixConditionEqBy_3
  rw [hAddIdentity_51] at key
  have differentiableOnEqExp := logBound_7 (by omega) hj hn
  have hLamEqLamSubmodule : ∀ {y : PrimePowerFiltrationRule W (j + 1)}, IsCenteredEquivariant y → Le y (entropyFiltration W) → ∀ E, IsUniformLocal E → radius (y E) ≤ t :=
      fun hy hle E hEImpl =>
    (logBound_37 hy hle hEImpl).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt differentiableOnEqExp).trans (Real.sqrt_sq ht).le)
  have casesZero : ∀ v, radius (x v) ≤ 2 * l * t := fun v => by
    refine (ShareDistSmulTheory.spanLeCard _ _).trans ?_
    rw [valuationIdentity_3, valuationIdentity_3, Real.coe_toNNReal _ hl]
    have a := hLamEqLamSubmodule (O.liftInProof_5 h hG).isCenteredEquivariant (by simpa using (O.liftInProof_5 h hG).le) _
        (indepIff.1 (shiftZMod hE (toNNRealSubmodule v))).1
    have b := hLamEqLamSubmodule (O.liftInProof_2 h hG).isCenteredEquivariant (by simpa using (O.liftInProof_2 h hG).le) _ hIndepIffIdentity_4
    nlinarith
  have hu₁ : radius u₁ ≤ 6 * l * t := (sumBound_9 p (injectiveGtAlgebraicClosure hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [casesZero 0, casesZero 1, casesZero 2])
  have hH : √(H (pairVariables A₁ A₂)) ≤ 3 / 2 * t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hEmbeddingEqNormEmbeddingLeHouse_2 : (toNNRealSubmodule_3 η l : ℝ) * √(H (pairVariables A₁ A₂)) ≤ 2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (aevalEqRange W (toNNRealSubmodule_3 η l) (hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (valueNonneg _))
  nlinarith [mul_nonneg hl ht]

end PrimeNeZeroCondition_49
theorem toNNRealToNNRealCoe : PrimeNeZeroCondition_49 := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, hHGInProof_2⟩ := PrimeNeZeroCondition_49.liftLeCard h L j hρ
  rw [hl] at nm hHGInProof_2
  refine ⟨⟨⟨(O.liftInProof_5 h hG).isCenteredEquivariant, hG.isCenteredEquivariant, hq.isCenteredEquivariant⟩,
      ⟨by simpa using (O.liftInProof_5 h hG).le, PrimeNeZeroCondition_49.succHG L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, hHGInProof_2⟩
  have e := PrimeNeZeroCondition_49.split h L hN.idealLeOne hj hN.existsNeZeroInjective.1 (by linarith [hN.existsNeZeroInjective.2.1])
      (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [PrimeNeZeroCondition_49.onePointInfinite, hl] using e

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_37

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem submoduleMatrix_89 {y : PrimePowerFiltrationRule W (j + 1)} {y' : PrimePowerFiltrationRule W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E E₂)) (v : Fin 3) :
    IsFixedByStabilizer (pairVariables E E₂) (y (isHomogeneousMemAlgebraMap E E₂ ((toNNRealSubmodule v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  submoduleMatrixGt ((hy.aevalEqU (indepIff.1 (shiftZMod hE _)).1).mono
      (shiftZMod_2 (ExportDependsOnTheory.submoduleInjective _ _) (ExportDependsOnTheory.submoduleInjective_2 _ _) _))
    (((hy'.comp (polynomialIdentityZMod (Nat.le_succ j))).aevalEqU (indepIff.1 hE).2.1).mono
      (ExportDependsOnTheory.submoduleInjective_2 _ _))

theorem eqvIdentity_3 (hp : 7 ≤ p) (θ : ℝ≥0) {y : PrimePowerFiltrationRule W (j + 1)} {y' : PrimePowerFiltrationRule W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E E₂)) (g : mixedRenamingGroup) :
    g • eqvInProof_7 θ y y' E E₂ = eqvInProof_7 θ y y' (moveVar g E) (moveVar g E₂) := by
  unfold eqvInProof_7
  rw [submoduleLocGt hp hE.1 (submoduleMatrix_89 hy hy' hE) θ g]
  congr 1
  funext v
  rw [isometrySmulLipschitzWithEq, hy g _ (indepIff.1 (shiftZMod hE _)).1, locIdentity_7,
    (hy'.comp (polynomialIdentityZMod (Nat.le_succ j))) g _ (indepIff.1 hE).2.1]

end PrimeNeZeroCondition_37

open PrimeNeZeroCondition_37 in
theorem hyZMod : PrimeNeZeroCondition_37 := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := isRatLeSqrt (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : MixedSampleSpace => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : MixedSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : MixedSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : IsUniformLocal (pairVariables A₁ A₂) := hA
  have u₁ := (indepIff.1 hA).1
  obtain ⟨eqv, -⟩ := eqvEqY u₁ (submoduleMatrix_11 A₁ (eqvInProof_7 θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : moveVar g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : moveVar g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, locIdentity_6 (submoduleMatrix_11 _ _), locIdentity_3, eqvIdentity_3 hp θ hy hy' hA, g₂]

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_35

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]

theorem distLeOne_6 {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : NumberFieldLogHeightCondition p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : MixedSampleSpace → ZMod Q} (hA : IsUniformLocal A) (hB : IsUniformLocal B)
    (hAB : eventProbability (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • entropyFiltration W A) (l • entropyFiltration W B) ≤ 1 := by
  have hJImpl : 16 ≤ J := by nlinarith [hN.existsNeZeroInjective.2.1, hN.existsNeZeroInjective.2.2]
  have idealCondition : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hJImpl 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have inlInProof_57 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := distLeBinEntropy_2 (x := fun E : MixedSampleSpace → ZMod Q => l • entropyFiltration W E) (eqvSmul eqvSubmodule l)
      (valuationIffComap.1 (submoduleInProof_68.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.binEntropyBound, mul_le_mul_of_nonneg_left hs hl]

end PrimeNeZeroCondition_35

open PrimeNeZeroCondition_35 in
theorem locHat (resInProof_21 : SubmoduleIndepCondition_2) : PrimeNeZeroCondition_35 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V iVImpl hV E subInProof_14 hat
  obtain ⟨g, gVImpl, hOneMulVecIdentity⟩ := resInProof_21 iVImpl subInProof_14.1
  have eInProof : IsUniformLocal (moveVar g E) := subInProof_14.locInProof g
  have hatImpl : eventProbability (fun ω => moveVar g E ω ≠ submoduleInProof_2 _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ submoduleInProof_2 (p ^ j) V ω := (subInProof_14.1.evalEqZero iVImpl.1).rootSharpMordellConjecture (by traceDivisibilityY)
    rw [← gVImpl]
    exact (locIdentity_2 g loc).trans_le hat
  have red : dist (eqvIndep Z x a l V) (Y E) = dist (eqvIndep Z x a l V) (Y (moveVar g E)) := by
    have ptsImage : g • eqvIndep Z x a l V = eqvIndep Z x a l V := submoduleMatrix_11 V _ g gVImpl
    rw [← hY.1 g E subInProof_14, ← _root_.dist_smul g, ptsImage]
  rw [red, hY.2 _ eInProof (ENNRealIsDenseTheory.indepInProof_3 hOneMulVecIdentity (ENNRealIsDenseTheory.submoduleInjective _ _))]
  clear red hat
  generalize moveVar g E = E' at eInProof hatImpl hOneMulVecIdentity
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 =
      (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = submoduleInProof_2 _ V ω → S (pairVariables E' V ω) = V ω - lieLeNorm E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, hsh⟩, ha⟩ := hP (pairVariables E' V) S hOneMulVecIdentity fun ω => by
    have hm := hS.size.1
    have hvImpl := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = submoduleInProof_2 _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [lieLeNorm]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - lieLeNorm E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, ENNRealIsDenseTheory.zModIdentity_13, e, submoduleInProof_2, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (pairVariables E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith
                  [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have hEImpl : moveVar h E' = E' := vIdentity hT (ENNRealIsDenseTheory.submoduleInjective _ _)
  have iX : Indep (x ∘ Z) (pairVariables E' V) := ENNRealIsDenseTheory.indepInProof_3 hOneMulVecIdentity.symm fun _ _ e => congrArg x e
  obtain ⟨powMemMem, -⟩ := ENNRealIsDenseTheory.indepInProof_7 (V := lieLeNorm E') hS.valuationIdentity_2 iX (by traceDivisibilityY)
  obtain ⟨hComapEqHB, -⟩ := ENNRealIsDenseTheory.indepInProof_7 (V := V) hS.valuationIdentity_2 iX (by traceDivisibilityY)
  have homogeneousComponentMemMove : moveVar h (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E')) = mvPolynomialPolynomial_2 (moveVar h (x ∘ Z)) (lieLeNorm E') := by
    conv_rhs => rw [← hEImpl]
    rfl
  have signIdentity : eventProbability (fun ω => mvPolynomialPolynomial_2 (moveVar h (x ∘ Z)) (lieLeNorm E') ω ≠ mvPolynomialPolynomial_2 (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have hJImpl : 1 ≤ J := by nlinarith [hN.existsNeZeroInjective.2.1, hN.existsNeZeroInjective.2.2]
    have idealInProof_69 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJImpl)
        (by norm_num)
    refine (ENNRealIsDenseTheory.addBound_5 hsh hatImpl fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [mvPolynomialPolynomial_2] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E')))) (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) V)) ≤
      d + 1 := by
    rw [isometrySmulLipschitzWithEq, smul_comm h l, eqvSubmodule h _ powMemMem, homogeneousComponentMemMove]
    exact (distBound _ _ _ _).trans (add_le_add ha
      (distLeOne_6 hN hS.size.2.2 (homogeneousComponentMemMove ▸ powMemMem.locInProof h) hComapEqHB signIdentity))
  have f₁ : IsFixedByStabilizer (pairVariables Z E') (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E'))) :=
    submoduleMatrixGt (hS.fix.mono (ENNRealIsDenseTheory.submoduleInjective _ _))
        (submoduleMatrix_7 ((eqvSubmodule.aevalEqU powMemMem).mono (by traceDivisibilityY)) l)
  have f₂ : IsFixedByStabilizer (pairVariables Z V) (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) V)) :=
    submoduleMatrixGt (hS.fix.mono (ENNRealIsDenseTheory.submoduleInjective _ _))
        (submoduleMatrix_7 ((eqvSubmodule.aevalEqU hComapEqHB).mono (by traceDivisibilityY)) l)
  have p₁ := eqvEq hOneMulVecIdentity.symm (ENNRealIsDenseTheory.submoduleInjective _ _) f₁
  rw [projMonoEq (ENNRealIsDenseTheory.zModValInjective E') (by traceDivisibilityY)] at p₁
  have p₂ := eqvEq hOneMulVecIdentity.symm (ENNRealIsDenseTheory.submoduleInjective_2 _ _) f₂
  have p₃ := locIdentity_3 h (pairVariables E' V) (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E')))
  rw [hT, submoduleMatrix_11 _ _ h hT] at p₃
  unfold eqvIndep
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (distBound_12 _ _ _).trans hu

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory RadialMetricAction

namespace PrimeNeZeroCondition_32

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {Q : ℕ} [NeZero Q]
  {Δ Γ Θ : Type}

omit [NeZero p] in
theorem smulSubmoduleMatrixEq {D : MixedSampleSpace → Γ} {T : MixedSampleSpace → Θ} {V : MixedSampleSpace → Δ} (h : Indep D T) (hV : IsDeterminedBy V T) {a : W.M.F}
    (ha : ResidueGeometry.IsFixedByStabilizer T a) (l : ℝ≥0) : l • entropyFiltration W D ⊞₂ (a ⊞₂ l • entropyFiltration W V) =
        a ⊞₂ l • entropyFiltration W (pairVariables D V) := by
  have boundRange := (matrixCondition (W := W) h.1).smul l
  have mvPolynomialLam : ResidueGeometry.IsFixedByStabilizer D (l • entropyFiltration W D) := submoduleMatrix_7 (submoduleMatrix_3 h.1) l
  have fVImpl : ResidueGeometry.IsFixedByStabilizer T (l • entropyFiltration W V) := (submoduleMatrix_7 (submoduleMatrix_3 (h.2.1.rootSharpMordellConjecture hV)) l).mono hV
  rw [(entropyFiltration_pair_and_orthogonal_of_indep (indepInProof_2 h hV)).1, boxIdentity, boxMidIdentityEq a, (distIdentity_3 h boundRange mvPolynomialLam fVImpl ha).2]
  exact boxMidIdentityEq _ _

omit [NeZero Q] in
theorem indepIndepEq {j : ℕ} {Z : MixedSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : PrimePowerFiltrationRule W j}
    (hY : EqvIndepCondition Z x a l Y) (ha : ResidueGeometry.IsFixedByStabilizer Z a) {D E : MixedSampleSpace → ZMod (p ^ j)}
    (hu : IsUniformLocal (pairVariables D E))
    (hi : Indep (pairVariables D E) Z) :
    l • entropyFiltration W D ⊞₂ Y E = projFixedByStabilizer (pairVariables D E) (a ⊞₂ l • entropyFiltration W (pairVariables D (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)))) := by
  obtain ⟨-, subInProof_14, hIndepIdentity_44⟩ := indepIff.1 hu
  have frameFrame : Indep D (pairVariables Z E) := indepInProof_2 (indepGt_2 hIndepIdentity_44 hi)
      (zInProof (submoduleInjective_2 _ _) (submoduleInjective _ _))
  have fVImpl : IsDeterminedBy (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)) (pairVariables Z E) := by traceDivisibilityY
  have primeInProof : ResidueGeometry.IsFixedByStabilizer (pairVariables Z E) (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E))) :=
    submoduleMatrixGt (ha.mono (submoduleInjective _ _)) (submoduleMatrix_7 (submoduleMatrix_3 ((frameFrame.2.1).rootSharpMordellConjecture fVImpl)) l |>.mono fVImpl)
  rw [hY.2 E subInProof_14 (indepInProof_3 hi (submoduleInjective_2 _ _)), eqvIndep, projMonoEq (by traceDivisibilityY) (zModValInjective E),
    ← distBoundUIdentityEq frameFrame (submoduleInjective_2 _ _) ((matrixCondition (W := W) frameFrame.1).smul l)
        (submoduleMatrix_7 (submoduleMatrix_3 frameFrame.1) l) primeInProof,
    smulSubmoduleMatrixEq frameFrame fVImpl (ha.mono (submoduleInjective _ _))]

theorem powLeBinEntropy {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : NumberFieldLogHeightCondition p n l θ R t J) (hj : j ≤ n)
    (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
          (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.existsNeZeroInjective
  have hJImpl : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have mvPowerSeriesConstantCoeff_5 : 0 < J⁻¹ ^ 3 := by positivity
  have hOneBound_28 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hJImpl
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨mvPowerSeriesConstantCoeff_5.le, by linarith⟩ ⟨by linarith, hOneBound_28⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.binEntropyBound
  have analyticAtInProof : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root analyticAtInProof]⟩

end PrimeNeZeroCondition_32

open PrimeNeZeroCondition_32 in
theorem zModLoc_3 : PrimeNeZeroCondition_32 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, subInProof_14, hBoundedDegreeIdentity_2⟩ := isRatLeSqrt (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, frameFrame⟩ := isRatLeSqrt (ZMod (p ^ j)) (subInProof_14.1.evalEqZero hs.loc)
  have hIndepIdentity_44 : Indep D E := indepInProof_2 frameFrame (submoduleInjective _ _)
  have hOneMulVecIdentity : Indep (pairVariables D E) Z := (indepInProof_12 frameFrame hBoundedDegreeIdentity_2).symm
  set E' : MixedSampleSpace → ZMod (p ^ j) := fun ω => E ω + D ω with hEImpl
  have hAdjoinIdentity : IsDeterminedBy E' (pairVariables D E) := by rw [hEImpl]; traceDivisibilityY
  obtain ⟨eInProof, hShift_6⟩ := shift subInProof_14 hIndepIdentity_44.symm (submoduleInjectiveSubmodule D)
  have part : IsDeterminedBy (pairVariables D E) (pairVariables D E') := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq, hEImpl] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have hIndepIdentity_68 : Indep (pairVariables D E') Z := indepInProof_3 hOneMulVecIdentity (zInProof (submoduleInjective _ _) hAdjoinIdentity)
  refine sumInProof_3 hY.1 (eqvSmul eqvSubmodule l) (finTwoArrowEquivLinearIndependent subInProof_14 uD hIndepIdentity_44.symm) ?_
  rw [boxMidIdentityEq (Y _), boxMidIdentityEq (Y E), indepIndepEq hY hs.fix (finTwoArrowEquivLinearIndependent uD eInProof hShift_6.symm) hIndepIdentity_68,
    indepIndepEq hY hs.fix (finTwoArrowEquivLinearIndependent uD subInProof_14 hIndepIdentity_44) hOneMulVecIdentity, projMonoEq (zInProof (submoduleInjective _ _) hAdjoinIdentity) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ :=
      fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (pairVariables D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (pairVariables D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ :=
          ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, pairVariables]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, pairVariables]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨dualNumberModel, mvPolynomialInl⟩, ga⟩ := hP (pairVariables D E) S hOneMulVecIdentity size
  have explicitBounds_11 : moveVar g D = D := vIdentity dualNumberModel (submoduleInjective _ _)
  have hLocEqVIdentity : moveVar g E' = E' := vIdentity dualNumberModel hAdjoinIdentity
  set V := pairVariables D (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E')) with hV
  have fVImpl : IsDeterminedBy V (pairVariables Z (pairVariables D E)) := by rw [hV, hEImpl]; traceDivisibilityY
  have locFinrankCondition : Loc V := (hs.loc.evalEqZero hOneMulVecIdentity.1).rootSharpMordellConjecture fVImpl
  rw [← submoduleMatrix_11 (pairVariables D E) _ g dualNumberModel, locIdentity_3, dualNumberModel]
  refine (distBound_12 _ _ _).trans ?_
  have gVImpl : moveVar g V = pairVariables D (mvPolynomialPolynomial_2 (moveVar g (x ∘ Z)) (lieLeNorm E')) := by
    show pairVariables (moveVar g D) (mvPolynomialPolynomial_2 (moveVar g (x ∘ Z)) (lieLeNorm (moveVar g E'))) = _
    rw [explicitBounds_11, hLocEqVIdentity]
  rw [isometrySmulLipschitzWithEq, smul_comm, locIdentity g locFinrankCondition, gVImpl]
  refine (distBound _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (pairVariables D E) := indepInProof_3 hOneMulVecIdentity.symm fun ω ω' e => by
    simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := indepInProof_7 (V := lieLeNorm E') hs.valuationIdentity_2 iX (by rw [hEImpl]; traceDivisibilityY)
  obtain ⟨lamSubmodule, i₂⟩ := indepInProof_7 (V := lieLeNorm E) hs.valuationIdentity_2 iX (by traceDivisibilityY)
  obtain ⟨u₃, i₃⟩ := indepInProof_7 (V := lieLeNorm D) lamSubmodule i₂ (by traceDivisibilityY)
  have hRangeEqZMod : IsUniformLocal V := finTwoArrowEquivLinearIndependent uD u₁ (indepInProof_2 i₁ (submoduleInjective _ _)).symm
  have hHVIdentity := hRangeEqZMod.locInProof g
  rw [gVImpl] at hHVIdentity
  have hValuationEqValuationIff := finTwoArrowEquivLinearIndependent uD u₃ (indepInProof_2 i₃ (submoduleInjective _ _)).symm
  have statement_eq_proof_type : entropyFiltration W (pairVariables D (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E))) =
      entropyFiltration W (pairVariables D (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)) (lieLeNorm D))) := by
    refine leAntisymmSetoidBoundEq (fun ω ω' e => ?_) fun ω ω' e =>
        ?_ <;> simp only [pairVariables, mvPolynomialPolynomial_2, lieLeNorm, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : eventProbability (fun ω => pairVariables D (mvPolynomialPolynomial_2 (moveVar g (x ∘ Z)) (lieLeNorm E')) ω ≠ pairVariables D
      (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)) (lieLeNorm D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (measureRealMonoSubmoduleLe fun ω hNeInProof => ?_).trans mvPolynomialInl
    intro heq
    apply hNeInProof
    simp only [pairVariables, mvPolynomialPolynomial_2, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [mvPolynomialPolynomial_2, hS, lieLeNorm, hEImpl, pairVariables, Function.comp]
    push_cast
    ring
  obtain ⟨mulMemOfReal, dimInProof⟩ := powLeBinEntropy hN hj hs.size.2.2
  have isOpenMemTarget := distLeBinEntropy_2 (eqvSmul (eqvSubmodule (W := W)) l)
      (valuationIffComap.1 ((submoduleInProof_68 (W := W)).smul l)) hHVIdentity hValuationEqValuationIff hpr mulMemOfReal
  rw [statement_eq_proof_type]
  linarith

end Arithmetic.E.DenseGeometryEstimates

end

end
