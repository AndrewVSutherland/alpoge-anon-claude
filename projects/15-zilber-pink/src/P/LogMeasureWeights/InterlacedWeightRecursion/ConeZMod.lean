module
public import P.LogMeasureWeights.InterlacedWeightRecursion.DistLeLog
public import P.GaloisReductionEstimates.UniformModularVariables.MeasurableConditionSpanRange
public import P.LogMeasureWeights.InterlacedWeightRecursion.HuDist
public import P.LogMeasureWeights.InterlacedWeightRecursion.ToNNRealEqLam
public import P.LogMeasureWeights.InterlacedWeightRecursion.MvPolynomial
public import P.LogMeasureWeights.InterlacedWeightRecursion.RangeMeasurePrime
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.CastEqValMeasurableZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane

variable {p : ℕ} [Fact p.Prime]

theorem xEqY_16 {n : ℕ} {x y : ZMod (p ^ (n + 1))}
    (hr : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n)))
    (ht : (((x).val / p ^ n : ℕ) : ZMod p) = (((y).val / p ^ n : ℕ) : ZMod p)) : x = y := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hx : x.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt x
  have hy : y.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt y
  rw [ZMod.natCast_eq_natCast_iff'] at hr
  rw [ZMod.natCast_eq_natCast_iff'] at ht
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hy)] at ht
  apply ZMod.val_injective
  rw [← Nat.div_add_mod x.val (p ^ n), ← Nat.div_add_mod y.val (p ^ n), ht, hr]

theorem zModIdentity_79 {n : ℕ} (x : ZMod (p ^ (n + 1))) :
    ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def zMod_141 (q : ℕ) (c : ZMod q) : ZMod q × ZMod q ≃ ZMod q × ZMod q where
  toFun z := (z.1 + c * z.2, z.2)
  invFun z := (z.1 - c * z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem updateGt {q : ℕ} [NeZero q] {F₁ F₂ : MixedSampleSpace → ZMod q} (h : IsUniformLocal (pairVariables F₁ F₂)) (c : ZMod q) :
    IsUniformLocal (pairVariables (fun o => F₁ o + c * F₂ o) F₂) :=
  h.comp (uniqueApplySymmApply (zMod_141 q c))


theorem zModIdentity_84 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    (((x + (p : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) =
      ((x.val : ℕ) : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) := by
  rw [zModIdentity_79, zModIdentity_79 x, zModIdentity_79 y, map_add, map_mul, map_natCast]

theorem cardCardCongrGt {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] (e : Γ ≃ Δ × Θ) :
    SubmoduleCondition_3 fun a => (e a).1 := by
  intro c
  have h₁ : Nat.card {a // (e a).1 = c} = Nat.card {x : Δ × Θ // x.1 = c} :=
    Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have e₂ : {x : Δ × Θ // x.1 = c} ≃ Θ :=
    { toFun := fun x => x.1.2
      invFun := fun t => ⟨(c, t), rfl⟩
      left_inv := fun x => by
        obtain ⟨⟨a, b⟩, h⟩ := x
        simp only at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [h₁, Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_prod, mul_comm]

theorem zModGt_25 {n : ℕ} {ρ : Type} [Fintype ρ] (v : ZMod (p ^ n))
    {A B : MixedSampleSpace → ZMod (p ^ (n + 1))} {R R' : MixedSampleSpace → ρ} {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)}
    (hu : IsUniformLocal fun o => (A o, B o, R o, R' o))
    (h₁ : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = submoduleZMod_135 o + v * submoduleZMod_136 o)
    (h₂ : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = submoduleZMod_136 o) :
    IsUniformLocal fun o => ((submoduleZMod_135 o, submoduleZMod_136 o), (((((A o)).val / p ^ n : ℕ) : ZMod p), R o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero p := ⟨hp.ne'⟩
  let red : ZMod (p ^ (n + 1)) → ZMod (p ^ n) := fun x => ((x.val : ℕ) : ZMod (p ^ n))
  let g : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ →
      ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ) :=
    fun x => (((red x.1 - v * red x.2.1, red x.2.1), ((((x.1).val / p ^ n : ℕ) : ZMod p), x.2.2.1)),
      ((((x.2.1).val / p ^ n : ℕ) : ZMod p), x.2.2.2))
  have hinj : Function.Injective g := by
    rintro ⟨a, b, r, r'⟩ ⟨a', b', s, s'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨⟨⟨hA, hB⟩, addBoundCls, hr⟩, htbImpl, hr'⟩ := h
    have hA' : red a = red a' := by rw [hB] at hA; exact sub_left_injective hA
    have ha : a = a' := xEqY_16 hA' addBoundCls
    have hb : b = b' := xEqY_16 hB htbImpl
    rw [ha, hb, hr, hr']
  have hcard : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ) =
      Fintype.card (((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ)) := by
    simp only [Fintype.card_prod, ZMod.card, pow_succ]
    ring
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, hcard⟩)
  have hc := hu.comp (cardCardCongrGt e)
  convert hc using 1
  funext o
  simp only [Function.comp_apply, e, Equiv.ofBijective_apply, g, red, h₁, h₂, add_sub_cancel_right]


theorem locInProof_48 {Γ : Type} {L : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : IsDeterminedBy L (submoduleSize I)) : Loc L :=
  ⟨I, fun x y hxy => h x y (funext fun n => hxy n (by exact_mod_cast n.2))⟩

theorem submoduleSizeUnfold_2 {W : ResidueGaussianGeometry p} [W.IsDense] {I₀ : Finset MixedAlphabetIndex} {η δ : ℝ} {u u' : W.M.F}
    (hu : DistSubmoduleSizeCondition I₀ η u) (h : dist u' u ≤ δ) : DistSubmoduleSizeCondition I₀ (η + δ) u' := by
  have hc := submoduleMatrixIsClosed (X := W.M.F) (submoduleSize I₀)
  have hC := hc.1.projIdentitySmul hc.2
  unfold DistSubmoduleSizeCondition at *
  calc dist u' (projFixedByStabilizer (submoduleSize I₀) u') ≤ dist u' (projFixedByStabilizer (submoduleSize I₀) u) := distBound_14 hC _ (projMembership hC u)
    _ ≤ dist u' u + dist u (projFixedByStabilizer (submoduleSize I₀) u) := dist_triangle _ _ _
    _ ≤ δ + η := add_le_add h hu
    _ = η + δ := add_comm _ _

theorem submoduleMatrixMono {W : ResidueGaussianGeometry p} [W.IsDense] {I₀ : Finset MixedAlphabetIndex} {Γ Δ : Type} {L : MixedSampleSpace → Γ}
    {Z : MixedSampleSpace → Δ} {δ : ℝ} (hL : IsDeterminedBy L (submoduleSize I₀)) (h : dist (entropyFiltration W L) (entropyFiltration W Z) ≤ δ) : DistSubmoduleSizeCondition I₀ δ (entropyFiltration W Z) := by
  have h0 : DistSubmoduleSizeCondition I₀ 0 (entropyFiltration W L) := submoduleSizeUnfold (IsFixedByStabilizer.mono (submoduleMatrix_3 (locInProof_48 hL)) hL)
  simpa using submoduleSizeUnfold_2 h0 (by rw [dist_comm]; exact h)


section Cone

variable {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)

theorem measurableConditionCone_2 {n : ℕ} : MeasurableCondition n (Cone.coneInProof_2 n (1 : ℝ → ℝ≥0)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold Cone.coneInProof_2; split_ifs
    · exact measurable_one
    · exact measurable_zero
  · unfold Cone.coneInProof_2; split_ifs <;> simp
  · unfold Cone.coneInProof_2; split_ifs <;> first | omega | simp
  · unfold Cone.coneInProof_2; simp [show ¬ m < n by omega]

open AeOfAllMinLtIffTheory in
theorem towerConstantsCone {n : ℕ} {ω : ℕ → ℝ → ℝ≥0} (hω : MeasurableCondition n ω) :
    towerConstants ω n = ω + Cone.coneInProof_2 n (1 : ℝ → ℝ≥0) := by
  funext i μ
  simp only [towerConstants, Cone.coneInProof_2, Pi.add_apply]
  split_ifs with h
  · simp
  · simp [hω.2.2.2 i (by omega)]

open AeOfAllMinLtIffTheory in
theorem spanRangeIdentity_17 (hW : IooCondition) {n : ℕ} {ρ' : Type} {A : MixedSampleSpace → ZMod (p ^ (n + 1))} {submoduleInProof_30 : MixedSampleSpace → ρ'}
    {ConstantCoeffRingHomCondition F₂ : MixedSampleSpace → ZMod (p ^ n)} {ω : ℕ → ℝ → ℝ≥0} (hω : MeasurableCondition n ω)
    (hred : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = ConstantCoeffRingHomCondition o) (hU : IsUniformLocal (pairVariables ConstantCoeffRingHomCondition F₂))
    (hI : Indep (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), submoduleInProof_30 o)) (pairVariables ConstantCoeffRingHomCondition F₂)) :
    (spanRange S n ω ConstantCoeffRingHomCondition ⊞₂ spanRange S n ω F₂) ⊞₂ entropyFiltration W (pairVariables A submoduleInProof_30) =
      (spanRange S n (towerConstants ω n) ConstantCoeffRingHomCondition ⊞₂ spanRange S n ω F₂) ⊞₂ entropyFiltration W (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), submoduleInProof_30 o)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set Z : MixedSampleSpace → ZMod p × ρ' := fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), submoduleInProof_30 o) with hZImpl
  have hL : IsUniformLocal ConstantCoeffRingHomCondition := hU.computableGt
  have logHeightInProof_10 : spanRange S n (Cone.coneInProof_2 n 1) ConstantCoeffRingHomCondition = entropyFiltration W ConstantCoeffRingHomCondition := by
    rw [Cone.tendstoGtSingle S hW le_rfl hL]
    congr 1
    funext o
    simp [Function.comp, lowDigits]
  have hLogDerivIdealSheafIterateLePow : Indep ConstantCoeffRingHomCondition Z :=
    hI.symm.mono (fun o o' h => congrArg Prod.fst h) (fun _ _ h => h)
  have hA : entropyFiltration W (pairVariables A submoduleInProof_30) = entropyFiltration W ConstantCoeffRingHomCondition ⊞₂ entropyFiltration W Z := by
    have h1 : entropyFiltration W (pairVariables A submoduleInProof_30) = entropyFiltration W (pairVariables ConstantCoeffRingHomCondition Z) := by
      apply leAntisymmSetoidBoundEq
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        have hPrimrecSuccEqZero_5 : A o = A o' := xEqY_16 ((hred o).trans (h1.trans (hred o').symm)) h3
        show (A o, submoduleInProof_30 o) = (A o', submoduleInProof_30 o')
        rw [hPrimrecSuccEqZero_5, h4]
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        show (ConstantCoeffRingHomCondition o, (((((A o)).val / p ^ n : ℕ) : ZMod p), submoduleInProof_30 o)) = (ConstantCoeffRingHomCondition o', (((((A o')).val / p ^ n : ℕ) : ZMod p), submoduleInProof_30 o'))
        rw [← hred o, ← hred o', h1, h2]
    rw [h1, (entropyFiltration_pair_and_orthogonal_of_indep hLogDerivIdealSheafIterateLePow).1]
  have hB : spanRange S n (towerConstants ω n) ConstantCoeffRingHomCondition = spanRange S n ω ConstantCoeffRingHomCondition ⊞₂ entropyFiltration W ConstantCoeffRingHomCondition := by
    rw [towerConstantsCone hω, Cone.addEqCastAdd S hω measurableConditionCone_2 hL, logHeightInProof_10]
  obtain ⟨ℒ, coneInProof_45, hmem, hfix, -⟩ := S.matrixEqZero_5 (IsUniformLocal.finTwoArrowEquivFinCasesGt hU)
  have hu : spanRange S n ω ConstantCoeffRingHomCondition ∈ ℒ := hmem 0 _ (Cone.coneSpanRange S hω)
  have hw : spanRange S n ω F₂ ∈ ℒ := hmem 1 _ (Cone.coneSpanRange S hω)
  have hf : entropyFiltration W ConstantCoeffRingHomCondition ∈ ℒ := logHeightInProof_10 ▸ hmem 0 _ (Cone.coneSpanRange S measurableConditionCone_2)
  have periodPair : IsDeterminedBy (fun o (α : Fin 2) => ![ConstantCoeffRingHomCondition, F₂] α o) (pairVariables ConstantCoeffRingHomCondition F₂) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have hOfAddIdentity : ∀ x ∈ ℒ, IsFixedByStabilizer (pairVariables ConstantCoeffRingHomCondition F₂) x := fun x hx => (hfix x hx).2.mono periodPair
  have key := (distIdentity_3 (W := W) hI (matrixCondition hI.1) (submoduleMatrix_3 hI.1) (hOfAddIdentity _ hf)
    (hOfAddIdentity _ (coneInProof_45.box _ hu _ hw))).2
  rw [hA, hB]
  calc (spanRange S n ω ConstantCoeffRingHomCondition ⊞₂ spanRange S n ω F₂) ⊞₂ (entropyFiltration W ConstantCoeffRingHomCondition ⊞₂ entropyFiltration W Z)
      = (entropyFiltration W Z ⊞₂ entropyFiltration W ConstantCoeffRingHomCondition) ⊞₂ (spanRange S n ω ConstantCoeffRingHomCondition ⊞₂ spanRange S n ω F₂) := by
        rw [boxMidIdentityEq (entropyFiltration W ConstantCoeffRingHomCondition) (entropyFiltration W Z), boxMidIdentityEq]
    _ = entropyFiltration W Z ⊞₂ (entropyFiltration W ConstantCoeffRingHomCondition ⊞₂ (spanRange S n ω ConstantCoeffRingHomCondition ⊞₂ spanRange S n ω F₂)) := key.symm
    _ = (entropyFiltration W ConstantCoeffRingHomCondition ⊞₂ (spanRange S n ω ConstantCoeffRingHomCondition ⊞₂ spanRange S n ω F₂)) ⊞₂ entropyFiltration W Z := boxMidIdentityEq _ _
    _ = ((spanRange S n ω ConstantCoeffRingHomCondition ⊞₂ entropyFiltration W ConstantCoeffRingHomCondition) ⊞₂ spanRange S n ω F₂) ⊞₂ entropyFiltration W Z := by
        rw [← coneInProof_45.elimInProof hf hu hw, boxMidIdentityEq (entropyFiltration W ConstantCoeffRingHomCondition) (spanRange S n ω ConstantCoeffRingHomCondition)]



theorem spanRangeIdentity_21 (hW : IooCondition) {n : ℕ} {ρ' : Type} {A B : MixedSampleSpace → ZMod (p ^ (n + 1))} {submoduleInProof_30 : MixedSampleSpace → ρ'}
    {ConstantCoeffRingHomCondition F₂ : MixedSampleSpace → ZMod (p ^ n)} {a a₀ c : ℕ → ℝ → ℝ≥0} (ha₀ : MeasurableCondition n a₀) (hc : MeasurableCondition n c)
    (hcongrImpl : ∀ i, ∀ μ ∈ windowRange p, a i μ = (a₀ + Cone.coneInProof_2 (n + 1) (1 : ℝ → ℝ≥0)) i μ)
    (coneInProof_49 : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = ConstantCoeffRingHomCondition o) (coneInProof_48 : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = F₂ o)
    (hU : IsUniformLocal (pairVariables A B)) (hI : Indep submoduleInProof_30 (pairVariables A B)) :
    (spanRange S (n + 1) a A ⊞₂ spanRange S (n + 1) c B) ⊞₂ entropyFiltration W submoduleInProof_30 =
      (spanRange S n a₀ ConstantCoeffRingHomCondition ⊞₂ spanRange S n c F₂) ⊞₂ entropyFiltration W (pairVariables A submoduleInProof_30) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hA : IsUniformLocal A := hU.computableGt
  have hB : IsUniformLocal B := (hU.comp (uniqueApplySymmApply (Equiv.prodComm _ _))).computableGt
  have ha₀' : MeasurableCondition (n + 1) a₀ :=
    ⟨ha₀.1, ha₀.2.1, ha₀.2.2.1, fun m hm => ha₀.2.2.2 m (by omega)⟩
  have hc' : MeasurableCondition (n + 1) c :=
    ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  have logHeightInProof_10 : spanRange S (n + 1) (Cone.coneInProof_2 (n + 1) 1) A = entropyFiltration W A := by
    rw [Cone.tendstoGtSingle S hW le_rfl hA]
    congr 1
    funext o
    simp [Function.comp, lowDigits]
  have hPa : spanRange S (n + 1) a A = spanRange S (n + 1) a₀ A ⊞₂ entropyFiltration W A := by
    rw [Cone.spanRangeIdentity_7 S hcongrImpl, Cone.addEqCastAdd S ha₀' measurableConditionCone_2 hA, logHeightInProof_10]
  have charZeroSubEqZero : spanRange S (n + 1) a₀ A = spanRange S n a₀ ConstantCoeffRingHomCondition := by
    rw [(Cone.submoduleMatrixEqSpanRange S ha₀ (Nat.le_succ n) hA).2]
    congr 1
    funext o
    simp [Function.comp, lowDigits, coneInProof_49]
  have hmcImpl : spanRange S (n + 1) c B = spanRange S n c F₂ := by
    rw [(Cone.submoduleMatrixEqSpanRange S hc (Nat.le_succ n) hB).2]
    congr 1
    funext o
    simp [Function.comp, lowDigits, coneInProof_48]
  have supportCoeff_37 : Indep A submoduleInProof_30 := hI.symm.mono (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => h)
  have hF : entropyFiltration W (pairVariables A submoduleInProof_30) = entropyFiltration W A ⊞₂ entropyFiltration W submoduleInProof_30 := (entropyFiltration_pair_and_orthogonal_of_indep supportCoeff_37).1
  obtain ⟨ℒ, coneInProof_45, hmem, hfix, -⟩ := S.matrixEqZero_5 (IsUniformLocal.finTwoArrowEquivFinCasesGt hU)
  have hu : spanRange S (n + 1) a₀ A ∈ ℒ := hmem 0 _ (Cone.coneSpanRange S ha₀')
  have hw : spanRange S (n + 1) c B ∈ ℒ := hmem 1 _ (Cone.coneSpanRange S hc')
  have hf : entropyFiltration W A ∈ ℒ := logHeightInProof_10 ▸ hmem 0 _ (Cone.coneSpanRange S measurableConditionCone_2)
  have periodPair : IsDeterminedBy (fun o (α : Fin 2) => ![A, B] α o) (pairVariables A B) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have hOfAddIdentity : ∀ x ∈ ℒ, IsFixedByStabilizer (pairVariables A B) x := fun x hx => (hfix x hx).2.mono periodPair
  have key := (distIdentity_3 (W := W) hI (matrixCondition hI.1) (submoduleMatrix_3 hI.1) (hOfAddIdentity _ hf)
    (hOfAddIdentity _ (coneInProof_45.box _ hu _ hw))).2
  rw [hPa, ← charZeroSubEqZero, ← hmcImpl, hF]
  set u := spanRange S (n + 1) a₀ A
  set w := spanRange S (n + 1) c B
  calc ((u ⊞₂ entropyFiltration W A) ⊞₂ w) ⊞₂ entropyFiltration W submoduleInProof_30 = (entropyFiltration W A ⊞₂ (u ⊞₂ w)) ⊞₂ entropyFiltration W submoduleInProof_30 := by
        rw [boxMidIdentityEq u (entropyFiltration W A), coneInProof_45.elimInProof hf hu hw]
    _ = entropyFiltration W submoduleInProof_30 ⊞₂ (entropyFiltration W A ⊞₂ (u ⊞₂ w)) := boxMidIdentityEq _ _
    _ = (entropyFiltration W submoduleInProof_30 ⊞₂ entropyFiltration W A) ⊞₂ (u ⊞₂ w) := key
    _ = (u ⊞₂ w) ⊞₂ (entropyFiltration W A ⊞₂ entropyFiltration W submoduleInProof_30) := by rw [boxMidIdentityEq (entropyFiltration W submoduleInProof_30) (entropyFiltration W A), boxMidIdentityEq]


end Cone

end ZeroFreeHalfPlane.CastEqValMeasurableZeroTheory
