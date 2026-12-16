module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistLeMul2
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound4
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound9
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound5
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistLePow2
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeanFixTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem zModGt_22 (n m : ℕ) [NeZero n] [NeZero m] :
    SubmoduleCondition_3 fun v : ZMod n × ZMod m => v.1 + ((v.2.val : ℕ) : ZMod n) := by
  intro c
  have e : {v : ZMod n × ZMod m // v.1 + ((v.2.val : ℕ) : ZMod n) = c} ≃ ZMod m :=
    { toFun := fun v => v.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, rfl⟩
        apply Subtype.ext
        simp
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem submoduleIndepIffGt {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (θ : ℝ≥0) (ξ : FamImpl w Γ) (y : FamImpl w Δ)
    {V : MixedSampleSpace → Γ × Δ} (hV : IsUniformLocal V) :
    aevalEqRange w.A.toGaussianGeometry θ (ξ.Y (fun o => (V o).1) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) ⊞₂
            y.Y (fun o => (V o).2) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) =
      ξ.Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) := by
  set A : MixedSampleSpace → Γ := fun o => (V o).1
  set X : MixedSampleSpace → Δ := fun o => (V o).2
  have h : IsUniformLocal (pairVariables A X) := hV
  obtain ⟨hA, hX, hi⟩ := indepIff.1 h
  have addBound : ∀ (ξ₁ : FamImpl w Γ) (y₁ p₁ : FamImpl w Δ),
      ξ₁.Y A ⊞₂ (y₁.Y X ⊞₂ p₁.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ p₁.Y X := fun ξ₁ y₁ p₁ =>
    (distIdentity_3 (W := w.A.toGaussianGeometry) hi (matrixCondition_2 (ξ₁.mean A hA)) (ξ₁.fix A hA) (y₁.fix X hX)
      (p₁.fix X hX)).2
  have zMod_4 : ∀ (ξ₁ ξ₂ : FamImpl w Γ) (y₁ y₂ : FamImpl w Δ),
      (ξ₁.Y A ⊞₂ ξ₂.Y A) ⊞₂ (y₁.Y X ⊞₂ y₂.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ (ξ₂.Y A ⊞₂ y₂.Y X) := by
    intro ξ₁ ξ₂ y₁ y₂
    have hm : (ξ₁.Y A ⊞₂ ξ₂.Y A).firstMoment = 0 := by rw [L2Filtration.addIdentity, ξ₁.mean A hA, ξ₂.mean A hA, add_zero]
    exact ((distIdentity_2 (W := w.A.toGaussianGeometry) hi (matrixCondition_2 (ξ₁.mean A hA)) (matrixCondition_2 (ξ₂.mean A hA))
      (matrixCondition_2 hm) (ξ₁.fix A hA) (ξ₂.fix A hA) (y₁.fix X hX) (y₂.fix X hX)).2.2).symm
  have hs := hZSubmoduleMatrixEq θ (φ := Prod.fst) (ψ := Prod.snd) (fun a b hab => by simpa using hab)
    (FamImpl.box ξ y) V hV hi (ξ.fix A hA) (y.fix X hX) (ξ.mean A hA) (y.mean X hX) rfl
  have hz : ∀ (Γ' : Type) [Fintype Γ'] (U : MixedSampleSpace → Γ'), (aevalIff : FamImpl w Γ').Y U = 0 := fun _ _ _ => rfl
  have e1 : ξ.Y A ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X ⊞₂ y.Y X ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry A =
      (ξ.Y A ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry A) ⊞₂ (θ • entropyFiltration w.A.toGaussianGeometry X ⊞₂ y.Y X) := by
    have a1 := addBound ξ (FamImpl.filterLocal θ) y
    have a2 := zMod_4 ξ (FamImpl.filterLocal θ) (add (FamImpl.filterLocal θ) y) aevalIff
    simp only [hz, RadialMetricAction.boxEqTop] at a2
    change ξ.Y A ⊞₂ (θ • entropyFiltration w.A.toGaussianGeometry X ⊞₂ y.Y X) = (ξ.Y A ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X) ⊞₂ y.Y X at a1
    change (ξ.Y A ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry A) ⊞₂ (θ • entropyFiltration w.A.toGaussianGeometry X ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ (θ • entropyFiltration w.A.toGaussianGeometry X ⊞₂ y.Y X)) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry A at a2
    rw [← a1, a2]
  have e2 : (ξ.Y A ⊞₂ y.Y X ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry A) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X =
      (ξ.Y A ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry A) ⊞₂ (θ • entropyFiltration w.A.toGaussianGeometry X ⊞₂ y.Y X) := by
    have b1Impl := zMod_4 ξ (FamImpl.filterLocal θ) y aevalIff
    simp only [hz, RadialMetricAction.boxEqTop] at b1Impl
    change (ξ.Y A ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry A) ⊞₂ y.Y X = (ξ.Y A ⊞₂ y.Y X) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry A at b1Impl
    have b2Impl := addBound (add ξ (FamImpl.filterLocal θ)) y (FamImpl.filterLocal θ)
    change (ξ.Y A ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry A) ⊞₂ (y.Y X ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X) =
      ((ξ.Y A ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry A) ⊞₂ y.Y X) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X at b2Impl
    rw [← b1Impl, ← b2Impl, RadialMetricAction.boxMidIdentityEq (y.Y X)]
  change aevalEqRange w.A.toGaussianGeometry θ (ξ.Y A ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X ⊞₂ y.Y X ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry A) = _
  rw [e1, ← e2]
  exact hs

theorem powBoundInProof_1744 (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    2 * oneInProof sc 2 + √(sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2 +
      4 * oneInProof sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2) + 4 * oneInProof sc 2 ^ 2) ≤
      oneInProof sc 3 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have e2 : oneInProof sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold oneInProof; norm_num
  have e3Impl : oneInProof sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold oneInProof; norm_num
  set r : ℝ := sc.T ^ (-(91 / 1800 : ℝ)) with hr
  set k : ℝ := sc.T ^ (1 / 100 : ℝ) with hk
  set ε : ℝ := oneInProof sc 2 with hε
  have hr0 : 0 ≤ r := by positivity
  have hk0Impl : 0 ≤ k := by positivity
  have hε0 : 0 ≤ ε := by rw [e2]; positivity
  have hLamEqBy_17 : k * ε = r ^ 2 := by
    rw [e2, hk, hr, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le, ← Real.rpow_add hT0Impl]
    norm_num
  have hCardEqLeTrans : ε ≤ r := by
    rw [e2, hr]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hsq : √(k ^ 2 + k * ε) ≤ k + r := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [hLamEqBy_17]
    nlinarith
  have hinImpl : k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2 ≤ (4 * r) ^ 2 := by
    have h1 : 4 * ε * √(k ^ 2 + k * ε) ≤ 4 * ε * (k + r) := by gcongr
    have h2 : ε * r ≤ r * r := by gcongr
    nlinarith
  have oneLeExpExp : √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 4 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hinImpl
  have h6Impl : (6 : ℝ) ≤ sc.T ^ (657 / 48600 : ℝ) := by
    have a1 : (6 : ℝ) ^ (100 : ℕ) ≤ sc.T := by
      refine le_trans ?_ hT
      calc (6 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (100 : ℕ) := by gcongr; norm_num
        _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have a2 : (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    calc (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ := a2
      _ ≤ sc.T ^ ((100 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) a1 (by positivity)
      _ ≤ sc.T ^ (657 / 48600 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h3 : 6 * r ≤ oneInProof sc 3 := by
    have : oneInProof sc 3 = r * sc.T ^ (657 / 48600 : ℝ) := by
      rw [e3Impl, hr, ← Real.rpow_add hT0Impl]; norm_num
    rw [this]
    nlinarith
  calc 2 * ε + √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 2 * r + 4 * r := by gcongr
    _ = 6 * r := by ring
    _ ≤ oneInProof sc 3 := h3

theorem distBound_179 {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂] {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : sc.T⁻¹ ≤ θ) (hOneLeExp : θ ≤ 1) (hT : TendstoNhdsCondition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (lab_2 : w.AtTopMeasureCondition sc Q a) (Jm : w.AtTopMeasureCondition sc Q (fun m μ => min (a m μ) θ)) (hSubGt_5 : w.AtTopMeasureCondition sc Q (fun m μ => a m μ - θ))
    (hZeroGe_18 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • a)) (hZeroGe_13 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (hZeroGe_17 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogLePow_18 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (hMinGt_12 : w.AtTopMeasureCondition sc Q₂ (fun m μ => min (a m μ) θ))
    {ζ : NeZeroFamZModCellData w sc q a} {hMinGt : NeZeroFamZModCellData w sc q (fun m μ => min (a m μ) θ)}
    {minInProof_12 : NeZeroFamZModCellData w sc q' (fun m μ => a m μ - θ)} {minInProof_14 : NeZeroFamZModCellData w sc q (fun m μ => a m μ - θ)}
    {minInProof_17 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • a)} {minInProof_18 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {minInProof_20 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))}
    (hζ : NeZeroSubmoduleZModData ζ) (hPowEqOne : NeZeroSubmoduleZModData hMinGt) (minInProof_13 : NeZeroSubmoduleZModData minInProof_12) (minInProof_15 : NeZeroSubmoduleZModData minInProof_14) (minInProof_16 : NeZeroSubmoduleZModData minInProof_17) (minInProof_19 : NeZeroSubmoduleZModData minInProof_18)
    (minInProof_21 : NeZeroSubmoduleZModData minInProof_20) {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (aevalEqRange w.A.toGaussianGeometry θ (aevalEqRange w.A.toGaussianGeometry 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • entropyFiltration w.A.toGaussianGeometry X' ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X') ⊞₂
        θ • entropyFiltration w.A.toGaussianGeometry Z))
      (hMinGt.Y Z ⊞₂ minInProof_12.Y X') ≤ oneInProof sc 3 := by
  have hm := zModGt_22 q q'
  let y₀ : FamImpl w (ZMod q × ZMod q') :=
    distDistBound θ Prod.snd (comapSubmodule (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm ζ.toFamImpl)
  let y₁ : FamImpl w (ZMod q × ZMod q') :=
    distDistBound θ Prod.snd (comapSubmodule (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm hMinGt.toFamImpl)
  let y₂ : FamImpl w (ZMod q × ZMod q') :=
    comapSubmodule (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm minInProof_14.toFamImpl
  let famZMod_33 : FamImpl w (ZMod q × ZMod q') := distDistBound θ Prod.snd (comapSubmodule Prod.fst toFunInvFunMap_2 hMinGt.toFamImpl)
  let y₂' : FamImpl w (ZMod q × ZMod q') := comapSubmodule Prod.snd toFunInvFunMap minInProof_12.toFamImpl
  have hA : CondSuccCondition y₀ (add y₁ y₂) (2 * oneInProof sc 2) := fun V hV =>
    TilesHXTheory.distLeMul_46 hT hQ hLogLePow_11 hq lab_2 Jm hSubGt_5 hZeroGe_18 hZeroGe_13 hZeroGe_17 hζ hPowEqOne minInProof_15 minInProof_16 minInProof_19 minInProof_21
      (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₁ : CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd y₁) famZMod_33 (oneInProof sc 2) := fun V hV =>
    TilesHXTheory.distBound_165 hOneLeExp hT hQ hLogLePow_11 hq Jm hQ₂ hLogLePow_18 hMinGt_12 hPowEqOne (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₂ : CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd y₂) y₂' (oneInProof sc 2) := fun V hV =>
    TilesHXTheory.distBound_166 hT hQ hLogLePow_11 hq hSubGt_5 minInProof_15 minInProof_13 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have hT0Impl : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hε : 0 ≤ oneInProof sc 2 := Real.rpow_nonneg hT0Impl _
  have hk0Impl : 0 ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_nonneg hT0Impl _
  set E : ℝ := 2 * oneInProof sc 2 + √(sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2 +
      4 * oneInProof sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2) + 4 * oneInProof sc 2 ^ 2) with hE
  have hC : CondSuccCondition (toExtLeMatrix 2 Prod.fst Prod.snd y₀) (add famZMod_33 y₂') E := by
    intro V hV
    have hd : dist (y₁.Y V) (y₂.Y V) ^ 2 ≤ dist (famZMod_33.Y V) (y₂'.Y V) ^ 2 + sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2 :=
      TilesHXTheory.distBound_171 hθ hOneLeExp hT hQ hLogLePow_11 hq lab_2 Jm hSubGt_5 hZeroGe_18 hQ₂ hLogLePow_18 hMinGt_12 hPowEqOne minInProof_15 minInProof_13 minInProof_16
        (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have hmid := LeOneAddRightTheory.distBound_104 hε (mul_nonneg hk0Impl hε) h₁ h₂ hV hd
    have hdl : dist (famZMod_33.Y V) (y₂'.Y V) ≤ sc.T ^ (1 / 100 : ℝ) :=
      TilesHXTheory.distLePow_23 hOneLeExp hT hQ hLogLePow_11 hq Jm hSubGt_5 hPowEqOne minInProof_13 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have hDistEqPowLePowLeft : dist (famZMod_33.Y V) (y₂'.Y V) ^ 2 ≤ (sc.T ^ (1 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hdl 2
    have hB := CondSuccCondition.toExtLeMatrix 2 Prod.fst Prod.snd hA V hV
    have hsq : dist ((toExtLeMatrix 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add famZMod_33 y₂').Y V) ^ 2 ≤
        sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2 +
          4 * oneInProof sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * oneInProof sc 2) + 4 * oneInProof sc 2 ^ 2 := by
      refine hmid.trans ?_
      gcongr
    calc dist ((toExtLeMatrix 2 Prod.fst Prod.snd y₀).Y V) ((add famZMod_33 y₂').Y V)
        ≤ dist ((toExtLeMatrix 2 Prod.fst Prod.snd y₀).Y V) ((toExtLeMatrix 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) +
          dist ((toExtLeMatrix 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add famZMod_33 y₂').Y V) := dist_triangle _ _ _
      _ ≤ E := add_le_add hB ((le_abs_self _).trans (Real.abs_le_sqrt hsq))
  have hF := CondSuccCondition.univCard θ (CondSuccCondition.distDistBound θ Prod.fst hC) (fun o => (Z o, X' o)) setoidInProof_19
  have key : dist (aevalEqRange w.A.toGaussianGeometry θ (aevalEqRange w.A.toGaussianGeometry 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • entropyFiltration w.A.toGaussianGeometry X' ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X') ⊞₂
        θ • entropyFiltration w.A.toGaussianGeometry Z))
      ((univCard θ (distDistBound θ Prod.fst (add famZMod_33 y₂'))).Y (fun o => (Z o, X' o))) ≤ E := hF
  have hreg : (univCard θ (distDistBound θ Prod.fst (add famZMod_33 y₂'))).Y (fun o => (Z o, X' o)) = hMinGt.Y Z ⊞₂ minInProof_12.Y X' :=
    submoduleIndepIffGt θ hMinGt.toFamImpl minInProof_12.toFamImpl setoidInProof_19
  rw [hreg] at key
  exact key.trans (powBoundInProof_1744 hT.1)

end ArtinLSeries.MeanFixTheory
