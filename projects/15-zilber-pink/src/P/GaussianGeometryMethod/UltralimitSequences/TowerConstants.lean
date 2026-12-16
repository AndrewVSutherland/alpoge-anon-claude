module

public import P.GaussianGeometryMethod.UltralimitSequences.DistLeMul
import P.GaussianGeometryMethod.UltralimitSequences.XBelow

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

open UltrafilterFilterAtTopUniformOnData ProbabilityTheoryMeasurableIdTheory

private theorem valueNonneg_78 (n r : ℕ) : 0 ≤ inlEqOne n r := by
  unfold inlEqOne
  exact Real.sqrt_nonneg _

private theorem powIdentity_253 (n : ℕ) {r : ℕ} (hr : 0 < r) : (inlEqOne n r * r) ^ 2 = 32 * n * r + 64 * n ^
    2 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [mul_pow, inlEqOne, Real.sq_sqrt (by positivity)]
  field_simp

private theorem valueNonnegLeSqrtOfSqLeLe (n r : ℕ) : inlEqOne n r ≤ depthInProof_6 n r := by
  unfold depthInProof_6
  have he := valueNonneg_78 n r
  have h2 : 2 * inlEqOne n r ≤ √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2) := by
    calc 2 * inlEqOne n r = √((2 * inlEqOne n r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  linarith [Real.sqrt_nonneg (8 * inlEqOne n r + 4 * inlEqOne n r ^ 2)]

private theorem aLeB_7 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans ((Real.sqrt_sq_eq_abs a).symm.le.trans
    ((Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hb).le))

private theorem oneBound_6 (R : UltrafilterFilterAtTopUniformOnData) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  R.hU (R.hJImpl.eventually_ge_atTop 1)

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)

private theorem valueNonneg_79 : 0 ≤ W.z2Impl :=
  mul_nonneg (Nat.cast_nonneg _) W.hValuePos_7.le

theorem distLePow_36 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hl : W.DepLamCondition 𝔭 𝔖 r
    z) {X L Y V : submoduleProjectiveVarieties}
    {realInProof_2 lowOnePoint} (hX : R.MeasureUniformOnCondition X realInProof_2) (hL : R.MeasureUniformOnCondition L lowOnePoint) (hX' : realInProof_2 ∈ 𝔖) (hL' : lowOnePoint ∈ 𝔖) (hY : ∀ i,
             Loc (Y i))
    {β : uniformOnInProof} (hβ : R.FilterExpCondition_2 β) (filterInProof_54 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (hLe : R.RealCondition_2 L (β • X + (𝔭.finInf ^ r) • Y)) (hb : R.BelowInProof Y fun i => Real.exp (z r i) / R.J i)
    (hbig : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (realInProof_2 i) ≤ Real.exp (z 0 i))
    (hV : R.MeasureUniformOnCondition V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y
        i ω)) productUniformMeasure) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2Impl + 8 * r * W.contDiffAtEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have hd : ValuationSubringLocLocXData R 𝔭 r z X L Y realInProof_2 lowOnePoint β := ⟨hX, hL, hY, hβ, filterInProof_54, hLe, hb, hbig⟩
  have hψ : Measurable fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2] := measurable_of_countable _
  have hiV : R.ProdRealCondition V ![X, L, Y] := by
    refine zeroGtCongr (hV.1 ()) hd.detLog fun i => ?_
    have e : (fun ω α => ![X, L, Y] α i ω) =
        (fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2]) ∘ fun ω => (X i ω, L i ω, Y i ω) := by
      funext ω α
      fin_cases α <;> rfl
    rw [e]
    exact (hi i).comp measurable_id hψ
  have hs := (hd.detLogBelow hV hiV).1
  have hcVImpl : R.LocMeasureCondition_2 ![V, X] ![z 0, realInProof_2] := measureRealNonneg hV hd.detLog hiV 0 hX
  have key := fun V' (h1 : R.MeasureUniformOnCondition V' (z 0)) (h2 : R.ProdRealCondition V' ![X, L, Y]) => by
    have hst := hd.polynomialIdentity_2 W hWeightedHomogeneousComponent hc hl h1 h2
    rwa [addIdentity_218 W hWeightedHomogeneousComponent hcVImpl (measureRealNonneg h1 hd.detLog h2 0 hX) hs] at hst
  have hnn := (sq_nonneg _).trans (key V hV hiV)
  have hle := distLeE_5 W hWeightedHomogeneousComponent hc hX hL hX' hL' hY (hl.1 0 (Nat.zero_le _)).2 (hl.1 0
      (Nat.zero_le _)).1
    (r : ℝ≥0) fun V' h1 h2 => (le_abs_self _).trans (Real.abs_le_sqrt (key V' h1 h2))
  rw [sq]
  exact (mul_le_mul hle hle dist_nonneg (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt hnn).le

def TowerConstantsImpl (R : UltrafilterFilterAtTopUniformOnData) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem TowerConstantsImpl.zModIff {𝔖} {z : ℕ → ℝ} (h : TowerConstantsImpl R 𝔖 z) : z ∈ 𝔖 := by
  simpa using h 0

private theorem expIdentity_217 (z : ℕ → ℝ) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    Real.exp (z i + ((k + 1 : ℕ) : ℝ) * zModGtSub R i) =
      Real.exp (z i + (k : ℝ) * zModGtSub R i) * (2 * R.J i ^ 2 * R.P₀ i) := by
  filter_upwards [oneBound_6 R] with i hi
  rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.exp_add, expEqPow_3 hi]

private theorem finGtAdd {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg
    : W.ValuationCondition 𝔖 P)
    {z} (hz : TowerConstantsImpl R 𝔖 z) (hs : R.FilterLogCondition z) (r : ℕ) :
    W.DepLamCondition (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i := by
  refine ⟨fun α _ => ⟨hz (r + 1 - α), addGt_19 hs _⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine hg.2.2 _ (hz (r + 1 - α)) _ (hz (r + 1 - (α + 1))) ?_
    filter_upwards [expIdentity_217 z (r + 1 - (α + 1))] with i hi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    exact le_of_eq (mul_comm _ _)
  · filter_upwards [expIdentity_217 z (r + 1 - (α + 1)), oneBound_6 R, hP] with i hi hJImpl hPi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    have hMvPolynomialEqZero_2 := Finset.mem_Icc.1 (Finset.mem_filter.1 hPi).1
    have hle : (P i : ℝ) ≤ 2 * R.J i ^ 10 :=
      (Nat.cast_le.2 hMvPolynomialEqZero_2.2).trans (Nat.floor_le (by positivity))
    have hP0 : R.J i ^ 10 ≤ (R.P₀ i : ℝ) := Nat.le_ceil _
    have logHeightInProof_11 : (P i : ℝ) ≤ 2 * R.P₀ i := by linarith
    have hJP : R.J i * (P i : ℝ) ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      have h0 : (0 : ℝ) ≤ 2 * R.J i * R.P₀ i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left logHeightInProof_11 (by linarith : (0 : ℝ) ≤ R.J i),
        mul_le_mul_of_nonneg_right hJImpl h0]
    have hE := Real.exp_pos (z i + ((r + 1 - (α + 1) : ℕ) : ℝ) * zModGtSub R i)
    simp only [valuationSubringInProof.finInf, Int.cast_natCast]
    nlinarith

private theorem expBound_49 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * zModGtSub R i) := by
  filter_upwards [oneBound_6 R] with i hi
  have h1 := oneLePow_5 hi
  have hP : (1 : ℝ) ≤ R.P₀ i := oneLePowLeCeilLe hi
  have hk' : Real.exp (zModGtSub R i) ≤ Real.exp (k * zModGtSub R i) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_left (Real.log_nonneg h1) (by exact_mod_cast hk))
  rw [expEqPow_3 hi] at hk'
  have h2 : 2 * R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i := by nlinarith
  rw [Real.exp_add]
  have hE := Real.exp_pos (z i)
  nlinarith

theorem distLeMul_64 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg :
    W.ValuationCondition 𝔖 P) {z}
    (hz : TowerConstantsImpl R 𝔖 z) {X X₂ : submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition X z) (h₂ : R.MeasureUniformOnCondition X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.RealZMODCondition (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ inlEqOne R.n r * r * √W.z2Impl := by
  have hok := finInProof_4 hP
  have hs : R.FilterLogCondition z := h.2.1 ()
  have naturalInProof_3 : ∀ i, Loc (X i) := h.1 ()
  have hLocIdentity_29 : ∀ i, Loc (X₂ i) := h₂.1 ()
  have hWithZeroIdentity : R.FilterExpCondition_2 (1 : uniformOnInProof) := ⟨0, .of_forall fun i => by simp⟩
  have hNeInProof : ∀ᶠ i in (R.U : Filter ℕ), (1 : uniformOnInProof) i ≠ 0 := .of_forall fun i => one_ne_zero
  have hLe : R.RealCondition_2 X₂ ((1 : uniformOnInProof) • X + ((valuationSubringInProof.fin P).finInf ^ r) • adjoinRootMaximalIdeal (fun i => P i ^ r) X X₂) := by
    convert realCondition hc using 2 <;> funext i ω <;> simp [valuationSubringInProof.finInf]
  have hb : R.BelowInProof (adjoinRootMaximalIdeal (fun i => P i ^ r) X X₂)
      fun i => Real.exp (z i + ((r + 1 - r : ℕ) : ℝ) * zModGtSub R i) / R.J i := by
    refine belowInProof_6 _ h h₂ ?_
    filter_upwards [expBound_49 (R := R) z (k := r + 1 - r) (by omega), oneBound_6 R] with i h1 h2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hbig : ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * |(1 : uniformOnInProof) i| * Real.exp (z i) ≤ Real.exp (z i + ((r + 1 - 0 : ℕ) : ℝ) * zModGtSub R i)
          := by
    filter_upwards [expBound_49 (R := R) z (k := r + 1 - 0) (by omega), oneBound_6 R] with i h1 h2
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    nlinarith [Real.exp_pos (z i)]
  have hd : ValuationSubringLocLocXData R (.fin P) r (fun α i => z i + ((r + 1 - α : ℕ) : ℝ) * zModGtSub R i) X X₂
      (adjoinRootMaximalIdeal (fun i => P i ^ r) X X₂) z z 1 := ⟨h, h₂, locInProof_20 _ naturalInProof_3 hLocIdentity_29, hWithZeroIdentity, hNeInProof, hLe, hb, hbig⟩
  have hpos : 0 ≤ inlEqOne R.n r * r * √W.z2Impl :=
    mul_nonneg (mul_nonneg (valueNonneg_78 _ _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  refine distLeE_5 W hok hg.1 h h₂ hz.zModIff hz.zModIff (locInProof_20 (fun i => P i ^ r) naturalInProof_3 hLocIdentity_29)
    (addGt_19 hs _) (hz (r + 1 - 0)) _ fun V hV hiV => aLeB_7 hpos ?_
  have hcVImpl : R.LocMeasureCondition_2 ![V, X] ![_, z] := measureRealNonneg hV hd.detLog hiV 0 h
  have hF := famInProof_17 (FamImpl.famInProof_2 (finCasesInProof hcVImpl)) hWithZeroIdentity hNeInProof (hd.detLogBelow hV hiV).1
  have e1 : V + (1 : uniformOnInProof) • X = V + X := by
    funext i ω
    simp
  rw [e1] at hF
  have hclImpl := hg.2.1 ![V, X] _ hcVImpl (fun α => by fin_cases α; exacts [hz (r + 1 - 0), hz.zModIff]) (by
    filter_upwards [hbig] with i hi
    simpa using hi)
  have hst := hd.polynomialIdentity_2 W hok hg.1 (W.finGtAdd hP hg hz hs r) hV hiV
  have hcd : W.contDiffAtEqFderiv (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := hclImpl _ (rangeMembership_6 W hF (r : ℝ≥0) 0) _ (rangeMembership_6
      W hF 1 1)
  rw [e1, hcd, mul_zero, add_zero] at hst
  rw [mul_pow, powIdentity_253 R.n hr, Real.sq_sqrt W.valueNonneg_79]
  exact hst

private theorem distLePow_44 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof
    i) (hg : W.ValuationCondition 𝔖 P) {x y}
    (hx : TowerConstantsImpl R 𝔖 x) (hy : TowerConstantsImpl R 𝔖 y) {X X' Y : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y])
    (h' : R.LocMeasureCondition_2 ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.RealZMODCondition (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * inlEqOne R.n r + 4 * inlEqOne R.n r ^ 2) * r * √W.z2Impl := by
  have hok := finInProof_4 hP
  have hF : FamImpl R ![X, Y] := FamImpl.famInProof_2 h
  have hF' : FamImpl R ![X', Y] := FamImpl.famInProof_2 h'
  have hδ := W.distLeMul_64 hP hg hx (X := X) (X₂ := X') (h.addGtLog 0) (h'.addGtLog 0) hr hc
  have hip : matrixInProof (W.ζ r X) (W.ζ r Y) ≤ matrixInProof (W.ζ r X') (W.ζ r Y) :=
    ((matrixEqZero_50 W hF (α := 0) (γ := 1) (by decide) _ _).trans (matrixEqZero_50 W hF' (α := 0) (γ := 1) (by decide)
        _ _).symm).le
  have hsq := distLePow_3 W hok hip hδ
  have hclImpl := hg.1 ![X, Y] ![x, y] h (fun α => by fin_cases α; exacts [hx.zModIff, hy.zModIff])
  have hcd : W.contDiffAtEqFderiv (.fin P) (W.ζ r Y) (W.ζ r X) = 0 := hclImpl _ (rangeMembership_6 W hF (r : ℝ≥0) 0) _ (rangeMembership_6 W hF
      (r : ℝ≥0) 1)
  rw [hcd, W.mulIdentity_122 (X := Y) (z := y) (h.addGtLog 1), mul_zero, add_zero, NNReal.coe_natCast] at hsq
  have he := valueNonneg_78 R.n r
  have h8Impl : 0 ≤ 8 * inlEqOne R.n r + 4 * inlEqOne R.n r ^ 2 := by nlinarith
  refine aLeB_7 (by positivity) (hsq.trans (le_of_eq ?_))
  linear_combination (-((r : ℝ) ^ 2 * √W.z2Impl ^ 2)) * Real.sq_sqrt h8Impl

private theorem distLeMul_71 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof
    i) (hg : W.ValuationCondition 𝔖 P) {x y}
    (hx : TowerConstantsImpl R 𝔖 x) (hy : TowerConstantsImpl R 𝔖 y) {X Y X₂ Y₂ : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y])
    (h₂ : R.LocMeasureCondition_2 ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.RealZMODCondition (fun i => P i ^ r) X X₂)
    (hY : R.RealZMODCondition (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ depthInProof_6 R.n r * r *
        √W.z2Impl := by
  obtain ⟨X₃, h13, h23, hDimEqPowLePowRight, hHZ_4⟩ :=
    existsRealZMODCondition h h₂ (fun i => P i ^ r) (oneLeExp hP (h.2.1 0) r) hX
  have s1 := W.distLePow_44 hP hg hx hy h h13 hr hDimEqPowLePowRight
  have s2 := W.distLePow_44 hP hg hy hx (finCasesInProof h13) (finCasesInProof h23) hr hY
  rw [MetricSpaceZeroMulActionCombClass.boxMidIdentityEq (W.ζ r Y), MetricSpaceZeroMulActionCombClass.boxMidIdentityEq (W.ζ r Y₂)] at s2
  have s3Impl := W.distLePow_44 hP hg hx hy h23 h₂ hr hHZ_4
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add s1 s2) s3Impl).trans (le_of_eq ?_))
  unfold depthInProof_6
  ring

theorem distLeMul_41 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg :
    W.ValuationCondition 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, TowerConstantsImpl R 𝔖 (z α) ∧ 0 < R.logHeightLeFinrank_2 (z
        α))
    {Z Z₂ : σ → submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 Z z) (h₂ : R.LocMeasureCondition_2 Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.RealZMODCondition (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ depthInProof_6 R.n r * r * √W.z2Impl := by
  have hpos : 0 ≤ depthInProof_6 R.n r * r * √W.z2Impl := by
    unfold depthInProof_6
    positivity
  rcases (by omega : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2) with h0 | h1 | h2
  · have := Fintype.card_eq_zero_iff.1 h0
    rw [show Z₂ = Z from funext fun α => isEmptyElim α, dist_self]
    exact hpos
  · obtain ⟨α, hα⟩ := Fintype.card_eq_one_iff.1 h1
    let e : Unit ≃ σ := ⟨fun _ => α, fun _ => (), fun _ => rfl, fun y => (hα y).symm⟩
    have hK : ∀ Z' : σ → submoduleProjectiveVarieties, R.LocMeasureCondition_2 Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' α) := fun Z' hZ' =>
      (W.toEmbeddingAbsurdGt (FamImpl.famInProof_2 hZ') e _).symm
    rw [hK Z h, hK Z₂ h₂, ← W.famFamEq (h.addGtLog α), ← W.famFamEq (h₂.addGtLog α)]
    refine (W.distLeMul_64 hP hg (hz α).1 (h.addGtLog α) (h₂.addGtLog α) hr (hc α)).trans ?_
    gcongr
    exact valueNonnegLeSqrtOfSqLeLe _ _
  · let e : Fin 2 ≃ σ := (Fintype.equivFinOfCardEq h2).symm
    have e1 : ∀ {T : Type} (f : σ → T), f ∘ e.toEmbedding = ![f (e 0), f (e 1)] := fun f => by
      funext k
      fin_cases k <;> rfl
    have hc2Impl : ∀ Z' : σ → submoduleProjectiveVarieties, R.LocMeasureCondition_2 Z' z → R.LocMeasureCondition_2 ![Z' (e 0), Z' (e 1)] ![z (e 0), z (e 1)]
        := by
      intro Z' hZ'
      have := hZ'.comp e.toEmbedding
      rwa [e1 Z', e1 z] at this
    have hK : ∀ Z' : σ → submoduleProjectiveVarieties, R.LocMeasureCondition_2 Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' (e 0)) ⊞ W.ζ 1 (Z' (e 1)) := by
      intro Z' hZ'
      rw [← W.toEmbeddingAbsurdGt (FamImpl.famInProof_2 hZ') e, ← topIdentity_23 W (FamImpl.famInProof_2 (hc2Impl Z' hZ'))]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hK Z h, hK Z₂ h₂, MetricSpaceZeroMulActionCombClass.boxIdentity, MetricSpaceZeroMulActionCombClass.boxIdentity, ← W.famFamEq (h.addGtLog (e 0)),
      ← W.famFamEq (h.addGtLog (e 1)), ← W.famFamEq (h₂.addGtLog (e 0)), ← W.famFamEq (h₂.addGtLog (e 1))]
    exact W.distLeMul_71 hP hg (hz (e 0)).1 (hz (e 1)).1 (hc2Impl Z h) (hc2Impl Z₂ h₂) hr (hc (e
        0)) (hc (e 1))

end ConeActMulActionDepthData

theorem tendstoAtTop_8 (n : ℕ) : Tendsto (depthInProof_6 n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => (8 * n : ℝ) / r) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun r : ℕ => inlEqOne n r) atTop (𝓝 0) := by
    have h3 := ((h1.const_mul 4).add (h1.pow 2)).sqrt
    rw [show (0 : ℝ) = √(4 * 0 + 0 ^ 2) by simp]
    refine h3.congr fun r => ?_
    unfold inlEqOne
    congr 1
    ring
  have h4 := (((h2.const_mul 8).add ((h2.pow 2).const_mul 4)).sqrt).const_mul 3
  show Tendsto (fun r => 3 * √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2)) atTop (𝓝 0)
  convert h4 using 2
  simp

end ArithmeticProofFramework.Ultralimits
