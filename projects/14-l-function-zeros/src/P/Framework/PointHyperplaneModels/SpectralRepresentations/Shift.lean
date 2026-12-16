module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOneCompat

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
variable {A B C W X Y Z : PointHyperplaneModel a}
theorem matrixIdentityEq_4 (A B : PointHyperplaneModel a) : pairing A B = pairing B A := matrixIdentity _ _
theorem tendstoGtAtTop_9 (A : PointHyperplaneModel a) : pairing A A = radius (A.f 0) ^ 2 := matrixEqPow _
theorem valueNonneg_76 (A : PointHyperplaneModel a) : 0 ≤ pairing A A := by rw [tendstoGtAtTop_9]; positivity
theorem mulIdentity_49 (c : ℝ≥0) (A B : PointHyperplaneModel a) : pairing (c • A) B = c * pairing A B :=
  matrixIdentity_4 c _ _
theorem mulIdentity_86 (c : ℝ≥0) (A B : PointHyperplaneModel a) : pairing A (c • B) = c * pairing A B :=
  matrixIdentity_2 c _ _
theorem eqvEqvEq {A' B' : PointHyperplaneModel a} (h : Eqv A A') (h' : Eqv B B') : pairing A B = pairing A' B' := by
  rw [pairing, pairing, h.1, h'.1]
theorem eqvInProof_2 (A : PointHyperplaneModel a) : Eqv A A := ⟨rfl, rfl⟩
theorem eqvInProof (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem eqvE (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem eqvSmul (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) :=
  ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem eqvInProof_23 {Z' : PointHyperplaneModel a} (h : IsBoxSum X Y Z) (h' : IsBoxSum X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem xIdentitySmul (h : Compatible A B) (c : ℝ≥0) : Compatible (c • A) B := by
  simpa only [PointHyperplaneModel.xIdentity_5] using h.smul c 1
theorem boxCondition (h : Compatible A B) (c : ℝ≥0) : Compatible A (c • B) := by
  simpa only [PointHyperplaneModel.xIdentity_5] using h.smul 1 c
theorem addIdentity_161 (h : IsBoxSum X Y Z) (hX : Compatible X W) (hY : Compatible Y W) :
    pairing W Z = pairing W X + pairing W Y := by
  rw [matrixIdentityEq_4 W Z, h.tendstoGtAtTop_4 hX hY, matrixIdentityEq_4 X, matrixIdentityEq_4 Y]
theorem boxCondition_8 (h : IsBoxSum X Y Z) : Compatible Z X := (Le.topBoxCondition ⟨Y, h⟩).symm
theorem eqvInProof_22 (h : IsBoxSum X Y Z) : Compatible Z Y := boxCondition_8 h.symm
theorem distEqAdd (A B : PointHyperplaneModel a) :
    dist (A.f 0) (B.f 0) ^ 2 = pairing A A + pairing B B - 2 * pairing A B := by
  rw [integrableOnEqIoi, tendstoGtAtTop_9, tendstoGtAtTop_9]
theorem distIdentity_48 (h : Compatible A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [integrableOnEqIoi, integrableOnEqIoi, A.matrixEqMatrixEq (eventuallyGtAtTopMono 0), B.matrixEqMatrixEq (eventuallyGtAtTopMono 0),
      h.matrixEqIntegral_3 (eventuallyGtAtTopMono 0)])
theorem eqvInProof_16 (h : Compatible A B) (h0 : pairing A A + pairing B B - 2 * pairing A B ≤ 0) : Eqv A B := by
  have e : A.f 0 = B.f 0 := dist_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (distEqAdd A B ▸ h0) (sq_nonneg _)))
  exact ⟨e, dist_eq_zero.1 (by rw [distIdentity_48 h, e, dist_self])⟩
theorem boxCondition_2 {X' Y' Z' : PointHyperplaneModel a} (h : IsBoxSum X Y Z) (hX : Eqv X X') (hY : Eqv Y Y')
    (hZImpl : Eqv Z Z') : IsBoxSum X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← hZImpl.1, ← hX.1, ← hY.1]; exact h.2.1,
    by rw [← hZImpl.2, ← hX.2, ← hY.2]; exact h.2.2⟩
theorem boxCondition_9 (hAB : Compatible A B) (hAC : Compatible A C) (hBC : Compatible B C)
    (h₁ : pairing C A = pairing A A + pairing B A) (h₂ : pairing C B = pairing A B + pairing B B)
    (h₃ : pairing C C = pairing A C + pairing B C) : IsBoxSum A B C := by
  have s := boxConditionBox hAB
  have e := eqvInProof_16 (s.topBoxCondition hAC hBC).symm (by
    linarith [addIdentity_161 s hAC hBC, s.tendstoGtAtTop_4 A.topConstSmul hAB.symm, s.tendstoGtAtTop_4 hAB B.topConstSmul,
      addIdentity_161 s (boxCondition_8 s).symm (eqvInProof_22 s).symm, matrixIdentityEq_4 A C,
      matrixIdentityEq_4 B C])
  exact ⟨hAB, e.1, e.2⟩
theorem boxConditionGe (h : Compatible A B) : IsBoxSum A ((0 : ℝ≥0) • B) A :=
  ⟨boxCondition h 0, by simp, by simp⟩
theorem eqvGe (h : Compatible A B) (h0 : pairing A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  eqvInProof_16 (boxCondition h 0) (by simpa [mulIdentity_49, mulIdentity_86] using h0)
theorem boxCondition_7 {P D D' V R R' : PointHyperplaneModel a} (h : IsBoxSum P D R) (h' : IsBoxSum P D' R')
    (hV : IsBoxSum R V R') : IsBoxSum D V D' := by
  have hIntermediateFieldIdentity := (hV.topBoxCondition_2 (boxCondition_8 h) (boxCondition_8 h')).symm
  have hDV := h.topBoxCondition_2 hIntermediateFieldIdentity hV.1
  have hDD' := (h'.topBoxCondition_2 h.1 (h.topBoxCondition_2 (boxCondition_8 h').symm
    (boxCondition_8 hV).symm).symm).symm
  have hEqvIdentity_5 := (h'.topBoxCondition_2 hIntermediateFieldIdentity (eqvInProof_22 hV)).symm
  have lin : ∀ U, Compatible P U → Compatible D U → Compatible V U → Compatible D' U →
      pairing D' U = pairing D U + pairing V U := fun U hP hD hV' hD' => by
    have hR := h.topBoxCondition hP hD
    linarith [hV.tendstoGtAtTop_4 hR hV', h.tendstoGtAtTop_4 hP hD, h'.tendstoGtAtTop_4 hP hD']
  exact boxCondition_9 hDV hDD' hEqvIdentity_5 (lin D h.1 D.topConstSmul hDV.symm hDD'.symm)
    (lin V hIntermediateFieldIdentity hDV V.topConstSmul hEqvIdentity_5.symm)
    (lin D' h'.1 hDD' hEqvIdentity_5 D'.topConstSmul)
private theorem tendstoGtLim {E : Type*} [MetricSpace E] [RadialMetricAction E] [IsCompleteCAT0 E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => conePairing (x n) (y n)) atTop (𝓝 (conePairing x' y')) := by
  simpa only [Function.comp_def] using (continuousGtMatrix.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem tendstoGeDist {E : Type*} [MetricSpace E] [RadialMetricAction E] [IsCompleteCAT0 E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using
    (RadialMetricAction.continuousGt.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def subfieldInProof_3 (A : ℕ → PointHyperplaneModel a) (B : PointHyperplaneModel a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem constIdentity_4 (B : PointHyperplaneModel a) : subfieldInProof_3 (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem subfieldInProof_3.tendstoGtAtTop_4 {A : ℕ → PointHyperplaneModel a} (h : subfieldInProof_3 A B) (W : PointHyperplaneModel a) :
    Tendsto (fun n => pairing (A n) W) atTop (𝓝 (pairing B W)) := tendstoGtLim h.1 tendsto_const_nhds
theorem subfieldInProof_3.tendstoGtAtTop_9 {A : ℕ → PointHyperplaneModel a} (h : subfieldInProof_3 A B) :
    Tendsto (fun n => PointHyperplaneModel.pairing (A n) (A n)) atTop (𝓝 (PointHyperplaneModel.pairing B B)) := tendstoGtLim h.1 h.1
theorem subfieldInProof_3.shift {A : ℕ → PointHyperplaneModel a} (h : subfieldInProof_3 A B) (k : ℕ) : subfieldInProof_3 (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem limIdentity_2 {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → PointHyperplaneModel a} (hc : Tendsto c atTop (𝓝 c'))
    (h : subfieldInProof_3 A B) : subfieldInProof_3 (fun n => c n • A n) (c' • B) :=
  ⟨(RadialMetricAction.continuousGe.tendsto _).comp (hc.prodMk_nhds h.1),
    (RadialMetricAction.continuousGe.tendsto _).comp (hc.prodMk_nhds h.2)⟩
theorem subfieldInProof_61 {X Y Z : ℕ → PointHyperplaneModel a} {X' Y' Z' : PointHyperplaneModel a} (h : ∀ n, IsBoxSum (X n) (Y n) (Z n))
    (h' : IsBoxSum X' Y' Z') (hX : subfieldInProof_3 X X') (hY : subfieldInProof_3 Y Y') : subfieldInProof_3 Z Z' := by
  rw [subfieldInProof_3, h'.2.1, h'.2.2]
  exact ⟨(tendstoGeDist hX.1 hY.1).congr fun n => (h n).2.1.symm,
    (tendstoGeDist hX.2 hY.2).congr fun n => (h n).2.2.symm⟩
theorem eventuallyAtTopLeAddLeft {X Y : ℕ → PointHyperplaneModel a} {X' Y' : PointHyperplaneModel a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (ecInProof_2 : ∀ m n, Compatible (X m) (X n)) (hXY : ∀ m n, Compatible (X m) (Y n))
    (ecInProof_3 : ∀ m n, Compatible (Y m) (Y n)) (hX : subfieldInProof_3 X X') (hY : subfieldInProof_3 Y Y') : Le X' Y' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact Le.ecInProof (X := fun n => X (n + N)) (Y := fun n => Y (n + N))
    (fun n => hN _ (Nat.le_add_left N n)) (fun _ _ => ecInProof_2 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => ecInProof_3 _ _) (hX.shift N) (hY.shift N)
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem addBound_148 {R D π : PointHyperplaneModel a} (hX : IsBoxSum R D X) (hA : IsBoxSum R C A) (eqvInProof_52 : Compatible X A)
    (hR : Compatible R π) (eqvInProof_57 : Compatible X π) (eqvInProof_59 : Compatible A π) :
    submonoidInProof_7 X A π ≤ (pairing X π - pairing A π) / 2 + pairing C π := by
  have hRA := (boxCondition_8 hA).symm
  have hDA := hX.topBoxCondition_2 hRA eqvInProof_52
  have integerInProof_25 := hX.topBoxCondition_2 hR eqvInProof_57; have hchart_2 := hA.topBoxCondition_2 hR eqvInProof_59
  have sub := submonoidBound hX (boxConditionGe hDA.symm) hRA (boxCondition hX.1 0) hDA
    (boxCondition D.topConstSmul 0) π
  rw [submonoidIdentity R A, submonoidIdentity_2 hA hchart_2, submonoidIdentity_2 (boxConditionGe D.topConstSmul).symm integerInProof_25] at sub
  linarith [hX.tendstoGtAtTop_4 hR integerInProof_25, hA.tendstoGtAtTop_4 hR hchart_2]
theorem powIdentity_368 (h : A.IsStarExtremal) : A.S ^ 2 = (p - 1) ^ 2 * pairing A A / 2 := by
  classical
  have e := A.topConstSmul.matrixIdentity_87 OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, matrixEqPow] at e
  rw [show A.S = _ from h, mul_pow, e]; ring
theorem addBound_180 [IsAlgClosed K] (hM : M.mass = 1) {P R : PointHyperplaneModel a} (hP : P.IsStarExtremal)
    (hR : R.IsStarExtremal) (h : Compatible P R) : (p + 1) * pairing P R ≤ p * pairing P P + pairing R R := by
  have le : P.S ^ 2 ≤ completionIdentity P R ^ 2 := pow_le_pow_left₀ (valueNonneg _) (completionIdentityBound hM P hR) 2
  rw [powIdentity_368 hP, completionIdentityEqPow h, ← tendstoGtAtTop_9, ← tendstoGtAtTop_9] at le
  linear_combination (1 / 2 : ℝ) * le
end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
