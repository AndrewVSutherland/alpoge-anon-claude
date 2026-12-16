module

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.AevalIdentity

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.OrderDualCondition

import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory

open RadialMetricAction PointHyperplaneModel

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {L : Type}

theorem linearIndependentZMod_3 {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s u hsuImpl => by
    simpa [e, h, h.symm] using And.intro (congrArg (· i) hsuImpl) (congrArg (· j) hsuImpl)

theorem genInProof_6 {X Y : PointHyperplaneModel a} (h : Compatible X Y) (i j : ℕ) : Y.IsBalancedAt i
    (X.f j) ∧ Y.IsBalancedAt i (X.h j) := by
  have hii : coordFunctional p i (e p i) ≠ 0 := by simp
  refine ⟨h.impTopSmulEq (eventuallyGtAtTopMono i) hii (valueNeZero_3 j) ?_, h.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) hii
      (eventuallyGtAtTopMono j) ?_⟩ <;>
  · by_cases hij : i = j
    · exact Or.inr ⟨1, by rw [one_smul, hij]⟩
    · exact Or.inl (by simp [hij, Ne.symm hij])

section Block

variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t) {δ : eventuallyFixingGL p →* eventuallyFixingGL p}
    (hδ : ZModRangeCondition t Finset.univ δ)

include ht hδ

theorem memUnivRootIffGt (X : PointHyperplaneModel a) (l : L) :
    IsPointHyperplaneModel (a.comp δ) (fun d => X.F (zMod_14 (t l) d)) fun φ => X.H (finsuppLcomapDomain (t l) φ) := by
  have hInjectiveDistinct : t l 0 ≠ t l 1 := (t l).injective.ne zero_ne_one
  have subIdentity_4 : LinearIndependent (ZMod p) ![coordFunctional p (t l 0), coordFunctional p (t l 1)] :=
    LinearIndependent.pair_iff.2 fun s u hsuImpl => by
      simpa [hInjectiveDistinct, hInjectiveDistinct.symm] using
        And.intro (LinearMap.congr_fun hsuImpl (e p (t l 0))) (LinearMap.congr_fun hsuImpl (e p (t l 1)))
  have span : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] (x y : V),
      Submodule.span (ZMod p) {x + y, y} = Submodule.span (ZMod p) {x, y} := fun {V} _ _ x y => by
    have m := fun {s : Set V} {z : V} (h : z ∈ s) => Submodule.subset_span (R := ZMod p) h
    apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨?_, m (by simp)⟩
    · exact Submodule.add_mem _ (m (by simp)) (m (by simp))
    · simpa using Submodule.sub_mem _ (m (Set.mem_insert (x + y) {y})) (m (by simp : y ∈ ({x + y, y} : Set _)))
  constructor
  · intro g d hd
    rw [Action.subAppEq, X.smul_F _ _ (zModNeZero_5 hd), (hδ g).1 l (Finset.mem_univ _)]
  · intro g φ hφ
    rw [Action.subAppEq, X.smul_H _ _ (hφ.finsuppLcomapDomain _)]
    exact congrArg X.H (hδ.toLinearMapOnePoint ht g l φ)
  · intro c d hc
    rw [map_smul, X.F_smul _ _ hc]
  · intro c φ hc
    rw [show finsuppLcomapDomain (t l) (c • φ) = c • finsuppLcomapDomain (t l) φ from LinearMap.smul_comp _ _ _]
    exact X.H_smul c _ hc
  · simpa using X.normIdentity (valueNeZero_3 (t l 0))
  · simpa using X.valueEqZero_32 (eventuallyGtAtTopMono (t l 0)) (by simp)
  · simpa using X.topConstSmul.matrixEqZero_26 (linearIndependentZMod_3 hInjectiveDistinct)
  · simpa [Ne.symm hInjectiveDistinct] using X.topConstSmul.matrixEqIntegral_2 (eventuallyGtAtTopMono (t l 1)) (valueNeZero_3 (t l 0))
  · simpa using X.topConstSmul.matrixEqZero_29 (eventuallyGtAtTopMono _) (eventuallyGtAtTopMono _) subIdentity_4
  · simpa using X.smulEqCongEq (LinearIndependent.pair_add_left_iff.mpr (linearIndependentZMod_3 hInjectiveDistinct)) (span _ _)
  · rw [show finsuppLcomapDomain (t l) (coordFunctional p 0 + coordFunctional p 1) = coordFunctional p (t l 0) + coordFunctional p (t l 1) by
      rw [← finsuppLapplyIdentity, ← finsuppLapplyIdentity]; exact LinearMap.add_comp _ _ _]
    simpa using X.neZeroEq (⟨fun e0 => by simpa [hInjectiveDistinct] using LinearMap.congr_fun e0 (e p (t l 0)),
      ((eventuallyGtAtTopMono (p := p) (t l 0)).2.and (eventuallyGtAtTopMono (p := p) (t l 1)).2).mono
          fun n hn => by
        rw [LinearMap.add_apply, hn.1, hn.2, add_zero]⟩) (eventuallyGtAtTopMono _)
            (LinearIndependent.pair_add_left_iff.mpr subIdentity_4) (span _ _)

def elimEqMatrix (X : PointHyperplaneModel a) (l : L) : PointHyperplaneModel (a.comp δ) := (memUnivRootIffGt ht hδ X l).toModel

theorem coeffIdentityGenEq (X : PointHyperplaneModel a) (l : L) (i : ℕ) : (elimEqMatrix ht hδ X l).f i = X.f (t l i) := congrArg X.F
    (zModIdentity_10 (t l) i)

theorem genEq (X : PointHyperplaneModel a) (l : L) (i : ℕ) : (elimEqMatrix ht hδ X l).h i = X.h (t l i) := congrArg X.H
    (finsuppLapplyIdentity (t l) i)

theorem genEqGen {X Y : PointHyperplaneModel a} (h : Compatible X Y) (l l' : L) : Compatible (elimEqMatrix ht hδ X l)
    (elimEqMatrix ht hδ Y l') := by
  have key : ∀ j, (elimEqMatrix ht hδ Y l').IsBalancedAt 0 ((elimEqMatrix ht hδ X l).f j) ∧
      (elimEqMatrix ht hδ Y l').IsBalancedAt 0 ((elimEqMatrix ht hδ X l).h j) := fun j => by
    simp only [PointHyperplaneModel.IsBalancedAt, coeffIdentityGenEq, genEq]
    exact genInProof_6 h _ _
  exact ⟨(key 0).1, (key 0).2, (key 1).1, (key 1).2⟩

theorem disjointLeftBlockEq [DecidableEq L] {X Y : PointHyperplaneModel a} (h : Compatible X Y) (l l' : L) :
    pairing (elimEqMatrix ht hδ X l) (elimEqMatrix ht hδ Y l') = if l = l' then pairing X Y else 0 := by
  simp only [PointHyperplaneModel.pairing, coeffIdentityGenEq]
  split_ifs with hl
  · subst hl
    exact h.matrixEqIntegral (valueNeZero_3 _)
  · exact h.matrixEqZero_26 (linearIndependentZMod_3 fun h' => Set.disjoint_left.1 (ht hl) ⟨0, rfl⟩ ⟨0, h'.symm⟩)

end Block

section Products

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : BoundedWeight (p := p) → X}
  (hf : ∀ γ γ', conePairing (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)

include supp hf

theorem matrixIntegralAddEq {γ γ' bsInProof_2 : BoundedWeight} (h : ∀ μ, bsInProof_2.1 μ = γ.1 μ + γ'.1 μ) : f bsInProof_2 = f γ ⊞₂ f γ' := by
  have I := fun (γ γ' : BoundedWeight (p := p)) => DisjointLeftFactTheory.integrableGtGaussianReal supp γ.2 γ'.2
  have g : ∀ γ₀ : BoundedWeight, ∫ μ, (bsInProof_2.1 μ * γ₀.1 μ : ℝ) ∂m =
      ∫ μ, (γ.1 μ * γ₀.1 μ : ℝ) ∂m + ∫ μ, (γ'.1 μ * γ₀.1 μ : ℝ) ∂m := fun γ₀ => by
    rw [← integral_add (I _ _) (I _ _)]; congr 1; ext μ; simp only [h]; push_cast; ring
  have c : ∀ a b : BoundedWeight (p := p), ∫ μ, (a.1 μ * b.1 μ : ℝ) ∂m = ∫ μ, (b.1 μ * a.1 μ : ℝ) ∂m :=
    fun a b => by simp only [mul_comm]
  refine ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.xEqY ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (matrixBound _ _ _) two_pos.le))
  rw [powEqMatrix, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow]
  simp only [hf, g, c γ bsInProof_2, c γ' bsInProof_2, c γ' γ]
  ring

omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem matrixIntegralConstMulEq {c : ℝ≥0} {γ γ' : BoundedWeight} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have e1 : ∫ μ, (γ'.1 μ * γ'.1 μ : ℝ) ∂m = c ^ 2 * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  have e2 : ∫ μ, (γ'.1 μ * γ.1 μ : ℝ) ∂m = c * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  refine ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.xEqY (le_of_eq ?_)
  rw [matrixIdentity_2, hf, valuationIdentity_3, mul_pow, ← matrixEqPow, ← matrixEqPow, hf, hf, e1, e2]
  ring

end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

def measureFin (P : BoundedWeight (p := p) → PointHyperplaneModel a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', Compatible (P γ) (P γ'))
    (hip : ∀ γ γ', pairing (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (placeInProof : ∀ (I : Set ℝ) (γ : BoundedWeight), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).IsStarExtremal) :
    SpectralRepresentation (P (.const 1)) :=
  have hMatrixIdentity_9 := fun γ γ' => ((hc γ γ').matrixEqIntegral_3 (eventuallyGtAtTopMono 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, ofWeight := P, pairing_ofWeight_eq_integral := hip, one := ⟨rfl, rfl⟩, isStarExtremal_indicator := placeInProof
    add γ γ' _ h := ⟨hc γ γ', matrixIntegralAddEq supp hip h, matrixIntegralAddEq supp hMatrixIdentity_9 h⟩
    smul _ _ _ h := ⟨matrixIntegralConstMulEq hip h, matrixIntegralConstMulEq hMatrixIdentity_9 h⟩ }

variable [IsAlgClosed K]

private theorem existsFoldrBox (hM : M.mass = 1) (X₀ : PointHyperplaneModel a) (Y : L → PointHyperplaneModel a)
    (hY : ∀ i j, Compatible (Y i) (Y j)) (l : List L) (hl : l.Nodup) :
    ∃ Z : PointHyperplaneModel a, (∀ d, Z.F d = (l.map fun i => (Y i).F d).foldr RadialMetricAction.box 0) ∧
      (∀ φ, Z.H φ = (l.map fun i => (Y i).H φ).foldr RadialMetricAction.box 0) ∧
      (∀ V : PointHyperplaneModel a, (∀ i ∈ l, Compatible (Y i) V) → Compatible Z V ∧ pairing Z V =
          (l.map fun i => pairing (Y i) V).sum) ∧
      ((∀ i ∈ l, ∀ j ∈ l, i ≠ j → pairing (Y i) (Y j) = 0) → (∀ i ∈ l, (Y i).IsStarExtremal) →
          Z.IsStarExtremal) := by
  induction l with
  | nil =>
    refine ⟨0 • X₀, fun d => by simp, fun φ => by simp, fun V _ => ⟨?_, ?_⟩, fun _ _ =>
        PointHyperplaneModel.mulZeroValueNonnegGe hM X₀⟩
    · have h0 := (PointHyperplaneModel.topConstSmul V).smul 0 1
      rw [PointHyperplaneModel.xIdentity_5] at h0
      simpa [PointHyperplaneModel.Compatible, PointHyperplaneModel.IsBalancedAt] using h0
    · simp [PointHyperplaneModel.pairing]
  | cons i l ih =>
    obtain ⟨Z, hF, hH, hC, hU⟩ := ih (List.nodup_cons.1 hl).2
    have hAlgebraicIndependentGt := hC (Y i) fun j _ => hY j i
    have hs := PointHyperplaneModel.boxConditionBox hAlgebraicIndependentGt.1.symm
    refine ⟨(Y i).box Z hAlgebraicIndependentGt.1.symm, fun d => by simp [hF], fun φ => by simp [hH], fun V hV => ?_,
        fun hYIdentity_2 hunImpl => ?_⟩
    · have hZV := hC V fun j hj => hV j (List.mem_cons_of_mem _ hj)
      refine ⟨hs.topBoxCondition (hV i List.mem_cons_self) hZV.1, ?_⟩
      rw [hs.tendstoGtAtTop_4 (hV i List.mem_cons_self) hZV.1, hZV.2, List.map_cons, List.sum_cons]
    · refine PointHyperplaneModel.IsStarExtremal.mprInProof hM hs ?_ (hunImpl i List.mem_cons_self)
        (hU (fun j hj k hk => hYIdentity_2 j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
          fun j hj => hunImpl j (List.mem_cons_of_mem _ hj))
      have hzeroImpl : pairing Z (Y i) = 0 := by
        rw [hAlgebraicIndependentGt.2]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact hYIdentity_2 j (List.mem_cons_of_mem _ hj) i List.mem_cons_self fun h =>
            (List.nodup_cons.1 hl).1 (h ▸ hj)
      rw [PointHyperplaneModel.pairing, matrixIdentity]
      exact hzeroImpl

theorem existsSpanUniv [Fintype L] (hM : M.mass = 1) (X₀ : PointHyperplaneModel a) (Y : L → PointHyperplaneModel a)
    (hc : ∀ i j, Compatible (Y i) (Y j)) : ∃ Z : PointHyperplaneModel a,
        (∀ d, Z.F d = boxSum Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = boxSum Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, Compatible (Y i) V) → Compatible Z V ∧ pairing Z V = ∑ i, pairing (Y i) V) ∧
      ((∀ i j, i ≠ j → pairing (Y i) (Y j) = 0) → (∀ i, (Y i).IsStarExtremal) → Z.IsStarExtremal) := by
  classical
  obtain ⟨Z, hF, hH, hC, hU⟩ := existsFoldrBox hM X₀ Y hc Finset.univ.toList
      (Finset.nodup_toList _)
  refine ⟨Z, hF, hH, fun V hV => ?_, fun hYIdentity_2 hunImpl => hU (fun i _ j _ hij => hYIdentity_2 i j hij)
      fun i _ => hunImpl i⟩
  obtain ⟨h1, h2⟩ := hC V fun i _ => hV i
  exact ⟨h1, h2.trans (Finset.sum_map_toList _ _)⟩

end ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
