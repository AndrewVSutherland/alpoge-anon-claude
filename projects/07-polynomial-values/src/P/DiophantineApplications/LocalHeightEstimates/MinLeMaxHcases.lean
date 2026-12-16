module
public import P.DiophantineApplications.LocalHeightEstimates.ArithmeticFrameCondition
public import P.DiophantineApplications.LocalHeightEstimates.ValuationIdentityEqInlIdentity

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Finset
open Corollaries.Curves.HslVecTheory

def coreInProof_37 (coreInProof_2 I : ℕ) : ℝ := 100 * (1 + I * 2 ^ I) * (coreInProof_2 + 1)

set_option maxHeartbeats 4000000 in
open Classical Arithmetic.SuperellipticCurves.Frame.LocalImpl Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent in
theorem corollariesCurves_15 (hpf : NumberFieldSupportCondition) (hfactImpl : NumberFieldSupportCondition_2) (infinitePlaceInProof_41 : ArithmeticCondition_66)
    (equationInProof : MaxCondition_6) (minLeMax_3 : ArithmeticCondition_99) (hyperfilterNeMul : AbsoluteValueIsNonarchimedean_2) (minLeMax_4 : NumberFieldDerivationCondition_2)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {M : Type} [Fintype M]
    [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier) (k : ℕ)
    (ho : o ∉ Set.range j) (z : PointImpl P.L F) (S Sc rangePoint : Finset F) (Ξ hyInProof_2 finiteSet_6 : M → Finset P.L) (finiteSet_11 finiteSet_2 : Finset K)
    (c : 𝓑.CardCarrier → F) (h : M → P.L) (m : 𝓑.CardCarrier → ℕ) (e : 𝓑.CardCarrier → 𝓑.CardCarrier → ℕ) (r N : ℕ) (E Hc : ℝ)
    (hconst : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c)
    (hc : ∀ i, ∀ u ∈ finiteSet_6 i, u ∈ Ξ i ∧ u ∈ hyInProof_2 i)
    (hvImpl : ∀ i, ∀ f ∈ finiteSet_11, P.x (.inr i) f ∈ Ξ i ∧ P.x (.inr i) f ∈ hyInProof_2 i)
    (h0 : ∀ i, ∀ f ∈ finiteSet_2, P.x (.inr i) f ∈ Ξ i)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ hyInProof_2 i)
    (logHeightLeNum : ∀ i ∉ insert o (Set.range j), matrixIdentity_3 P j o a₀ a₁ i ∈ Ξ i)
    (hfam : ∀ i, ∀ u ∈ Ξ i ∪ hyInProof_2 i, z.val u ≠ 0 ∧ z.val (P.pd (.inr i) u) ≠ 0)
    (periodPair : ∀ i a, inlIdentity P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A)
    (hdc : ∀ a b, matrixInlIdentity P j a b ∈ z.A)
    (hRangeNotMem : ∀ a, ∀ i ∉ Set.range j, z.val (subalgebraOpensDualNumber P j a i) ≠ 0)
    (hh : ∀ i, z.val (h i) ≠ 0)
    (hslImpl : ∀ i ∉ insert o (Set.range j), z.val (valuationIdentity_5 P j o a₀ a₁ i) ≠ 0)
    (hCardDistinct_2 : ∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.CardCarrier * m a) (hr : 0 < r) (hN : 0 < N)
    (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (hNS : (N : F) ∈ S)
    (minLeMax_2 : finiteSet_11.Nonempty) (hScSubsetS : Sc ⊆ S) (hHcBound : ∀ s ∈ Sc ∪ rangePoint, ht s ≤ Hc) (hHc : 0 ≤ Hc)
    (hcov : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ finiteSet_11, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (inlIdentity P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (inlIdentity P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (inlIdentity P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3)
    (absoluteValueInProof_14 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) →
      (∀ i, 0 < μ i) →
      (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ Sc, w s ≤ ν) → (∀ s ∈ rangePoint, w s ≤ ν) → (∀ i, ∀ u ∈ finiteSet_6 i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤
          max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
        ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
          w (c a * z.val (subalgebraOpensDualNumber P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
            ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
      (IsNonarchimedean w → (∀ s ∈ Sc, w s ≤ 1) → w (N : F) = 1 →
        (∀ i a, w (z.val (inlIdentity P (.inr i) a)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrixInlIdentity P j a b) ^ m a) ≤
          ∏ b', μ (j b') ^ e a b'))
    (hE : 0 ≤ E)
    (hsF : MatrixDerivationCondition (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E)
    (hsB : MatrixDerivationCondition (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) hyInProof_2 E) :
    (∀ i, MatrixDerivationCondition (fun _ : Unit => P.pd (.inr i)) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩)
      (fun _ => finiteSet_2.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
        (E + Fintype.card M * ((Sc.card + rangePoint.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
    ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      (∀ a, ht (z.val (matrixIdentity_3 P j o a₀ a i)) ≤ coreInProof_37 (Fintype.card M) (Fintype.card 𝓑.CardCarrier) *
        (E + ((Sc.card + rangePoint.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
      ht (z.val (valuationIdentity_5 P j o a₀ a₁ i) / z.val (valuationIdentity_5 P j o a₀ a₁ i')) ≤
        coreInProof_37 (Fintype.card M) (Fintype.card 𝓑.CardCarrier) * (E + ((Sc.card + rangePoint.card) * Hc / (k + 1) + 2 * Real.log N)) := by
  classical
  open Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MemOfSubringOfSubringTheory Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MinAddMaxHslTheory
    Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.NonsingInvApplyNotIsUnitLeibnizDivTheory in
  set S' : Finset P.L := S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩ with hS'
  have hByIdentity_63 : ∀ {u : P.L}, z.val u ≠ 0 → u ∈ z.A := fun {u} hu => by
    by_contra hA; exact hu (valueEqZero_148 z hA)
  have hMinLeMax_6 : ∀ {u : P.L}, z.val u ≠ 0 → u⁻¹ ∈ z.A := fun {u} hu => hinv u (hByIdentity_63 hu) hu
  have hnez : ∀ {u : P.L}, z.val u ≠ 0 → u ≠ 0 := fun {u} hu h0 => hu (by rw [h0, valueEqZero_2])
  have hFinitePlace_11 : ∀ w : FinitePlace F, (∀ c' ∈ S', w (z.val c') = 1) ↔ ∀ s ∈ S, w s = 1 := by
    intro w
    constructor
    · intro hw s hs
      have := hw _ (Finset.mem_map_of_mem _ hs)
      rwa [Function.Embedding.coeFn_mk, (hconst s).2] at this
    · intro hw c' hc'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hc'
      rw [Function.Embedding.coeFn_mk, (hconst s).2]
      exact hw s hs
  have hfA : ∀ i, ∀ u ∈ Ξ i ∪ hyInProof_2 i, (u ∈ z.A ∧ u⁻¹ ∈ z.A) ∧ (P.pd (.inr i) u ∈ z.A ∧ (P.pd (.inr i) u)⁻¹ ∈ z.A) :=
    fun i u hu => ⟨⟨hByIdentity_63 (hfam i u hu).1, hMinLeMax_6 (hfam i u hu).1⟩,
      ⟨hByIdentity_63 (hfam i u hu).2, hMinLeMax_6 (hfam i u hu).2⟩⟩
  have hUnionMembership : ∀ i, ∀ u ∈ Ξ i ∪ hyInProof_2 i,
      z.val (P.pd (.inr i) u / u) = z.val (P.pd (.inr i) u) / z.val u := fun i u hu =>
    mvPolynomialIdentity_17 z (hfA i u hu).2.1 (hfA i u hu).1.1 (hfA i u hu).1.2
  have hzeroImpl : ∀ i, ∀ u ∈ Ξ i ∪ hyInProof_2 i, z.val (P.pd (.inr i) u / u) ≠ 0 := fun i u hu => by
    rw [hUnionMembership i u hu]; exact div_ne_zero (hfam i u hu).2 (hfam i u hu).1
  have hxv : ∀ i, ∀ u ∈ finiteSet_11, P.x (.inr i) u ∈ Ξ i ∧ P.x (.inr i) u ∈ hyInProof_2 i := hvImpl
  have hFinitePlace_21 : ∀ i (w : FinitePlace F), (∀ c' ∈ S', w (z.val c') = 1) → ∃ u ∈ finiteSet_11,
      w (z.val (P.x (.inr i) u)) = 1 ∧ (∀ a, w (z.val (inlIdentity P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u)))) ∧
      ∀ a b, w (z.val (inlIdentity P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (inlIdentity P (.inr i) b)) ≤
          w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := fun i w hw => by
    obtain ⟨u, hu, h1, h2⟩ := hcov i w ((hFinitePlace_11 w).1 hw)
    obtain ⟨a₂⟩ : Nonempty 𝓑.CardCarrier := ⟨a₀⟩
    exact ⟨u, hu, h1, fun a => (h2 a a₂).1, fun a b => (h2 a b).2⟩
  obtain ⟨u₀, minimalPeriodInProof⟩ := minLeMax_2
  obtain ⟨hInr_13, hInr_3, hPolynomialEqMinpoly, hAlgebraMapIdentity_67, hInr_15, hInr_7, hInr_2, -, hEF⟩ := minLeMax_4 F P.L F M (P.pd ∘ Sum.inr) z S' Ξ E
    (fun i => ⟨_, (hxv i u₀ minimalPeriodInProof).1⟩) (fun i u hu => hzeroImpl i u (Finset.mem_union_left _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := hFinitePlace_21 i w hw
      exact ⟨_, (hxv i u hu).1, h1⟩) hsF
  obtain ⟨μB, hInr_11, hμB, hInr_8, hInr_4, hInr_12, hInr_10, -, algebraMapInProof_155⟩ := minLeMax_4 F P.L F M (P.pd ∘ Sum.inr) z S' hyInProof_2 E
    (fun i => ⟨_, (hxv i u₀ minimalPeriodInProof).2⟩) (fun i u hu => hzeroImpl i u (Finset.mem_union_right _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := hFinitePlace_21 i w hw
      exact ⟨_, (hxv i u hu).2, h1⟩) hsB
  set X : Finset F := (Finset.univ.biUnion fun i : M =>
      ((Ξ i ∪ hyInProof_2 i).image fun u => z.val (P.pd (.inr i) u / u)) ∪
      ({z.val (h i), z.val (valuationIdentity_5 P j o a₀ a₁ i)} ∪
      ((Finset.univ.image fun a => z.val (subalgebraOpensDualNumber P j a i)) ∪
      (Finset.univ.image fun a => z.val (matrixIdentity_3 P j o a₀ a i))))) ∪
      ((Sc ∪ rangePoint) ∪ insert (N : F) (Finset.univ.image c)) with hAlgebraMapEqEval
  have hMvPolynomialIdentity_19 : ∀ i, ∀ u ∈ Ξ i ∪ hyInProof_2 i, z.val (P.pd (.inr i) u / u) ∈ X := fun i u hu =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)⟩)
  have hUnderIdentity : ∀ i (y : F), (y = z.val (h i) ∨ y = z.val (valuationIdentity_5 P j o a₀ a₁ i) ∨
      (∃ a, y = z.val (subalgebraOpensDualNumber P j a i)) ∨ ∃ a, y = z.val (matrixIdentity_3 P j o a₀ a i)) → y ∈ X := by
    intro i y hy
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩)
    rcases hy with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hXs : ∀ s ∈ Sc ∪ rangePoint, s ∈ X := fun s hs => Finset.mem_union_right _ (Finset.mem_union_left _ hs)
  have hXN : (N : F) ∈ X := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hXc : ∀ a, c a ∈ X := fun a => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  obtain ⟨T, isometryInProof_8, hTν⟩ := wMemT hpf X (Sum.elim hInr_3 hInr_11)
    (fun s => by cases s with | inl i => exact hInr_15 i | inr i => exact hInr_4 i)
  have hTvImpl : ∀ y ∈ X, ∀ w : FinitePlace F, Real.log (w y) ≠ 0 → w ∈ T := fun y hy w hw => by
    by_cases h0 : y = 0
    · rw [h0, map_zero, Real.log_zero] at hw; exact absurd rfl hw
    · exact isometryInProof_8 y hy h0 w hw
  have hPlaceIdentity_14 : ∀ y ∈ X, y ≠ 0 → ∑ p : PlaceImpl T, p.expBound * Real.log (p.placeAbsoluteValue y) = 0 :=
    fun y hy h0 => placeEqZero_3 hpf T h0 (hTvImpl y hy)
  set mF : M → PlaceImpl T → ℝ := fun i => Sum.elim (hInr_13 i) (fun w => hInr_3 i w.1)
  set mBImpl : M → PlaceImpl T → ℝ := fun i => Sum.elim (μB i) (fun w => hInr_11 i w.1)
  have isHomogeneousGt : ∀ i p, 0 < mF i p := fun i p => by
    cases p with
    | inl v => exact hPolynomialEqMinpoly i v
    | inr w => exact hAlgebraMapIdentity_67 i w.1
  have hmBImpl : ∀ i p, 0 < mBImpl i p := fun i p => by
    cases p with
    | inl v => exact hμB i v
    | inr w => exact hInr_8 i w.1
  set lF : M → PlaceImpl T → ℝ := fun i p => Real.log (mF i p)
  set linearIndependentInProof_56 : M → PlaceImpl T → ℝ := fun i p => Real.log (mBImpl i p)
  set lam : M → PlaceImpl T → ℝ := fun i p => max (lF i p) (linearIndependentInProof_56 i p)
  set evalEqT : M → PlaceImpl T → ℝ := fun i p => min (lF i p) (linearIndependentInProof_56 i p)
  set placeMax_2 : PlaceImpl T → ℝ := fun p => ∑ s ∈ Sc ∪ rangePoint, max 0 (Real.log (p.placeAbsoluteValue s)) with hLBound_4
  set lamIdentityMatrix : PlaceImpl T → ℝ := fun p => Real.log (max 1 (p.placeAbsoluteValue (N : F)) * max 1 (p.placeAbsoluteValue (N : F)⁻¹))
    with hrN
  have hSumNonnegIdentity_25 : ∀ p, 0 ≤ placeMax_2 p := fun p => Finset.sum_nonneg fun g _ => le_max_left _ _
  have hMinLeMax_5 : ∀ p, 0 ≤ lamIdentityMatrix p := fun p =>
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
  have hMulEqCastLe : ∀ p : PlaceImpl T, ∀ s ∈ Sc ∪ rangePoint, p.placeAbsoluteValue s ≤ Real.exp (placeMax_2 p) := fun p s hs => by
    by_cases h0 : s = 0
    · rw [h0, map_zero]; exact (Real.exp_pos _).le
    · have hpos : 0 < p.placeAbsoluteValue s := (AbsoluteValue.pos_iff p.placeAbsoluteValue).2 h0
      calc p.placeAbsoluteValue s = Real.exp (Real.log (p.placeAbsoluteValue s)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (placeMax_2 p) := Real.exp_le_exp.2 ((le_max_right 0 _).trans
            (Finset.single_le_sum (f := fun s => max 0 (Real.log (p.placeAbsoluteValue s)))
              (fun s _ => le_max_left _ _) hs))
  have onePoint_30 : ∀ p, 1 ≤ Real.exp (placeMax_2 p) := fun p => Real.one_le_exp (hSumNonnegIdentity_25 p)
  have hLogIdentity_309 : ∀ i p, Real.log (min (mF i p) (mBImpl i p)) = evalEqT i p := fun i p =>
    logEqMin (isHomogeneousGt i p) (hmBImpl i p)
  have hLogEqLam : ∀ i p, Real.log (max (mF i p) (mBImpl i p)) = lam i p := fun i p =>
    logEqMax_5 (isHomogeneousGt i p) (hmBImpl i p)
  have hPlaceInr_2 : ∀ p : PlaceImpl T, ∀ i, ∀ u ∈ Ξ i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.placeAbsoluteValue (z.val (P.pd (.inr i) u / u)) ≤ mF i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact hInr_7 i v u hu
    | inr w => exact hInr_2 i w.1 u hu (hadm w rfl)
  have hPlaceInr : ∀ p : PlaceImpl T, ∀ i, ∀ u ∈ hyInProof_2 i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.placeAbsoluteValue (z.val (P.pd (.inr i) u / u)) ≤ mBImpl i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact hInr_12 i v u hu
    | inr w => exact hInr_10 i w.1 u hu (hadm w rfl)
  set supportLeLog : PlaceImpl T → Prop := fun p => ∀ w : T, p = .inr w → ¬ ∀ c' ∈ S', w.1 (z.val c') = 1
  have hcases : ∀ p : PlaceImpl T, supportLeLog p ∨ ∃ w : T, p = .inr w ∧ ∀ c' ∈ S', w.1 (z.val c') = 1 := fun p => by
    cases p with
    | inl v => exact Or.inl fun w h => absurd h Sum.inl_ne_inr
    | inr w =>
      by_cases hw : ∀ c' ∈ S', w.1 (z.val c') = 1
      · exact Or.inr ⟨w, rfl, hw⟩
      · exact Or.inl fun w' h => by cases Sum.inr_injective h; exact hw
  have hInrIdentity_58 : ∀ p, supportLeLog p → ∀ i, ∀ u ∈ Ξ i, p.placeAbsoluteValue (z.val (P.pd (.inr i) u / u)) ≤ mF i p :=
    fun p hb i u hu => hPlaceInr_2 p i u hu fun w hp hg => absurd hg (hb w hp)
  have hInrIdentity_67 : ∀ p, supportLeLog p → ∀ i, ∀ u ∈ hyInProof_2 i, p.placeAbsoluteValue (z.val (P.pd (.inr i) u / u)) ≤ mBImpl i p :=
    fun p hb i u hu => hPlaceInr p i u hu fun w hp hg => absurd hg (hb w hp)
  have hgood : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ i,
      (∀ a, w.1 (z.val (inlIdentity P (.inr i) a)) ≤ min (mF i (.inr w)) (mBImpl i (.inr w))) ∧
      ∀ a b, w.1 (z.val (inlIdentity P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (inlIdentity P (.inr i) b)) ≤
          min (mF i (.inr w)) (mBImpl i (.inr w)) ^ 3 := by
    intro w hw i
    obtain ⟨u, hu, h1, hs, hW⟩ := hFinitePlace_21 i w.1 hw
    have hxu := hxv i u hu
    have heq : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) =
        w.1 (z.val (P.x (.inr i) (𝓑.D u))) := by
      rw [hUnionMembership i _ (Finset.mem_union_left _ hxu.1), inrIdentity_22, map_div₀, h1, div_one]
    have hadm : ∀ w' : T, (Sum.inr w : PlaceImpl T) = .inr w' → (∀ c' ∈ S', w'.1 (z.val c') = 1) →
        w'.1 (z.val (P.x (.inr i) u)) = 1 := fun w' hw' _ => by
      cases Sum.inr_injective hw'; exact h1
    have hF : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ mF i (.inr w) :=
      hPlaceInr_2 (.inr w) i _ hxu.1 hadm
    have hB : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ mBImpl i (.inr w) :=
      hPlaceInr (.inr w) i _ hxu.2 hadm
    rw [heq] at hF hB
    have hm := le_min hF hB
    exact ⟨fun a => (hs a).trans hm, fun a b => (hW a b).trans (pow_le_pow_left₀ (by positivity) hm 3)⟩
  have hEncardEqBy_2 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ s ∈ Sc, w.1 s ≤ 1 := fun w hw s hs =>
    ((hFinitePlace_11 w.1).1 hw s (hScSubsetS hs)).le
  have hN1 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → w.1 (N : F) = 1 := fun w hw =>
    (hFinitePlace_11 w.1).1 hw _ hNS
  have hNoetherian : ∀ w : T, IsNonarchimedean (PlaceImpl.placeAbsoluteValue (Sum.inr w : PlaceImpl T)) := fun w x y =>
    FinitePlace.add_le w.1 x y
  have hOverBound : ∀ p : PlaceImpl T, IsNonarchimedean p.placeAbsoluteValue ∨ ∀ n : ℕ, (n : ℝ) ≤ p.placeAbsoluteValue n := fun p => by
    cases p with
    | inl v =>
      right
      intro n
      show (n : ℝ) ≤ v (n : F)
      rw [nIdentity_32]
    | inr w => exact Or.inl (hNoetherian w)
  set η : ℝ := 1 / (k + 1) with hη
  have hValueNonneg_21 : 0 ≤ η := by positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have NumberFieldLamCondition : ∀ i p, Real.log (p.placeAbsoluteValue (z.val (h i))) ≤ r * evalEqT i p + η * r * placeMax_2 p + lamIdentityMatrix p := by
    intro i p
    have hμ : ∀ i, 0 < min (mF i p) (mBImpl i p) := fun i => lt_min (isHomogeneousGt i p) (hmBImpl i p)
    have hpos : 0 < p.placeAbsoluteValue (z.val (h i)) := (AbsoluteValue.pos_iff _).2 (hh i)
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have hbdImpl := ((absoluteValueInProof_14 p.placeAbsoluteValue _ (hOverBound p) hμ).1 (Real.exp (placeMax_2 p)) (onePoint_30 p)
        (fun s hs => hMulEqCastLe p s (Finset.mem_union_left _ hs)) (fun s hs => hMulEqCastLe p s (Finset.mem_union_right _ hs))
        (fun i u hu => le_min (hInrIdentity_58 p hb i u (hc i u hu).1) (hInrIdentity_67 p hb i u (hc i u hu).2))).1 i
      beta_reduce at hbdImpl
      have hLp : 0 < max 1 (p.placeAbsoluteValue (N : F)) * max 1 (p.placeAbsoluteValue (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hl := Real.log_le_log hpos hbdImpl
      rw [Real.log_mul (mul_pos hLp (pow_pos (hμ i) r)).ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
        Real.log_mul hLp.ne' (pow_pos (hμ i) r).ne', Real.log_pow, Real.log_rpow (Real.exp_pos _), Real.log_exp,
        hLogIdentity_309] at hl
      have hLogIdentity_308 : lamIdentityMatrix p = Real.log (max 1 (p.placeAbsoluteValue (N : F)) * max 1 (p.placeAbsoluteValue (N : F)⁻¹)) := rfl
      have : (r : ℝ) / (k + 1) * placeMax_2 p = η * r * placeMax_2 p := by rw [hη]; ring
      linarith
    · have hgd := ((absoluteValueInProof_14 _ _ (hOverBound _) hμ).2 (hNoetherian w) (hEncardEqBy_2 w hw) (hN1 w hw)
        (fun i a => (hgood w hw i).1 a)).1 i
      have hl := Real.log_le_log hpos hgd
      rw [Real.log_pow, hLogIdentity_309] at hl
      have h1 : 0 ≤ η * r * placeMax_2 (.inr w) := by have := hSumNonnegIdentity_25 (.inr w); positivity
      have := hMinLeMax_5 (.inr w)
      linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hLogEqDivLeSelf : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hInlEqLog : ∀ v : InfinitePlace F, lamIdentityMatrix (.inl v) = Real.log N := fun v => by
    show Real.log (max 1 (v (N : F)) * max 1 (v (N : F)⁻¹)) = _
    rw [map_inv₀, nIdentity_32, max_eq_right hLogEqDivLeSelf, max_eq_left (inv_le_one_of_one_le₀ hLogEqDivLeSelf), mul_one]
  have hInrEqLog_4 : ∀ w : T, lamIdentityMatrix (.inr w) = Real.log (max 1 (w.1 (N : F)⁻¹)) := fun w => by
    show Real.log (max 1 (w.1 (N : F)) * max 1 (w.1 (N : F)⁻¹)) = _
    rw [max_eq_left (oneBound_213 w.1 N), one_mul]
  have hsupp : ∀ w : FinitePlace F, Real.log (max 1 (w (N : F)⁻¹)) ≠ 0 → w ∈ T := fun w hw => by
    by_contra hwTImpl
    have h0 : Real.log (w (N : F)) = 0 := by
      by_contra h; exact hwTImpl (hTvImpl _ hXN w h)
    have reflInProof_9 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : w (N : F) = 1 := Real.eq_one_of_pos_of_log_eq_zero ((AbsoluteValue.pos_iff _).2 reflInProof_9) h0
    apply hw
    rw [map_inv₀, h1, inv_one, max_self, Real.log_one]
  have hPlaceEqLog : ∑ p : PlaceImpl T, p.expBound * lamIdentityMatrix p = 2 * Real.log N := by
    have h1 : ∑ p : PlaceImpl T, p.expBound * lamIdentityMatrix p = ∑ p : PlaceImpl T, p.expBound *
        Sum.elim (fun _ => Real.log N) (fun w : T => Real.log (max 1 (w.1 (N : F)⁻¹))) p :=
      Finset.sum_congr rfl fun p _ => by
        cases p with
        | inl v => rw [hInlEqLog v]; rfl
        | inr w => rw [hInrEqLog_4 w]; rfl
    have h2 := placeEqMult T (fun _ => Real.log N) (fun w => Real.log (max 1 (w (N : F)⁻¹))) hsupp
    rw [h1]
    refine h2.trans ?_
    rw [(hfactImpl F N hN).2, ← Finset.sum_mul,
      show (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F by exact_mod_cast InfinitePlace.sum_mult_eq]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    field_simp
    ring
  set V : ℝ := ∑ p : PlaceImpl T, p.expBound * placeMax_2 p with hV
  set ρ : ℝ := 2 * Real.log N with hMaxSqrtEqMax
  have kInProof : 0 ≤ ρ := by have := Real.log_natCast_nonneg N; positivity
  have hwt : ∀ p : PlaceImpl T, 0 ≤ p.expBound := fun p => p.logNonneg_5
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (hSumNonnegIdentity_25 p)
  have hVleImpl : V ≤ (Sc.card + rangePoint.card) * Hc := by
    have hVeqImpl : V = ∑ s ∈ Sc ∪ rangePoint, ht s := by
      rw [hV]
      simp only [hLBound_4, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [placeIdentity_4 T s (hTvImpl s (hXs s hs))]
    rw [hVeqImpl]
    calc ∑ s ∈ Sc ∪ rangePoint, ht s ≤ ∑ _s ∈ Sc ∪ rangePoint, Hc := Finset.sum_le_sum fun s hs => hHcBound s hs
      _ = (Sc ∪ rangePoint).card * Hc := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Sc.card + rangePoint.card) * Hc := by
        gcongr
        exact_mod_cast Finset.card_union_le Sc rangePoint
  set lo : ℝ := η * V + ρ / r with hlo
  have hLoNonneg_2 : 0 ≤ lo := by positivity
  have hminImpl : ∀ i, -lo ≤ ∑ p : PlaceImpl T, p.expBound * min (lF i p) (linearIndependentInProof_56 i p) := fun i => by
    have listHeightLog : z.val (h i) ∈ X := hUnderIdentity i _ (Or.inl rfl)
    have := minLeMax_3 (PlaceImpl T) PlaceImpl.expBound (fun p => Real.log (p.placeAbsoluteValue (z.val (h i)))) (evalEqT i) placeMax_2 lamIdentityMatrix r η hr'
      hwt (hPlaceIdentity_14 _ listHeightLog (hh i)) (NumberFieldLamCondition i)
    rw [hPlaceEqLog] at this
    rw [hlo]
    linarith
  have hPlaceIdentity_11 : ∀ i, ∑ p : PlaceImpl T, p.expBound * lF i p =
      (∑ v, v.mult * Real.log (hInr_13 i v) + ∑ᶠ w, Real.log (hInr_3 i w)) / finrank ℚ F := fun i => by
    rw [← placeEqMult T (fun v => Real.log (hInr_13 i v)) (fun w => Real.log (hInr_3 i w))
      (fun w hw => hTν (.inl i) w (fun h1 : hInr_3 i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have hPlaceIdentity_17 : ∀ i, ∑ p : PlaceImpl T, p.expBound * linearIndependentInProof_56 i p =
      (∑ v, v.mult * Real.log (μB i v) + ∑ᶠ w, Real.log (hInr_11 i w)) / finrank ℚ F := fun i => by
    rw [← placeEqMult T (fun v => Real.log (μB i v)) (fun w => Real.log (hInr_11 i w))
      (fun w hw => hTν (.inr i) w (fun h1 : hInr_11 i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have hFE : ∑ i, ∑ p : PlaceImpl T, p.expBound * lF i p ≤ E := by simp only [hPlaceIdentity_11]; exact hEF
  have hBEImpl : ∑ i, ∑ p : PlaceImpl T, p.expBound * linearIndependentInProof_56 i p ≤ E := by simp only [hPlaceIdentity_17]; exact algebraMapInProof_155
  have famInProof_46 := fun i => sumLeCard_26 PlaceImpl.expBound hwt lF linearIndependentInProof_56 hLoNonneg_2 hFE hBEImpl hminImpl i
  set U : ℝ := 2 * E + (2 * Fintype.card M + 1) * lo with hU
  have hU0Impl : 0 ≤ U := by positivity
  have hPlaceIdentity_18 : ∀ i, ∑ p : PlaceImpl T, p.expBound * lam i p ≤ U := fun i => (famInProof_46 i).2
  have : Nonempty 𝓑.CardCarrier := ⟨a₀⟩
  have hc0 : ∀ a, c a ≠ 0 := fun a => (hCardDistinct_2 a).1
  have hRangeIdentity_34 : ∀ a, ∀ i ∉ Set.range j, subalgebraOpensDualNumber P j a i ∈ z.A ∧ (subalgebraOpensDualNumber P j a i)⁻¹ ∈ z.A :=
    fun a i hi => ⟨hByIdentity_63 (hRangeNotMem a i hi), hMinLeMax_6 (hRangeNotMem a i hi)⟩
  have hqA : ∀ i, ∀ u ∈ Ξ i ∪ hyInProof_2 i, P.pd (.inr i) u / u ∈ z.A := fun i u hu => by
    rw [div_eq_mul_inv]; exact z.A.mul_mem (hfA i u hu).2.1 (hfA i u hu).1.2
  have hExpEqMax : ∀ i p, Real.exp (lam i p) = max (mF i p) (mBImpl i p) := fun i p => by
    rw [← hLogEqLam, Real.exp_log (lt_max_of_lt_left (isHomogeneousGt i p))]
  have hMinLeMax_2 : ∀ a i, z.val (subalgebraOpensDualNumber P j a i) =
      ∑ b, z.val (matrixInlIdentity P j a b) * z.val (inlIdentity P (.inr i) b) := fun a i => by
    unfold subalgebraOpensDualNumber
    rw [algebraMapEqSum z _ _ (fun b _ => z.A.mul_mem (hdc a b) (periodPair i b).1)]
    exact Finset.sum_congr rfl fun b _ => algebraMapInProof_2 z (hdc a b) (periodPair i b).1
  have hLDistinct_4 : ∀ p, supportLeLog p → ∀ i l, l ≠ i →
      p.placeAbsoluteValue (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ max (mF i p) (mBImpl i p) := by
    intro p hb i l hl
    have hm := hdiff i l hl
    have heq : (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ =
        z.val (P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) / (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)) := by
      rw [hUnionMembership i _ hm, inrEqOne_2 P hl, valuationEqOne, one_div]
    rw [heq]
    rcases Finset.mem_union.1 hm with hm' | hm'
    · exact (hInrIdentity_58 p hb i _ hm').trans (le_max_left _ _)
    · exact (hInrIdentity_67 p hb i _ hm').trans (le_max_right _ _)
  have hLogLeS : ∀ a (p : PlaceImpl T), Real.log (∏ b, max (mF (j b) p) (mBImpl (j b) p) ^ e a b) =
      ∑ b, (e a b : ℝ) * lam (j b) p := fun a p => by
    rw [Real.log_prod (fun b _ => pow_ne_zero _ (lt_max_of_lt_left (isHomogeneousGt (j b) p)).ne')]
    exact Finset.sum_congr rfl fun b _ => by rw [Real.log_pow, hLogEqLam]
  have hLamBound_7 : ∀ a (p : PlaceImpl T), ∑ b, (e a b : ℝ) * lam (j b) p ≤
      lamIdentityMatrix p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * placeMax_2 p := fun a p => by
    have := hMinLeMax_5 p
    have : 0 ≤ η * m a * placeMax_2 p := by have := hSumNonnegIdentity_25 p; positivity
    linarith
  have hscalarImpl : ∀ a (i : {i : M // i ∉ Set.range j}) (p : PlaceImpl T),
      Real.log (p.placeAbsoluteValue (c a)) +
          m a * (Real.log (p.placeAbsoluteValue (z.val (subalgebraOpensDualNumber P j a i.1))) - lam i.1 p) ≤
        lamIdentityMatrix p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * placeMax_2 p := by
    intro a i p
    have hμ : ∀ i, 0 < max (mF i p) (mBImpl i p) := fun i => lt_max_of_lt_left (isHomogeneousGt i p)
    have hv0Impl : c a * z.val (subalgebraOpensDualNumber P j a i.1) ^ m a ≠ 0 :=
      mul_ne_zero (hc0 a) (pow_ne_zero _ (hRangeNotMem a i.1 i.2))
    have differentiableOnEqExp : Real.log (p.placeAbsoluteValue (c a * z.val (subalgebraOpensDualNumber P j a i.1) ^ m a)) =
        Real.log (p.placeAbsoluteValue (c a)) + m a * Real.log (p.placeAbsoluteValue (z.val (subalgebraOpensDualNumber P j a i.1))) := by
      rw [logIdentity_87 _ (hc0 a) (pow_ne_zero _ (hRangeNotMem a i.1 i.2)), logIdentity_101]
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have hbdImpl := ((absoluteValueInProof_14 p.placeAbsoluteValue _ (hOverBound p) hμ).1 (Real.exp (placeMax_2 p)) (onePoint_30 p)
        (fun s hs => hMulEqCastLe p s (Finset.mem_union_left _ hs)) (fun s hs => hMulEqCastLe p s (Finset.mem_union_right _ hs))
        (fun i u hu => (hInrIdentity_58 p hb i u (hc i u hu).1).trans (le_max_left _ _))).2 (hLDistinct_4 p hb) a i.1
      beta_reduce at hbdImpl
      have hLp : 0 < max 1 (p.placeAbsoluteValue (N : F)) * max 1 (p.placeAbsoluteValue (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hB : 0 < (∏ b, max (mF (j b) p) (mBImpl (j b) p) ^ e a b) * max (mF i.1 p) (mBImpl i.1 p) ^ m a *
          Real.exp (placeMax_2 p) ^ ((m a : ℝ) / (k + 1)) :=
        mul_pos (mul_pos (Finset.prod_pos fun b _ => pow_pos (hμ (j b)) _) (pow_pos (hμ i.1) _))
          (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 hv0Impl) hbdImpl
      rw [Real.log_mul hLp.ne' hB.ne', logIdentity_140 (fun b => max (mF (j b) p) (mBImpl (j b) p)) (e a) _ _ _ (m a)
        (fun b => hμ (j b)) (hμ i.1) (Real.exp_pos _), Real.log_exp, differentiableOnEqExp, hLogEqLam] at hl
      simp only [hLogEqLam] at hl
      have hLogIdentity_308 : lamIdentityMatrix p = Real.log (max 1 (p.placeAbsoluteValue (N : F)) * max 1 (p.placeAbsoluteValue (N : F)⁻¹)) := rfl
      have : (m a : ℝ) / (k + 1) * placeMax_2 p = η * m a * placeMax_2 p := by rw [hη]; ring
      linarith
    · have hgd := ((absoluteValueInProof_14 _ _ (hOverBound _) hμ).2 (hNoetherian w) (hEncardEqBy_2 w hw) (hN1 w hw)
        (fun i a => ((hgood w hw i).1 a).trans min_le_max)).2 a
      have hdl := vecLePow (PlaceImpl.placeAbsoluteValue (Sum.inr w : PlaceImpl T)) (hNoetherian w) (c a)
        (fun b => z.val (matrixInlIdentity P j a b)) (fun b => z.val (inlIdentity P (.inr i.1) b)) (m a) _
        (max (mF i.1 (.inr w)) (mBImpl i.1 (.inr w))) (hμ i.1).le hgd
        (fun b => ((hgood w hw i.1).1 b).trans min_le_max)
      rw [← hMinLeMax_2] at hdl
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 hv0Impl) hdl
      rw [differentiableOnEqExp, Real.log_mul (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ (j b)).ne')
        (pow_ne_zero _ (hμ i.1).ne'), hLogLeS, Real.log_pow, hLogEqLam] at hl
      have := hLamBound_7 a (.inr w)
      linarith
  set o' : {i : M // i ∉ Set.range j} := ⟨o, ho⟩
  set L : 𝓑.CardCarrier → {i : M // i ∉ Set.range j} → PlaceImpl T → ℝ :=
    fun a i p => Real.log (p.placeAbsoluteValue (z.val (subalgebraOpensDualNumber P j a i.1)))
  set algebraMapInProof : 𝓑.CardCarrier → PlaceImpl T → ℝ := fun a p => Real.log (p.placeAbsoluteValue (c a))
  set finiteIndexInProof_47 : {i : M // i ∉ Set.range j} → PlaceImpl T → ℝ := fun i => lam i.1
  set R : 𝓑.CardCarrier → PlaceImpl T → ℝ := fun a p => lamIdentityMatrix p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * placeMax_2 p
  set matrixInProof_60 : 𝓑.CardCarrier → ℝ := fun a => (m a : ℝ) with hMultiplicityEqBy
  have hMatrixIdentityEqMul : ∀ a i, matrixIdentity_3 P j o a₀ a i = subalgebraOpensDualNumber P j a i * (subalgebraOpensDualNumber P j a o)⁻¹ *
      (subalgebraOpensDualNumber P j a₀ i)⁻¹ * subalgebraOpensDualNumber P j a₀ o := fun a i => by
    simp only [matrixIdentity_3, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hPowEqAlgebraMap : ∀ a, ∀ i ∉ Set.range j,
      z.val (subalgebraOpensDualNumber P j a i * (subalgebraOpensDualNumber P j a o)⁻¹ * (subalgebraOpensDualNumber P j a₀ i)⁻¹ * subalgebraOpensDualNumber P j a₀ o) =
      z.val (subalgebraOpensDualNumber P j a i) * (z.val (subalgebraOpensDualNumber P j a o))⁻¹ * (z.val (subalgebraOpensDualNumber P j a₀ i))⁻¹ *
        z.val (subalgebraOpensDualNumber P j a₀ o) := fun a i hi => by
    have h1 := (hRangeIdentity_34 a i hi).1
    have h2 := (hRangeIdentity_34 a o ho).1
    have h2' := (hRangeIdentity_34 a o ho).2
    have h3 := (hRangeIdentity_34 a₀ i hi).1
    have h3Impl := (hRangeIdentity_34 a₀ i hi).2
    have h4 := (hRangeIdentity_34 a₀ o ho).1
    rw [algebraMapInProof_2 z (z.A.mul_mem (z.A.mul_mem h1 h2') h3Impl) h4, algebraMapInProof_2 z (z.A.mul_mem h1 h2') h3Impl,
      algebraMapInProof_2 z h1 h2', eqOrNeInvZeroEq z h2 h2', eqOrNeInvZeroEq z h3 h3Impl]
  have hLogEqLogExp : ∀ a (i : {i : M // i ∉ Set.range j}) (p : PlaceImpl T),
      Real.log (p.placeAbsoluteValue (z.val (matrixIdentity_3 P j o a₀ a i.1))) = L a i p - L a o' p - L a₀ i p + L a₀ o' p :=
    fun a i p => by
      rw [hMatrixIdentityEqMul, hPowEqAlgebraMap a i.1 i.2, map_mul, map_mul, map_mul, map_inv₀, map_inv₀]
      exact logIdentity_109 ((AbsoluteValue.pos_iff _).2 (hRangeNotMem a i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (hRangeNotMem a o ho)) ((AbsoluteValue.pos_iff _).2 (hRangeNotMem a₀ i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (hRangeNotMem a₀ o ho))
  have FrameCondition_2 : ∀ i : {i : M // i ∉ Set.range j}, i.1 ≠ o → ∀ p : PlaceImpl T,
      Real.log (p.placeAbsoluteValue (z.val (valuationIdentity_5 P j o a₀ a₁ i.1))) ≤
          finiteIndexInProof_47 i p + L a₁ i p - L a₁ o' p - 2 * L a₀ i p + L a₀ o' p ∨
        Real.log (p.placeAbsoluteValue (z.val (valuationIdentity_5 P j o a₀ a₁ i.1))) ≤ L a₀ o' p - L a₁ o' p +
          (R a₀ p - algebraMapInProof a₀ p) / matrixInProof_60 a₀ + (R a₁ p - algebraMapInProof a₁ p) / matrixInProof_60 a₁ + 3 * finiteIndexInProof_47 i p - 3 * L a₀ i p := by
    intro i inlInProof_59 p
    have hi' : i.1 ∉ insert o (Set.range j) := fun h => (Set.mem_insert_iff.1 h).elim inlInProof_59 i.2
    have hs0 : z.val (valuationIdentity_5 P j o a₀ a₁ i.1) ≠ 0 := hslImpl i.1 hi'
    have hValueNeZero_36 := hRangeNotMem a₁ i.1 i.2
    have hValueNeZero_44 := hRangeNotMem a₁ o ho
    have hValueNeZero_38 := hRangeNotMem a₀ i.1 i.2
    have hValueNeZero_54 := hRangeNotMem a₀ o ho
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · left
      have hMatrixIdentityEqHi : matrixIdentity_3 P j o a₀ a₁ i.1 ∈ Ξ i.1 := logHeightLeNum i.1 hi'
      have hrm : matrixIdentity_3 P j o a₀ a₁ i.1 ∈ Ξ i.1 ∪ hyInProof_2 i.1 := Finset.mem_union_left _ hMatrixIdentityEqHi
      have hr0 : matrixIdentity_3 P j o a₀ a₁ i.1 ≠ 0 := hnez (hfam i.1 _ hrm).1
      have hvalImpl := valuationIdentityEqInr P j o a₀ a₁ i.1 z hr0 (hqA i.1 _ hrm) (hfA i.1 _ hrm).1.1
        (hRangeIdentity_34 a₀ i.1 i.2).1 (hRangeIdentity_34 a₀ i.1 i.2).2 (by rw [hMatrixIdentityEqMul, hPowEqAlgebraMap a₁ i.1 i.2])
      have hq : p.placeAbsoluteValue (z.val (P.pd (.inr i.1) (matrixIdentity_3 P j o a₀ a₁ i.1) / matrixIdentity_3 P j o a₀ a₁ i.1)) ≤
          Real.exp (lam i.1 p) := by
        rw [hExpEqMax]
        exact (hInrIdentity_58 p hb i.1 _ hMatrixIdentityEqHi).trans (le_max_left _ _)
      exact logLeLam_3 p.placeAbsoluteValue hvalImpl hs0 hValueNeZero_36 hValueNeZero_44 hValueNeZero_38 hValueNeZero_54 hq
    · right
      have hμ : ∀ i, 0 < max (mF i (.inr w)) (mBImpl i (.inr w)) := fun i => lt_max_of_lt_left (isHomogeneousGt i _)
      have hgd := ((absoluteValueInProof_14 _ _ (hOverBound _) hμ).2 (hNoetherian w) (hEncardEqBy_2 w hw) (hN1 w hw)
        (fun i a => ((hgood w hw i).1 a).trans min_le_max)).2
      have hvalImpl := valuationIdentityEqInlIdentity P j a₀ a₁ z i.2 (Ne.symm inlInProof_59) (hRangeIdentity_34 a₀ i.1 i.2).1
        (hRangeIdentity_34 a₀ i.1 i.2).2 (hRangeIdentity_34 a₁ i.1 i.2).1 (hRangeIdentity_34 a₀ o ho).1 (hRangeIdentity_34 a₁ o ho).1 (hRangeIdentity_34 a₁ o ho).2 hdc
        (periodPair i.1) (hnez hValueNeZero_38) (hnez hValueNeZero_54) (hnez hValueNeZero_44)
      have hα : ∀ a', ∀ b, PlaceImpl.placeAbsoluteValue (Sum.inr w : PlaceImpl T) (z.val (matrixInlIdentity P j a' b)) ≤
          Real.exp ((R a' (.inr w) - algebraMapInProof a' (.inr w)) / matrixInProof_60 a') := fun a' b =>
        expBound_108 _ (hCardDistinct_2 a').1 (hCardDistinct_2 a').2.1 (hgd a' b) (by rw [hLogLeS]; exact hLamBound_7 a' (.inr w))
      exact logBound_297 (PlaceImpl.placeAbsoluteValue (Sum.inr w : PlaceImpl T)) hyperfilterNeMul (hNoetherian w)
        (fun b => z.val (inlIdentity P (.inr i.1) b))
        (fun b => z.val (P.x (.inr i.1) (𝓑.D (𝓑.s b)))) (fun b => z.val (matrixInlIdentity P j a₀ b))
        (fun b => z.val (matrixInlIdentity P j a₁ b)) (lam := lam i.1 (.inr w)) hvalImpl hs0 hValueNeZero_54 hValueNeZero_44 hValueNeZero_38
        (fun a b => ((hgood w hw i.1).2 a b).trans (by
          rw [hExpEqMax]; exact pow_le_pow_left₀ (lt_min (isHomogeneousGt _ _) (hmBImpl _ _)).le min_le_max 3)) (hα a₀) (hα a₁)
  have logInProof_168 : ∀ a, ∑ p : PlaceImpl T, p.expBound * algebraMapInProof a p = 0 := fun a => hPlaceIdentity_14 _ (hXc a) (hCardDistinct_2 a).1
  have hLEqLog : ∀ a (i : {i : M // i ∉ Set.range j}), ∑ p : PlaceImpl T, p.expBound * L a i p = 0 := fun a i =>
    hPlaceIdentity_14 _ (hUnderIdentity i.1 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))) (hRangeNotMem a i.1 i.2)
  have hmpos : ∀ a, 0 < matrixInProof_60 a := fun a => by simp only [hMultiplicityEqBy]; exact_mod_cast (hCardDistinct_2 a).2.1
  set g₂ : ℝ := Fintype.card 𝓑.CardCarrier * 2 ^ Fintype.card 𝓑.CardCarrier with hg₂
  set Q : ℝ := ρ + g₂ * U + η * V with hQEqAdd
  have hQ : ∀ a, (∑ p : PlaceImpl T, p.expBound * R a p) / matrixInProof_60 a ≤ Q := fun a => by
    have := lamLeCard PlaceImpl.expBound lamIdentityMatrix placeMax_2 (fun b => lam (j b)) (fun b => (e a b : ℝ)) (m a) η ρ U V
      hPlaceEqLog kInProof (by exact_mod_cast (hCardDistinct_2 a).2.1) hValueNonneg_21 (fun b => ⟨by positivity, by exact_mod_cast (hCardDistinct_2 a).2.2 b⟩)
      hU0Impl (fun b => hPlaceIdentity_18 (j b)) le_rfl
    calc _ ≤ _ := this
      _ = Q := by rw [hQEqAdd, hg₂]
  have hUI : ∀ i : {i : M // i ∉ Set.range j}, ∑ p : PlaceImpl T, p.expBound * finiteIndexInProof_47 i p ≤ U := fun i => hPlaceIdentity_18 i.1
  set hLNonneg : ℝ := (Sc.card + rangePoint.card) * Hc / (k + 1) + 2 * Real.log N with hL0Impl
  have hLe_86 : η * V ≤ (Sc.card + rangePoint.card) * Hc / (k + 1) := by
    rw [hη, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hVleImpl (by positivity)
  have hGLeLamIdentity : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hρr : ρ / r ≤ ρ := div_le_self kInProof (by exact_mod_cast hr)
  have hMinLeMax_4 : lo ≤ hLNonneg := by rw [hlo, hL0Impl]; linarith
  have isIntegralIntermediateField_3 : ρ ≤ hLNonneg := by
    rw [hL0Impl]; have : 0 ≤ (Sc.card + rangePoint.card) * Hc / (k + 1) := by positivity
    linarith
  have hMulIdentity_306 : η * V ≤ hLNonneg := by rw [hL0Impl]; linarith
  have hValueNonneg_124 : 0 ≤ η * V := mul_nonneg hValueNonneg_21 hV0
  have coeffInProof_52 := addBound_357 (coreInProof_2 := Fintype.card M) (g₂ := g₂) (E := E) (hLNonneg := hLNonneg) (lo := lo) (ρ := ρ)
    (castNonneg_9 := η * V) (U := U) (Q := Q) (Nat.cast_nonneg _) (by positivity) hE hLoNonneg_2 hMinLeMax_4 kInProof isIntegralIntermediateField_3 hValueNonneg_124 hMulIdentity_306 rfl rfl
  have hκ : 100 * (1 + g₂) * (Fintype.card M + 1) = coreInProof_37 (Fintype.card M) (Fintype.card 𝓑.CardCarrier) := by
    rw [hg₂, coreInProof_37]
  rw [hκ] at coeffInProof_52
  refine ⟨fun i => ?_, fun i hi i' hi' => ⟨fun a => ?_, ?_⟩⟩
  ·
    intro a b ha' hb' hadm
    have hMinLeMax : ∀ w, b () w ∈ Ξ i := fun w => by
      obtain ⟨u, hu, hIsAlgebraicEqBy_5⟩ := Finset.mem_map.1 (hb' () w)
      rw [← hIsAlgebraicEqBy_5]
      exact h0 i u hu
    have hMinLeMax_3 : ∀ v, a () v ∈ Ξ i := fun v => by
      obtain ⟨u, hu, hIsAlgebraicEqBy_5⟩ := Finset.mem_map.1 (ha' () v)
      rw [← hIsAlgebraicEqBy_5]
      exact h0 i u hu
    have key : infinitePlaceMult_5 (fun v => z.val (P.pd (.inr i) (a () v) / a () v))
        (fun w => z.val (P.pd (.inr i) (b () w) / b () w)) ≤ ∑ p : PlaceImpl T, p.expBound * lF i p := by
      unfold infinitePlaceMult_5
      rw [← placeEqMult T (fun v => Real.log (v (z.val (P.pd (.inr i) (a () v) / a () v))))
        (fun w => Real.log (w (z.val (P.pd (.inr i) (b () w) / b () w))))
        (fun w hw => hTvImpl _ (hMvPolynomialIdentity_19 i _ (Finset.mem_union_left _ (hMinLeMax w))) w hw)]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hwt p)
      cases p with
      | inl v =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (hzeroImpl i _ (Finset.mem_union_left _ (hMinLeMax_3 v))))
          (hInr_7 i v _ (hMinLeMax_3 v))
      | inr w =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (hzeroImpl i _ (Finset.mem_union_left _ (hMinLeMax w.1))))
          (hInr_2 i w.1 _ (hMinLeMax w.1) (fun hg => hadm w.1 hg ()))
    have h1 := (famInProof_46 i).1
    refine (le_of_eq (Fintype.sum_unique _)).trans (key.trans ?_)
    have := mul_le_mul_of_nonneg_left hMinLeMax_4 (Nat.cast_nonneg (Fintype.card M) : (0 : ℝ) ≤ Fintype.card M)
    linarith
  ·
    have hRangeEqMemInsertOfMem : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    rw [placeIdentity_4 T _ (hTvImpl _ (hUnderIdentity i _ (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))))]
    have hr := logHeightBound_3 PlaceImpl.expBound infinitePlaceInProof_41 hwt L finiteIndexInProof_47 algebraMapInProof R matrixInProof_60 Q U hmpos logInProof_168 hLEqLog hscalarImpl hQ hUI a a₀ ⟨i, hRangeEqMemInsertOfMem⟩ o'
    have heq : ∑ p : PlaceImpl T, p.expBound * max 0 (Real.log (p.placeAbsoluteValue (z.val (matrixIdentity_3 P j o a₀ a i)))) =
        ∑ p : PlaceImpl T, p.expBound * max 0 (L a ⟨i, hRangeEqMemInsertOfMem⟩ p - L a o' p - L a₀ ⟨i, hRangeEqMemInsertOfMem⟩ p + L a₀ o' p) :=
      Finset.sum_congr rfl fun p _ => by rw [hLogEqLogExp a ⟨i, hRangeEqMemInsertOfMem⟩ p]
    linarith [coeffInProof_52.1]
  ·
    have hRangeEqMemInsertOfMem : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    have hRangeEqHi : i' ∉ Set.range j := fun h => hi' (Set.mem_insert_of_mem _ h)
    have inlInProof_59 : i ≠ o := fun h => hi (h ▸ Set.mem_insert _ _)
    have hHiDistinct : i' ≠ o := fun h => hi' (h ▸ Set.mem_insert _ _)
    have hs0 := hslImpl i hi
    have hs0Impl := hslImpl i' hi'
    have hValuationIdentityEqInr_4 : z.val (valuationIdentity_5 P j o a₀ a₁ i) ∈ X := hUnderIdentity i _ (Or.inr (Or.inl rfl))
    have hValuationIdentityEqInr_3 : z.val (valuationIdentity_5 P j o a₀ a₁ i') ∈ X := hUnderIdentity i' _ (Or.inr (Or.inl rfl))
    rw [placeIdentity_4 T _ (fun w hw => ?_)]
    · have hPlaceIdentity_16 := maxLeAdd PlaceImpl.expBound equationInProof hwt L finiteIndexInProof_47 algebraMapInProof R matrixInProof_60 Q U a₀ a₁ o' ⟨i, hRangeEqMemInsertOfMem⟩ ⟨i', hRangeEqHi⟩
        (fun p => Real.log (p.placeAbsoluteValue (z.val (valuationIdentity_5 P j o a₀ a₁ i))))
        (fun p => Real.log (p.placeAbsoluteValue (z.val (valuationIdentity_5 P j o a₀ a₁ i')))) hmpos logInProof_168 hLEqLog hscalarImpl hQ hUI
        (hPlaceIdentity_14 _ hValuationIdentityEqInr_4 hs0) (hPlaceIdentity_14 _ hValuationIdentityEqInr_3 hs0Impl) (FrameCondition_2 ⟨i, hRangeEqMemInsertOfMem⟩ inlInProof_59) (FrameCondition_2 ⟨i', hRangeEqHi⟩ hHiDistinct)
      have heq : ∑ p : PlaceImpl T, p.expBound * max 0 (Real.log (p.placeAbsoluteValue
            (z.val (valuationIdentity_5 P j o a₀ a₁ i) / z.val (valuationIdentity_5 P j o a₀ a₁ i')))) =
          ∑ p : PlaceImpl T, p.expBound * max 0 (Real.log (p.placeAbsoluteValue (z.val (valuationIdentity_5 P j o a₀ a₁ i))) -
            Real.log (p.placeAbsoluteValue (z.val (valuationIdentity_5 P j o a₀ a₁ i')))) :=
        Finset.sum_congr rfl fun p _ => by
          rw [map_div₀, Real.log_div ((AbsoluteValue.pos_iff _).2 hs0).ne' ((AbsoluteValue.pos_iff _).2 hs0Impl).ne']
      linarith [coeffInProof_52.2]
    · have hw1 : w (z.val (valuationIdentity_5 P j o a₀ a₁ i)) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 hs0).ne'
      have hw2Impl : w (z.val (valuationIdentity_5 P j o a₀ a₁ i')) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 hs0Impl).ne'
      rw [map_div₀, Real.log_div hw1 hw2Impl] at hw
      by_cases h1 : Real.log (w (z.val (valuationIdentity_5 P j o a₀ a₁ i))) = 0
      · exact hTvImpl _ hValuationIdentityEqInr_3 w fun h2 => hw (by rw [h1, h2, sub_zero])
      · exact hTvImpl _ hValuationIdentityEqInr_4 w h1

end Corollaries.Curves
