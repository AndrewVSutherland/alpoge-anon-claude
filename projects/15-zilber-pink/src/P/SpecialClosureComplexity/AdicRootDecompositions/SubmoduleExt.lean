import Mathlib
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.Val
import P.SpecialClosureComplexity.AdicRootDecompositions.Erase
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FlipCondition
import P.SpecialClosureComplexity.AdicRootDecompositions.ToFunMapOne
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.IhaIsNilpotent
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.MatrixAevalSubalgebra

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix

section hV1InProof_4
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}

theorem subringInProof_228 {x : ι → K} {r s : ℝ} (h : subringInProof v r x) (hs : r ≤ s) : subringInProof v s x := fun i => (h i).trans hs
theorem matrixInProof_535 {A : Matrix ι κ K} {r s : ℝ} (h : matrixInProof_25 v r A) (hs : r ≤ s) : matrixInProof_25 v s A :=
  fun i j => (h i j).trans hs
theorem subringInProof_308 {x : ι → K} {r : ℝ} (h : subringInProof v r x) : subringInProof v r (-x) := fun i => by
  rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i
theorem subringInProof_246 {x y : ι → K} {r : ℝ} (hx : subringInProof v r x) (hy : subringInProof v r y) : subringInProof v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (subringInProof_308 hy)
theorem matrixInProof_767 {A B : Matrix ι κ K} {r : ℝ} (ha : matrixInProof_25 v r A) (hb : matrixInProof_25 v r B) : matrixInProof_25 v r (A - B) :=
  fun i => subringInProof_246 (ha i) (hb i)
theorem subringInProof_431 {c : K} {x : ι → K} {ρ r : ℝ} (hc : v.ν c ≤ ρ) (h : subringInProof v r x) (h0 : 0 ≤ r) :
    subringInProof v (ρ * r) (c • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_mul hc (h i) (v.ν.nonneg _) ((v.ν.nonneg _).trans hc)
theorem matrixInProof_911 {c : K} {A : Matrix ι κ K} {ρ r : ℝ} (hc : v.ν c ≤ ρ) (h : matrixInProof_25 v r A) (h0 : 0 ≤ r) :
    matrixInProof_25 v (ρ * r) (c • A) := fun i => subringInProof_431 hc (h i) h0
theorem subringMembership_81 {α : Type} (s : Finset α) {f : α → ι → K} {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ a ∈ s, subringInProof v r (f a)) : subringInProof v r (∑ a ∈ s, f a) := fun i => by
  rw [Finset.sum_apply]; exact logBound_12 s h0 fun a ha => h a ha i
theorem matrixMembership_56 {α : Type} (s : Finset α) {f : α → Matrix ι κ K} {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ a ∈ s, matrixInProof_25 v r (f a)) : matrixInProof_25 v r (∑ a ∈ s, f a) := fun i j => by
  rw [Matrix.sum_apply]; exact logBound_12 s h0 fun a ha => h a ha i j
theorem subringInProof_457 {r : ℝ} (h0 : 0 ≤ r) : subringInProof v r (0 : ι → K) := fun i => by simpa using h0
end hV1InProof_4

section hV1InProof_3
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
theorem matrixInProof_574 {A : FlipCondition n K} {R : ℝ} (h : matrixInProof_25 v R (A - 1)) (hR : 1 ≤ R) : matrixInProof_25 v R A := by
  have := (matrixInProof_535 (matrixMatrix_2 (v := v) (n := n)) hR).add h
  rwa [add_sub_cancel] at this
theorem sumIdentity_722 {α : Type} (s : Finset α) (M : α → FlipCondition n K) (y : MatrixMvPolynomialCondition n K) :
    (∑ a ∈ s, M a) *ᵥ y = ∑ a ∈ s, M a *ᵥ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]
theorem mulVecMulVecUnitsEq {T : GL (Fin n) K} {μ : K} (hμ : μ ≠ 0) {y : MatrixMvPolynomialCondition n K} (h : T.1 *ᵥ y = μ • y) :
    (T⁻¹).1 *ᵥ y = μ⁻¹ • y := by
  have e := congrArg ((T⁻¹).1 *ᵥ ·) h
  simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_smul] at e
  calc (T⁻¹).1 *ᵥ y = μ⁻¹ • (μ • (T⁻¹).1 *ᵥ y) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    _ = μ⁻¹ • y := by rw [← e]
end hV1InProof_3

section hV1InProof_6
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {x : MatrixMvPolynomialCondition n K} {π : ℤ → FlipCondition n K}

theorem iccEqOne_3 (hZImpl : Zd L 2 x) (hπ : ∀ j i (y : MatrixMvPolynomialCondition n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0) :
    ∑ j ∈ Finset.Icc (-2 : ℤ) 2, π j = 1 := aEqB_34 hZImpl fun i hi y hy => by
  have hi' : i ∈ Finset.Icc (-2 : ℤ) 2 := by
    obtain ⟨h1, h2⟩ := hi; push_cast at h1 h2; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [sumIdentity_722, one_mulVec]
  simp only [hπ _ i y hy]
  rw [Finset.sum_ite_eq, if_pos hi']

theorem tEqIcc (hZImpl : Zd L 2 x) (hπ : ∀ j i (y : MatrixMvPolynomialCondition n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {T : FlipCondition n K} {f : ℤ → K} (hT : ∀ i, ∀ y ∈ wt L x i, T *ᵥ y = f i • y) :
    T = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, f j • π j := aEqB_34 hZImpl fun i hi y hy => by
  have hi' : i ∈ Finset.Icc (-2 : ℤ) 2 := by
    obtain ⟨h1, h2⟩ := hi; push_cast at h1 h2; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [hT i y hy, sumIdentity_722]
  simp only [Matrix.smul_mulVec, hπ _ i y hy, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq, if_pos hi']

theorem comapMulVecLinMem_5 (hZImpl : Zd L 2 x) (hπ : ∀ j i (y : MatrixMvPolynomialCondition n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    (j : ℤ) (z : MatrixMvPolynomialCondition n K) : π j *ᵥ z ∈ wt L x j := by
  have hk : ⊤ ≤ (wt L x j).comap (π j).mulVecLin := by
    unfold Zd at hZImpl
    rw [← hZImpl]
    refine iSup₂_le fun i _ y hy => ?_
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hπ j i y hy]
    split_ifs with h
    · exact h ▸ hy
    · exact Submodule.zero_mem _
  exact hk Submodule.mem_top

theorem valueEqZero_934 (hπ : ∀ j i (y : MatrixMvPolynomialCondition n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {i j : ℤ} (hij : i < j) {z : MatrixMvPolynomialCondition n K} (hz : z ∈ lo L x i) : π j *ᵥ z = 0 := by
  have hk : lo L x i ≤ LinearMap.ker (π j).mulVecLin := by
    refine iSup₂_le fun i' hi' y hy => ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hπ j i' y hy, if_neg (by omega)]
  exact hk hz

theorem leISupOfLeLe_5 {i j : ℤ} (h : j ≤ i) : wt L x j ≤ lo L x i := le_iSup₂_of_le j h le_rfl
end hV1InProof_6

section hV1InProof_10
variable {l : ℕ} [Fact l.Prime]

theorem normIdentity_89 (q : ℚ_[l]) : (subIffIdeal l).ν q = ‖q‖ := rfl

theorem lBound_14 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le

theorem powIdentity_571 (k : ℤ) : (subIffIdeal l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := by
  rw [normIdentity_89, norm_zpow, Padic.norm_p, _root_.inv_zpow']

theorem powBoundInProof_1812 {k m : ℤ} (h : -k ≤ m) : (subIffIdeal l).ν ((l : ℚ_[l]) ^ k) ≤ (l : ℝ) ^ m := by
  rw [powIdentity_571]; exact _root_.zpow_le_zpow_right₀ lBound_14 h
end hV1InProof_10

section hV1InProof
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice n} {x : MatrixMvPolynomialCondition n ℚ_[l]} {π : ℤ → FlipCondition n ℚ_[l]}

theorem iccIdentity_24 (hZImpl : Zd L 2 x) (hπ : ∀ j i (y : MatrixMvPolynomialCondition n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {a : ℕ} {t : SubsemiringDepSubringCondition n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) :
    t.1 = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, (l : ℚ_[l]) ^ ((a : ℤ) * j) • π j ∧
    (t⁻¹).1 = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, (l : ℚ_[l]) ^ (-((a : ℤ) * j)) • π j := by
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  refine ⟨tEqIcc hZImpl hπ ht, tEqIcc hZImpl hπ fun i y hy => ?_⟩
  rw [mulVecMulVecUnitsEq (_root_.zpow_ne_zero _ hl) (ht i y hy), ← _root_.zpow_neg]

theorem matrixInProof_649 (hZImpl : Zd L 2 x) (hπ : ∀ j i (y : MatrixMvPolynomialCondition n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (matrixInProof_956 : ∀ j, matrixInProof_25 (subIffIdeal l) B (π j))
    {a : ℕ} {t : SubsemiringDepSubringCondition n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) :
    matrixInProof_25 (subIffIdeal l) ((l : ℝ) ^ (2 * (a : ℤ)) * B) t.1 ∧ matrixInProof_25 (subIffIdeal l) ((l : ℝ) ^ (2 * (a : ℤ)) * B) (t⁻¹).1 := by
  obtain ⟨e1, e2⟩ := iccIdentity_24 hZImpl hπ ht
  have h0 : 0 ≤ (l : ℝ) ^ (2 * (a : ℤ)) * B := mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB
  refine ⟨?_, ?_⟩
  · rw [e1]
    refine matrixMembership_56 _ h0 fun j hj => matrixInProof_911 (powBoundInProof_1812 ?_) (matrixInProof_956 j) hB
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    nlinarith
  · rw [e2]
    refine matrixMembership_56 _ h0 fun j hj => matrixInProof_911 (powBoundInProof_1812 ?_) (matrixInProof_956 j) hB
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    nlinarith

theorem btMatrix (hZImpl : Zd L 2 x) (hπ : ∀ j i (y : MatrixMvPolynomialCondition n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (matrixInProof_956 : ∀ j, matrixInProof_25 (subIffIdeal l) B (π j))
    {a : ℕ} {t k : SubsemiringDepSubringCondition n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    (hk : matrixInProof_25 (subIffIdeal l) 1 k.1) (hk' : matrixInProof_25 (subIffIdeal l) 1 (k⁻¹).1) :
    Bd (subIffIdeal l) (((l : ℝ) ^ (2 * (a : ℤ)) * B) * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * B)) (t⁻¹ * k * t) := by
  obtain ⟨prodEvalIdentity, bt'⟩ := matrixInProof_649 hZImpl hπ hB matrixInProof_956 ht
  have h0 : 0 ≤ (l : ℝ) ^ (2 * (a : ℤ)) * B := mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (bt'.mul hk h0 zero_le_one).mul prodEvalIdentity (by positivity) h0
  · have e : (t⁻¹ * k * t)⁻¹ = t⁻¹ * k⁻¹ * t := by group
    rw [e, Units.val_mul, Units.val_mul]
    exact (bt'.mul hk' h0 zero_le_one).mul prodEvalIdentity (by positivity) h0
end hV1InProof

section hV1InProof_9
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]

theorem mulVecMulVecMulVecSmulMem_6 {g : FlipCondition n K} (hg : PureShimura.L.MvPolynomialIsHomogeneousCondition L g) {x y : MatrixMvPolynomialCondition n K} {i : ℤ} (hy : y ∈ wt L x i) :
    g *ᵥ y ∈ wt L (g *ᵥ x) i := by
  rw [iffEndMemEigenspaceIff_3] at hy ⊢
  have e := congrArg (· *ᵥ y) (hg x)
  simp only [← mulVec_mulVec, hy, mulVec_smul] at e
  exact e.symm

theorem comapMulVecLinMem_3 {g : FlipCondition n K} (hg : PureShimura.L.MvPolynomialIsHomogeneousCondition L g) {x y : MatrixMvPolynomialCondition n K} {i : ℤ} (hy : y ∈ lo L x i) :
    g *ᵥ y ∈ lo L (g *ᵥ x) i := by
  have hk : lo L x i ≤ (lo L (g *ᵥ x) i).comap g.mulVecLin :=
    iSup₂_le fun j hj z hz => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact leISupOfLeLe_5 (L := L) hj (mulVecMulVecMulVecSmulMem_6 hg hz)
  exact hk hy

theorem unfoldIcc {g : GL (Fin n) K} (hg : PureShimura.L.MvPolynomialIsHomogeneousCondition L g.1) {x : MatrixMvPolynomialCondition n K} {c : ℕ} (hZImpl : Zd L c x) :
    Zd L c (g.1 *ᵥ x) := by
  unfold Zd at hZImpl ⊢
  have hk : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L x i) ≤
      (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ x) i).comap g.1.mulVecLin :=
    iSup₂_le fun j hj z hz => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ x) i) j hj le_rfl
        (mulVecMulVecMulVecSmulMem_6 hg hz)
  rw [hZImpl] at hk
  refine eq_top_iff.2 fun z _ => ?_
  have := hk (Submodule.mem_top (x := (g⁻¹).1 *ᵥ z))
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec] at this

theorem finrankBound_45 {g : GL (Fin n) K} {P Q : Submodule K (MatrixMvPolynomialCondition n K)} (h : ∀ y ∈ P, g.1 *ᵥ y ∈ Q) :
    Module.finrank K P ≤ Module.finrank K Q := by
  have inj : Function.Injective g.1.mulVecLin := fun y z e => by
    have := congrArg ((g⁻¹).1 *ᵥ ·) e
    simpa [Matrix.mulVecLin_apply, mulVec_mulVec] using this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ inj P)]
  exact Submodule.finrank_mono fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
    exact h y hy
end hV1InProof_9

section hV1InProof_5
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice n} {x : MatrixMvPolynomialCondition n ℚ_[l]} {π : ℤ → FlipCondition n ℚ_[l]}

theorem sumIdentity_810 {α : Type} (s : Finset α) (M : FlipCondition n ℚ_[l]) (f : α → MatrixMvPolynomialCondition n ℚ_[l]) :
    M *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, M *ᵥ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

theorem mulEqPow_49 (hZImpl : Zd L 2 x) (hπ : ∀ j i (y : MatrixMvPolynomialCondition n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {a : ℕ} {T : SubsemiringDepSubringCondition n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) (j : ℤ) :
    π j * T.1 = (l : ℚ_[l]) ^ ((a : ℤ) * j) • π j := aEqB_34 hZImpl fun i _ y hy => by
  rw [← mulVec_mulVec, hT i y hy, mulVec_smul, Matrix.smul_mulVec, hπ j i y hy]
  split_ifs with h
  · rw [h]
  · simp

theorem submoduleMemInf_5 (hZImpl : Zd L 2 x) (hπ : ∀ j i (y : MatrixMvPolynomialCondition n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (matrixInProof_956 : ∀ j, matrixInProof_25 (subIffIdeal l) B (π j))
    {a : ℕ} {T κ kkImpl : SubsemiringDepSubringCondition n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    (hκ : matrixInProof_25 (subIffIdeal l) 1 κ.1) {V : Submodule ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l])}
    (hkkImpl : ∀ z ∈ V, kkImpl.1 *ᵥ z = T.1 *ᵥ κ.1 *ᵥ (T⁻¹).1 *ᵥ z)
    (hkk' : matrixInProof_25 (subIffIdeal l) 1 (kkImpl⁻¹).1) (hVLeK : ∀ z ∈ V, (kkImpl⁻¹).1 *ᵥ z ∈ V)
    (hlo : ∀ i, ∀ z ∈ lo L (kkImpl.1 *ᵥ x) i, (kkImpl⁻¹).1 *ᵥ z ∈ lo L x i)
    (hr1 : (l : ℝ) ^ (-(a : ℤ)) * (B * B) ≤ 1) (i : ℤ) :
    CondSuccCondition (subIffIdeal l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B)) (V ⊓ lo L (kkImpl.1 *ᵥ x) i) (lo L x i) := by
  intro z hz σ hσ subringInProof_506
  obtain ⟨hzV, hzlImpl⟩ := Submodule.mem_inf.1 hz
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = (kkImpl⁻¹).1 *ᵥ z := ⟨_, rfl⟩
  have hBtInProof : z₀ ∈ V := hz₀ ▸ hVLeK z hzV
  have hBtInProof_2 : z₀ ∈ lo L x i := hz₀ ▸ hlo i z hzlImpl
  have hByIdentity_208 : subringInProof (subIffIdeal l) σ z₀ := by
    have := hkk'.inlIdentity subringInProof_506 zero_le_one hσ
    rw [one_mul] at this
    rw [hz₀]; exact this
  have hzzImpl : z = T.1 *ᵥ κ.1 *ᵥ (T⁻¹).1 *ᵥ z₀ := by
    rw [← hkkImpl z₀ hBtInProof, hz₀, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hres : ∀ w : MatrixMvPolynomialCondition n ℚ_[l], w = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, π j *ᵥ w := fun w => by
    rw [← sumIdentity_722, iccEqOne_3 hZImpl hπ, one_mulVec]
  have hw : (T⁻¹).1 *ᵥ z₀ = ∑ j' ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i),
      (l : ℚ_[l]) ^ (-((a : ℤ) * j')) • (π j' *ᵥ z₀) := by
    rw [(iccIdentity_24 hZImpl hπ hT).2, sumIdentity_722]
    simp only [Matrix.smul_mulVec]
    refine (Finset.sum_filter_of_ne fun j' _ hNeInProof => ?_).symm
    by_contra h
    exact hNeInProof (by rw [valueEqZero_934 hπ (not_le.1 h) hBtInProof_2, smul_zero])
  have htermImpl : ∀ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (fun j => ¬ j ≤ i),
      subringInProof (subIffIdeal l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B) * σ) (π j *ᵥ z) := fun j hj => by
    have hji : i < j := not_le.1 (Finset.mem_filter.1 hj).2
    rw [hzzImpl, mulVec_mulVec _ (π j) T.1, mulEqPow_49 hZImpl hπ hT j, Matrix.smul_mulVec, hw, sumIdentity_810, sumIdentity_810,
      Finset.smul_sum]
    refine subringMembership_81 _ (by positivity) fun j' hj' => ?_
    have hNeInProof_10 : j' ≤ i := (Finset.mem_filter.1 hj').2
    rw [mulVec_smul, mulVec_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)]
    have hvImpl : subringInProof (subIffIdeal l) (B * (1 * (B * σ))) (π j *ᵥ κ.1 *ᵥ π j' *ᵥ z₀) :=
      (matrixInProof_956 j).inlIdentity (hκ.inlIdentity ((matrixInProof_956 j').inlIdentity hByIdentity_208 hB hσ) zero_le_one (by positivity)) hB (by positivity)
    refine subringInProof_228 (subringInProof_431 (powBoundInProof_1812 (m := -(a : ℤ)) ?_) hvImpl (by positivity)) (le_of_eq (by ring))
    nlinarith
  have hd : subringInProof (subIffIdeal l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B) * σ)
      (z - ∑ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i), π j *ᵥ z) := by
    have h2 := Finset.sum_filter_add_sum_filter_not (Finset.Icc (-2 : ℤ) 2) (· ≤ i) (fun j => π j *ᵥ z)
    rw [← hres z] at h2
    rw [sub_eq_iff_eq_add.2 (h2.symm.trans (add_comm _ _))]
    exact subringMembership_81 _ (by positivity) htermImpl
  refine ⟨∑ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i), π j *ᵥ z, ?_, ?_, hd⟩
  · exact Submodule.sum_mem _ fun j hj => leISupOfLeLe_5 (Finset.mem_filter.1 hj).2 (comapMulVecLinMem_5 hZImpl hπ j z)
  · have := subringInProof_246 subringInProof_506 (subringInProof_228 hd (mul_le_of_le_one_left hσ hr1))
    simpa using this
end hV1InProof_5

section hV1InProof_8
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]

theorem yMembership_15 {x y : MatrixMvPolynomialCondition n K} {i : ℤ} (hy : y ∈ wt L x i) : y ∈ wt L (-x) (-i) := by
  rw [iffEndMemEigenspaceIff_3] at hy ⊢
  rw [PureShimura.L.matrixMapNegEq, neg_mulVec, hy, Int.cast_neg, neg_smul]

theorem unfoldEqTopIff {x : MatrixMvPolynomialCondition n K} {c : ℕ} (hZImpl : Zd L c x) : Zd L c (-x) := by
  unfold Zd at hZImpl ⊢
  rw [eq_top_iff, ← hZImpl]
  refine iSup₂_le fun i hi y hy => ?_
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Icc (-c : ℤ) c) => wt L (-x) i) (-i)
    ⟨by linarith [hi.2], by linarith [hi.1]⟩ le_rfl (yMembership_15 hy)

theorem linearMapIff_5 {e : FlipCondition n K} (he : e * e = e) {z : MatrixMvPolynomialCondition n K} : z ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ z = z :=
  ⟨fun ⟨w, hw⟩ => by rw [← hw, Matrix.mulVecLin_apply, mulVec_mulVec, he], fun h => ⟨z, h⟩⟩

theorem subfieldInProof_105 {v : Val K} {c : ℕ} {V : Submodule K (MatrixMvPolynomialCondition n K)} {h : MatrixMvPolynomialCondition n K} {r r' : ℝ}
    {u P : GL (Fin n) K}
    (hex : ∀ y g (k : GL (Fin n) K), matrixInProof_7 L y g → PureShimura.L.MvPolynomialIsHomogeneousCondition L k.1 → matrixInProof_7 L (k.1 *ᵥ y) (k * g * k⁻¹))
    (hP : PureShimura.L.MvPolynomialIsHomogeneousCondition L P.1) (hIntermediateFieldIdentity : ∀ y ∈ V ⊓ lo L (-h) (-1), P.1 *ᵥ y ∈ V ⊓ lo L (-h) (-1))
    (primeInProof_32 : ∀ y ∈ V ⊓ lo L (-h) (-1), subringInProof v r y → subringInProof v r' (P.1 *ᵥ y)) (hu : subfieldInProof_2 L v c V h r u) :
    subfieldInProof_2 L v c V h r' (P * u * P⁻¹) := by
  obtain ⟨s, hl, rfl, hs⟩ := hu
  refine ⟨s.map (fun g => P * g * P⁻¹), by simpa using hl, ?_, ?_⟩
  · clear hs hl
    induction s with
    | nil => simp
    | cons g s ih => simp only [List.map_cons, List.prod_cons, ← ih]; group
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨y, hy, hyr, hyg⟩ := hs g hg
    exact ⟨P.1 *ᵥ y, hIntermediateFieldIdentity y hy, primeInProof_32 y hy hyr, hex y g P hyg hP⟩
end hV1InProof_8

section hV1InProof_2
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice n} {x : MatrixMvPolynomialCondition n ℚ_[l]} {π : ℤ → FlipCondition n ℚ_[l]}

theorem subringInProof_219 (hZImpl : Zd L 2 x)
    (hπ : ∀ j i (y : MatrixMvPolynomialCondition n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (matrixInProof_956 : ∀ j, matrixInProof_25 (subIffIdeal l) B (π j))
    {a : ℕ} {T : SubsemiringDepSubringCondition n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    {z : MatrixMvPolynomialCondition n ℚ_[l]} (hz : z ∈ lo L x 0) {σ : ℝ} (hσ : 0 ≤ σ) (subringInProof_506 : subringInProof (subIffIdeal l) σ z) :
    subringInProof (subIffIdeal l) (B * σ) ((T⁻¹).1 *ᵥ z) := by
  rw [(iccIdentity_24 hZImpl hπ hT).2, sumIdentity_722]
  refine subringMembership_81 _ (mul_nonneg hB hσ) fun j _ => ?_
  rw [Matrix.smul_mulVec]
  by_cases hj0 : j ≤ 0
  · have := subringInProof_431 (powBoundInProof_1812 (k := -((a : ℤ) * j)) (m := 0) (by nlinarith))
      ((matrixInProof_956 j).inlIdentity subringInProof_506 hB hσ) (mul_nonneg hB hσ)
    rwa [_root_.zpow_zero, one_mul] at this
  · rw [valueEqZero_934 hπ (not_le.1 hj0) hz, smul_zero]; exact subringInProof_457 (mul_nonneg hB hσ)
end hV1InProof_2


section hV1InProof_7
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K]

theorem mulLeMulOfNonnegRight_5 {v : Val K} {c : ℕ} {b b' : ℝ} (h : SubringLamCondition L v c b) (hb : b ≤ b') : SubringLamCondition L v c b' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hb (v.ν.nonneg _))⟩

theorem matrixInProof_664 {v : Val K} {b : ℝ} (hb : 0 ≤ b) {p q : ℕ} {A B : FlipCondition n K} (ha : matrixInProof_25 v (b ^ p) A)
    (hb' : matrixInProof_25 v (b ^ q) B) : matrixInProof_25 v (b ^ (p + q)) (A * B) := by
  rw [pow_add]; exact ha.mul hb' (pow_nonneg hb _) (pow_nonneg hb _)

theorem subringInProof_259 {v : Val K} {b : ℝ} (hb : 0 ≤ b) {p q : ℕ} {A : FlipCondition n K} {y : MatrixMvPolynomialCondition n K} (ha : matrixInProof_25 v (b ^ p) A)
    (hy : subringInProof v (b ^ q) y) : subringInProof v (b ^ (p + q)) (A *ᵥ y) := by
  rw [pow_add]; exact ha.inlIdentity hy (pow_nonneg hb _) (pow_nonneg hb _)

theorem matrixInProof_596 {v : Val K} {b : ℝ} (hb : 1 ≤ b) {p q : ℕ} (h : p ≤ q) {A : FlipCondition n K} (ha : matrixInProof_25 v (b ^ p) A) :
    matrixInProof_25 v (b ^ q) A := matrixInProof_535 ha (pow_le_pow_right₀ hb h)

theorem powIdentity_420 (b : ℝ) (e C : ℕ) : (b ^ e) ^ C * b ^ e = b ^ (e * C + e) := by rw [pow_add, pow_mul]

theorem mulVecMulVecEq_3 {e A : FlipCondition n K} (h : e * A = A * e) {z : MatrixMvPolynomialCondition n K} (hz : e *ᵥ z = z) :
    e *ᵥ (A *ᵥ z) = A *ᵥ z := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec, hz]

theorem vMembership_20 {A : FlipCondition n K} {V : Submodule K (MatrixMvPolynomialCondition n K)} (h : V.map A.mulVecLin = V) {y : MatrixMvPolynomialCondition n K} (hy : y ∈ V) :
    A *ᵥ y ∈ V := by
  rw [← h]; exact Submodule.mem_map.2 ⟨y, hy, rfl⟩

variable [CharZero K]

theorem unfoldEqTopIff_4 {x : MatrixMvPolynomialCondition n K} {c c' : ℕ} (hZImpl : Zd L c x) (h : c ≤ c') : Zd L c' x := by
  unfold Zd at hZImpl ⊢
  rw [eq_top_iff, ← hZImpl]
  exact biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩

theorem mulVecMulVecMulVecSmulMem_7 {x y : MatrixMvPolynomialCondition n K} {i : ℤ} {M : FlipCondition n K} (hM : ad L K x * M = M * ad L K x) (hy : y ∈ wt L x i) :
    M *ᵥ y ∈ wt L x i := by
  rw [iffEndMemEigenspaceIff_3] at hy ⊢
  rw [mulVec_mulVec, hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem lieSub_9 {e : FlipCondition n K} (he : e * e = e) (hc : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) :
    Lie.Sub L (LinearMap.range e.mulVecLin) := fun x hx y hy => by
  rw [linearMapIff_5 he] at hx hy ⊢
  show e *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ y
  rw [mulVec_mulVec, ← hc x hx, ← mulVec_mulVec, hy]

theorem aEqZero_22 {e : FlipCondition n K} (he : e * e = e) (hc : ∀ a, e *ᵥ a = a → (ad L K a * e = 0 → a = 0)) :
    ∀ a ∈ LinearMap.range e.mulVecLin, (∀ y ∈ LinearMap.range e.mulVecLin, ad L K a *ᵥ y = 0) → a = 0 :=
  fun a ha h => hc a ((linearMapIff_5 he).1 ha) (aEqB_72 fun z => by
    rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩)
end hV1InProof_7

def submoduleExt_5 (submoduleExt prodMapInProof : ℕ) : ℕ := (submoduleExt + 1) * prodMapInProof + ((submoduleExt + 1) * prodMapInProof + (submoduleExt + 1))
def submoduleExt_9 (RangeStepCondition_2 submoduleExt prodMapInProof : ℕ) : ℕ := (RangeStepCondition_2 + (submoduleExt + 1)) * prodMapInProof + (RangeStepCondition_2 + (submoduleExt + 1))
def submoduleExt_6 (RangeStepCondition_2 submoduleExt prodMapInProof : ℕ) : ℕ := submoduleExt_5 submoduleExt prodMapInProof + (submoduleExt_9 RangeStepCondition_2 submoduleExt prodMapInProof + 1)
def submoduleExt_11 (RangeStepCondition_2 submoduleExt prodMapInProof : ℕ) : ℕ := submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof * prodMapInProof + submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof
def submoduleExt_8 (RangeStepCondition_2 submoduleExt prodMapInProof : ℕ) : ℕ := submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof * prodMapInProof + submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof
def submoduleExt_10 (RangeStepCondition_2 submoduleExt prodMapInProof : ℕ) : ℕ := submoduleExt_8 RangeStepCondition_2 submoduleExt prodMapInProof + submoduleExt_9 RangeStepCondition_2 submoduleExt prodMapInProof + submoduleExt_5 submoduleExt prodMapInProof

theorem submoduleExtSubgroupZMod (fb : MvPolynomialSubringCondition_2) (subgroupZMod_15 : MvPolynomialSubringCondition_4) (xIdentity_6 : MvPolynomialSubgroupCondition_2) : MvPolynomialSubgroupCondition_34 := by
  intro c
  obtain ⟨RangeStepCondition_2, inclInProof_2⟩ := matrixAeval c
  obtain ⟨submoduleExt, hCF⟩ := fb c
  obtain ⟨prodMapInProof, hCUImpl⟩ := subgroupZMod_15 c
  obtain ⟨etaleCoordinates, hCE⟩ := xIdentity_6 c
  refine ⟨0, fun C _ => ⟨4 * (submoduleExt + 2 * RangeStepCondition_2) + 2 * RangeStepCondition_2 + submoduleExt_10 RangeStepCondition_2 submoduleExt prodMapInProof, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg hgeImpl hκ
  obtain ⟨T, argumentInProof⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, argumentInProof] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← argumentInProof]; exact d.tt.2.2
  have realInProof_49 : T ∈ G L ℚ_[l] := by rw [← argumentInProof, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, hbdImpl⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have hok : SubringLamCondition L (subIffIdeal l) c b := by rw [← hbdImpl]; exact d.ok.1
  have hb1 : 1 ≤ b := oneLeB_2 L (subIffIdeal l) hok
  have hb0Impl : 0 ≤ b := zero_le_one.trans hb1
  have hl1Impl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.powMemIdeal.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.cardIdentityEqZero
  have hc2Impl : 2 ≤ c := by have := hok.1; omega
  have hZc : Zd L c d.x := unfoldEqTopIff_4 hZ2 hc2Impl
  have hxb : subringInProof (subIffIdeal l) b d.x := by rw [← hbdImpl]; exact d.valuationLePow.1 d.x (by simp)
  have hMatrix_7 : ∀ j : ℤ, ∃ π : FlipCondition n ℚ_[l], matrixInProof_25 (subIffIdeal l) (b ^ RangeStepCondition_2) π ∧
      ∀ i (y : MatrixMvPolynomialCondition n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, hSubring_6, hπ⟩ := inclInProof_2 n L ℚ_[l] (subIffIdeal l) b hok d.x hZc hxb {j}
    refine ⟨π, hSubring_6, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π matrixInProof_956 hπ using hMatrix_7
  have hB0 : 0 ≤ b ^ RangeStepCondition_2 := pow_nonneg hb0Impl RangeStepCondition_2
  have hx0 : d.x ∈ wt L d.x 0 := by rw [iffEndMemEigenspaceIff_3, PureShimura.L.valueEqZero_5]; simp
  have hEvalGtInl : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have hHV1_3 : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← hEvalGtInl]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hCast : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.powMemIdeal.2.2 d.x hex).1
  have hTe : d.e * T.1 = T.1 * d.e := aEqB_34 hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (mulVecMulVecMulVecSmulMem_7 hCast hy)]
  have hMulEqCommute_2 : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right hTe).eq
  have hMvPolynomialIdentity_66 : k ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have hKMembership_2 : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hMvPolynomialIdentity_66).1
  obtain ⟨⟨hk1Impl, hMulNonneg⟩, ⟨hk1', -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hMvPolynomialIdentity_66).2
  have realInProof_40 : (k : FlipCondition n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have castHomIdentity : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 realInProof_40 _ (by simp)
  have hMulEqCommute : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right castHomIdentity).eq
  have hkH : PureShimura.L.MvPolynomialIsHomogeneousCondition L k.1 := hKMembership_2.1.1
  have hHV1_4 : PureShimura.L.MvPolynomialIsHomogeneousCondition L (k⁻¹).1 := hKMembership_2.1.2
  have hPowEqBy_40 : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ lBound_14)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, hgeImpl]
  have hHBSubmoduleIdentity : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (mulVecMulVecEq_3 castHomIdentity (mulVecMulVecEq_3 hTe hz))]
  have hκ' : T⁻¹ * g * k * T ∈ mvPolynomialInProof_23 L (subIffIdeal l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨hOneStrictBound_3, -⟩, ⟨hLeMaxRightIdentity, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, hDerivBound⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have hMonotoneEqMono : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← hDerivBound]; exact linearMapIff_5 he
  have hVs : Lie.Sub L V := by rw [← hDerivBound]; exact lieSub_9 he fun a ha => (ty.powMemIdeal.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← hDerivBound]; exact aEqZero_22 he fun a ha => (ty.powMemIdeal.2.2 a ha).2
  have hxV : d.x ∈ V := (hMonotoneEqMono _).2 hex
  by_cases hsmImpl : a ≤ (submoduleExt + 2 * RangeStepCondition_2) * β
  · have hs := btMatrix hZ2 hπ hB0 matrixInProof_956 hT hk1Impl hk1'
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ RangeStepCondition_2 * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ RangeStepCondition_2) ≤
        (l : ℝ) ^ ((4 * (submoduleExt + 2 * RangeStepCondition_2) + 2 * RangeStepCondition_2 + submoduleExt_10 RangeStepCondition_2 submoduleExt prodMapInProof) * β) := by
      rw [hz, ← hbdImpl, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ lBound_14 (by nlinarith [hsmImpl, Nat.zero_le (submoduleExt_10 RangeStepCondition_2 submoduleExt prodMapInProof * β)])
    exact ⟨matrixInProof_535 hs.1 hle, matrixInProof_535 hs.2 hle⟩
  have hlg : (submoduleExt + 2 * RangeStepCondition_2) * β < a := not_le.1 hsmImpl
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ RangeStepCondition_2 * b ^ RangeStepCondition_2) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have hbbImpl : b ^ submoduleExt * (b ^ RangeStepCondition_2 * b ^ RangeStepCondition_2) = (l : ℝ) ^ ((submoduleExt + 2 * RangeStepCondition_2) * β) := by
    rw [← hbdImpl, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ submoduleExt * r < 1 := by
    have e1 : b ^ submoduleExt * r = (l : ℝ) ^ ((submoduleExt + 2 * RangeStepCondition_2) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← hbbImpl, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ hl1Impl hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have hHV1_2 : k.1 *ᵥ d.x ∈ V := (hMonotoneEqMono _).2 (mulVecMulVecEq_3 castHomIdentity hex)
  have hPowEqPowAdd : Zd L c (k.1 *ᵥ d.x) := unfoldIcc hkH hZc
  have hSubringEqBy_4 : subringInProof (subIffIdeal l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := hMulNonneg.inlIdentity hxb (abs_nonneg _) hb0Impl
    rw [sub_mulVec, one_mulVec] at h1
    exact subringInProof_228 h1 (mul_le_of_le_one_left hb0Impl hPowEqBy_40)
  have hkkImpl : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [hHBSubmoduleIdentity _ (mulVecMulVecEq_3 hMulEqCommute_2 ((hMonotoneEqMono z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have hVLeK : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (hMonotoneEqMono _).2 (mulVecMulVecEq_3 hMulEqCommute ((hMonotoneEqMono z).1 hz))
  have hMulVecMulVecIdentity_2 : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := comapMulVecLinMem_3 hHV1_4 hz; rwa [hMulVecMulVecIdentity_2] at this
  have valuationAlgebraMap_5 : ∀ i, CondSuccCondition (subIffIdeal l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, finrankBound_45 (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(hMonotoneEqMono _).2 (mulVecMulVecEq_3 castHomIdentity ((hMonotoneEqMono y).1 (Submodule.mem_inf.1 hy).1)), comapMulVecLinMem_3 hkH (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := submoduleMemInf_5 hZ2 hπ hB0 matrixInProof_956 hT hOneStrictBound_3 hkkImpl hk1' hVLeK hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (subIffIdeal l) b hok V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc hPowEqPowAdd hHV1_2 hSubringEqBy_4 hρ valuationAlgebraMap_5
  have hIfPosIdentity : b ≤ b ^ (submoduleExt + 1) := le_self_pow₀ hb1 (by omega)
  have kInProof : 0 ≤ b ^ submoduleExt * r := mul_nonneg (pow_nonneg hb0Impl _) hr0
  have boundedDegree_142 : b ^ submoduleExt * r ≤ b ^ (submoduleExt + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have isNilpotentInProof_22 : Zd L c (-d.x) := unfoldEqTopIff hZc
  have hSubringIdentity_24 : subringInProof (subIffIdeal l) b (-d.x) := subringInProof_308 hxb
  have hNegMemIdentity_2 : -d.x ∈ V := V.neg_mem hxV
  have extInProof := (hCUImpl n L ℚ_[l] (subIffIdeal l) (b ^ (submoduleExt + 1)) (mulLeMulOfNonnegRight_5 hok hIfPosIdentity) V d.x (b ^ submoduleExt * r) hZc
    (subringInProof_228 hxb hIfPosIdentity) hVs hxV kInProof boundedDegree_142).2
  obtain ⟨hHV1_16, hubImpl, hUnitsIdentity, huV, hHV1_15, -⟩ := extInProof u hu
  obtain ⟨-, hContinuousAtDistinct, -, -, -, -⟩ := extInProof u⁻¹ hUnitsIdentity
  rw [← pow_succ] at hu'
  have hSubmoduleBound_4 := (hCUImpl n L ℚ_[l] (subIffIdeal l) (b ^ (submoduleExt + 1)) (mulLeMulOfNonnegRight_5 hok hIfPosIdentity) V (-d.x) (b ^ (submoduleExt + 1)) isNilpotentInProof_22
    (subringInProof_228 hSubringIdentity_24 hIfPosIdentity) hVs hNegMemIdentity_2 (pow_nonneg hb0Impl _) le_rfl).2
  obtain ⟨hHu_6, hHu_8, hHu_5, hMemUnionLeft_10, -, -⟩ := hSubmoduleBound_4 u' hu'
  obtain ⟨-, hHV1_9, -, -, -, -⟩ := hSubmoduleBound_4 u'⁻¹ hHu_5
  have hu1 : matrixInProof_25 (subIffIdeal l) (b ^ ((submoduleExt + 1) * prodMapInProof)) u.1 := matrixInProof_574 (matrixInProof_535 hubImpl (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hb0Impl _) _) hρ.le)) (one_le_pow₀ hb1)
  have hPlaceIdentity_3 : matrixInProof_25 (subIffIdeal l) (b ^ ((submoduleExt + 1) * prodMapInProof)) (u⁻¹).1 := matrixInProof_574 (matrixInProof_535 hContinuousAtDistinct (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hb0Impl _) _) hρ.le)) (one_le_pow₀ hb1)
  have hAlgOfSizeIdentity_2 : matrixInProof_25 (subIffIdeal l) (b ^ ((submoduleExt + 1) * prodMapInProof + (submoduleExt + 1))) u'.1 :=
    matrixInProof_574 (by rw [← powIdentity_420 b (submoduleExt + 1) prodMapInProof]; exact hHu_8) (one_le_pow₀ hb1)
  have hMatrixIdentity_96 : matrixInProof_25 (subIffIdeal l) (b ^ ((submoduleExt + 1) * prodMapInProof + (submoduleExt + 1))) (u'⁻¹).1 :=
    matrixInProof_574 (by rw [← powIdentity_420 b (submoduleExt + 1) prodMapInProof]; exact hHV1_9) (one_le_pow₀ hb1)
  have hk0Impl : matrixInProof_25 (subIffIdeal l) (b ^ 0) k.1 := by rw [pow_zero]; exact hk1Impl
  have hMatrixIdentity_3 : matrixInProof_25 (subIffIdeal l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact hk1'
  obtain ⟨m, hmdImpl⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have hIdealIdentityNotMem := (hCE n L ℚ_[l] (subIffIdeal l) b hok).1
  have realInProof_59 : m ∈ G L ℚ_[l] := by rw [hmdImpl]; exact mul_mem (inv_mem (mul_mem (hIdealIdentityNotMem hHV1_16) (hIdealIdentityNotMem hHu_6))) hKMembership_2
  have hCastRingHomNeMapZero : PureShimura.L.MvPolynomialIsHomogeneousCondition L m.1 := realInProof_59.1.1
  have hmxImpl : m.1 *ᵥ d.x = d.x := by
    rw [hmdImpl, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (aEqB_34 hZ2 fun i _ y hy => by
    have subringIdentity_57 : m.1 *ᵥ y ∈ wt L d.x i := by have := mulVecMulVecMulVecSmulMem_6 hCastRingHomNeMapZero hy; rwa [hmxImpl] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ subringIdentity_57, mulVec_smul])
  have hk' : k = u * u' * m := by rw [hmdImpl, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [hmdImpl]; group
  have hm1 : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_5 submoduleExt prodMapInProof) m.1 := by
    rw [hmdImpl, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact matrixInProof_596 hb1 (le_of_eq (by unfold submoduleExt_5; ring))
      (matrixInProof_664 hb0Impl (matrixInProof_664 hb0Impl hMatrixIdentity_96 hPlaceIdentity_3) hk0Impl)
  have hMatrixEqBy_26 : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_5 submoduleExt prodMapInProof) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact matrixInProof_596 hb1 (le_of_eq (by unfold submoduleExt_5; ring))
      (matrixInProof_664 hb0Impl hMatrixIdentity_3 (matrixInProof_664 hb0Impl hu1 hAlgOfSizeIdentity_2))
  have hHV1_5 : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact hVLeK _ (vMembership_20 huV (vMembership_20 hMemUnionLeft_10 hy))
  have hexc := (hCE n L ℚ_[l] (subIffIdeal l) b hok).2.1
  have hHV1_6 : PureShimura.L.MvPolynomialIsHomogeneousCondition L (T⁻¹).1 := realInProof_49.1.2
  have hHV1_7 : ∀ (h : MatrixMvPolynomialCondition n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(hMonotoneEqMono _).2 (mulVecMulVecEq_3 hMulEqCommute_2 ((hMonotoneEqMono y).1 (Submodule.mem_inf.1 hy).1)),
      by have := comapMulVecLinMem_3 hHV1_6 (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have hMulVecNegIdentity : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, hHV1_3]
  have hU' : subfieldInProof_2 L (subIffIdeal l) c V (-d.x) (b ^ (RangeStepCondition_2 + (submoduleExt + 1))) (T⁻¹ * u' * T) := by
    have := subfieldInProof_105 (P := T⁻¹) (r' := b ^ (RangeStepCondition_2 + (submoduleExt + 1))) hexc hHV1_6 (by rw [neg_neg]; exact hHV1_7 d.x (-1) hHV1_3)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact subringInProof_219 hZ2 hπ hB0 matrixInProof_956 hT
          (iSupMonoLe_2 L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg hb0Impl _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have htbImpl := matrixInProof_649 hZ2 hπ hB0 matrixInProof_956 hT
  have hU : subfieldInProof_2 L (subIffIdeal l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ RangeStepCondition_2 * (b ^ submoduleExt * r)) (T⁻¹ * u * T) := by
    have := subfieldInProof_105 (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ RangeStepCondition_2 * (b ^ submoduleExt * r)) hexc hHV1_6 (hHV1_7 (-d.x) (-1) hMulVecNegIdentity)
      (fun y _ hyr => htbImpl.2.inlIdentity hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) kInProof) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (RangeStepCondition_2 + (submoduleExt + 1)) := le_self_pow₀ hb1 (by omega)
  have hU2Impl := (hCUImpl n L ℚ_[l] (subIffIdeal l) (b ^ (RangeStepCondition_2 + (submoduleExt + 1))) (mulLeMulOfNonnegRight_5 hok hb2) V (-d.x) (b ^ (RangeStepCondition_2 + (submoduleExt + 1))) isNilpotentInProof_22
    (subringInProof_228 hSubringIdentity_24 hb2) hVs hNegMemIdentity_2 (pow_nonneg hb0Impl _) le_rfl).2
  obtain ⟨-, hChartIdentity_2, hHUInProof_2, -, -, -⟩ := hU2Impl _ hU'
  obtain ⟨-, hHV1_13, -, hHV1_14, -, -⟩ := hU2Impl _ hHUInProof_2
  have hV1 : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_9 RangeStepCondition_2 submoduleExt prodMapInProof) (T⁻¹ * u' * T).1 :=
    matrixInProof_574 (by rw [submoduleExt_9, ← powIdentity_420]; exact hChartIdentity_2) (one_le_pow₀ hb1)
  have hV1' : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_9 RangeStepCondition_2 submoduleExt prodMapInProof) (T⁻¹ * u' * T)⁻¹.1 :=
    matrixInProof_574 (by rw [submoduleExt_9, ← powIdentity_420]; exact hHV1_13) (one_le_pow₀ hb1)
  obtain ⟨sigmaInProof, hWLeD⟩ : ∃ sigmaInProof, sigmaInProof = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : subringInProof (subIffIdeal l) (b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof) sigmaInProof := by
    rw [hWLeD]; exact subringInProof_259 hb0Impl hMatrixEqBy_26 (subringInProof_259 hb0Impl hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ sigmaInProof = sigmaInProof := (hMonotoneEqMono _).1 (by rw [hWLeD]; exact hHV1_5 _ (vMembership_20 hHV1_14 hxV))
  have hUe : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ sigmaInProof := by
    rw [hHBSubmoduleIdentity sigmaInProof hwV, hWLeD]
    conv_lhs => rw [hUe]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have finiteIndexInProof_16 : b ≤ b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof := le_self_pow₀ hb1 (by unfold submoduleExt_6; positivity)
  have hSubringEqBy : subringInProof (subIffIdeal l) (b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := hOneStrictBound_3.inlIdentity hwb zero_le_one (pow_nonneg hb0Impl _); rwa [one_mul] at this
  have hNeEqDistinct : subringInProof (subIffIdeal l) (b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    subringInProof_246 hSubringEqBy (subringInProof_228 hxb finiteIndexInProof_16)
  have hLeRflIdentity_18 : d.x ∈ lo L (-d.x) 0 := leISupOfLeLe_5 le_rfl (by simpa using yMembership_15 hx0)
  have hMulEqSub_2 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, hHV1_3]; simp only [Units.val_mul, ← mulVec_mulVec, hEvalGtInl]
  have hMulEqBy_82 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [hMulEqSub_2]
    refine hHV1_7 (-d.x) (-1) hMulVecNegIdentity _ (Submodule.mem_inf.2 ⟨V.sub_mem (vMembership_20 huV hxV) hxV, ?_⟩)
    have := hHV1_15 0 d.x hLeRflIdentity_18; rwa [zero_sub] at this
  have hNormLeExp := hCUImpl n L ℚ_[l] (subIffIdeal l) (b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof) (mulLeMulOfNonnegRight_5 hok finiteIndexInProof_16) V d.x (b ^ submoduleExt_6 RangeStepCondition_2 submoduleExt prodMapInProof) hZc
    (subringInProof_228 hxb finiteIndexInProof_16) hVs hxV (pow_nonneg hb0Impl _) le_rfl
  obtain ⟨ũ, hAevalAeval_5, hHV1_8⟩ := hNormLeExp.1 _ hMulEqBy_82 hNeEqDistinct
  rw [powIdentity_420] at hAevalAeval_5
  have realInProof_35 : b ≤ b ^ submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof :=
    finiteIndexInProof_16.trans (pow_le_pow_right₀ hb1 (by unfold submoduleExt_11; exact Nat.le_add_left _ _))
  have naturalInProof_47 := (hCUImpl n L ℚ_[l] (subIffIdeal l) (b ^ submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof) (mulLeMulOfNonnegRight_5 hok realInProof_35) V d.x (b ^ submoduleExt_11 RangeStepCondition_2 submoduleExt prodMapInProof) hZc
    (subringInProof_228 hxb realInProof_35) hVs hxV (pow_nonneg hb0Impl _) le_rfl).2
  obtain ⟨-, hHV1_11, hHV1_12, -, -, hHV1_17⟩ := naturalInProof_47 ũ hAevalAeval_5
  obtain ⟨-, hHV1_10, -, -, -, -⟩ := naturalInProof_47 ũ⁻¹ hHV1_12
  have hAddSubCancelIdentity : ũ = T⁻¹ * u * T := hHV1_17 _ _ hU (by rw [hHV1_8, add_sub_cancel])
  have hAddGt : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_8 RangeStepCondition_2 submoduleExt prodMapInProof) (T⁻¹ * u * T).1 :=
    matrixInProof_574 (by rw [← hAddSubCancelIdentity, submoduleExt_8, ← powIdentity_420]; exact hHV1_11) (one_le_pow₀ hb1)
  have hUU' : matrixInProof_25 (subIffIdeal l) (b ^ submoduleExt_8 RangeStepCondition_2 submoduleExt prodMapInProof) (T⁻¹ * u * T)⁻¹.1 :=
    matrixInProof_574 (by rw [← hAddSubCancelIdentity, submoduleExt_8, ← powIdentity_420]; exact hHV1_10) (one_le_pow₀ hb1)
  have hfin : b ^ submoduleExt_10 RangeStepCondition_2 submoduleExt prodMapInProof ≤ (l : ℝ) ^ ((4 * (submoduleExt + 2 * RangeStepCondition_2) + 2 * RangeStepCondition_2 + submoduleExt_10 RangeStepCondition_2 submoduleExt prodMapInProof) * β) := by
    rw [← hbdImpl, ← pow_mul]
    exact pow_le_pow_right₀ lBound_14 (by nlinarith [Nat.zero_le ((4 * (submoduleExt + 2 * RangeStepCondition_2) + 2 * RangeStepCondition_2) * β)])
  rw [heq]
  refine ⟨matrixInProof_535 ?_ hfin, matrixInProof_535 ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact matrixInProof_664 hb0Impl (matrixInProof_664 hb0Impl hAddGt hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact matrixInProof_596 hb1 (le_of_eq (by unfold submoduleExt_10; ring)) (matrixInProof_664 hb0Impl (matrixInProof_664 hb0Impl hMatrixEqBy_26 hV1') hUU')

theorem matrixAeval_7 : MvPolynomialSubgroupCondition_34 := submoduleExtSubgroupZMod matrixAevalSubalgebra_2 matrixAeval_4 subgroupClosureLe

end PureShimura.AdicIndexBounds
