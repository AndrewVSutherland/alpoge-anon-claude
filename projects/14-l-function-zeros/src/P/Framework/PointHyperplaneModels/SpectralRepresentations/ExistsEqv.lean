module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DescentIsClosedRangeTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel ZeroNeOneOnePointTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
  {b : Action (eventuallyFixingGL p) N}
theorem finsuppLapplyIdentity_10 {d : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ toLinearMapOnePoint g (coordFunctional p 0) = φ := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity (n := 1) (fun _ => (φ d)⁻¹ • d) (fun _ => φ) (fun _ => hφ)
    fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ hd]
  exact ⟨g, hg 0⟩
theorem limTendstoMem (Y : PointHyperplaneModel a) {𝒦 : Set M.F} (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦) (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ)
    (h : ∀ l > n, ∀ s, a.smul (subgroupZMod_5 p 1 l) (Y.pointFiltration s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  obtain ⟨t₀, t₁⟩ := tendstoGtSetoid Y n
  have m : ∀ s k, succBoxMem (fun l => a.smul (subgroupZMod_5 p 1 (l + n + 1)) (Y.pointFiltration s)) k ∈ 𝒦 := fun s k => by
    induction k with
    | zero => simpa [succBoxMem] using hs 0 _ (h (n + 1) (by omega) s)
    | succ k ih => exact hb _ ih _ (h _ (by omega) s)
  have mulMemOfReal : ∀ y : M.F, (1 / 2 : ℝ≥0) • y ∈ 𝒦 → y ∈ 𝒦 := fun y hy => by
    simpa [_root_.smul_smul] using hs 2 _ hy
  refine ⟨mulMemOfReal _ (hc.mem_of_tendsto t₀ ?_), mulMemOfReal _ (hc.mem_of_tendsto t₁ ?_)⟩ <;>
    exact .of_forall fun k => by rw [addIdentity_52]; exact hs _ _ (m _ _)
theorem matrixMembership_16 (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ conePairing z u}, c • z ∈ {z | 0 ≤ conePairing z u} :=
  fun z hz => by rw [Set.mem_setOf_eq, matrixIdentity_4]; exact mul_nonneg c.coe_nonneg hz
theorem matrixMembership_19 (u : M.F) :
    ∀ z ∈ {z | 0 ≤ conePairing z u}, ∀ w ∈ {z | 0 ≤ conePairing z u}, z ⊞₂ w ∈ {z | 0 ≤ conePairing z u} :=
  fun z hz w hw => (add_nonneg hz hw).trans (by simpa only [matrixIdentity u] using matrixBound u z w)
theorem matrixEqZero_12 (X : PointHyperplaneModel a) (g : eventuallyFixingGL p) {u : M.F}
    (h : ∀ s t, s ≠ t → conePairing u (X.F (g.1 (pointVector s))) + conePairing u (X.H (toLinearMapOnePoint g (pointCovector t))) = 0) (s) :
    conePairing u (a.smul g (X.pointFiltration s)) = 0 := by
  have pair : ∀ s t, s ≠ t → conePairing u (a.smul g (X.pointFiltration s)) + conePairing u (a.smul g (X.pointFiltration t)) = 0 :=
    fun s t hst => by
    refine le_antisymm (matrixNonpos_2 (by rw [← continuousContinuousEq, X.setoidInProof_4 hst]; exact coneEqZero _ _) u) ?_
    rw [setoidIdentity_6, setoidIdentity_6, matrixIdentity_2, matrixIdentity_2]
    push_cast
    linarith [h s t hst, h t s hst.symm, matrixBound u (X.F (g.1 (pointVector s))) (X.H (toLinearMapOnePoint g (pointCovector s))),
      matrixBound u (X.F (g.1 (pointVector t))) (X.H (toLinearMapOnePoint g (pointCovector t)))]
  obtain ⟨t, w, h₁, h₂, h₃⟩ := sDistinct_2 s
  linarith [pair s t h₁, pair s w h₂, pair t w h₃]
theorem atTopIdentity (g : eventuallyFixingGL p) {n : ℕ} (hn : ∀ i < n, toLinearMapOnePoint g (coordFunctional p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, toLinearMapOnePoint (g * subgroupZMod_5 p 1 l) (pointCovector s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventuallyFixingGL.finsuppLapplyIdentity_4 g).and (eventually_gt_atTop n))
  refine ⟨N, fun l hl s i hi => ?_⟩
  obtain ⟨hg, hln⟩ := hN l hl.le
  have c₀ : toLinearMapOnePoint g (toLinearMapOnePoint (subgroupZMod_5 p 1 l) (coordFunctional p 0)) (e p i) = 0 := by
    rw [subgroupZMod_5, subgroupZMod_10, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega)]
    exact hn i hi
  have c₁ : toLinearMapOnePoint g (toLinearMapOnePoint (subgroupZMod_5 p 1 l) (coordFunctional p 1)) (e p i) = 0 := by
    rw [subgroupZMod_5, subgroupZMod_10, Equiv.swap_apply_left, hg, finsuppLapplyIdentity_2]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  change toLinearMapOnePoint g (toLinearMapOnePoint (subgroupZMod_5 p 1 l) (pointCovector s)) (e p i) = 0
  induction s using OnePoint.rec with
  | infty => exact c₀
  | coe c =>
    simp only [pointCovector, toLinearMapOnePoint, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.sub_apply,
      LinearMap.smul_apply] at c₀ c₁ ⊢
    rw [c₀, c₁, _root_.smul_zero, sub_zero]
section Descent
variable (i : SubAppZModLeComapData a b)
theorem injectiveInProof_59 : Function.Injective i.linearMapIff := (isometryCone_2 _ _).injective
theorem rangeMembership_20 {z : N.F} (h : z ∈ Set.range i.linearMapIff) (g : eventuallyFixingGL p) :
    b.smul g z ∈ Set.range i.linearMapIff := by
  obtain ⟨x, rfl⟩ := h; exact ⟨a.smul g x, i.zModEq g x⟩
theorem isClosedRange : IsClosed (Set.range i.linearMapIff) :=
  (isometryCone_2 _ _).isClosedEmbedding.isClosed_range
theorem rangeMembership_5 (c : ℝ≥0) : ∀ z ∈ Set.range i.linearMapIff, c • z ∈ Set.range i.linearMapIff := by
  rintro _ ⟨x, rfl⟩; exact ⟨c • x, coneIdentity_2 _ _ c x⟩
theorem rangeMembership_7 : ∀ z ∈ Set.range i.linearMapIff, ∀ w ∈ Set.range i.linearMapIff, z ⊞₂ w ∈ Set.range i.linearMapIff := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊞₂ y, coneIdentity _ _ x y⟩
variable {Y : PointHyperplaneModel b} (hf : Y.f 0 ∈ Set.range i.linearMapIff) (hh : Y.h 0 ∈ Set.range i.linearMapIff)
include hf in
theorem rangeMembership_25 {v : FpSpace p} (hvImpl : v ≠ 0) : Y.F v ∈ Set.range i.linearMapIff := by
  obtain ⟨j, hj : coordFunctional p j v ≠ 0⟩ := Finsupp.ne_iff.1 hvImpl
  obtain ⟨g, hg, -⟩ := finsuppLapplyIdentity_10 (eventuallyGtAtTopMono j) hj
  have := rangeMembership_20 i hf g
  rwa [Y.smul_F g _ (valueNeZero_3 0), hg, Y.F_smul _ _ (inv_ne_zero hj)] at this
include hh in
theorem rangeMembership_21 {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) : Y.H φ ∈ Set.range i.linearMapIff := by
  obtain ⟨v, hvImpl⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := finsuppLapplyIdentity_10 hφ (d := v) hvImpl
  have := rangeMembership_20 i hh g
  rw [Y.smul_H g _ (eventuallyGtAtTopMono 0)] at this
  exact hg ▸ this
include hf hh in
theorem invFunGt :
    IsPointHyperplaneModel a (fun v => Function.invFun i.linearMapIff (Y.F v)) fun φ => Function.invFun i.linearMapIff (Y.H φ) := by
  have F' : ∀ {v}, v ≠ 0 → i.linearMapIff (Function.invFun i.linearMapIff (Y.F v)) = Y.F v :=
    fun hvImpl => Function.invFun_eq (rangeMembership_25 i hf hvImpl)
  have H' : ∀ {φ}, IsNonzeroFinitelySupported p φ → i.linearMapIff (Function.invFun i.linearMapIff (Y.H φ)) = Y.H φ :=
    fun hφ => Function.invFun_eq (rangeMembership_21 i hh hφ)
  have hMatrixIdentity_215 : ∀ x y, conePairing (i.linearMapIff x) (i.linearMapIff y) = conePairing x y := matrixIdentity_20 _ _
  have hCardLeSc : ∀ x y, i.linearMapIff (x ⊞₂ y) = i.linearMapIff x ⊞₂ i.linearMapIff y := coneIdentity _ _
  have mean' : ∀ x, (i.linearMapIff x).firstMoment = x.firstMoment := coneIdentity_5 _ _
  have valueEqZero_32 : ∀ {x y}, L2Filtration.IsOpposite (i.linearMapIff x) (i.linearMapIff y) → L2Filtration.IsOpposite x y := (coneInProof_5 _ _).1
  have e₂ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFunctional p 0) h
  have s₂ : IsNonzeroFinitelySupported p (coordFunctional p 0 + coordFunctional p 1) := by
    rw [← finsuppLapplyIdentity_3, ← finsuppLapplyIdentity_3, ← addIdentity_67]; exact injectiveMono e₂
  refine
    { smul_F := fun g v hvImpl => injectiveInProof_59 i (by
        rw [i.zModEq, F' hvImpl, F' (g.1.map_ne_zero_iff.2 hvImpl), Y.smul_F g v hvImpl])
      smul_H := fun g φ hφ => injectiveInProof_59 i (by rw [i.zModEq, H' hφ, H' (hφ.toLinearMapOnePoint g), Y.smul_H g φ hφ])
      F_smul := fun c v hc => by simp only [Y.F_smul c v hc]
      H_smul := fun c φ hc => by simp only [Y.H_smul c φ hc]
      mean := (mean' _).symm.trans ?_
      antipodal := valueEqZero_32 ?_
      conePairing_F_F_eq_zero := (hMatrixIdentity_215 _ _).symm.trans ?_
      conePairing_F_H_eq_zero := (hMatrixIdentity_215 _ _).symm.trans ?_
      conePairing_H_H_eq_zero := (hMatrixIdentity_215 _ _).symm.trans ?_
      box_F_add_self_left := injectiveInProof_59 i ?_
      box_H_add_self_left := injectiveInProof_59 i ?_ }
  all_goals simp only [hCardLeSc, F' (valueNeZero_3 0), F' (valueNeZero_3 1), F' e₂, H' (eventuallyGtAtTopMono 0),
    H' (eventuallyGtAtTopMono 1), H' s₂, Y.mean, Y.antipodal, Y.conePairing_F_F_eq_zero, Y.conePairing_F_H_eq_zero, Y.conePairing_H_H_eq_zero, Y.box_F_add_self_left, Y.box_H_add_self_left]
end Descent
theorem existsEqv (i : SubAppZModLeComapData a b) {Y : PointHyperplaneModel b} (h : ∀ s, Y.pointFiltration s ∈ Set.range i.linearMapIff) :
    ∃ Z : PointHyperplaneModel a, (Z.topNullCondition i).Eqv Y := by
  obtain ⟨hf, hh⟩ := limTendstoMem Y (isClosedRange i) (rangeMembership_5 i) (rangeMembership_7 i) 0
    fun _ _ s => rangeMembership_20 i (h s) _
  exact ⟨(invFunGt i hf hh).toModel, ⟨Function.invFun_eq hf, Function.invFun_eq hh⟩⟩
end ArithmeticProofFramework.ResidueGeometry.DescentIsClosedRangeTheory
