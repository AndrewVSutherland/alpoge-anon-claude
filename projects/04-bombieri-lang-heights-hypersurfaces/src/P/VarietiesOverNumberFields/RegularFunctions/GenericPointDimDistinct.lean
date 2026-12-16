module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition2
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section

namespace Arithmetic.CompleteVarieties.ArithmeticConditionCondition_82
open AlgebraicGeometry Module Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.Variety

variable {k : Type} [Field k] {V : Variety k}

private theorem regAtEqDim (evalInProof_32 : KaehlerDifferentialAlgebraMap) {x : V.X}
    {z : Fin V.dim → V.K} (hz : ∀ i, RegAt x (z i))
    (hgen : ∀ f, RegAt x f → ∃ c : Fin V.dim → V.K, (∀ l, RegAt x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (z l))
    {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hω : PresheafStalkCondition_2 x ω) :
    ∃ s, RegAt x s ∧ ω = s • dimInProof_4 z := by
  obtain ⟨T, c, a, hc, ha, rfl⟩ := hω
  choose y hy using hz
  choose c' hc' using hc
  choose a' ha' using ha
  obtain ⟨s, hs⟩ := evalInProof_32 k V.K (V.X.presheaf.stalk x) V.dim y (fun b => by
    obtain ⟨e, he, hD⟩ := hgen _ ⟨b, rfl⟩
    choose e' heImpl using he
    exact ⟨e', by simp only [heImpl, hy]; exact hD⟩) T c' a'
  refine ⟨algebraMap _ V.K s, ⟨s, rfl⟩, ?_⟩
  simp only [hc', ha', hy] at hs
  exact hs

private theorem dimDistinct_2 (hK : RankDimCondition) {z : Fin V.dim → V.K}
    (hz : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (z l)) :
    dimInProof_4 z ≠ 0 ∧ ∀ ω : ⋀[V.K]^V.dim Ω[V.K⁄k], ∃ g : V.K, ω = g • dimInProof_4 z := by
  have hr := hK k V
  have := FiniteDimensional.of_rank_eq_nat hr
  have hcard : Fintype.card (Fin V.dim) = finrank V.K Ω[V.K⁄k] := by
    rw [Fintype.card_fin, finrank_eq_of_rank_eq hr]
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] :=
    Basis.mk hz (hz.span_eq_top_of_card_eq_finrank' hcard).ge
  have hwz : dimInProof_4 z = exteriorPower.ιMulti V.K V.dim b :=
    congrArg _ (funext fun l => (Basis.mk_apply hz _ l).symm)
  let φ := exteriorPower.alternatingMapLinearEquiv b.det
  have hφ : φ (dimInProof_4 z) = 1 := by
    rw [hwz, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self]
  have key : ∀ v, exteriorPower.ιMulti V.K V.dim v = b.det v • dimInProof_4 z := by
    intro v
    have h := b.ext_alternating (f := exteriorPower.ιMulti V.K V.dim (M := Ω[V.K⁄k]))
      (g := (LinearMap.toSpanSingleton V.K _ (dimInProof_4 z)).compAlternatingMap b.det) fun i hi => by
        let σ : Equiv.Perm (Fin V.dim) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
        change exteriorPower.ιMulti V.K V.dim (b ∘ σ) = b.det (b ∘ σ) • dimInProof_4 z
        rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Basis.det_self, hwz]
        simp only [Units.smul_def]
        exact (smul_one_smul V.K _ _).symm
    exact congrArg (fun F => F v) h
  refine ⟨fun h => by simp [h] at hφ, fun ω => ⟨φ ω, ?_⟩⟩
  have hidImpl : (LinearMap.id : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] _) =
      (LinearMap.toSpanSingleton V.K _ (dimInProof_4 z)) ∘ₗ φ := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, φ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact key v
  exact congrArg (fun F => F ω) hidImpl

private theorem xMemRegAt {ι : Type} [Finite ι] {x : V.X} {c : ι → V.K}
    (hc : ∀ i, RegAt x (c i)) :
    ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, ∀ i, RegAt y (c i) := by
  choose W hxW hW using fun i => genericPointMemRegAt (hc i)
  exact ⟨⟨⋂ i, (W i : Set V.X), isOpen_iInter_of_finite fun i => (W i).isOpen⟩,
    Set.mem_iInter.2 hxW, fun y hy i => hW i y (Set.mem_iInter.1 hy i)⟩

private theorem fromSpecEqZ (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem existsRegAtSubsetAdjoin (hCE : AffineOpensCondition) (hCB : AffineOpensDimCondition)
    (hK : RankDimCondition) (evalInProof_32 : KaehlerDifferentialAlgebraMap) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (hω : ω ≠ 0) :
    ∃ D : V.Divisor, D.RegAtEqnCondition ω := by
  choose U hxU using fun x : V.X => fromSpecEqZ x
  choose s t ht using fun x => hCE k V (U x) ⟨x, hxU x⟩
  choose I hI hgen using fun x => hCB k V (U x) (s x) (t x) x (ht x) (hxU x)
  have hreg : ∀ x, ∀ y ∈ (U x).1, ∀ j, RegAt y (t x j) := fun x y hy j =>
    ((ht x) (t x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  have hspImpl := fun x => dimDistinct_2 hK (z := t x ∘ I x) (hI x)
  choose g hg using fun x => (hspImpl x).2 ω
  have hg0 : ∀ x, g x ≠ 0 := fun x h => hω (by rw [hg x, h, zero_smul])
  have valuationAlgebraMap_5 : ∀ x, ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, y ∈ (U x).1 ∧ ∀ f, RegAt y f →
      ∃ c : Fin V.dim → V.K, (∀ l, RegAt y (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K ((t x ∘ I x) l) := by
    intro x
    choose c hc hD using fun j => hgen x (t x j) (hreg x x (hxU x) j)
    obtain ⟨W, hxW, hW⟩ := xMemRegAt (x := x)
      (c := fun p : Fin (s x) × Fin V.dim => c p.1 p.2) fun p => hc p.1 p.2
    refine ⟨W ⊓ (U x).1, ⟨hxW, hxU x⟩, fun y hy => ⟨hy.2, fun f hf => ?_⟩⟩
    obtain ⟨J, -, hJImpl⟩ := hCB k V (U x) (s x) (t x) y (ht x) hy.2
    obtain ⟨e, he, hDf⟩ := hJImpl f hf
    refine ⟨fun l => ∑ m, e m * c (J m) l, fun l => ?_, ?_⟩
    · exact (localRingImpl y).sum_mem fun m _ => (localRingImpl y).mul_mem (he m) (hW y hy.1 (J m, l))
    · simp only [Function.comp_apply, Finset.sum_smul, mul_smul]
      rw [hDf, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hD (J m), Finset.smul_sum]
  choose W hxW hW using valuationAlgebraMap_5
  have isIntegralInProof_181 : ∀ x y, y ∈ W x → ∀ ω', PresheafStalkCondition_2 y ω' →
      ∃ a, RegAt y a ∧ ω' = a • dimInProof_4 (t x ∘ I x) := fun x y hy _ h =>
    regAtEqDim evalInProof_32 (fun i => hreg x y (hW x y hy).1 (I x i)) (hW x y hy).2 h
  have hwx : ∀ x y, y ∈ (U x).1 → PresheafStalkCondition_2 y (dimInProof_4 (t x ∘ I x)) := fun x y hy =>
    ⟨1, fun _ => 1, fun _ => t x ∘ I x, fun _ => (localRingImpl y).one_mem,
      fun _ i => hreg x y hy (I x i), by rw [Fin.sum_univ_one, one_smul]⟩
  have infinitePlaceInProof_41 : ∀ x y, y ∈ W x → RegAt y (g x / g y) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := isIntegralInProof_181 x y hy _ (hwx y y (hW y y (hxW y)).1)
    have h : g x = g y * a := smul_left_injective V.K (hspImpl x).1 (by
      simp only
      rw [← hg x, mul_smul, ← he, ← hg y])
    rw [h, mul_div_cancel_left₀ _ (hg0 y)]
    exact ha
  have hToNNRealEqBy : ∀ x y, y ∈ W x → RegAt y (g y / g x) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := isIntegralInProof_181 y y (hxW y) _ (hwx x y (hW x y hy).1)
    have h : g y = g x * a := smul_left_injective V.K (hspImpl y).1 (by
      simp only
      rw [← hg y, mul_smul, ← he, ← hg x])
    rw [h, mul_div_cancel_left₀ _ (hg0 x)]
    exact ha
  refine ⟨⟨g, fun x => ⟨W x, hxW x, fun y hy => ⟨div_ne_zero (hg0 x) (hg0 y), infinitePlaceInProof_41 x y hy,
    by rw [inv_div]; exact hToNNRealEqBy x y hy⟩⟩⟩, hω, fun x f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, ha, he⟩ := isIntegralInProof_181 x x (hxW x) _ h
    have hfaImpl : f * g x = a := smul_left_injective V.K (hspImpl x).1 (by
      simp only
      rw [mul_smul, ← hg x, he])
    exact hfaImpl ▸ ha
  · refine ⟨1, fun _ => f * g x, fun _ => t x ∘ I x, fun _ => h,
      fun _ i => hreg x x (hxU x) (I x i), ?_⟩
    rw [Fin.sum_univ_one, mul_smul, ← hg x]

end Arithmetic.CompleteVarieties.ArithmeticConditionCondition_82

namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry Arithmetic.CompleteVarieties.ArithmeticConditionCondition_82

theorem genericPointDimDistinct : ArithmeticConditionCondition_82 := by
  intro hCE _ hCB hK evalInProof_32 k _ V
  refine ⟨fun ω hω => existsRegAtSubsetAdjoin hCE hCB hK evalInProof_32 ω hω, ?_⟩
  obtain ⟨U, hU⟩ := fromSpecEqZ (genericPoint V.X)
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨_, hU⟩
  obtain ⟨I, hI, -⟩ := hCB k V U s t _ ht hU
  obtain ⟨D, hD⟩ := existsRegAtSubsetAdjoin hCE hCB hK evalInProof_32 _
    (dimDistinct_2 hK (z := t ∘ I) hI).1
  exact ⟨D, _, hD⟩

end Arithmetic.CompleteVarieties
