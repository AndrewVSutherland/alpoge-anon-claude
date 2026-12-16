import P.ShafarevichVarieties.HarmonicForms.CompletionCompletion

set_option autoImplicit false
noncomputable section
open Filter Topology Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
open NormedAddCommGroupInnerProductData
namespace IsStrictTotalOrderCondition
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

theorem completionIdentity_12 (y : S →L[ℂ] S₀) (s : S) : y.completion s = (y s : S₀) := by simp
theorem depEqCompletion (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (x : S →L[ℂ] S) (u : Completion S₀) : (depInProof_6 e e' x).completion u = e.completion (x.completion (e'.completion u)) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a => simp [depInProof_6]
theorem push {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u a : Completion S} (l : subfieldInProof_3 X u a) :
    subfieldInProof_3 X₀ (y'.completion u) (y.completion a) := by
  obtain ⟨s, p, q⟩ := l
  exact ⟨fun j => y' (s j), ((y'.completion.continuous.tendsto _).comp p).congr fun j => completionIdentity_12 _ _,
    ((y.completion.continuous.tendsto _).comp q).congr fun j => (completionIdentity_12 _ _).trans (congrArg _ (h _))⟩
theorem subfieldCompletion {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u : Completion S} (l : subfieldInProof_3 X u 0) :
    subfieldInProof_3 X₀ (y'.completion u) 0 := map_zero y.completion ▸ push h l
theorem matrixInProof_78 {X X' : Module.End ℂ S} (ad : InrInlCondition_2 X X') {u : Completion S} (l : subfieldInProof_3 X u 0) : NegZeroBoxCondition X' u := fun t => by
  obtain ⟨s, p, q⟩ := l
  refine (tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) p) (((tendsto_const_nhds (x := (t : Completion S))).inner (𝕜 := ℂ) q).congr fun j => ?_)).trans
    (inner_zero_right _)
  rw [Completion.inner_coe, Completion.inner_coe, ad.symm]

variable (k : GrpOverSubmoduleCondition) (st : SubmoduleCompletionGrpOverCondition) (topIdentity_2 : SubmoduleCompletionGrpOverCondition_2) (matrixIdentity_5 : CompletionFinrankCondition) {P : NormedAddCommGroupInnerProductData S} {P₀ : NormedAddCommGroupInnerProductData S₀} (p : P.CompletionCondition_2) (p₀ : P₀.CompletionCondition_2)
  {r r₀ : ℕ} {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀} (f : P.OrthonormalCondition b) (f₀ : P₀.OrthonormalCondition b₀)
include st p in
theorem completionEqZero {u : Completion S} (m : u ∈ P.submoduleCompletion_3) : subfieldInProof_3 P.grpOver u 0 := (((st S P p).1 u).1.1 m).imp fun _ a =>
  ⟨a.1, ((Completion.continuous_coe S).tendsto' 0 0 Completion.coe_zero).comp (a.2 _ (by simp))⟩
include k st topIdentity_2 matrixIdentity_5 p p₀ f f₀
theorem idealInclusion {y y' : S →L[ℂ] S₀} (h : ∀ s, y (P.grpOver s) = P₀.grpOver (y' s)) {u : Completion S} (l : subfieldInProof_3 P.grpOver u 0) : co b₀ (y.completion u) = matrixInProof_315 b₀ b y *ᵥ co b u := by
  have ad := (k S P p.1).1.adj
  have m : ∑ i, co b u i • b i ∈ P.submoduleCompletion_3 := f.2 ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨w, -, lw⟩ := topIdentity_2 S P p (u - ∑ i, co b u i • b i) (((matrixIdentity_5 S P p r b f).2.2.2.2.2.2.2.1 _).2.2.1 (funext fun i => by
    rw [co, inner_sub_right, f.1.inner_right_fintype]; exact sub_self _)) (P.grpOver, P.endInProof_8) (by simp) fun t => by
    rw [inner_sub_right, matrixInProof_78 ad l t, matrixInProof_78 ad (completionEqZero st p m) t, sub_self]
  obtain ⟨s, -, q⟩ := push h lw
  funext i
  have z := tendsto_nhds_unique ((tendsto_const_nhds (x := b₀ i)).inner (𝕜 := ℂ) q)
    (tendsto_const_nhds.congr fun j => (congrFun (((matrixIdentity_5 S₀ P₀ p₀ r₀ b₀ f₀).2.2.2.2.2.2.2.2.2.1 P₀.grpOver (by simp)).1 (s j)) i).symm)
  rw [map_sub, inner_sub_right, Pi.zero_apply, sub_eq_zero, map_sum, inner_sum] at z
  refine z.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, inner_smul_right, mul_comm]
  rfl

theorem finrankBound_3 {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : ∀ s, e (P.grpOver s) = P₀.grpOver (e s)) (h' : ∀ s, e' (P₀.grpOver s) = P.grpOver (e' s)) {x x' x'' : S →L[ℂ] S}
    (a : ∀ s, x (P.grpOver s) = P.grpOver (x' s)) (a' : ∀ s, x'' (P.grpOver s) = P.grpOver (x s)) : matrixInProof_315 b₀ b e * matrixInProof_100 b x * matrixInProof_315 b b₀ e' = matrixInProof_100 b₀ (depInProof_6 e e' x) := by
  ext i j
  have l := subfieldCompletion h' (completionEqZero st p₀ (f₀.2.le (Submodule.subset_span ⟨j, rfl⟩)))
  have := idealInclusion k st topIdentity_2 matrixIdentity_5 p p₀ f f₀ h (subfieldCompletion a' l)
  rw [idealInclusion k st topIdentity_2 matrixIdentity_5 p p f f a l, ← depEqCompletion, mulVec_mulVec] at this
  exact (congrFun this i).symm
end IsStrictTotalOrderCondition
open IsStrictTotalOrderCondition

theorem matrixCondition_61 : ProjectiveVarietiesCondition_7 → GrpOverSubmoduleCondition → SubmoduleCompletionGrpOverCondition → SubmoduleCompletionGrpOverCondition_2 → CompletionFinrankCondition → MatrixCondition_5 → DepMatrixCondition := by
  intro pl k st topIdentity_2 matrixIdentity_5 tr S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ p p₀ io f f₀ hN
  have n : ∀ s, e (P.N s) = P₀.N (e s) := fun s => by simp [← hN, depInProof_6, io.left]
  have h : ∀ s, e (P.grpOver s) = P₀.grpOver (e s) := fun s => by simp [NormedAddCommGroupInnerProductData.grpOver, NormedAddCommGroupInnerProductData.supportEqUpdate, n, io.d]
  have h' : ∀ s, e' (P₀.grpOver s) = P.grpOver (e' s) := fun s => by rw [← io.left (P.grpOver _), h, io.right]
  have w : ∀ s, P.N (P.grpOver s) = P.grpOver (P.N s) - P.grpOver s := fun s => by
    have := LinearMap.congr_fun (k S P p.1).2.2.2.2.2.2.2.2.1 s
    rw [neg_one_smul] at this
    exact (eq_add_of_sub_eq' this).trans (sub_eq_add_neg _ _).symm
  have matrixInProof_52 : matrixInProof_315 b₀ b e * matrixInProof_100 b P.N * matrixInProof_315 b b₀ e' = matrixInProof_100 b₀ P₀.N :=
    hN ▸ finrankBound_3 k st topIdentity_2 matrixIdentity_5 p p₀ f f₀ h h' (x' := P.N - 1) (x'' := P.N + 1) (fun s => by simp [w]) fun s => by simp [w]
  refine ⟨matrixInProof_52, fun x c => finrankBound_3 k st topIdentity_2 matrixIdentity_5 p p₀ f f₀ h h' (LinearMap.congr_fun c.eq) (LinearMap.congr_fun c.eq), fun s z => ?_, fun nlImpl => ?_⟩
  · rw [← completionIdentity_12]
    exact idealInclusion k st topIdentity_2 matrixIdentity_5 p p₀ f f₀ h ⟨fun _ => s, tendsto_const_nhds, by simp only [z, Completion.coe_zero]; exact tendsto_const_nhds⟩
  obtain ⟨rfl, -, i, q, -, -, -, t⟩ := tr S P S₀ P₀ e e' r r₀ b b₀ p p₀ io f f₀
  obtain ⟨eL, singleIdentityIdentity⟩ := t nlImpl
  obtain ⟨-, -, -, -, g, s, -⟩ := matrixIdentity_5 S P p r b f
  obtain ⟨-, -, -, -, -, s₀, -⟩ := matrixIdentity_5 S₀ P₀ p₀ r b₀ f₀
  have eT : matrixInProof_100 b₀ P₀.T * matrixInProof_315 b₀ b e = matrixInProof_315 b₀ b e * matrixInProof_100 b P.T := by
    simp only [NormedAddCommGroupInnerProductData.T, map_add, map_smul, map_sub, ← matrixInProof_52, ← eL, ← singleIdentityIdentity, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, i, mul_one]
  have c := ((pl _ P.n _).1 _ _ eT).2
  have o := ((pl _ P.n _).2.2.1 g).2.2.2.2.1
  rw [← s] at c o
  rw [io.n_eq, ← s₀, ← q, mul_assoc, i, mul_one] at c
  have := congrArg (· * matrixInProof_100 b P.σ) c
  simp only [mul_assoc, o, mul_one] at this
  rw [← this, conjTranspose_conjTranspose]
end ProjectiveVarieties.Hodge
