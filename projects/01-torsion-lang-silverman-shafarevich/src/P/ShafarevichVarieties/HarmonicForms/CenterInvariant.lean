import P.ShafarevichVarieties.HarmonicForms.CompletionCompletion

set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

open NormedAddCommGroupInnerProductData

namespace MvPowerSeriesSliceCondition

variable {S S₀ S₁ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
  [InnerProductSpace ℂ S₀] [NormedAddCommGroup S₁] [InnerProductSpace ℂ S₁]

theorem completionIdentity_10 (f : S₀ →L[ℂ] S₁) (g : S →L[ℂ] S₀) (u : Completion S) :
    (f ∘L g).completion u = f.completion (g.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f ∘L g).completion.continuous (f.completion.continuous.comp g.completion.continuous)
  | ih a => simp

theorem completionIdentity_9 (f g : S →L[ℂ] S) (u : Completion S) : (f * g).completion u = f.completion (g.completion u) :=
  completionIdentity_10 f g u

theorem completionEqU (f : S₀ →L[ℂ] S) (g : S →L[ℂ] S₀) (h : ∀ u, f (g u) = u) (u : Completion S) :
    f.completion (g.completion u) = u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f.completion.continuous.comp g.completion.continuous) continuous_id
  | ih a => simp [h]

theorem depEqCompletion_2 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) (u : Completion S₀) :
    (depInProof_6 e e' y).completion u = e.completion (y.completion (e'.completion u)) := by
  unfold depInProof_6
  rw [completionIdentity_10, completionIdentity_10]

theorem completionIdentity_5 (x x' : S →L[ℂ] S) (h : InrInlCondition_2 (padicIntIffValuation x) (padicIntIffValuation x')) (u v : Completion S) :
    ⟪x.completion u, v⟫_ℂ = ⟪u, x'.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (x.completion.continuous.comp continuous_fst) continuous_snd)
      (Continuous.inner (𝕜 := ℂ) continuous_fst (x'.completion.continuous.comp continuous_snd))
  | ih a b => simpa using h a b

variable {P : NormedAddCommGroupInnerProductData S} {P₀ : NormedAddCommGroupInnerProductData S₀} {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S}

theorem completionIdentity_11 (hI : P.NEqCompletionData P₀ e e') (u v : Completion S) :
    ⟪e.completion u, P₀.σ.completion (e.completion v)⟫_ℂ = ⟪u, P.σ.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (e.completion.continuous.comp continuous_fst)
        (P₀.σ.completion.continuous.comp (e.completion.continuous.comp continuous_snd)))
      (Continuous.inner (𝕜 := ℂ) continuous_fst (P.σ.completion.continuous.comp continuous_snd))
  | ih a b => simpa [NormedAddCommGroupInnerProductData.Q] using hI.Q a b

theorem nEq (hI : P.NEqCompletionData P₀ e e') : P₀.NEqCompletionData P e' e where
  n_eq := hI.n_eq.symm
  left := hI.right
  right := hI.left
  d u := by
    have := congrArg e' (hI.d (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  h u := by
    have := congrArg e' (hI.h (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  Q u v := by rw [← hI.Q, hI.right, hI.right]

theorem completionInProof_4 {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} (f g : S →L[ℂ] S₀) (h : ∀ s, f (X s) = X₀ (g s))
    {u a : Completion S} (hl : subfieldInProof_3 X u a) : subfieldInProof_3 X₀ (g.completion u) (f.completion a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => g (s j), ?_, ?_⟩
  · refine ((g.completion.continuous.tendsto u).comp h1).congr fun j => ?_
    simp
  · refine ((f.completion.continuous.tendsto a).comp h2).congr fun j => ?_
    simp [h]

theorem negCompletion {X : Module.End ℂ S} {u a : Completion S} (hl : subfieldInProof_3 X u a) : subfieldInProof_3 X (-u) (-a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => -s j, h1.neg.congr fun j => ?_, h2.neg.congr fun j => ?_⟩
  · rw [Completion.coe_neg]
  · rw [map_neg, Completion.coe_neg]

theorem completionEqZero_2 {X : Module.End ℂ S} {u a w : Completion S} (hl : subfieldInProof_3 X u a) (hw : NegZeroBoxCondition X w) : ⟪a, w⟫_ℂ = 0 := by
  obtain ⟨s, -, h2⟩ := hl
  have h3 : Tendsto (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) atTop (𝓝 ⟪a, w⟫_ℂ) :=
    h2.inner tendsto_const_nhds
  have h4 : (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) = fun _ => 0 := funext fun j => hw (s j)
  rw [h4] at h3
  exact tendsto_nhds_unique h3 tendsto_const_nhds

theorem grpOverCompletion (hd : P.d = P.endInProof_2 + P.grpOver) {u : Completion S} (h : P.TendstoCompletionCondition u) : subfieldInProof_3 P.d u 0 := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨s, h1, ?_⟩
  have h3 := (h2 P.endInProof_2 (by simp)).add (h2 P.grpOver (by simp))
  have h4 := ((Completion.continuous_coe S).tendsto _).comp h3
  rw [add_zero, Completion.coe_zero] at h4
  refine h4.congr fun j => ?_
  rw [hd]
  rfl

theorem completionIdentity_13 (hσ : InrInlCondition_2 (padicIntIffValuation P.σ) (padicIntIffValuation P.σ)) (s : S) (u : Completion S) :
    ⟪((P.d' s : S) : Completion S), u⟫_ℂ = -⟪((P.d (P.σ s) : S) : Completion S), P.σ.completion u⟫_ℂ := by
  have : P.d' s = -(P.σ (P.d (P.σ s))) := by simp [NormedAddCommGroupInnerProductData.d']
  rw [this, Completion.coe_neg, inner_neg_left, ← completionIdentity_5 _ _ hσ, ContinuousLinearMap.completion_apply_coe]

def subIsSymm {r : ℕ} (b : Fin r → Completion S) (β : Fin r → ℂ) : Completion S := ∑ i, β i • b i

variable {r r₀ r₁ : ℕ}

theorem algebraMapIdentity_295 (b : Fin r → Completion S) (u v : Completion S) : co b (u - v) = co b u - co b v := by
  funext i
  simp [co, inner_sub_right]

theorem completionIdentity_14 (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (f : S →L[ℂ] S₀) (β : Fin r → ℂ) :
    co b₀ (f.completion (subIsSymm b β)) = matrixInProof_315 b₀ b f *ᵥ β := by
  funext i
  show ⟪b₀ i, f.completion (∑ l, β l • b l)⟫_ℂ = ∑ l, ⟪b₀ i, f.completion (b l)⟫_ℂ * β l
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

theorem starIdentity_46 (b : Fin r → Completion S) (β : Fin r → ℂ) (w : Completion S) :
    ⟪subIsSymm b β, w⟫_ℂ = ∑ l, star (β l) * co b w l := by
  unfold subIsSymm
  rw [sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left]
  rfl

theorem tEqSupport (b : Fin r → Completion S) (x : S →L[ℂ] S) (A B : Matrix (Fin r) (Fin r₀) ℂ) (i j : Fin r₀) :
    (Aᴴ * matrixInProof_100 b x * B) i j = ⟪subIsSymm b fun l => A l i, x.completion (subIsSymm b fun l => B l j)⟫_ℂ := by
  rw [starIdentity_46, completionIdentity_14, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => rfl

structure ValuationCondition (P : NormedAddCommGroupInnerProductData S) (b : Fin r → Completion S) : Prop where
  mulBoundInProof : InrInlCondition_2 (padicIntIffValuation P.σ) (padicIntIffValuation P.σ)
  sq : P.σ * P.σ = 1
  fr : P.OrthonormalCondition b
  solve : ∀ a ∈ P.submoduleCompletion_3ᗮ, NegZeroBoxCondition P.d' a → ∃ u, subfieldInProof_3 P.d u a
  coeffEqZero : ∀ u, co b u = 0 → u ∈ P.submoduleCompletion_3ᗮ

variable {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀}

theorem algebIdentity (hK : GrpOverSubmoduleCondition) (hSo : SubmoduleCompletionGrpOverCondition_2) (hM : CompletionFinrankCondition) (hP : P.CompletionCondition_2) (hb : P.OrthonormalCondition b) : ValuationCondition P b := by
  obtain ⟨-, -, -, h4, h5, -⟩ := hK S P hP.1
  obtain ⟨-, -, -, -, -, -, -, h8Impl, -⟩ := hM S P hP r b hb
  refine ⟨h4, h5, hb, fun a ha hp => ?_, fun u hu => (h8Impl u).2.2.1 hu⟩
  obtain ⟨u, -, hu⟩ := hSo S P hP a ha (P.d, P.d') (by simp) hp
  exact ⟨u, hu⟩

theorem ValuationCondition.submoduleIff_40 (G : ValuationCondition P b) (u : Completion S) : NegZeroBoxCondition P.d' u ↔ NegZeroBoxCondition P.d (P.σ.completion u) := by
  constructor
  · intro h s
    have h1 := h (P.σ s)
    have h2 : P.σ (P.σ s) = s := congrArg (fun f : S →L[ℂ] S => f s) G.sq
    rw [completionIdentity_13 G.mulBoundInProof, h2, neg_eq_zero] at h1
    exact h1
  · intro h s
    rw [completionIdentity_13 G.mulBoundInProof, h (P.σ s), neg_zero]

theorem ValuationCondition.submoduleSubsetSpanMem_6 (G : ValuationCondition P b) (i : Fin r) : b i ∈ P.submoduleCompletion_3 := by
  rw [← G.fr.2]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem ValuationCondition.submoduleSumMemMem_3 (G : ValuationCondition P b) (β : Fin r → ℂ) : subIsSymm b β ∈ P.submoduleCompletion_3 :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (G.submoduleSubsetSpanMem_6 i)

theorem ValuationCondition.innerRightFintypeEq (G : ValuationCondition P b) (β : Fin r → ℂ) : co b (subIsSymm b β) = β :=
  funext fun i => G.fr.1.inner_right_fintype β i

theorem ValuationCondition.split (G : ValuationCondition P b) {z : Completion S} (hz : NegZeroBoxCondition P.d' z) : ∃ u, subfieldInProof_3 P.d u (z - subIsSymm b (co b z)) := by
  refine G.solve _ (G.coeffEqZero _ ?_) fun s => ?_
  · rw [algebraMapIdentity_295, G.innerRightFintypeEq, sub_self]
  · rw [inner_sub_right, hz s, (G.submoduleSumMemMem_3 _).2 s, sub_zero]

theorem ValuationCondition.tendstoNeCond (G : ValuationCondition P b) {u a : Completion S} (hl : subfieldInProof_3 P.d u a) : co b a = 0 :=
  funext fun i => inner_eq_zero_symm.1 (completionEqZero_2 hl (G.submoduleSubsetSpanMem_6 i).1)

theorem centerInvariant (G : ValuationCondition P b) (G₀ : ValuationCondition P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    {z : Completion S} (hz : NegZeroBoxCondition P.d' z) : co b₀ (f.completion z) = matrixInProof_315 b₀ b f *ᵥ co b z := by
  obtain ⟨u, hu⟩ := G.split hz
  have := G₀.tendstoNeCond (completionInProof_4 f g h hu)
  rwa [map_sub, algebraMapIdentity_295, completionIdentity_14, sub_eq_zero] at this

theorem mulIdentity_512 (G : ValuationCondition P b) (G₀ : ValuationCondition P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    (b₁ : Fin r₁ → Completion S₁) (x : S₁ →L[ℂ] S) (hx : ∀ j, NegZeroBoxCondition P.d' (x.completion (b₁ j))) :
    matrixInProof_315 b₀ b f * matrixInProof_315 b b₁ x = matrixInProof_315 b₀ b₁ (f ∘L x) := by
  ext i j
  have h1 := congrFun (centerInvariant G G₀ f g h (hx j)) i
  rw [← completionIdentity_10] at h1
  exact h1.symm

theorem completionInProof_3 (G : ValuationCondition P b) (G₀ : ValuationCondition P₀ b₀) (hI : P.NEqCompletionData P₀ e e') {z : Completion S} (hz : NegZeroBoxCondition P.d' z) :
    NegZeroBoxCondition P₀.d' (e.completion z) := by
  rw [G₀.submoduleIff_40]
  intro s
  have h1 : ((P₀.d s : S₀) : Completion S₀) = e.completion ((P.d (e' s) : S) : Completion S) := by
    rw [ContinuousLinearMap.completion_apply_coe, hI.d, hI.right]
  rw [h1, completionIdentity_11 hI]
  exact (G.submoduleIff_40 z).1 hz _

theorem cardEqT (G : ValuationCondition P b) (G₀ : ValuationCondition P₀ b₀) (hI : P.NEqCompletionData P₀ e e') :
    (matrixInProof_315 b b₀ e')ᴴ * matrixInProof_100 b P.σ * matrixInProof_315 b b₀ e' = matrixInProof_100 b₀ P₀.σ := by
  ext i j
  have hz : ∀ j, NegZeroBoxCondition P.d' (e'.completion (b₀ j)) := fun j => completionInProof_3 G₀ G (nEq hI) (G₀.submoduleSubsetSpanMem_6 j).2
  obtain ⟨u1, h1⟩ := G.split (hz i)
  obtain ⟨primrecGtUnpair, h2⟩ := G.split (hz j)
  have a1 := completionEqZero_2 h1 ((G.submoduleIff_40 _).1 (G.submoduleSumMemMem_3 (co b (e'.completion (b₀ j)))).2)
  have a2 := inner_eq_zero_symm.1 (completionEqZero_2 h2 ((G.submoduleIff_40 _).1 (hz i)))
  have a4Impl := completionIdentity_11 (nEq hI) (b₀ i) (b₀ j)
  rw [completionIdentity_5 _ _ G.mulBoundInProof, map_sub, inner_sub_right] at a2
  rw [inner_sub_left] at a1
  rw [tEqSupport]
  show ⟪subIsSymm b (co b (e'.completion (b₀ i))), P.σ.completion (subIsSymm b (co b (e'.completion (b₀ j))))⟫_ℂ =
    ⟪b₀ i, P₀.σ.completion (b₀ j)⟫_ℂ
  linear_combination a4Impl - a1 - a2

theorem lam (hS : CommuteSubmoduleCondition) (U : Matrix (Fin r₀) (Fin r) ℂ) (U' : Matrix (Fin r) (Fin r₀) ℂ) (hU : U' * U = 1)
    (L Λ h : Matrix (Fin r) (Fin r) ℂ) (L₀ Λ₀ h₀ : Matrix (Fin r₀) (Fin r₀) ℂ) (s : SubmoduleNilIsNilpotentPeriodData L Λ h) (s₀ : SubmoduleNilIsNilpotentPeriodData L₀ Λ₀ h₀)
    (hL : U * L * U' = L₀) (hh : U * h * U' = h₀) : U * Λ * U' = Λ₀ := by
  have cm : ∀ x y : Matrix (Fin r) (Fin r) ℂ, U * x * U' * (U * y * U') = U * (x * y) * U' := fun x y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U, hU, Matrix.one_mul]
  have colIdentity : ∀ x y : Matrix (Fin r) (Fin r) ℂ,
      U * x * U' * (U * y * U') - U * y * U' * (U * x * U') = U * (x * y - y * x) * U' := fun x y => by
    rw [cm, cm, Matrix.mul_sub, Matrix.sub_mul]
  have h1 := colIdentity L Λ
  have h2 := colIdentity h Λ
  have e1 : L * Λ - Λ * L = h := s.hMulEqH
  have e2 : h * Λ - Λ * h = (-2 : ℂ) • Λ := s.hΛ
  have hMulIdentity_401 : L₀ * Λ₀ - Λ₀ * L₀ = h₀ := s₀.hMulEqH
  have hMulIdentity_516 : h₀ * Λ₀ - Λ₀ * h₀ = (-2 : ℂ) • Λ₀ := s₀.hΛ
  rw [hL, e1, hh] at h1
  rw [hh, e2, Matrix.mul_smul, Matrix.smul_mul] at h2
  generalize U * Λ * U' = Y at h1 h2 ⊢
  refine sub_eq_zero.1 (hS _ L₀ Λ₀ h₀ (Y - Λ₀) 1 s₀ ?_ ?_)
  · show L₀ * (Y - Λ₀) = (Y - Λ₀) * L₀
    rw [Matrix.mul_sub, Matrix.sub_mul, ← sub_eq_zero]
    have : L₀ * Y - L₀ * Λ₀ - (Y * L₀ - Λ₀ * L₀) = (L₀ * Y - Y * L₀) - (L₀ * Λ₀ - Λ₀ * L₀) := by abel
    rw [this, h1, hMulIdentity_401, sub_self]
  · show h₀ * (Y - Λ₀) - (Y - Λ₀) * h₀ = (-(((1 : ℕ) : ℂ) + 1)) • (Y - Λ₀)
    have c : (-(((1 : ℕ) : ℂ) + 1)) = -2 := by norm_num
    rw [c, Matrix.mul_sub, Matrix.sub_mul, smul_sub, ← h2, ← hMulIdentity_516]
    abel

end MvPowerSeriesSliceCondition

open MvPowerSeriesSliceCondition in
theorem algebIdentityMap : CommuteSubmoduleCondition → GrpOverSubmoduleCondition → SubmoduleCompletionGrpOverCondition → SubmoduleCompletionGrpOverCondition_2 → CompletionFinrankCondition → MatrixCondition_5 := by
  intro hS hK hSt hSo hM S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ hP hP₀ hI hb hb₀
  have G := algebIdentity hK hSo hM hP hb
  have G₀ := algebIdentity hK hSo hM hP₀ hb₀
  obtain ⟨-, hd, -, -, -, hAdjoinRootIdentity, isPrimeMemOrMem, -⟩ := hK S P hP.1
  obtain ⟨-, m1, hCompletion_6, -, -, -, hCompletion_4, -⟩ := hM S P hP r b hb
  obtain ⟨-, hCompletion_2, -, -, -, -, hCompletion_5, -, -, hCompletion_3, -⟩ := hM S₀ P₀ hP₀ r₀ b₀ hb₀
  obtain ⟨st, keep⟩ := hSt S P hP
  have hz : ∀ j, NegZeroBoxCondition P.d' (e'.completion (b₀ j)) := fun j => completionInProof_3 G₀ G (nEq hI) (G₀.submoduleSubsetSpanMem_6 j).2
  have hz₀ : ∀ j, NegZeroBoxCondition P₀.d' (e.completion (b j)) := fun j => completionInProof_3 G G₀ hI (G.submoduleSubsetSpanMem_6 j).2
  have hAddGt : matrixInProof_315 b₀ b e * matrixInProof_315 b b₀ e' = 1 := by
    have h1 : e ∘L e' = 1 := ContinuousLinearMap.ext hI.right
    rw [mulIdentity_512 G G₀ e e hI.d b₀ e' hz, h1]
    exact hCompletion_2
  have hMatrixIdentity_26 : matrixInProof_315 b b₀ e' * matrixInProof_315 b₀ b e = 1 := by
    have h1 : e' ∘L e = 1 := ContinuousLinearMap.ext hI.left
    rw [mulIdentity_512 G₀ G e' e' (nEq hI).d b e hz₀, h1]
    exact m1
  have hr : ∀ j, rep b₀ b e e' j = e.completion (subIsSymm b fun l => matrixInProof_315 b b₀ e' l j) := fun _ => rfl
  have cjImpl : ∀ y ∈ P.vanishingIdealIff, ∀ y' : S →L[ℂ] S, (∀ s, y (P.d s) = P.d (y' s)) →
      matrixInProof_315 b₀ b e * matrixInProof_100 b y * matrixInProof_315 b b₀ e' = matrixInProof_100 b₀ (depInProof_6 e e' y) := by
    intro y hy y' h
    have h1 : matrixInProof_315 b₀ b e * matrixInProof_100 b y = matrixInProof_315 b₀ b (e ∘L y) :=
      mulIdentity_512 G G₀ e e hI.d b y fun j => (keep y hy _ (G.submoduleSubsetSpanMem_6 j)).2
    rw [h1]
    exact mulIdentity_512 G G₀ (e ∘L y) (e ∘L y') (fun s => by simp [h, hI.d]) b₀ e' hz
  refine ⟨?_, hAddGt, hMatrixIdentity_26, cardEqT G G₀ hI, fun s hs => ?_, fun y i j => ?_, fun j => ⟨?_, fun y hy => ?_⟩, fun hN => ?_⟩
  · have t := Matrix.trace_mul_comm (matrixInProof_315 b₀ b e) (matrixInProof_315 b b₀ e')
    rw [hAddGt, hMatrixIdentity_26, Matrix.trace_one, Matrix.trace_one] at t
    simpa using t.symm
  · have hp : NegZeroBoxCondition P.d' (s : Completion S) := (G.submoduleIff_40 _).2 fun t => by
      rw [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]
      have := hP.1.hEqInProof_9 t s
      rw [hs] at this
      simpa [NormedAddCommGroupInnerProductData.Q] using this
    have := centerInvariant G G₀ e e hI.d hp
    rwa [ContinuousLinearMap.completion_apply_coe] at this
  · have h1 : matrixInProof_100 b₀ P₀.σ * (matrixInProof_315 b₀ b e * matrixInProof_100 b y * matrixInProof_315 b b₀ e') =
        (matrixInProof_315 b b₀ e')ᴴ * matrixInProof_100 b (P.σ * y) * matrixInProof_315 b b₀ e' := by
      rw [← cardEqT G G₀ hI, ((hCompletion_6 _ hAdjoinRootIdentity).1 y).1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (matrixInProof_315 b b₀ e') (matrixInProof_315 b₀ b e), hMatrixIdentity_26, Matrix.one_mul]
    rw [h1, tEqSupport, completionIdentity_9, completionIdentity_9, depEqCompletion_2, hr i, hr j, completionEqU e' e hI.left, completionIdentity_11 hI]
  · obtain ⟨u, hu⟩ := G.split (hz j)
    have := completionInProof_4 e e hI.d (negCompletion hu)
    rw [neg_sub, map_sub, completionEqU e e' hI.right] at this
    exact ⟨_, this⟩
  · rw [depEqCompletion_2, hr j, completionEqU e' e hI.left]
    have := completionInProof_4 e e hI.d (grpOverCompletion hd ((st _).1.1 (keep y hy _ (G.submoduleSumMemMem_3 fun l => matrixInProof_315 b b₀ e' l j))))
    rwa [map_zero] at this
  · have hL : matrixInProof_315 b₀ b e * matrixInProof_100 b P.L * matrixInProof_315 b b₀ e' = matrixInProof_100 b₀ P₀.L := by
      rw [cjImpl P.L (Algebra.subset_adjoin (by simp)) P.L fun s => LinearMap.congr_fun hP.1.subInProof_13.eq s]
      have := (hCompletion_3 P₀.d (by simp)).2.1 _ hN
      rwa [map_sub, sub_eq_zero] at this
    have hh : matrixInProof_315 b₀ b e * matrixInProof_100 b P.h * matrixInProof_315 b b₀ e' = matrixInProof_100 b₀ P₀.h := by
      have h0 : padicIntIffValuation P.h * P.d - P.d * padicIntIffValuation P.h = (1 : ℂ) • P.d := hP.1.hd
      have h2 : depInProof_6 e e' P.h = P₀.h := ContinuousLinearMap.ext fun u => by
        show e (P.h (e' u)) = P₀.h u
        rw [hI.h, hI.right]
      rw [cjImpl P.h isPrimeMemOrMem (P.h + 1) fun s => ?_, h2]
      have h1 : P.h (P.d s) - P.d (P.h s) = (1 : ℂ) • P.d s := LinearMap.congr_fun h0 s
      rw [one_smul, sub_eq_iff_eq_add] at h1
      show P.h (P.d s) = P.d (P.h s + s)
      rw [map_add, h1, add_comm]
    exact ⟨hL, lam hS _ _ hMatrixIdentity_26 _ _ _ _ _ _ hCompletion_4 hCompletion_5 hL hh⟩

end ProjectiveVarieties.Hodge
