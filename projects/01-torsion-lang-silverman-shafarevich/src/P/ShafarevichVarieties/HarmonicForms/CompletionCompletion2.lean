import P.ShafarevichVarieties.HarmonicForms.CompletionCompletion

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Complex
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
open NormedAddCommGroupInnerProductData
namespace MatrixDetCondition
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {J : ℕ → S →L[ℂ] S} {X Y : Module.End ℂ S} {P : NormedAddCommGroupInnerProductData S} {u : Completion S}
def ValuationCondition (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) ∧ ∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖
theorem ValuationCondition.add (a : ValuationCondition J X) (b : ValuationCondition J Y) : ValuationCondition J (X + Y) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    obtain ⟨C', q⟩ := b.1 k
    exact ⟨C + C', fun u => by rw [LinearMap.add_apply, add_mul]; exact (norm_add_le _ _).trans (add_le_add (p u) (q u))⟩
  · obtain ⟨C, p⟩ := a.2
    obtain ⟨C', q⟩ := b.2
    refine ⟨C + C', fun k u => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p k u) (q k u))
theorem ValuationCondition.smul (a : ValuationCondition J X) (c : ℂ) : ValuationCondition J (c • X) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    exact ⟨‖c‖ * C, fun u => by rw [LinearMap.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p u) (norm_nonneg c)⟩
  · obtain ⟨C, p⟩ := a.2
    exact ⟨‖c‖ * C, fun k u => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p k u) (norm_nonneg c)⟩
theorem ValuationCondition.of_eqImpl (a : ValuationCondition J X) (e : ∀ u, X u = Y u) : ValuationCondition J Y := (LinearMap.ext e : X = Y) ▸ a
def G (P : NormedAddCommGroupInnerProductData S) (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := ∀ a ∈ P.vanishingIdealIff, ∀ b ∈ P.vanishingIdealIff, ValuationCondition J (padicIntIffValuation a * X * padicIntIffValuation b)
theorem G.add (p : G P J X) (q : G P J Y) : G P J (X + Y) := fun a ha b hb => by rw [mul_add, add_mul]; exact (p a ha b hb).add (q a ha b hb)
theorem G.smul (p : G P J X) (c : ℂ) : G P J (c • X) := fun a ha b hb => by rw [mul_smul_comm, smul_mul_assoc]; exact (p a ha b hb).smul c
theorem G.existsCharZeroIsAlgClosed (p : G P J X) : G P J (-X) := neg_one_smul ℂ X ▸ p.smul (-1)
theorem G.intermediateFieldGt (p : G P J X) (q : G P J Y) : G P J (X - Y) := by rw [sub_eq_add_neg]; exact p.add q.existsCharZeroIsAlgClosed
theorem G.submatrixIdentity (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.vanishingIdealIff) : G P J (padicIntIffValuation c * X) := fun a ha b hb => (p (a * c) (mul_mem ha hc) b hb).of_eqImpl fun _ => rfl
theorem G.r (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.vanishingIdealIff) : G P J (X * padicIntIffValuation c) := fun a ha b hb => (p a ha (c * b) (mul_mem hc hb)).of_eqImpl fun _ => rfl
theorem G.algebIdentity (p : G P J X) : ValuationCondition J X := (p 1 (one_mem _) 1 (one_mem _)).of_eqImpl fun _ => rfl
theorem logHeightBound (C : ℝ) (b : S →L[ℂ] S) (u : S) : C * ‖b u‖ ≤ |C| * ‖b‖ * ‖u‖ := by
  rw [mul_assoc]; exact mul_le_mul (le_abs_self C) (b.le_opNorm u) (norm_nonneg _) (abs_nonneg C)
theorem evalIdentity_3 (σ c a J : S →L[ℂ] S) (d : Module.End ℂ S) (C : ℝ) (hσ : ∀ u v, ⟪σ u, σ v⟫_ℂ = ⟪u, v⟫_ℂ) (ha : ∀ w z, ⟪w, σ (a z)⟫_ℂ = ⟪c w, σ z⟫_ℂ)
    (hJImpl : ∀ u v, ⟪J u, σ v⟫_ℂ = ⟪u, σ (J v)⟫_ℂ) (hd : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) (h : ∀ u, ‖d (c (J u) - J (c u))‖ ≤ C * ‖u‖) (v : S) :
    ‖a (J (d v)) - J (a (d v))‖ ≤ C * ‖v‖ := by
  have hZDistinct : ∀ u, ‖σ u‖ = ‖u‖ := fun u => by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hσ, ← norm_eq_sqrt_re_inner]
  have e : ∀ w, ⟪w, σ (a (J (d v)) - J (a (d v)))⟫_ℂ = ⟪d (c (J w) - J (c w)), σ v⟫_ℂ := fun w => by
    rw [map_sub σ, inner_sub_right, ha w, ← hJImpl (c w), ← hJImpl w, ha (J w), map_sub d, inner_sub_left, hd, hd]; ring
  generalize a (J (d v)) - J (a (d v)) = z at e
  have h1 : ‖z‖ * ‖z‖ ≤ ‖z‖ * (C * ‖v‖) := calc
    ‖z‖ * ‖z‖ = ‖⟪σ z, σ z⟫_ℂ‖ := by rw [hσ, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
    _ ≤ ‖d (c (J (σ z)) - J (c (σ z)))‖ * ‖σ v‖ := by rw [e]; exact norm_inner_le_norm _ _
    _ ≤ C * ‖σ z‖ * ‖σ v‖ := mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
    _ = _ := by rw [hZDistinct, hZDistinct]; ring
  rcases (norm_nonneg z).eq_or_lt with z0 | z0
  · exact z0.symm.trans_le ((norm_nonneg _).trans (h v))
  · exact le_of_mul_le_mul_left h1 z0
theorem valuationLtOne (A : P.CommuteSubmoduleCompletionData) (M : P.BddCommSmoothCompletionData J) (hσ : ∀ u v, ⟪P.σ u, v⟫_ℂ = ⟪u, P.σ v⟫_ℂ) (iIdentity_6 : ∀ u, P.σ (P.σ u) = u) (hMem_34 : P.σ ∈ P.vanishingIdealIff) (adj : ∀ y ∈ P.vanishingIdealIff, ∃ y' ∈ P.vanishingIdealIff, InrInlCondition_2 (padicIntIffValuation y) (padicIntIffValuation y')) : G P J P.d := by
  intro a ha b hb
  obtain ⟨a', ha', aaImpl⟩ := adj a ha
  obtain ⟨C1, h1⟩ := M.comm b hb
  obtain ⟨C2Impl, h2⟩ := M.hNormBound
  obtain ⟨fEqFinrank, h3⟩ := M.comm (P.σ * a' * P.σ) (mul_mem (mul_mem hMem_34 ha') hMem_34)
  have hIIdentityIdentity : ∀ u v, ⟪P.σ u, P.σ v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by rw [hσ, iIdentity_6]
  refine ⟨fun k => ?_, ‖a‖ * (C1 + |C2Impl| * ‖b‖) + |fEqFinrank| * ‖b‖, fun k u => ?_⟩
  · obtain ⟨logHeightDistinct, h4⟩ := M.smooth k
    refine ⟨‖a‖ * (C1 + |logHeightDistinct| * ‖b‖), fun u => ?_⟩
    have e : P.d (b (J k u)) = P.d (b (J k u) - J k (b u)) + P.d (J k (b u)) := by rw [map_sub, sub_add_cancel]
    calc ‖a (P.d (b (J k u)))‖ ≤ ‖a‖ * ‖P.d (b (J k u))‖ := a.le_opNorm _
      _ ≤ ‖a‖ * (C1 * ‖u‖ + |logHeightDistinct| * ‖b‖ * ‖u‖) := mul_le_mul_of_nonneg_left ((congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h4 _).trans (logHeightBound _ _ _))))) (norm_nonneg _)
      _ = _ := by ring
  · have e : a (P.d (b (J k u))) - J k (a (P.d (b u))) = a (P.d (b (J k u) - J k (b u)) + (P.d (J k (b u)) - J k (P.d (b u)))) + (a (J k (P.d (b u))) - J k (a (P.d (b u)))) := by
      simp only [map_add, map_sub]; abel
    have h5 := evalIdentity_3 P.σ (P.σ * a' * P.σ) a (J k) P.d fEqFinrank hIIdentityIdentity (fun w z => (hσ w _).symm.trans ((aaImpl.symm _ _).symm.trans (hIIdentityIdentity _ _).symm)) (M.symm k) A.hEqInProof_9 (h3 k) (b u)
    calc ‖a (P.d (b (J k u))) - J k (a (P.d (b u)))‖ ≤ ‖a‖ * (C1 * ‖u‖ + |C2Impl| * ‖b‖ * ‖u‖) + |fEqFinrank| * ‖b‖ * ‖u‖ := (congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add
          ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h2 k _).trans (logHeightBound _ _ _)))) (norm_nonneg _))) (h5.trans (logHeightBound _ _ _))))
      _ = _ := by ring
theorem tendstoGtCompletion_2 (M : P.BddCommSmoothCompletionData J) (ddImpl : InrInlCondition_2 P.d P.d') (s s' : S) : Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ) := Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨δ, hDivPosDivMulCancel, hPowEqDivDiv⟩ : ∃ δ > 0, δ * (‖P.d' s'‖ * ‖s‖ + ‖s'‖ * ‖P.d s‖ + ‖s'‖ * ‖s‖ + 1) = ε := ⟨ε / _, div_pos hε (by positivity), div_mul_cancel₀ ε (by positivity)⟩
  refine (M.homotopy δ hDivPosDivMulCancel).mono fun k ⟨A, R, hA, hR, e⟩ => ?_
  have h : ∀ (B : S →L[ℂ] S) (v w : S), ‖B‖ ≤ δ → ‖⟪v, B w⟫_ℂ‖ ≤ ‖v‖ * (δ * ‖w‖) := fun B v w hB =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hB w) (norm_nonneg _))
  rw [dist_eq_norm, ← inner_sub_right, e, inner_add_right, inner_add_right, ← ddImpl.symm s' (A s)]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h _ _ _ hA) (h _ _ _ hA))) (h _ _ _ hR))).trans_lt ?_
  nlinarith
theorem matrixInProof_78 {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : InrInlCondition_2 X Y) (hY : Tendsto (fun j => Y (s j)) atTop (𝓝 0)) : NegZeroBoxCondition X u := fun v =>
  tendsto_nhds_unique ((tendsto_const_nhds (x := ((X v : S) : Completion S))).inner (𝕜 := ℂ) hs) (by
    simp only [Completion.inner_coe, h v]
    simpa only [inner_zero_right] using (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hY)
theorem linearMapAddApply (p : NegZeroBoxCondition X u) (q : NegZeroBoxCondition Y u) : NegZeroBoxCondition (X + Y) u := fun s => by rw [LinearMap.add_apply, Completion.coe_add, inner_add_left, p s, q s, add_zero]
theorem linearMapAddApply_3 {X' Y' : Module.End ℂ S} (p : InrInlCondition_2 X X') (q : InrInlCondition_2 Y Y') : InrInlCondition_2 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, p, q]
theorem sumLeCard_6 (p : InrInlCondition_2 X Y) : InrInlCondition_2 (X + Y) (X + Y) := by
  have := linearMapAddApply_3 p p.symm
  rwa [add_comm Y X] at this
theorem completionIdentity_3 {y y' : S →L[ℂ] S} (h : InrInlCondition_2 (padicIntIffValuation y') (padicIntIffValuation y)) (w : S) (u : Completion S) : ⟪(w : Completion S), y.completion u⟫_ℂ = ⟪((y' w : S) : Completion S), u⟫_ℂ := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_const.inner y.completion.continuous) (continuous_const.inner continuous_id)
  | ih a => simpa using (h w a).symm
theorem mvPolynomialIffMatrix {y y' : S →L[ℂ] S} {Z Z' : Module.End ℂ S} {c c' : ℂ} {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : InrInlCondition_2 X Y) (hy : InrInlCondition_2 (padicIntIffValuation y') (padicIntIffValuation y))
    (e : padicIntIffValuation y * X - X * padicIntIffValuation y = c • Z) (e' : padicIntIffValuation y' * X - X * padicIntIffValuation y' = c' • Z') (tX : Tendsto (fun j => X (s j)) atTop (𝓝 0)) (memSupMapAddMem : Tendsto (fun j => Z (s j)) atTop (𝓝 0))
    (pXImpl : NegZeroBoxCondition X u) (completionInProof_5 : NegZeroBoxCondition Z' u) : NegZeroBoxCondition (X + Y) (y.completion u) := by
  refine linearMapAddApply (fun v => ?_) (matrixInProof_78 (s := fun j => y (s j)) (by simpa [Function.comp_def] using (y.completion.continuous.tendsto u).comp hs) h.symm ?_)
  · have : y' (X v) = X (y' v) + c' • Z' v := eq_add_of_sub_eq' (LinearMap.congr_fun e' v)
    rw [completionIdentity_3 hy, this, Completion.coe_add, Completion.coe_smul, inner_add_left, inner_smul_left, pXImpl, completionInProof_5, mul_zero, add_zero]
  · have : ∀ v, X (y v) = y (X v) - c • Z v := fun v => eq_sub_of_add_eq (eq_add_of_sub_eq' (LinearMap.congr_fun e v)).symm
    simp only [this]
    simpa [Function.comp_def] using ((y.continuous.tendsto 0).comp tX).sub (memSupMapAddMem.const_smul c)
theorem coeffMemW (y z : S →L[ℂ] S) (u : Completion S) : (y * z).completion u = y.completion (z.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y * z).completion.continuous (y.completion.continuous.comp z.completion.continuous)
  | ih a => simp
theorem coeffIdentity (y z : S →L[ℂ] S) (u : Completion S) : (y + z).completion u = y.completion u + z.completion u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y + z).completion.continuous (y.completion.continuous.add z.completion.continuous)
  | ih a => simp [Completion.coe_add]
theorem algebraMapIdentity_480 (c : ℂ) (u : Completion S) : (algebraMap ℂ (S →L[ℂ] S) c).completion u = c • u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (algebraMap ℂ (S →L[ℂ] S) c).completion.continuous (continuous_const_smul c)
  | ih a => simp [Completion.coe_smul]
end MatrixDetCondition
open MatrixDetCondition
theorem mvPolynomialMulIdentityMap : GrpOverSubmoduleCondition → NormedAddCommGroupInnerProduct_14 → SubmoduleCompletionGrpOverCondition := by
  intro K F S _ _ P ⟨A, J, M⟩
  obtain ⟨isNonarchimedeanFactorial, mvPolynomialInProof_20, hSubtypeIdentity_3, hσ, iIdentity_6, hMem_34, -, -, mulIdentity, -, -, -, FrameCondition, hMulEqMulLeMulLeft, -, adj, nm⟩ := K S P A
  have hDFunLikeIdentity_2 : ∀ u, P.σ (P.σ u) = u := fun u => DFunLike.congr_fun iIdentity_6 u
  have g := valuationLtOne A M hσ hDFunLikeIdentity_2 hMem_34 adj
  have subsetAdjoinInlMem : P.N ∈ P.vanishingIdealIff := Algebra.subset_adjoin (by simp)
  have gc : G P J P.supportEqUpdate := (g.submatrixIdentity subsetAdjoinInlMem).intermediateFieldGt (g.r subsetAdjoinInlMem)
  have g1 : G P J P.endInProof_2 := (g.add gc).smul _
  have g2 : G P J P.grpOver := (g.intermediateFieldGt gc).smul _
  have continuousLinearMapInProof : G P J P.endInProof_11 := ((g2.submatrixIdentity hMem_34).r hMem_34).existsCharZeroIsAlgClosed
  have subgroupInProof_2 : G P J P.endInProof_8 := ((g1.submatrixIdentity hMem_34).r hMem_34).existsCharZeroIsAlgClosed
  have decayLog : G P J P.d' := ((g.submatrixIdentity hMem_34).r hMem_34).existsCharZeroIsAlgClosed
  have ddImpl : InrInlCondition_2 P.d P.d' := by rw [hSubtypeIdentity_3]; exact (congrArg (InrInlCondition_2 · _) mvPolynomialInProof_20).mpr (linearMapAddApply_3 isNonarchimedeanFactorial.kahlerInProof_2 isNonarchimedeanFactorial.adj)
  have le : ∀ {a b : S}, ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 → ‖a‖ ≤ ‖b‖ := fun h => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have st : ∀ X Y : Module.End ℂ S, InrInlCondition_2 X Y → G P J X → G P J Y → (∀ v, ‖(P.grpOver + P.endInProof_8) v‖ ≤ ‖(X + Y) v‖) → ∀ u, NegZeroBoxCondition (X + Y) u → P.TendstoCompletionCondition u := fun X Y a p q l u h => by
    obtain ⟨s, hs, t⟩ := F S (X + Y) J (fun k => P.σ * J k * P.σ) (sumLeCard_6 a) (fun k u v => (congrArg (fun w => ⟪J k u, w⟫_ℂ) (hDFunLikeIdentity_2 v)).symm.trans (M.symm k u (P.σ v))) M.bdd (tendstoGtCompletion_2 M ddImpl)
      (p.add q).algebIdentity.1 (p.add q).algebIdentity.2 u h
    have t' : Tendsto (fun j => ‖(X + Y) (s j)‖) atTop (𝓝 0) := by simpa only [Completion.norm_coe, norm_zero] using t.norm
    refine ⟨s, hs, fun Z hZImpl => squeeze_zero_norm (fun j => le_trans ?_ (l _)) t'⟩
    obtain ⟨-, n1, n2Impl, -, toNNRealSubmodule⟩ := nm (s j)
    rw [toNNRealSubmodule] at n2Impl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hZImpl
    rcases hZImpl with rfl | rfl | rfl | rfl
    · exact le (n2Impl.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (n2Impl.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
  have four : ∀ u, P.TendstoCompletionCondition u → NegZeroBoxCondition P.endInProof_2 u ∧ NegZeroBoxCondition P.grpOver u ∧ NegZeroBoxCondition P.endInProof_11 u ∧ NegZeroBoxCondition P.endInProof_8 u := fun u ⟨s, hs, t⟩ =>
    ⟨matrixInProof_78 hs isNonarchimedeanFactorial.kahlerInProof_2 (t _ (by simp)), matrixInProof_78 hs isNonarchimedeanFactorial.adj (t _ (by simp)), matrixInProof_78 hs isNonarchimedeanFactorial.kahlerInProof_2.symm (t _ (by simp)), matrixInProof_78 hs isNonarchimedeanFactorial.adj.symm (t _ (by simp))⟩
  have s1 := st _ _ ddImpl g decayLog fun v => le (by rw [(nm v).2.2.2.1]; nlinarith [sq_nonneg ‖(P.grpOver + P.endInProof_8) v‖])
  have s2 := st _ _ isNonarchimedeanFactorial.adj g2 subgroupInProof_2 fun v => le_rfl
  have s3Impl := st _ _ isNonarchimedeanFactorial.kahlerInProof_2 g1 continuousLinearMapInProof fun v => (nm v).2.2.2.2.ge
  have hs : ∀ u, u ∈ P.submoduleCompletion_3 ↔ P.TendstoCompletionCondition u := fun u => ⟨fun h => s1 u (linearMapAddApply h.1 h.2), fun h => by
    obtain ⟨a, b, c, d⟩ := four u h
    exact ⟨(congrArg (NegZeroBoxCondition · u) mvPolynomialInProof_20).mpr (linearMapAddApply a b), (congrArg (NegZeroBoxCondition · u) hSubtypeIdentity_3).mpr (linearMapAddApply c d)⟩⟩
  refine ⟨fun u => ⟨hs u, (hs u).trans ⟨fun h => linearMapAddApply (four u h).2.1 (four u h).2.2.2, s2 u⟩, (hs u).trans ⟨fun h => linearMapAddApply (four u h).1 (four u h).2.2.1, s3Impl u⟩,
    fun h => linearMapAddApply h.1 h.2, fun h => (hs u).2 (s1 u h)⟩, fun y hy => ?_⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    intro u hu
    obtain ⟨-, b, c, -⟩ := four u ((hs u).1 hu)
    obtain ⟨s, existsSubalgebraIsAlgebraic, t⟩ := (hs u).1 hu
    have hLNonneg : padicIntIffValuation P.L * P.grpOver - P.grpOver * padicIntIffValuation P.L = (0 : ℂ) • P.grpOver := by rw [zero_smul, FrameCondition.eq, sub_self]
    have tb := t P.grpOver (by simp)
    refine (hs _).2 (s2 _ ?_)
    rcases hy with rfl | rfl | rfl
    · exact mvPolynomialIffMatrix existsSubalgebraIsAlgebraic isNonarchimedeanFactorial.adj A.completionInProof_2 mulIdentity mulIdentity tb tb b b
    · exact mvPolynomialIffMatrix existsSubalgebraIsAlgebraic isNonarchimedeanFactorial.adj A.completionInProof.symm hLNonneg hMulEqMulLeMulLeft tb tb b c
    · exact mvPolynomialIffMatrix existsSubalgebraIsAlgebraic isNonarchimedeanFactorial.adj A.completionInProof hMulEqMulLeMulLeft hLNonneg tb (t P.endInProof_11 (by simp)) b b
  | algebraMap c => exact fun u hu => by rw [algebraMapIdentity_480]; exact P.submoduleCompletion_3.smul_mem c hu
  | add y z _ _ p q => exact fun u hu => by rw [coeffIdentity]; exact add_mem (p u hu) (q u hu)
  | mul y z _ _ p q => exact fun u hu => by rw [coeffMemW]; exact p _ (q u hu)
end ProjectiveVarieties.Hodge
