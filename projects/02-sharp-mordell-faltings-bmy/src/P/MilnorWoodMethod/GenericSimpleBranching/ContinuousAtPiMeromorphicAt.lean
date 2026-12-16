import P.MilnorWoodMethod.GenericSimpleBranching.CentralTransport
import P.MilnorWoodMethod.GenericSimpleBranching.IteratedComap
import P.MilnorWoodMethod.GenericSimpleBranching.ContinuousAtGtEvalIff

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
open GenusImpl (MvPolynomialPolynomialConstBallData CoeffCondition_2)
open PointedCurveAlgebra (shift CoeffConditionCondition)

variable {g n k d : ℕ}

private theorem uEqV_20 (differentiableOnGtEval : SubalgebraIsAdmissibleCondition_2) {M : CellData ℂ g n} (hM : M.IsAdmissibleImpl) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : TopologicalSpaceCarrier k d n}
    (hu : ShiftValueCondition M a a' u) (hvImpl : ShiftValueCondition M a a' v) : u = v := by
  obtain ⟨w, θ, τ, -, -, -, h⟩ := differentiableOnGtEval g n k d Unit ⊤ M.cardLeDistBound (fun _ => M) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hM, rfl⟩) (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [((h ()).1 u).1 hu, ((h ()).1 v).1 hvImpl]

private theorem continuousAtMembership_2 (differentiableOnGtEval : SubalgebraIsAdmissibleCondition_2) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {O : Set ℂ} (hO : IsOpen O) (hNeInProof : O.Nonempty) {G : Finset ℕ} {M : ℂ → CellData ℂ g n}
    (hM : ∀ s ∈ O, (M s).IsAdmissibleImpl ∧ (M s).cardLeDistBound = G) (hc : ∀ q, ContinuousOn (fun s => (M s).evalIdentity_2 q) O)
    {α : ℂ → Fin k → ℂ} {α' : ℂ → Fin (k + 1) → ℂ} (hα : ∀ j, ContinuousOn (fun s => α s j) O)
    (hα' : ∀ j, ContinuousOn (fun s => α' s j) O) (a : Fin k → ℂ) :
    ∃ v : ℂ × ℂ → TopologicalSpaceCarrier k d n, ∀ s ∈ O, ∀ l, ContinuousAt v (s, l) ∧
      ShiftValueCondition (M s) ((1 - l) • α s + l • a) ((1 - l) • α' s) (v (s, l)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hNeInProof
  let S : Subalgebra ℂ (ℂ × ℂ → ℂ) :=
    { carrier := {F | ContinuousOn F (O ×ˢ univ)}
      mul_mem' := fun h₁ h₂ => ContinuousOn.mul h₁ h₂
      add_mem' := fun h₁ h₂ => ContinuousOn.add h₁ h₂
      algebraMap_mem' := fun _ => continuousOn_const }
  have hfst : ∀ {F : ℂ → ℂ}, ContinuousOn F O → ContinuousOn (fun p : ℂ × ℂ => F p.1) (O ×ˢ univ) := fun h =>
    h.comp continuousOn_fst fun _ hp => hp.1
  have hsnd : ContinuousOn (fun p : ℂ × ℂ => 1 - p.2) (O ×ˢ univ) := continuousOn_const.sub continuousOn_snd
  let M₁ : ℂ × ℂ → CellData ℂ g n := fun p => if p.1 ∈ O then M p.1 else M s₀
  obtain ⟨v, θ, τ, h₁, h₂, h₃, h₄⟩ := differentiableOnGtEval g n k d (ℂ × ℂ) S G M₁ (fun p => (1 - p.2) • α p.1 + p.2 • a)
    (fun p => (1 - p.2) • α' p.1) hk hg hd
    (fun p => by
      by_cases hp : p.1 ∈ O
      · simpa [M₁, hp] using hM p.1 hp
      · simpa [M₁, hp] using hM s₀ hs₀)
    (fun q => ContinuousOn.congr (hfst (hc q)) fun p hp => by simp [M₁, hp.1])
    (fun j => (hsnd.mul (hfst (hα j))).add (continuousOn_snd.mul continuousOn_const))
    fun j => hsnd.mul (hfst (hα' j))
  refine ⟨v, fun s hs l => ⟨?_, ?_⟩⟩
  · have hn : O ×ˢ (univ : Set ℂ) ∈ 𝓝 (s, l) := (hO.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩
    have hC : ∀ {F : ℂ × ℂ → ℂ}, F ∈ S → ContinuousAt F (s, l) := fun hF => ContinuousOn.continuousAt hF hn
    exact ((continuousAt_pi.2 fun i => hC (h₁ i)).prodMk (continuousAt_pi.2 fun i => hC (h₂ i))).prodMk
      (continuousAt_pi.2 fun i => (hC (h₃ i).1).prodMk (hC (h₃ i).2))
  · have h := ((h₄ (s, l)).1 (v (s, l))).2 rfl
    simpa [M₁, hs] using h

private theorem valuationCondition_79 (differentiableOnGtEval : SubalgebraIsAdmissibleCondition_2) {M : CellData ℂ g n} (hM : M.IsAdmissibleImpl) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {α a : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : ℂ → TopologicalSpaceCarrier k d n}
    (hvImpl : ∀ l, ShiftValueCondition M ((1 - l) • α + l • a) ((1 - l) • α') (v l)) (h0 : (v 0).ValuationCondition) :
    {l | ¬(v l).ValuationCondition}.Finite := by
  let P : ℂ[X] →ₐ[ℂ] ℂ → ℂ := AlgHom.pi fun l => Polynomial.aeval l
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ P.range := fun c => P.range.algebraMap_mem c
  have hX : (fun l : ℂ => l) ∈ P.range := (AlgHom.mem_range _).2 ⟨X, funext fun l => by simp [P]⟩
  obtain ⟨w, θ, τ, -, -, -, h⟩ := differentiableOnGtEval g n k d ℂ P.range M.cardLeDistBound (fun _ => M) (fun l => (1 - l) • α + l • a)
    (fun l => (1 - l) • α') hk hg hd (fun _ => ⟨hM, rfl⟩) (fun q => hconst _)
    (fun j => add_mem (mul_mem (sub_mem (hconst 1) hX) (hconst (α j))) (mul_mem hX (hconst (a j))))
    fun j => mul_mem (sub_mem (hconst 1) hX) (hconst (α' j))
  have hw : ∀ l, v l = w l := fun l => ((h l).1 (v l)).1 (hvImpl l)
  obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 θ.2
  have hθ : ∀ l, θ.1 l = q.eval l := fun l => by rw [← hq]; simp [P]
  have hq0Impl : q ≠ 0 := fun h₀ => (h 0).2.1.2 (hw 0 ▸ h0) (by rw [hθ, h₀, eval_zero])
  refine (finite_setOfPred_isRoot hq0Impl).subset fun l hl => ?_
  by_contra hr
  exact hl (hw l ▸ (h l).2.1.1 (by rwa [hθ]))

private theorem valueIdentity_72 (p : ℕ → ℂ) (l : ℂ) (y y' : ℂ⸨X⸩) :
    valueImpl p ((1 - l) • y + l • y') = (1 - l) * valueImpl p y + l * valueImpl p y' := by
  have hfin : ∀ z : ℂ⸨X⸩, (Function.support fun j : ℕ => z.coeff (-(j : ℤ)) * p j).Finite := fun z => by
    refine (Set.finite_Iic (-z.order).toNat).subset fun j hj => ?_
    by_contra h
    apply hj
    simp only [Set.mem_Iic, not_le] at h
    show z.coeff (-(j : ℤ)) * p j = 0
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_mul]
  simp only [valueImpl, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, add_mul, mul_assoc]
  rw [finsum_add_distrib ((hfin y).subset (Function.support_mul_subset_right _ _))
    ((hfin y').subset (Function.support_mul_subset_right _ _)), mul_finsum, mul_finsum]

private theorem shiftIdentity_26 (C : MvPolynomialPolynomialConstBallData ℂ g) (k : ℕ) (l : ℂ) (b b₁ : Fin k → ℂ) :
    shift C k ((1 - l) • b + l • b₁) = (1 - l) • shift C k b + l • shift C k b₁ := by
  simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]
  module

private theorem addIdentity_1263 {M : CellData ℂ g n} (l : ℂ) {b b₁ : Fin k → ℂ} {b' : Fin (k + 1) → ℂ}
    {v v₀ v₁ : TopologicalSpaceCarrier k d n} (hvImpl : ShiftValueCondition M ((1 - l) • b + l • b₁) ((1 - l) • b') v) (h₀ : ShiftValueCondition M b b' v₀)
    (h₁ : ShiftValueCondition M b₁ 0 v₁) (i : Fin n) : v.2 i = (1 - l) • v₀.2 i + l • v₁.2 i := by
  have h' : (1 - l) • b' = (1 - l) • b' + l • (0 : Fin (k + 1) → ℂ) := by simp
  rw [hvImpl.2 i, h₀.2 i, h₁.2 i, h', shiftIdentity_26, shiftIdentity_26, valueIdentity_72, valueIdentity_72]
  simp

private theorem continuousAtGtEvalIff_2 {κ : ℂ × ℂ → ℂ} {v : ℂ × ℂ → TopologicalSpaceCarrier k d n} {x : ℂ × ℂ}
    (hκ : ContinuousAt κ x) (hvImpl : ContinuousAt v x) : ContinuousAt (fun x => TopologicalSpaceCarrier.evalIff (κ x) (v x)) x :=
  (PointedCurveAlgebra.continuousAtGtEvalIff hκ hvImpl.fst).prodMk (continuousAt_pi.2 fun i =>
    ((hκ.pow k).mul (continuousAt_pi.1 hvImpl.snd i).fst).prodMk ((hκ.pow (k + 1)).mul (continuousAt_pi.1 hvImpl.snd i).snd))

private theorem evalIff_72 (cl : PointedCurveAlgebra.CardInjectiveSupportMonomialPrimes) (tr : MatrixCondition_5) (hk : 0 < k) (hg : 2 * g ≤ k)
    {M M' : CellData ℂ g n} (hM : M.IsAdmissibleImpl) (hM' : M'.IsAdmissibleImpl) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : M.subsemiringDep M' μ Φ)
    {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : TopologicalSpaceCarrier k d n}
    (hu : ShiftValueCondition M' (PointedCurveAlgebra.iteratedComap Φ μ k (shift M.toMvPolynomialPolynomialConstBallData k a))
      (PointedCurveAlgebra.iteratedComap Φ μ (k + 1) (shift M.toMvPolynomialPolynomialConstBallData (k + 1) a')) u) :
    ShiftValueCondition M a a' (u.evalIff ((μ : ℂ)⁻¹)) := by
  obtain ⟨φ, hφ, measurableInProof_43⟩ := cl.logBound_8 hM.1 hg a
  obtain ⟨f, hf, hfm⟩ := cl.logBound_8 hM.1 (hg.trans k.le_succ) a'
  obtain ⟨φ', hφ', piTensorProductInProof⟩ := PointedCurveAlgebra.shiftIdentity_17 cl hM'.1 h.1 measurableInProof_43
  obtain ⟨f', hf', efImpl⟩ := PointedCurveAlgebra.shiftIdentity_17 cl hM'.1 h.1 hfm
  have key := ((tr k d n μ⁻¹ u hk).2.2 g M M' Φ a a' (PointedCurveAlgebra.iteratedComap Φ μ k (shift M.toMvPolynomialPolynomialConstBallData k a))
    (PointedCurveAlgebra.iteratedComap Φ μ (k + 1) (shift M.toMvPolynomialPolynomialConstBallData (k + 1) a')) hg hM hM' (by rwa [inv_inv])).2
  rw [Units.val_inv_eq_inv_val] at key
  refine key ?_ ?_ hu
  · rw [← hφ, ← hφ']
    have e := congrArg Subtype.val piTensorProductInProof
    simp only [PointedCurveAlgebra.subalgebraMapSubalgebra, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  · rw [← hf, ← hf']
    have e := congrArg Subtype.val efImpl
    simp only [PointedCurveAlgebra.subalgebraMapSubalgebra, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

theorem hCHg : ArithmeticCondition_152 := by
  intro E differentiableOnGtEval tr ce g n k d N e M M' a a' y hg hPowEqBy_13 hd hM hb hMeromorphicAtGt hy
  obtain ⟨hN, r, hr, hdiff, hC', Φ, hΦ, hiso⟩ := hM
  have cl := E.leadingInProof
  have existsCastSubmatrix := E.arithmeticCondition_3
  have nm := E.arithmeticCondition_9
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have logHeightLeFinrank : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  have hNormBound_3 : ∀ m : ℤ, ContinuousOn (fun s : ℂ => s ^ m) (ball 0 r \ {0}) := fun m =>
    continuousOn_id.zpow₀ m fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, (μ : ℂ) = s ^ e ∧ (M (s ^ N)).subsemiringDep (M' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have interInProof_7 : ∀ s ∈ ball (0 : ℂ) r \ {0}, (M' s).OrderDualCondition := fun s hs => by
    obtain ⟨μ, -, h⟩ := hI s hs
    have minpolyInProof_4 := hy (s ^ N)
    refine ((tr k d n μ⁻¹ (y (s ^ N)) hk).2.2 g _ _ (Φ s) a a' a a' hg' minpolyInProof_4.1 (hC' s hs.1).2
      (by rwa [inv_inv])).1.1 ⟨(PointedCurveAlgebra.ShiftCondition_2.isIntegrallyClosedIff cl existsCastSubmatrix nm minpolyInProof_4.1.1 hk hg' minpolyInProof_4.2.1.1).1 minpolyInProof_4.2.2.1.1.1,
        fun i j hij => minpolyInProof_4.2.2.2 ?_⟩
    show ((y (s ^ N)).2 i).2 = ((y (s ^ N)).2 j).2
    rw [minpolyInProof_4.2.1.2 i, minpolyInProof_4.2.1.2 j, hij]
  let z : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ k * ((y (s ^ N)).2 i).1
  let w : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ (k + 1) * ((y (s ^ N)).2 i).2
  have mulRightInProof : ∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0 := fun i => by
    have hp : AnalyticAt ℂ (fun s : ℂ => s ^ N) 0 := analyticAt_id.pow N
    have h0 : (fun s : ℂ => s ^ N) 0 = 0 := zero_pow hN.ne'
    have hs : MeromorphicAt (fun s : ℂ => s ^ e) 0 := analyticAt_id.meromorphicAt.zpow e
    have h₁ : MeromorphicAt (fun s => ((y s).2 i).1) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (hMeromorphicAtGt i).1
    have h₂ : MeromorphicAt (fun s => ((y s).2 i).2) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (hMeromorphicAtGt i).2
    exact ⟨(hs.pow k).mul (h₁.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp),
      (hs.pow (k + 1)).mul (h₂.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp)⟩
  have hcondImpl : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (M' s).OrderDualCondition ∧ Function.Injective fun i => w i s := by
    filter_upwards [logHeightLeFinrank] with s hs
    exact ⟨interInProof_7 s hs, fun i j hij => (hy (s ^ N)).2.2.2
      (mul_left_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ hs.2)) hij)⟩
  obtain ⟨a₁, u, hu, hgen, hcusp, hnorm, hcen⟩ := ce g n k d M' r z w hg hr hPowEqBy_13 hd hdiff hC' hb mulRightInProof hcondImpl
  obtain ⟨v, hvImpl⟩ := continuousAtMembership_2 differentiableOnGtEval hk hg' hd hO logHeightLeFinrank.exists (M := M') (G := (M' 0).cardLeDistBound)
    (fun s hs => ⟨(hC' s hs.1).2, (hC' s hs.1).1⟩) (fun q => (hdiff q).continuousOn.mono sdiff_subset)
    (PointedCurveAlgebra.continuousOnGtIteratedComap (C := fun s => (M (s ^ N)).toMvPolynomialPolynomialConstBallData) hΦ (hNormBound_3 e) a)
    (PointedCurveAlgebra.continuousOnGtIteratedComap (C := fun s => (M (s ^ N)).toMvPolynomialPolynomialConstBallData) hΦ (hNormBound_3 e) a') a₁
  refine ⟨u, ⟨hN, hu, hgen, hcusp, fun p => (v p).evalIff (p.1 ^ (-e)), ?_⟩, hnorm⟩
  filter_upwards [logHeightLeFinrank, hcen] with s hs hcs
  obtain ⟨hElim, hgood, hdetImpl⟩ := hcs
  obtain ⟨μ, hμ, hIs⟩ := hI s hs
  have minpolyInProof_4 := hy (s ^ N)
  have hHCIdentity_5 := (hC' s hs.1).2
  have hκ : (s ^ (-e) : ℂ) = (μ : ℂ)⁻¹ := by rw [zpow_neg, hμ]
  have hκ' : (s ^ (-e) : ℂ) = ((μ⁻¹ : ℂˣ) : ℂ) := by rw [Units.val_inv_eq_inv_val, hκ]
  have hvl := fun l => (hvImpl s hs l).2
  have h₀ := hvl 0
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  have h₁ := hvl 1
  simp only [sub_self, zero_smul, one_smul, zero_add] at h₁
  have hv1 : v (s, 1) = u s := uEqV_20 differentiableOnGtEval hHCIdentity_5 hk hg' hd h₁ hElim
  have hH0 : (v (s, 0)).evalIff (s ^ (-e)) = y (s ^ N) := by
    rw [hκ]
    refine uEqV_20 differentiableOnGtEval minpolyInProof_4.1 hk hg' hd (evalIff_72 cl tr hk hg' minpolyInProof_4.1 hHCIdentity_5 hIs ?_) minpolyInProof_4.2.1
    rw [hμ]
    exact h₀
  have hscImpl : ∀ l, (((v (s, l)).evalIff (s ^ (-e))).SubMatrixLowRelEqCases ↔ (v (s, l)).SubMatrixLowRelEqCases) ∧
      (((v (s, l)).evalIff (s ^ (-e))).ValuationCondition ↔ (v (s, l)).ValuationCondition) := fun l => by
    rw [hκ']
    exact ⟨(tr k d n μ⁻¹ (v (s, l)) hk).1, (tr k d n μ⁻¹ (v (s, l)) hk).2.1⟩
  have hp0 : ∀ i, (v (s, 0)).2 i = (z i s, w i s) := fun i => by
    have h := congrArg (fun x : TopologicalSpaceCarrier k d n => x.2 i) hH0
    simp only [TopologicalSpaceCarrier.evalIff] at h
    have hs' : (s ^ e) * s ^ (-e) = 1 := by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hs.2)]
    simp only [z, w, ← h, ← mul_assoc, ← mul_pow, hs', one_pow, one_mul]
  have hplImpl : ∀ l i, (v (s, l)).2 i = (1 - l) • (z i s, w i s) + l • (u s).2 i := fun l i => by
    rw [← hp0, ← hv1]
    exact addIdentity_1263 l (hvl l) h₀ h₁ i
  have hinj : ∀ l, Function.Injective (v (s, l)).2 := fun l i j hij => by
    by_contra hNeInProof
    apply hdetImpl i j hNeInProof
    rw [hplImpl l i, hplImpl l j] at hij
    have e₁ := congrArg Prod.fst hij
    have e₂ := congrArg Prod.snd hij
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
    linear_combination (((u s).2 i).2 - ((u s).2 j).2 - (w i s - w j s)) * e₁ +
      (z i s - z j s - (((u s).2 i).1 - ((u s).2 j).1)) * e₂
  have hValuationConditionIdentity : (v (s, 0)).ValuationCondition := (hscImpl 0).2.1 (hH0 ▸ minpolyInProof_4.2.2.1)
  refine ⟨fun l => ⟨continuousAtGtEvalIff_2 (κ := fun p => p.1 ^ (-e))
      (((hNormBound_3 (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl) (hvImpl s hs l).1,
    (hscImpl l).1.2 ⟨(PointedCurveAlgebra.ShiftCondition_2.isIntegrallyClosedIff cl existsCastSubmatrix nm hHCIdentity_5.1 hk hg' (hvl l).1).2 (interInProof_7 s hs).1, hinj l⟩⟩,
    ?_, hH0, by rw [← hv1], hgood⟩
  exact (valuationCondition_79 differentiableOnGtEval hHCIdentity_5 hk hg' hd (v := fun l => v (s, l)) hvl hValuationConditionIdentity).subset fun l hl h =>
    hl ((hscImpl l).2.2 h)

end Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
