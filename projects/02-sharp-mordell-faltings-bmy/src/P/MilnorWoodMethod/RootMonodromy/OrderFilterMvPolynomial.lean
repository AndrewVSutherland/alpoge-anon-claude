import P.MilnorWoodMethod.RootMonodromy.BirationalData
import P.MilnorWoodMethod.RootMonodromy.SameCycleIdentity
import P.MilnorWoodMethod.RootMonodromy.LawsConditionEqCol
import P.MilnorWoodMethod.RootMonodromy.CLeNorm
import P.MilnorWoodMethod.RootMonodromy.ValuationConditionEqNorm

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic.MilnorWood.RootMonodromy
open _root_.Arithmetic.MilnorWood.Order TranspositionSystems Complex

theorem orderFilterMvPolynomial : ArithmeticCondition_534 := by
  intro orderFilter nestedInProof nestedInProof_2 nestedInProof_10 infinityInProof_2 infinityInProof mvPolynomialInProof_64 k d Q u L a β t b hu hCutEqMin ht
    hframe evalIdentity_510
  have hk : 0 < k := Q.pos
  have hIooIdentity_6 : (β t).re ∈ Ioo (a t) (a (t + 1)) := hCutEqMin.2.1 t ht
  have jInvInProof_2 : ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) → T ≠ β t →
      ((u 0).F T).Separable ∧ (orderEqLeadingCoeff (u 0).2).eval T ≠ 0 := by
    intro T hT hTB
    by_contra hUnivGtGood
    have aMemB : ¬((u 0).F T).Separable ∨ (orderEqLeadingCoeff (u 0).2).IsRoot T := by
      by_cases hs : ((u 0).F T).Separable
      · exact Or.inr (by simpa [IsRoot] using fun h => hUnivGtGood ⟨hs, h⟩)
      · exact Or.inl hs
    obtain ⟨t', ht', rfl⟩ := hCutEqMin.2.2 T aMemB
    have h1 := hCutEqMin.2.1 t' ht'
    rcases lt_trichotomy t' t with hlt | heq | hgt
    · have : a (t' + 1) ≤ a t := hCutEqMin.1.monotone (by omega)
      linarith [h1.2, hT.1]
    · exact hTB (heq ▸ rfl)
    · have : a (t + 1) ≤ a t' := hCutEqMin.1.monotone (by omega)
      linarith [h1.1, hT.2]
  set ρ₀ := min ((β t).re - a t) (a (t + 1) - (β t).re) with lenInProof_14
  have hOneBound_25 : 0 < ρ₀ := lt_min (by linarith [hIooIdentity_6.1]) (by linarith [hIooIdentity_6.2])
  have hiso : ∀ T ∈ closedBall (β t) ρ₀, T ≠ β t → ((u 0).F T).Separable ∧ (orderEqLeadingCoeff (u 0).2).eval T ≠ 0 := by
    intro T hT hTB
    refine jInvInProof_2 T ?_ hTB
    have hreImpl : |T.re - (β t).re| ≤ ρ₀ := by
      have := Complex.abs_re_le_norm (T - β t)
      rw [mem_closedBall, dist_eq_norm] at hT
      simpa using this.trans hT
    rw [abs_le] at hreImpl
    constructor <;> linarith [min_le_left ((β t).re - a t) (a (t + 1) - (β t).re),
      min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]
  set O : Set ℂ := {T | T.re ∈ Ioo (a t) (a (t + 1))} with latticeInProof_22
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨ρ, hρ, C, hC, -, hbound⟩ :=
    WeierstrassCurveCondition.valuationConditionEqNorm nestedInProof_2 mvPolynomialInProof_64 u (β t) b hk hu hframe ρ₀ hOneBound_25 hiso O hO hIooIdentity_6
  set h' : ℝ := (β t).im + 1 with algebraMapInProof_191
  have hh' : (β t).im < h' := by linarith
  have hroots := ProdCongrProdUnivGetElemTheory.lawsConditionEqCol nestedInProof Q u L a β t hu hCutEqMin h' hh'
  have hA : a t ≤ a (t + 1) := hCutEqMin.1.monotone (Nat.le_succ t)
  have hadm : IntegralIdentityLogCondition (u 0) (a t) (a (t + 1)) h' := by
    refine ⟨hA, fun y => ⟨(jInvInProof_2 _ ⟨le_rfl, hA⟩ ?_).1, (jInvInProof_2 _ ⟨hA, le_rfl⟩ ?_).1⟩, fun x hx =>
      (jInvInProof_2 _ hx ?_).1⟩
    · intro h; have := congrArg Complex.re h; simp at this; linarith [hIooIdentity_6.1]
    · intro h; have := congrArg Complex.re h; simp at this; linarith [hIooIdentity_6.2]
    · intro h; have := congrArg Complex.im h; simp at this; linarith
  have hPowIdentity_9 := hu.eventually (nestedInProof_10 k (d + 2) Q.S (u 0) (a t) (a (t + 1)) h' hk hadm).2.2
  obtain ⟨χ, -, -, hfr⟩ := hframe
  have hSelfOfNhdsIdentity := hfr.self_of_nhds
  have hb₀ : ∀ z ∈ (u 0).aevalEqAlgebraMap univ, ContinuousAt (fun z => b (0, z)) z := fun z hz =>
    (hSelfOfNhdsIdentity.1 z hz).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  refine ⟨1 / C, by positivity, ?_⟩
  refine EventuallyAtBotNotNeIffTheory.cLeNorm nestedInProof_2 infinityInProof_2 Q.S (u 0) (a t) (a (t + 1)) (β t) (fun z => b (0, z)) hk
    hIooIdentity_6 (fun T hT hTB => (jInvInProof_2 T hT hTB).1) hb₀ h' hh' (1 / C) ρ hρ ?_
  intro x y hx hxB hxy j j' hnot
  have hIooSubsetIccSelfIdentity : ∀ y', CoeffEvalCondition (u 0) x y' := fun y' => (jInvInProof_2 ⟨x, y'⟩ (Ioo_subset_Icc_self hx)
    (fun h => hxB (by rw [← h]))).1
  obtain ⟨-, hcont, valuationAlgebraMap_5⟩ := Q.S.line (u 0) x y hIooSubsetIccSelfIdentity
  have hTendstoEqProdMkNhds : Tendsto (fun s => (u s, x)) (𝓝 0) (𝓝 (u 0, x)) := hu.prodMk_nhds tendsto_const_nhds
  have hSmulEqBy : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ y', CoeffEvalCondition (u s) x y' := hTendstoEqProdMkNhds.eventually valuationAlgebraMap_5
  have hY : ∀ i, Tendsto (fun s => Q.S.Y i (u s, x, y)) (𝓝 0) (𝓝 (Q.S.Y i (u 0, x, y))) := fun i =>
    (hcont i).tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
  have isIrreducibleOfMemIntersection : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (u 0, x, y)) ∈ (u 0).aevalEqAlgebraMap univ := by
    intro i
    have hi := (Q.S.line (u 0) x y hIooSubsetIccSelfIdentity).1.mapsTo (mem_univ i)
    rw [mem_rootSet] at hi
    exact ⟨mem_univ _, hIooSubsetIccSelfIdentity y, by simpa [IsRoot, aeval_def] using hi.2⟩
  have hlim : Tendsto (fun s => C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) - b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖)
      (𝓝 0) (𝓝 (C * ‖b (0, (⟨x, y⟩, Q.S.Y j' (u 0, x, y))) - b (0, (⟨x, y⟩, Q.S.Y j (u 0, x, y)))‖)) := by
    have hb : ∀ i, Tendsto (fun s => b (s, (⟨x, y⟩, Q.S.Y i (u s, x, y)))) (𝓝 0)
        (𝓝 (b (0, (⟨x, y⟩, Q.S.Y i (u 0, x, y))))) := fun i =>
      (hSelfOfNhdsIdentity.1 _ (isIrreducibleOfMemIntersection i)).continuousAt.tendsto.comp
        (tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hY i)))
    exact ((hb j').sub (hb j)).norm.const_mul C
  have hBallIdentity_9 : ∃ᶠ s in 𝓝 (0 : ℂ), C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) -
      b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖ ∈ Ici 1 := by
    refine (evalIdentity_510.and_eventually (hbound.and (hroots.and (hPowIdentity_9.and hSmulEqBy)))).mono ?_
    rintro s ⟨⟨w, col, hw, hcol, hColMembership⟩, hbdImpl, hat, ⟨hadm', hM⟩, hreg⟩
    rw [← hw] at hbdImpl hadm' hM hreg ⊢
    obtain ⟨e, he₁, he₂⟩ := SameCyclePowRightSameCycleTheory.sameCycleIdentity orderFilter infinityInProof Q w L a col t h' hCutEqMin.1 hcol hColMembership
      (hat w col hw hcol) hadm' j
    have hmem : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (w.1, x, y)) ∈ w.1.aevalEqAlgebraMap (ball (β t) ρ) := by
      intro i
      have hi := (Q.S.line w.1 x y hreg).1.mapsTo (mem_univ i)
      rw [mem_rootSet] at hi
      exact ⟨hxy, hreg y, by simpa [IsRoot, aeval_def] using hi.2⟩
    have hej := he₂ x hx hreg y j
    have hInrIdentity_36 := he₂ x hx hreg y j'
    rw [hM] at hej hInrIdentity_36
    simp only [Equiv.Perm.SameCycle.refl, ite_true] at hej
    simp only [hnot, ite_false] at hInrIdentity_36
    have := hbdImpl e w.2 he₁ _ (hmem j) _ (hmem j') rfl
    rw [hej, hInrIdentity_36] at this
    simpa using this
  have h1 := isClosed_Ici.mem_of_frequently_of_tendsto hBallIdentity_9 hlim
  rw [mem_Ici] at h1
  rw [div_le_iff₀ hC]
  linarith [h1]

end Arithmetic.MilnorWood.RootMonodromy
