import P.MilnorWoodMethod.RootMonodromy.Curves

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open RootMonodromy

private lemma cBound_25 {a : ℕ → ℝ} (ha : StrictMono a) {x x' : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x' ∈ Ioo (a c') (a (c' + 1))) (h : x ≤ x') : c ≤ c' := by
  by_contra hc
  have : a (c' + 1) ≤ a c := ha.monotone (by omega)
  linarith [hx.1, hx'.2]

private lemma cIdentity_46 {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x ∈ Ioo (a c') (a (c' + 1))) : c = c' :=
  le_antisymm (cBound_25 ha hx hx' le_rfl) (cBound_25 ha hx' hx le_rfl)

private lemma tendstoLeExp {D L : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) (y : Fin D → ℂ)
    (hy : Monotone fun p => (y p).re) (h : ∀ p, ∃ t < L, (y p).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ col, MonotoneColCondition y L a col := by
  choose col hcol hmem using h
  exact ⟨col, fun p q hpq => cBound_25 ha (hmem p) (hmem q) (hy hpq), fun p => ⟨hcol p, hmem p⟩⟩

private lemma colIdentity_16 {D : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) {y : Fin D → ℂ} {col col' : Fin D → ℕ}
    (h : ∀ p, (y p).re ∈ Ioo (a (col p)) (a (col p + 1))) (h' : ∀ p, (y p).re ∈ Ioo (a (col' p)) (a (col' p + 1))) :
    col = col' :=
  funext fun p => cIdentity_46 ha (h p) (h' p)

private lemma monotoneGt_5 {D : ℕ} (R : LamCountableCondition D) (b : SubmoduleColIdentityCondition D) : Monotone fun p => (R.y b p).re := by
  intro p q hpq
  rcases hpq.lt_or_eq with h | h
  · have := R.sorted b h
    rcases Prod.Lex.lt_iff.1 this with h₁ | ⟨h₁, -⟩
    · exact h₁.le
    · exact h₁.le
  · rw [h]

theorem hcountInProof : CurvesCondition_9 := by
  intro fieldEqCorollaries k d n Q u₀ L a β hCutEqMin
  obtain ⟨hCol_8, hptImpl⟩ := hCutEqMin
  obtain ⟨ha, hβ, -⟩ := id hCol_8
  choose tm htm hMulBound_34 using hptImpl
  obtain ⟨-, O₁, withBoundary_2, hcountImpl⟩ := fieldEqCorollaries.nestedInProof_6 k d Q.toSchemeBranchSmoothCurveIntegralData u₀.1 L a β hCol_8
  set O₂ : Set (TopologicalSpaceCarrier k (d + 2) n) := ⋂ i, (fun w : TopologicalSpaceCarrier k (d + 2) n => (w.2 i).1.re) ⁻¹'
    Ioo (a (tm i)) (a (tm i + 1))
  have hIsOpenEqIsOpenIInterOfFinite : IsOpen O₂ := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have minimalPeriodInProof : u₀ ∈ O₂ := mem_iInter.2 fun i => by
    rw [mem_preimage, hMulBound_34 i]; exact hβ _ (htm i)
  refine ⟨Prod.fst ⁻¹' O₁ ∩ O₂, inter_mem (continuous_fst.continuousAt.preimage_mem_nhds withBoundary_2)
    (hIsOpenEqIsOpenIInterOfFinite.mem_nhds minimalPeriodInProof), fun u hu => ?_⟩
  obtain ⟨hHcount_3, ⟨-, hHcount_2⟩, hc₀⟩ := hcountImpl u.aevalEqAlgebraMap hu.1
  have hmarkImpl : ∀ i, (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a (tm i)) (a (tm i + 1)) := fun i => by
    rw [(Q.point u i).1]; exact mem_iInter.1 hu.2 i
  refine ⟨tendstoLeExp ha _ (monotoneGt_5 _ _) fun p => ?_, fun col ⟨hmono, hcol⟩ => ?_⟩
  · by_cases hp : p ∈ range (Q.j u)
    · obtain ⟨i, rfl⟩ := hp
      refine ⟨hHcount_3 i, (hHcount_2 i).1, ?_⟩
      rw [Q.branch]; exact (hHcount_2 i).2
    · obtain ⟨i, rfl⟩ := (Q.cover u p).1 hp
      exact ⟨tm i, htm i, hmarkImpl i⟩
  have hj : LawsCondition Q.R u.aevalEqAlgebraMap L a (col ∘ Q.j u) :=
    ⟨hmono.comp (Q.j u).monotone, fun i => ⟨(hcol _).1, by
      have := (hcol (Q.j u i)).2; rwa [Q.branch] at this⟩⟩
  have heq : col ∘ Q.j u = hHcount_3 := colIdentity_16 ha (fun i => hj.2 i |>.2) fun i => (hHcount_2 i).2
  refine ⟨hj, fun i => ?_, fun t ht => ?_⟩
  · rw [cIdentity_46 ha (hcol _).2 (hmarkImpl i)]; exact (hMulBound_34 i).symm
  · have := (hc₀ t ht).2.2
    rw [this]
    simp only [← heq, Function.comp_apply]

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
