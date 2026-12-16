module

public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity

@[expose] public section

noncomputable section
namespace ArtinLSeries.SubTranscendentalCondition.SigmaMkApplyUnivSigmaUnivTheory
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {K : Set X}

theorem spanIdentity_89 (h : SmulBoxMatrixInfixlData K) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] (u : (Σ b, σ b) → X) (hu : ∀ k, u k ∈ K) :
    boxSum Finset.univ u = boxSum Finset.univ fun b => boxSum Finset.univ fun α => u ⟨b, α⟩ := by
  have key : ∀ t : Finset β, boxSum (t.sigma fun _ => Finset.univ) u =
      boxSum t fun b => boxSum Finset.univ fun α => u ⟨b, α⟩ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have he : (∅ : Finset β).sigma (fun b => (Finset.univ : Finset (σ b))) = ∅ := by ext x; simp
      rw [he, spanEqZero_8, spanEqZero_8]
    | @insert b t hb ih =>
      have hsplit : (insert b t).sigma (fun _ => (Finset.univ : Finset (σ _))) =
          (Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b) ∪
            t.sigma fun _ => Finset.univ := by
        ext ⟨a, α⟩
        simp only [Finset.mem_union, Finset.mem_sigma, Finset.mem_insert, Finset.mem_univ, and_true,
          Finset.mem_map, Function.Embedding.sigmaMk_apply, true_and]
        constructor
        · rintro (rfl | ha)
          · exact Or.inl ⟨α, rfl⟩
          · exact Or.inr ha
        · rintro (⟨x, hx⟩ | ha)
          · exact Or.inl (congrArg Sigma.fst hx).symm
          · exact Or.inr ha
      have hd : Disjoint ((Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b))
          (t.sigma fun _ => Finset.univ) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, α⟩ h1 h2
        obtain ⟨x, -, hx⟩ := Finset.mem_map.mp h1
        have hab : b = a := congrArg Sigma.fst hx
        rw [Finset.mem_sigma] at h2
        exact hb (hab ▸ h2.1)
      rw [hsplit, spanIdentity_58 h hd (fun k _ => hu k), ih,
        spanIdentity_68 h _ _ (fun k _ => hu k),
        spanIdentity_4 h hb (fun j _ => spanMemK h _ fun α _ => hu ⟨j, α⟩)]
      rfl
  rw [← key Finset.univ, Finset.univ_sigma_univ]

end ArtinLSeries.SubTranscendentalCondition.SigmaMkApplyUnivSigmaUnivTheory
