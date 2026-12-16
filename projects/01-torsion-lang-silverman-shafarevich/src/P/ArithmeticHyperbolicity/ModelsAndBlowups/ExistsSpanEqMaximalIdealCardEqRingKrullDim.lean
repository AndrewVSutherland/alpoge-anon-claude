import P.ArithmeticHyperbolicity.ModelsAndBlowups.ExistsPowMulMemOfMemMap

noncomputable section

open Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_span_eq_maximalIdeal_card_eq_ringKrullDim {Y : Model k K} (Jb : ∀ b, Ideal (Y.chartImpl b)) {R e : ℕ} (g : Fin R → K)
    (a : ∀ b, Fin R → Y.chartImpl b) (ha : ∀ b l, (a b l : K) = g l / Y.x b ^ e)
    (hJImpl : ∀ b, Jb b = Ideal.span (Set.range (a b))) (hNeInProof : ∃ l, g l ≠ 0) :
    ∃ G : FlatComapBoundMemSpanData Y, ∀ b, Jb b = Ideal.span (Set.range (G.a b)) := by
  classical
  set S : Finset (Fin R) := Finset.univ.filter (fun l => g l ≠ 0) with hS
  have hSneImpl : S.Nonempty := by
    obtain ⟨l, hl⟩ := hNeInProof
    exact ⟨l, by simp [hS, hl]⟩
  obtain ⟨R', hR'⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hSneImpl)
  set f := S.orderEmbOfFin hR' with hf
  have hfSImpl : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem hR' i
  have hfg : ∀ i, g (f i) ≠ 0 := fun i => by
    have := hfSImpl i
    simpa [hS] using this
  refine ⟨⟨R', e, fun i => g (f i), hfg, fun b i => a b (f i), fun b i => ha b (f i)⟩,
    fun b => ?_⟩
  rw [hJImpl b]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : g l = 0
    · have h0 : a b l = 0 := by
        apply Subtype.ext
        rw [ha b l, hl, zero_div]
        rfl
      rw [h0]
      exact Ideal.zero_mem _
    · have hLogBound_44 : l ∈ Set.range f := by
        rw [hf, Finset.range_orderEmbOfFin]
        simp [hS, hl]
      obtain ⟨i, rfl⟩ := hLogBound_44
      exact Ideal.subset_span ⟨i, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨f i, rfl⟩

end Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory
