import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.IsComplex
import P.ClassFieldTheory.ArtinReciprocity.IsCoprimeIffTop2
import P.ClassFieldTheory.ArtinReciprocity.SubgroupEqTop

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem isCoprimeIffTop_4 (hH : NumberFieldDifferentiableCondition) (h₁ : NumberFieldIsGaloisCondition_5)
    (h₂ : NumberFieldIsGaloisCondition_10) {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] [IsGalois E L] (ψ : Gal(L/E) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (hQ2Impl : 2 < Q) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ Q)
    (galInProof_11 : ∀ g : Gal(L/E), g • ζ = ζ → g = 1) :
    ∃ m₀ : Ideal (𝓞 E), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 E), p.IsMaximal → (m₀ ≤ p ↔ IdealIsMaximalCondition E L p)) ∧
      ∀ m : Ideal (𝓞 E), m ≠ ⊥ → m ≤ m₀ → m ≤ Ideal.span {(Q : 𝓞 E)} →
        ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I m →
          (uniqueFactorizationMonoidInProof_2 E L ψ I = 1 ↔ IdealIsCoprimeCondition E L m I ⊤) := by
  have hab : ∀ a b : Gal(L/E), a * b = b * a := fun a b =>
    hψ (by rw [map_mul, map_mul, mul_comm])
  have hc : IsCyclic Gal(L/E) := isCyclicInProof ψ hψ
  obtain ⟨m₀, hm₀, hsupp, hIdxEqInr⟩ := h₁ E L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm hFindEqFindMin hMLeIntermediateField
  have hidx : cardQuotInProof E L m = Module.finrank E L :=
    le_antisymm (h₂ E L m hm) (hIdxEqInr m hm hFindEqFindMin)
  have idealInProof_71 : ∀ p : Ideal (𝓞 E), p.IsMaximal → IdealIsMaximalCondition E L p → m ≤ p :=
    fun p hp hr => hFindEqFindMin.trans ((hsupp p hp).2 hr)
  have hsurj := subgroupEqTop h₁ hc m hm
  have hallImpl : ∀ v : {v : InfinitePlace E // v.IsReal}, v ∈ infinitePlaceIsReal_2 E L := by
    intro v
    obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) (k := E) v.1
    simp only [infinitePlaceIsReal_2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hw, isComplexInProof hQ2Impl hζ w⟩
  have hIsLocalRingEqBy_2 : ∀ c : 𝓞 E, EmbeddingOfIsRealCondition E L m c → uniqueFactorizationMonoidInProof_2 E L ψ (Ideal.span {c}) = 1 := by
    rintro c ⟨hc0, hc1, hcpos⟩
    have hBoundedDegreeIdentity_3 : c - 1 ∈ Ideal.span {(Q : 𝓞 E)} := hMLeIntermediateField hc1
    have hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (c : E) :=
      fun w hw => hcpos ⟨w, hw⟩ (hallImpl ⟨w, hw⟩)
    have hmodImpl := idealEqOne_3 hc0 hBoundedDegreeIdentity_3 hpos
    have hcop : IsCoprime (Ideal.span {c}) (Ideal.span {(Q : 𝓞 E)}) := by
      rw [Ideal.isCoprime_iff_add, Ideal.one_eq_top, Ideal.eq_top_iff_one]
      have h1 : (1 : 𝓞 E) = c + -(c - 1) := by ring
      rw [h1]
      exact Submodule.add_mem_sup (Ideal.subset_span rfl) (neg_mem hBoundedDegreeIdentity_3)
    have hspanImpl : Ideal.span {c} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨g, hg1, hg2⟩ := idealIdentity_59 ψ hQ hζ.pow_eq_one hspanImpl hcop
    have hN : Ideal.absNorm (Ideal.span {c}) % Q = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (Ideal.absNorm (Ideal.span {c})) 1 Q).1
        (by simpa using hmodImpl)
      unfold Nat.ModEq at h
      rw [h]
      exact Nat.mod_eq_of_lt (by omega)
    have hpowImpl : ζ ^ Ideal.absNorm (Ideal.span {c}) = ζ := by
      calc ζ ^ Ideal.absNorm (Ideal.span {c})
          = ζ ^ (Q * (Ideal.absNorm (Ideal.span {c}) / Q) +
              Ideal.absNorm (Ideal.span {c}) % Q) := by rw [Nat.div_add_mod]
        _ = ζ := by rw [hN, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, pow_one]
    have hg : g = 1 := galInProof_11 g (hg2.trans hpowImpl)
    rw [hg1, hg, map_one, Units.val_one]
  refine isCoprimeIffTop_3 ψ hψ hm idealInProof_71 hidx hsurj ?_
  intro I hI hIm hrel
  obtain ⟨a, b, A, B, ha, hb, hA, hB, isCoprimeAlgebraMap_2, hMatrixBound_2, heq⟩ := hrel
  rw [Ideal.mul_top] at heq
  have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
  have hsbImpl : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
  have hnA : Ideal.relNorm (𝓞 E) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have hnB : Ideal.relNorm (𝓞 E) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have key := congrArg (uniqueFactorizationMonoidInProof_2 E L ψ) heq
  rw [mulIdentity_87 ψ (mul_ne_zero hsa hnA) hI, mulIdentity_87 ψ hsa hnA,
    mulIdentity_87 ψ hsbImpl hnB, hIsLocalRingEqBy_2 a ha, hIsLocalRingEqBy_2 b hb, idealEqOne hab ψ idealInProof_71 hA isCoprimeAlgebraMap_2,
    idealEqOne hab ψ idealInProof_71 hB hMatrixBound_2] at key
  simpa using key

end

end ArtinReciprocity

end DeductionImpl
