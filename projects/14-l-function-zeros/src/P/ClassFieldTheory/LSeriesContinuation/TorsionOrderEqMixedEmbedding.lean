import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.EmbeddingOfIsRealExp
import P.ClassFieldTheory.LSeriesContinuation.IsRealInfinitePlace

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private abbrev mixedEmbeddingFundamentalCone_2 (S : FractionalIdeal (𝓞 K)⁰ K) :=
  {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}

private abbrev fundamentalConeInProof (S : FractionalIdeal (𝓞 K)⁰ K) := {b : K // b ∈ S ∧ b ≠ 0}

omit [NumberField K] in
private theorem mulMemS_2 (S : FractionalIdeal (𝓞 K)⁰ K) (ε : (𝓞 K)ˣ) {a : K} (ha : a ∈ S) :
    (ε : K) * a ∈ S := by
  have h := (S : Submodule (𝓞 K) K).smul_mem (ε : 𝓞 K) ha
  rwa [Algebra.smul_def] at h

omit [NumberField K] in
private theorem mixedEmbeddingIdentity_4 (u : (𝓞 K)ˣ) (x : K) :
    u • mixedEmbedding K x = mixedEmbedding K ((u : K) * x) := by
  rw [mixedEmbedding.unitSMul_smul, map_mul]

private theorem aNeZero_8 {a : K}
    (h : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) : a ≠ 0 := by
  intro h0
  subst h0
  exact (mixedEmbedding.fundamentalCone.norm_pos_of_mem h).ne' (by simp)

omit [NumberField K] in
private theorem mulEqA_9 {a0 a : K} {ε ε0 : (𝓞 K)ˣ} (h : (ε0 : K) * a0 = ε * a) :
    ((ε⁻¹ * ε0 : (𝓞 K)ˣ) : K) * a0 = a := by
  rw [NumberField.Units.coe_mul, mul_assoc, h, ← mul_assoc, ← NumberField.Units.coe_mul,
    inv_mul_cancel, NumberField.Units.coe_one, one_mul]

omit [NumberField K] in
private theorem mulIdentity_1565 (a0 : K) (ε0 ζ : (𝓞 K)ˣ) :
    ((ε0 * ζ⁻¹ : (𝓞 K)ˣ) : K) * ((ζ : K) * a0) = ε0 * a0 := by
  rw [NumberField.Units.coe_mul, mul_assoc, ← mul_assoc (((ζ⁻¹ : (𝓞 K)ˣ)) : K),
    ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one, one_mul]

private theorem mulMemTorsion {a0 a : K}
    (ha0 : mixedEmbedding K a0 ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) {ε ε0 : (𝓞 K)ˣ}
    (h : (ε0 : K) * a0 = ε * a) : ε⁻¹ * ε0 ∈ torsion K := by
  rw [← mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion ha0, mixedEmbeddingIdentity_4,
    mulEqA_9 h]
  exact ha

private theorem mulEqB_2 (S : FractionalIdeal (𝓞 K)⁰ K) (b : fundamentalConeInProof S) :
    ∃ p : mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ, ((p.2 : K) * p.1) = b := by
  obtain ⟨hbSImpl, hb0Impl⟩ := b.2
  have hn : mixedEmbedding.norm (mixedEmbedding K (b : K)) ≠ 0 := by
    rw [Ne, mixedEmbedding.norm_eq_zero_iff' ⟨(b : K), rfl⟩, map_eq_zero]
    exact hb0Impl
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hn
  rw [mixedEmbeddingIdentity_4] at hu
  refine ⟨(⟨(u : K) * b, mulMemS_2 S u hbSImpl, hu⟩, u⁻¹), ?_⟩
  change ((u⁻¹ : (𝓞 K)ˣ) : K) * ((u : K) * b) = b
  rw [← mul_assoc, ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one,
    one_mul]

private def mulNeZeroNumberField (S : FractionalIdeal (𝓞 K)⁰ K) (p : mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ) : fundamentalConeInProof S :=
  ⟨(p.2 : K) * p.1, mulMemS_2 S p.2 p.1.2.1,
    mul_ne_zero (NumberField.Units.coe_ne_zero _) (aNeZero_8 p.1.2.2)⟩

private def abcStatementPair (S : FractionalIdeal (𝓞 K)⁰ K) (g : fundamentalConeInProof S → mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) (p : mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ) :
    fundamentalConeInProof S × torsion K :=
  (mulNeZeroNumberField S p, ⟨p.2⁻¹ * (g (mulNeZeroNumberField S p)).2,
    mulMemTorsion (g (mulNeZeroNumberField S p)).1.2.2 p.1.2.2 (hg (mulNeZeroNumberField S p))⟩)

private def bombieriLangHeightsAbcStatement (S : FractionalIdeal (𝓞 K)⁰ K) (g : fundamentalConeInProof S → mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ)
    (q : fundamentalConeInProof S × torsion K) : mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ :=
  (⟨((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1, mulMemS_2 S _ (g q.1).1.2.1, by
      rw [← mixedEmbeddingIdentity_4]
      exact mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem (g q.1).1.2.2 q.2.2⟩,
    (g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹)

omit [NumberField K] in
private theorem mulIdentity_895 (ε ε0 : (𝓞 K)ˣ) : ε0 * (ε⁻¹ * ε0)⁻¹ = ε := by group

omit [NumberField K] in
private theorem mulIdentity_1157 (ζ ε0 : (𝓞 K)ˣ) : (ε0 * ζ⁻¹)⁻¹ * ε0 = ζ := by group

private def latticeInProof_2 (S : FractionalIdeal (𝓞 K)⁰ K) (g : fundamentalConeInProof S → mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) : mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ ≃ fundamentalConeInProof S × torsion K where
  toFun := abcStatementPair S g hg
  invFun := bombieriLangHeightsAbcStatement S g
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact mulEqA_9 (hg (mulNeZeroNumberField S p))
    · exact mulIdentity_895 p.2 (g (mulNeZeroNumberField S p)).2
  right_inv q := by
    have h1 : mulNeZeroNumberField S (bombieriLangHeightsAbcStatement S g q) = q.1 := by
      apply Subtype.ext
      change (((g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹ : (𝓞 K)ˣ) : K) * (((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1) = q.1
      rw [mulIdentity_1565, hg]
    refine Prod.ext h1 (Subtype.ext ?_)
    change (bombieriLangHeightsAbcStatement S g q).2⁻¹ * (g (mulNeZeroNumberField S (bombieriLangHeightsAbcStatement S g q))).2 = (q.2 : (𝓞 K)ˣ)
    rw [h1]
    exact mulIdentity_1157 _ _

theorem torsionOrderEqMixedEmbedding (S : FractionalIdeal (𝓞 K)⁰ K) (F : K → ENNReal) :
    ((torsionOrder K : ℕ) : ENNReal) * ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, F b =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∑' ε : (𝓞 K)ˣ, F ((ε : K) * a) := by
  classical
  choose g hg using mulEqB_2 S
  have : Fintype (torsion K) := Fintype.ofFinite _
  have hinImpl : ∀ b : fundamentalConeInProof S, ∑' _ : torsion K, F (b : K) = ((torsionOrder K : ℕ) : ENNReal) * F b := by
    intro b
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, torsionOrder,
      Nat.card_eq_fintype_card]
  calc ((torsionOrder K : ℕ) : ENNReal) * ∑' b : fundamentalConeInProof S, F b
      = ∑' b : fundamentalConeInProof S, ∑' _ : torsion K, F (b : K) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => (hinImpl b).symm
    _ = ∑' q : fundamentalConeInProof S × torsion K, F (q.1 : K) :=
        (ENNReal.tsum_prod' (f := fun q : fundamentalConeInProof S × torsion K => F (q.1 : K))).symm
    _ = ∑' p : mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ, F ((p.2 : K) * p.1) :=
        ((latticeInProof_2 S g hg).tsum_eq (fun q : fundamentalConeInProof S × torsion K => F (q.1 : K))).symm
    _ = _ := ENNReal.tsum_prod' (f := fun p : mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ => F ((p.2 : K) * p.1))

end LSeriesContinuation

end DeductionImpl
