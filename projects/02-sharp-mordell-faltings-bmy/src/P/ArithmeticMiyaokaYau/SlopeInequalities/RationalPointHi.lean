import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace rationalPointHi

variable {F K : Type} [Field F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] {n : ℕ}
  (C : ComputableIrreducibleCondition F K n)

theorem matrixZModEqZMod (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) (a : AlgebraicClosureCarrier) (φ : K) : C.ρ γ (a • φ) = γ a • C.ρ γ φ := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.heightConjectureIffRoot]

theorem rationalPointSmul {φ : K} (z : F) (h : C.RationalPointInProof F φ) : C.RationalPointInProof F (up z • φ) := by
  intro γ hγ
  rw [matrixZModEqZMod, hγ, h γ hγ]

theorem rationalPoint_7 {a b : K} (ha : C.RationalPointInProof F a) (hb : C.RationalPointInProof F b) : C.RationalPointInProof F (a * b) := by
  intro γ hγ
  rw [map_mul, ha γ hγ, hb γ hγ]

theorem rationalPoint_9 {a b : K} (ha : C.RationalPointInProof F a) (hb : C.RationalPointInProof F b) : C.RationalPointInProof F (a - b) := by
  intro γ hγ
  rw [map_sub, ha γ hγ, hb γ hγ]

theorem rationalPointMembership {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, C.RationalPointInProof F (f i)) :
    C.RationalPointInProof F (∑ i ∈ s, f i) := by
  intro γ hγ
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi γ hγ

theorem oneBound_443 [NumberField F] {v : AbsoluteValue AlgebraicClosureCarrier ℝ} {l : FinitePlace F} (hvImpl : HermiteCondition v l)
    {a : F} (ha : l a ≤ 1) : v (up a) ≤ 1 := by
  obtain ⟨-, t, ht, hvt⟩ := hvImpl
  rw [hvt]
  exact Real.rpow_le_one (by positivity) ha ht.le

end rationalPointHi

theorem rationalPointHi : ArithmeticCondition_231 := by
  intro hP hR F K _ _ _ _ _ _ n C X g ν n₀ n₁ G q v l hx hvImpl hG η hη
  obtain ⟨hD, -, hind⟩ := hR F K n C
  obtain ⟨⟨m, c, p, hp, rfl⟩, hLe_52⟩ := hη
  have hw : ∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.RationalPointInProof F (G w j) := hG
  have arithmeticCondition_166 : ∀ i, C.RationalPointInProof F (p i) := by
    intro i
    obtain ⟨i', hi'⟩ := (hp i).1
    rw [← hi']
    exact hw 2 (by simp [toNNRealIdentity]) i'
  have hEvalGt : ∀ j, C.RationalPointInProof F (G (2 * n₀ + n₁ - 1) j) := hw _ (by simp [toNNRealIdentity])
  have h2 := hLe_52
  choose M d φ hφ hsum using h2
  have hAevalIdentity_49 : ∀ j k, C.RationalPointInProof F (φ j k) := by
    intro j k
    rcases (hφ j k).1 with ((⟨i, i', l', h⟩ | ⟨i, l', -, h⟩) | ⟨i, h⟩) <;>
      first | rw [h] | rw [← h]
    · have h0 := hw n₀ (by simp [toNNRealIdentity])
      have hD' : ∀ a, C.RationalPointInProof F a → C.RationalPointInProof F (X.D a) := fun a ha γ hγ => by
        rw [hD X hx γ a, ha γ hγ]
      exact rationalPointHi.rationalPoint_7 C (rationalPointHi.rationalPoint_9 C
        (rationalPointHi.rationalPoint_7 C (h0 i) (hD' _ (h0 i')))
        (rationalPointHi.rationalPoint_7 C (h0 i') (hD' _ (h0 i)))) (hw n₁ (by simp [toNNRealIdentity]) l')
    · exact rationalPointHi.rationalPoint_7 C (hw 2 (by simp [toNNRealIdentity]) i) (hEvalGt l')
    · exact rationalPointHi.rationalPointSmul C q (hw _ (by simp [toNNRealIdentity]) i)
  let x : (Fin m ⊕ Σ j : Fin (dim g (2 * n₀ + n₁ - 1)), Fin (M j)) → AlgebraicClosureCarrier :=
    Sum.elim c fun matrixIdentityEqToP => d matrixIdentityEqToP.1 matrixIdentityEqToP.2
  have hx1 : ∀ i, v (x i) ≤ 1 := by
    rintro (i | ⟨j, k⟩)
    · exact (hp i).2
    · exact (hφ j k).2
  obtain ⟨N, β, z, hβ, hbdImpl, hxs⟩ := hP.flat F v l hvImpl _ x hx1
  have hupImpl : ∀ r i, v (up (z r i)) ≤ 1 := fun r i => rationalPointHi.oneBound_443 hvImpl ((hbdImpl r).2 i)
  let η' : Fin N → K := fun r => ∑ i, up (z r (.inl i)) • p i
  let χ : Fin N → Fin (dim g (2 * n₀ + n₁ - 1)) → K := fun r j =>
    ∑ k, up (z r (.inr ⟨j, k⟩)) • φ j k
  have hSumEqDivLeIff : ∀ r, C.RationalPointInProof F (η' r) := fun r =>
    rationalPointHi.rationalPointMembership C _ _ fun i _ => rationalPointHi.rationalPointSmul C _ (arithmeticCondition_166 i)
  have hRationalPointIdentity_2 : ∀ r j, C.RationalPointInProof F (χ r j) := fun r j =>
    rationalPointHi.rationalPointMembership C _ _ fun k _ => rationalPointHi.rationalPointSmul C _ (hAevalIdentity_49 j k)
  have hAevalIdentity_40 : ∑ i, c i • p i = ∑ r, β r • η' r := by
    have hc : ∀ i, c i = ∑ r, β r * up (z r (.inl i)) := fun i => hxs (.inl i)
    simp only [η', Finset.smul_sum, smul_smul, hc, Finset.sum_smul]
    exact Finset.sum_comm
  have hNormEqCard : ∀ j, (∑ i, c i • p i) * G (2 * n₀ + n₁ - 1) j = ∑ r, β r • χ r j := by
    intro j
    have hd : ∀ k, d j k = ∑ r, β r * up (z r (.inr ⟨j, k⟩)) := fun k => hxs (.inr ⟨j, k⟩)
    rw [hsum j]
    simp only [χ, Finset.smul_sum, smul_smul, hd, Finset.sum_smul]
    exact Finset.sum_comm
  have hzeroImpl : ∀ j r, η' r * G (2 * n₀ + n₁ - 1) j = χ r j := by
    intro j
    have h0 : ∑ r, β r • (η' r * G (2 * n₀ + n₁ - 1) j - χ r j) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← hNormEqCard j, hAevalIdentity_40, Finset.sum_mul, smul_mul_assoc]
      exact sub_self _
    intro r
    exact sub_eq_zero.mp (hind N β _ hβ (fun r => rationalPointHi.rationalPoint_9 C
      (rationalPointHi.rationalPoint_7 C (hSumEqDivLeIff r) (hEvalGt j)) (hRationalPointIdentity_2 r j)) h0 r)
  refine ⟨N, β, η', fun r => ⟨⟨⟨⟨m, _, p, fun i => ⟨(hp i).1, hupImpl r (.inl i)⟩, rfl⟩, fun j => ?_⟩,
    hSumEqDivLeIff r⟩, (hbdImpl r).1⟩, hAevalIdentity_40⟩
  exact ⟨M j, _, φ j, fun k => ⟨(hφ j k).1, hupImpl r (.inr ⟨j, k⟩)⟩, hzeroImpl j r⟩

end Arithmetic.Parshin.PluricanonicalDegree
