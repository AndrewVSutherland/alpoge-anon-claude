import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.Box

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val NumberField
open scoped Classical NNReal

theorem oddBound (hN : OddGenusConditionCondition) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, GenusDimCondition g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  obtain ⟨S, M, P, h3, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  refine ⟨S, M, P, h3, h4.trans ?_⟩
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem coreCast : CoreCondition_3 := by
  intro hN hL hS hF g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := oddBound hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have onePointData := fun (m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (onePointData m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C hToNatIdentity
  obtain ⟨L, X, s, b, e, hX, hValuationIdentity_2⟩ := hSt F K C hToNatIdentity
  have sinInProof_4 : AtTopMeasureCondition X s 1 ((N + 1) ^ 2) := (addGePow hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch sinInProof_4).1 hToNatIdentity hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch sinInProof_4).2 f hf
  refine ⟨X, s, b, e, V, hValuationIdentity_2, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T hZImpl => (hV.2 E T hZImpl).2.ge⟩, ?_⟩
  intro m hm r n' p u hu ε hε
  have key := Classical.choose_spec (onePointData m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV hValuationIdentity_2.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

end Arithmetic.Parshin.DataImpl
