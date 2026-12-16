import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ruleZeta

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

def ValuationCondition (G : Finset W) (P : W → Prop) (G' : Finset W) (S : Finset K) : Prop :=
  rootsInProof S ∧ ∀ (V : ValuationSubring K) (γ : V.ValueGroup) (w : W),
    w ∈ zModIff V γ (G' : Set W) ↔ P w ∧ w ∈ zModIff V (γ * logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V) (G : Set W)

variable [IsAlgClosed K]

theorem polynomialIdentity_2 (G : Finset W) (la : W →ₗ[K] K) :
    ∃ (G' : Finset W) (S : Finset K), ValuationCondition G (fun w => la w = 0) G' S := by
  by_cases h : ∀ g ∈ G, la g = 0
  · refine ⟨G, 1, oneMemOneOneNeZero, fun V γ w => ⟨fun hw => ⟨?_, ?_⟩, fun hw => ?_⟩⟩
    · have hle : Submodule.span K (G : Set W) ≤ LinearMap.ker la :=
        Submodule.span_le.mpr fun g hg => h g hg
      exact hle (yMemSubmodule_2 hw)
    · rwa [oneIdentity_71, mul_one]
    · rw [oneIdentity_71, mul_one] at hw
      exact hw.2
  simp only [not_forall] at h
  obtain ⟨g₁, hg₁, hNeInProof⟩ := h
  have hS : rootsInProof (G.image la) := ⟨la g₁, Finset.mem_image_of_mem _ hg₁, hNeInProof⟩
  refine ⟨(G ×ˢ G).image (fun p => la p.1 • p.2 - la p.2 • p.1), G.image la, hS,
    fun V γ w => ⟨fun hw => ⟨?_, ?_⟩, ?_⟩⟩
  · have hle : Submodule.span K
        (((G ×ˢ G).image (fun p : W × W => la p.1 • p.2 - la p.2 • p.1) : Finset W) : Set W) ≤
        LinearMap.ker la := by
      refine Submodule.span_le.mpr ?_
      intro z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
      obtain ⟨p, _, rfl⟩ := hz
      simp [mul_comm]
    exact hle (yMemSubmodule_2 hw)
  · refine mulBoundInProof_132 (fun z hz => ?_) hw
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product] at hz
    obtain ⟨p, ⟨h1, h2⟩, rfl⟩ := hz
    refine sub_mem (addSubgroupSubsetClosureMem (Finset.mem_coe.mpr h2) ?_) ?_
    · simpa using valuationBound_27 (K := K) hS V (Finset.mem_image_of_mem la h1)
    · refine addSubgroupSubsetClosureMem (Finset.mem_coe.mpr h1) ?_
      simpa using valuationBound_27 (K := K) hS V (Finset.mem_image_of_mem la h2)
  · rintro ⟨hla, hw⟩
    obtain ⟨c, hc, rfl⟩ := ringHomIffBind.mp hw
    obtain ⟨s, hs, constantZeroNumberField⟩ := valuationIdentity_27 (K := K) hS V
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hs
    replace constantZeroNumberField : V.valuation (la g₀) = logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (G.image la)) V := constantZeroNumberField
    have hz := valueNeZero_25 (isAlgClosedIsLocalRing K (G.image la)) V
    have h0 : la g₀ ≠ 0 := fun h0 => hz (by rw [← constantZeroNumberField, h0, map_zero])
    have hsum : ∑ g ∈ G, c g * la g = 0 := by simpa [map_sum] using hla
    have e : ∑ g ∈ G, c g • g = ∑ g ∈ G, (c g / la g₀) • (la g₀ • g - la g • g₀) := by
      simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, div_mul_cancel₀ _ h0,
        ← Finset.sum_smul]
      have h' : ∑ g ∈ G, c g / la g₀ * la g = 0 := by
        simp only [div_mul_eq_mul_div, ← Finset.sum_div, hsum, zero_div]
      rw [h', zero_smul, sub_zero]
    rw [e]
    refine sum_mem fun g hg => addSubgroupSubsetClosureMem ?_ ?_
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
      exact ⟨(g₀, g), ⟨hg₀, hg⟩, rfl⟩
    · rw [map_div₀, constantZeroNumberField, div_eq_mul_inv]
      calc V.valuation (c g) * (logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (G.image la)) V)⁻¹
          ≤ γ * logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (G.image la)) V * (logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (G.image la)) V)⁻¹ :=
            mul_le_mul' (hc g hg) le_rfl
        _ = γ := mul_inv_cancel_right₀ hz γ

theorem sumLePow_3 (G : Finset W) (l : List (W →ₗ[K] K)) :
    ∃ (G' : Finset W) (S : Finset K), ValuationCondition G (fun w => ∀ la ∈ l, la w = 0) G' S := by
  induction l with
  | nil => exact ⟨G, 1, oneMemOneOneNeZero, fun V γ w => by simp [oneIdentity_71 (K := K) (F := K)]⟩
  | cons la l ih =>
    obtain ⟨G₁, S₁, hS₁, h₁⟩ := ih
    obtain ⟨G₂, S₂, hS₂, h₂⟩ := polynomialIdentity_2 G₁ la
    refine ⟨G₂, S₂ * S₁, hS₂.mul hS₁, fun V γ w => ?_⟩
    rw [h₂, h₁, mulIdentity_151 hS₂ hS₁, mul_assoc]
    simp only [List.forall_mem_cons]
    tauto

end ruleZeta

theorem ruleZeta : ArithmeticAllDegreesFormCondition_2 := by
  intro L Ω K _ _ _ _ _ t x _ hx W _ _ _ G A
  have := hx.closed
  obtain ⟨G', S, hS, h⟩ := ruleZeta.sumLePow_3 G
    (List.ofFn fun i => ((Module.finBasis K (W ⧸ A)).coord i).comp A.mkQ)
  have hA : ∀ w, (∀ la ∈ List.ofFn (fun i => ((Module.finBasis K (W ⧸ A)).coord i).comp A.mkQ),
      la w = 0) ↔ w ∈ A := by
    intro w
    simp only [List.forall_mem_ofFn_iff, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Basis.forall_coord_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  exact ⟨G', S, hS, fun V γ w => (h V γ w).trans (and_congr_left fun _ => hA w)⟩

end Arithmetic.Parshin.LatticeChernInequality
