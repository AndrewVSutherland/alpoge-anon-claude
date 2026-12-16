module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CutOutInWeight
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.ToPointImpl

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace GroupMapIdProjData

def coordImpl (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) : Fin (cardCardCarrier r t + 1) :=
  (index r t).symm (b, l, ε)

@[simp] theorem indexIdentity_18 (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    index r t (coordImpl r t b l ε) = (b, l, ε) :=
  Equiv.apply_symm_apply _ _

theorem coord_injective {r t : ℕ} {b l b' l' : Fin (r + 1)} {ε ε' : Option (Fin t × Bool)}
    (h : coordImpl r t b l ε = coordImpl r t b' l' ε') : b = b' ∧ l = l' ∧ ε = ε' := by
  have h' := congrArg (index r t) h
  simp only [indexIdentity_18, Prod.mk.injEq] at h'
  exact h'

variable {T : MvPolynomialGroupMapIdDualNumberData ρ} {t : ℕ} {E : GroupMapIdProjData T t}

namespace ModelDerivationCondition
variable (D : E.ModelDerivationCondition)

@[simp] theorem coordEqAeval (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    D.imLmEqReLm b x u (coordImpl r t b'' l ε) = x l * aeval x (D.H b b'' ε) * secInProof u ε := by
  simp [imLmEqReLm]

theorem aevalNeZero_51 (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) {L : Type} [Field L] [Algebra k L] {b₀ b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (hb : ξ b ≠ 0)
    (ε : Option (Fin t × Bool)) : aeval ξ (D.H b₀ b ε) ≠ 0 := by
  obtain ⟨Q, hQ⟩ := T.existsRelativeInequalityAt (hT b₀) h1 h0
  have hQ' : T.RelativeInequalityAt Q b ((ξ b)⁻¹ • ξ) := T.smul (hT b) hQ (inv_mul_cancel₀ hb)
  have hp : E.proj (D.sec b₀ L ⟨ξ, T.relativeInequalityAtIff hQ⟩ - D.sec b L ⟨(ξ b)⁻¹ • ξ, T.relativeInequalityAtIff hQ'⟩) = 0 := by
    rw [map_sub, T.ext (D.relativeInequalityAtProj b₀ L _) hQ, T.ext (D.relativeInequalityAtProj b L _) hQ', sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 hp
  have h := D.finiteIndexInProof_4 b₀ b L Q ξ _ hQ hQ' (Additive.toMul s) hs.symm b ε
  rw [h, D.relativeInequalityAt_5 b L Q _ hQ' ε, mul_one]
  exact mul_ne_zero (pow_ne_zero _ hb) (isUnitInProof_66 _ ε).ne_zero

theorem coordIff_4 (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) {L : Type} [Field L] [Algebra k L] {b₀ : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (u : Fin t → Lˣ) (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (b l : Fin (r + 1))
    (ε : Option (Fin t × Bool)) : D.imLmEqReLm b₀ ξ u (coordImpl r t b l ε) ≠ 0 ↔ ξ b ≠ 0 ∧ ξ l ≠ 0 := by
  rw [coordEqAeval]
  constructor
  · intro h
    refine ⟨fun hb => h ?_, fun hl => h (by rw [hl, zero_mul, zero_mul])⟩
    obtain ⟨Q, hQ⟩ := T.existsRelativeInequalityAt (hT b₀) h1 h0
    rw [D.relativeInequalityAt_14 b₀ b L Q ξ hQ hb ε, mul_zero, zero_mul]
  · rintro ⟨hb, hl⟩
    exact mul_ne_zero (mul_ne_zero hl (D.aevalNeZero_51 hT h1 h0 hb ε)) (isUnitInProof_66 _ ε).ne_zero

variable {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardCardCarrier r t + 1)) k}

theorem mvPolynomialEqAlgOfSize (hLamBound_4 : Homogeneous ρ') (hC : D.CutOutInWeightImpl ρ') {L : Type} [Field L] [Algebra k L]
    {x : Fin (cardCardCarrier r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (coordImpl r t b₀ b₀ none) ≠ 0) :
    ∃ (ξ : Fin (r + 1) → L) (u : Fin t → Lˣ), ξ b₀ = 1 ∧ (∀ i, aeval ξ (ρ i) = 0) ∧
      (x (coordImpl r t b₀ b₀ none))⁻¹ • x = D.imLmEqReLm b₀ ξ u := by
  refine hC L b₀ _ (show (x (coordImpl r t b₀ b₀ none))⁻¹ * x (coordImpl r t b₀ b₀ none) = 1 from inv_mul_cancel₀ hb₀)
    fun i => ?_
  obtain ⟨d, hd⟩ := hLamBound_4 i
  rw [LiftPairCondition.aevalEqAlgebraMap_2 hd, hx i, mul_zero]

end ModelDerivationCondition
end GroupMapIdProjData
end Corollaries.LogCotangent
