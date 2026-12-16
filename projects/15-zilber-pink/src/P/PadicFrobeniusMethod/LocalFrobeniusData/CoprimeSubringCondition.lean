import P.PadicFrobeniusMethod.LocalFrobeniusData.ContainsSpecialLinearPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : valuationSubringInProof p) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {M : ℕ}
def DisjointRenamingCondition (D : Dt) (α : FlipCondition D.n ℚ) : Prop := ∀ x : MatrixMvPolynomialCondition D.n ℂ, (∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0) → ((∀ i, x i ∈ v.V) ↔ ∀ i, (idealEqFinrank α *ᵥ x) i ∈ v.V)
def MvPolynomialSubringCondition (D : Dt) (M j : ℕ) (o : Prop) (α₀ : FlipCondition D.n ℚ) : Set (FlipCondition D.n ℚ) := {α | DenEqvCondition D D (p ^ j) α ∧ Eqv p M α α₀ ∧ (o → DisjointRenamingCondition v D α)}
variable {v} (a a' : EtaleCoordinates v C s M)
structure submoduleInProof_49 (𝓗 : Set (FlipCondition D.n ℚ)) (B : Type) [CommRing B] (ι : a.R →+* B) (ι' : a'.R →+* B) (ω : B) (ζ : v.V) (e : ℕ)
    (c : FlipCondition s.N B) : Prop where
  fin : (ι.range ⊔ ι'.range).subtype.Finite ∧ ∃ q : ℕ, q.Coprime p ∧ ω ^ q = 1 ∧ ζ ^ q = 1
  pts : ∀ x x' (Γ : FlipCondition s.N ℂ), (∃ z : B →+* v.V, z ω = ζ ∧ z.comp ι = x ∧ z.comp ι' = x' ∧ Γ = c.map fun b => (z b : ℂ)) ↔
    ∃ α ∈ 𝓗, ∃ y E E', a.subringInProof_3 x y E ∧ a'.subringInProof_3 x' (algebraicIndependentEqZero α y) E' ∧ (p : ℂ) ^ e • (E' * idealEqFinrank α) = Γ * E
  lie : AddSubgroupMonoEqZeroOfNegEqZeroOf c ∧ FrameMatrixCondition s ((p : B) ^ e) c
  aevalEqPolynomial : ∀ i, ∃ (k : ℕ) (d : Derivation ℤ B B), (∀ f, d (ι f) = p ^ k * ι (a.d i f)) ∧
    (∀ f, d (ι' f) = ∑ j, ι' (a'.d j f) * d (ι' (a'.t j))) ∧ c.map d + c * ad s.L B ((p : B) ^ k • fun r => ι (a.A i r)) =
      ad s.L B (∑ j, d (ι' (a'.t j)) • fun r => ι' (a'.A j r)) * c
  alg : ∀ b, (b ∈ Set.range (ι' ∘ a'.t) ∨ ∃ i j, b = c i j) → (∃ P : Polynomial a.R, P ≠ 0 ∧ P.eval₂ ι b = 0) ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : B →+* F), IsAlgebraic (z.comp ι).range (z b)
  valuationLePow : ∀ i f, OverSpecOpensData a' i f → ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (z : B →+* K), (∀ r, z (ι r) ∈ O) →
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (ι' (f l)) ≠ 0 ∧ ∀ l', z (ι' (f l')) / z (ι' (f l)) ∈ O
def GeneralPositionCountCondition (𝒜 : ∀ M, Set (EtaleCoordinates v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ a' ∈ 𝒜 (3 * M), ∀ j o α₀,
  ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ e c, submoduleInProof_49 a a' (MvPolynomialSubringCondition v D (3 * M) j o α₀) B ι ι' ω ζ e c
def SubringEtaleCoordinatesCondition {A : Type} [CommRing A] {W₀ : Subring v.V} (j : W₀ →+* A) (ξ : a.R →+* A) : Prop :=
  ∃ x y E, a.subringInProof_3 x y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w : W₀, w.1 = x c ∧ ξ c = j w
def CoprimeSubringCondition (𝒜 : ∀ M, Set (EtaleCoordinates v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ b ∈ 𝒜 (3 * M), ∀ i f i' f', OverSpecOpensData a i f →
  OverSpecOpensData b i' f' → ∀ (A : Type) [CommRing A] (W₀ : Subring v.V) (j : W₀ →+* A) ξ finiteIndexInProof, IsAdicComplete (Ideal.span {(p : A)}) A →
    IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ c ∈ 𝒜 (3 * M), ∀ x y E r, c.subringInProof_3 x y E → (∀ i, c.d i r = 0) → x r ∈ W₀) →
    SubringEtaleCoordinatesCondition a j ξ → SubringEtaleCoordinatesCondition b j finiteIndexInProof → (∀ l l', ξ (f l) * finiteIndexInProof (f' l') = ξ (f l') * finiteIndexInProof (f' l)) → ∃ γ ∈ D.subMembership 3, ∃ c ∈ 𝒜 (3 * M),
      ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' (isAlgebraicIff γ.1) ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = finiteIndexInProof ∧ SubringEtaleCoordinatesCondition c j ζ

end PureShimura.matrixInProof_3
