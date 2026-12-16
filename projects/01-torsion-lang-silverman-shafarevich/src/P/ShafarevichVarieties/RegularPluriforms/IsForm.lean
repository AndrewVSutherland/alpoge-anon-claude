import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.RegularPluriforms.AddSubmonoidCondition

noncomputable section

open MvPolynomial SmoothHypersurfaces Matrix

namespace ProjectiveVarieties.B

section Defs
variable {N n r m p : ℕ} {k E L J J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L]

def DistCondition_3 (G : J → AddSubmonoidSubmoduleCarrier N E) (x : Fin N → L) : Prop :=
  subringInProof_3 (gen G) (algebraMap E L) x ∧ IntermediateField.adjoin E {w | ∃ i j, w = x i / x j} = ⊤

def RangeValuationCondition {A T I : Type} [CommRing A] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → AddSubmonoidSubmoduleCarrier N A) (x : I → Fin N → L)
    (D : T ⊕ I × Fin n → Derivation k L L) (M : ℕ) (g : L) (O : ValuationSubring L) : Prop :=
  ∀ (l : I → Fin N) (S : I → Fin n → Fin N) (ι : I → Fin (N - (n + 1)) → J) (κ : I → Fin (N - (n + 1)) → Fin N),
    (∀ i, (∀ j, j ∈ Set.range (κ i) ↔ j ≠ l i ∧ j ∉ Set.range (S i)) ∧ x i (l i) ≠ 0 ∧ (∀ j, x i j / x i (l i) ∈ O) ∧
      O.valuation (eval₂ φ ((x i (l i))⁻¹ • x i) (adjugateEqPerm G (ι i) (κ i))) = 1) → O.valuation g ≤ O.valuation
        (Matrix.of fun u v : I × Fin n => D (.inr u) (x v.1 (S v.1 v.2) / x v.1 (l v.1))).det ^ M

structure IsFormImpl (κ : ℕ) (τ : Fin p → E) (y : Fin m → E) (η : Fin r × Fin n → L)
    (D : Fin p ⊕ Fin r × Fin n → Derivation k L L) (ω : L) : Prop where
  fg : (⊤ : IntermediateField E L).FG
  basis : IsTranscendenceBasis E η
  dual : ∀ u v, D u (Sum.elim (fun i => algebraMap E L (τ i)) η v) = if u = v then 1 else 0
  ne : ω ≠ 0
  reg : ∀ i, RegularImpl D (ω * algebraMap E L (ackMembership y i) ^ κ)

structure ArithmeticHeightTransferCondition (d : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N E) (x : Fin r → Fin N → L) (D : Fin p ⊕ Fin r × Fin n → Derivation k L L)
    (ω : L) : Prop where
  evalEqZero_3 : IsHomogeneousGenCondition n d 0 0 G
  on : ∀ i, subringInProof_3 (gen G) (algebraMap E L) (x i)
  detEqFromCols : ∀ u i j, u.1 ≠ i → D (.inr u) (x i j) = 0
  int : ∀ O, Over E O → RangeValuationCondition (algebraMap E L) G x D 1 ω O

structure DerivationSpecIdentityFilterData {σ : DepTauCardDepData} (G' : J' → AddSubmonoidSubmoduleCarrier σ.N' E) (P : GenData σ E) (x : Fin σ.r → Fin σ.N → L)
    (D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L) (ω : L) (z : Fin σ.N' → L) : Prop where
  evalEqZero_3 : IsHomogeneousGenCondition (σ.r * σ.n) σ.d' 0 0 G'
  specIdentity : FilterCondition G' z
  top : IntermediateField.adjoin E {w | ∃ i j, w = z i / z j} = ⊤
  pos : 0 < σ.e
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  cover : ∀ (K : Type) [Field K] (φ : E →+* K) w, subringInProof_3 (gen G') φ w → ∃ β, eval₂ φ w (P.h β) ≠ 0
  val : ∀ β, P.h β ≠ 0 → aeval z (P.h β) ≠ 0 ∧ (∀ i, P.mvPolynomialEqAeval (algebraMap E L) β z i = (x i (σ.l β i))⁻¹ • x i) ∧
    aeval z (P.u β) / aeval z (P.h β) * (Matrix.of fun u v : Fin σ.r × Fin σ.n =>
      D (.inr u) (P.mvPolynomialEqAeval (algebraMap E L) β z v.1 (σ.S β v.1 v.2))).det = ω

end Defs

def CharZeroDerivationCondition_7 : Prop := ∀ (N n d q M : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L] [Algebra k L]
  [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → AddSubmonoidSubmoduleCarrier N A) (t : T → L)
  (η : I × Fin n → L) (y : Fin q → L) (x : I → Fin N → L) (D : T ⊕ I × Fin n → Derivation k L L) (g : L),
  (∀ j, (G j).IsHomogeneous d) → (∀ i, subringInProof_3 (gen G) φ (x i)) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ {w | ∃ i j j', w = x i j / x i j'}) = ⊤ → UniformBounds.subringInProof_4 (Sum.elim t η) D →
  UniformBounds.TwoFamGenSymData D M (fun _ => 1) g → ∀ O : ValuationSubring L, Over k O → (∀ i, y i ∈ O) → RangeValuationCondition φ G x D M g O

def AlgebraicNumbersDerivationCondition (Q : ∀ (N _n _d p : ℕ) (E J H : Type) [Field E] [Algebra AlgebraicNumbersImpl E] [Fintype J] (_ : Fin p → E)
    (_ : Fin p → Derivation AlgebraicNumbersImpl E E) (_ : Option H → J → AddSubmonoidSubmoduleCarrier N E), Prop) : Prop :=
  ∀ (N n d p : ℕ) (E R J H : Type) [Field E] [Algebra AlgebraicNumbersImpl E] [Field R] [Algebra E R] [Fintype J] [Fintype H]
    (τ : Fin p → E) (δ : Fin p → Derivation AlgebraicNumbersImpl E E) (G : Option H → J → AddSubmonoidSubmoduleCarrier N E) (x : Option H → Fin N → R), ElimInrCondition τ δ →
    Algebra.trdeg E R = n → UniformBounds.NumberFieldHeightOneSpectrum E R → GT.GeneralType E R → UniformBoundsAlgebraicNumbers_2 E R →
    (∀ h, IsHomogeneousGenCondition n d 0 0 (G h) ∧ DistCondition_3 (G h) (x h)) → Q N n d p E J H τ δ G

def SubalgebraAlgebraicNumbersCondition : Prop := AlgebraicNumbersDerivationCondition fun N n d p E _ H _ _ _ τ δ G => ∀ (m κ : ℕ) (y : Fin m → E) (A : Subalgebra AlgebraicNumbersImpl E),
  SignTypeCondition_2 τ δ y A → (∀ j α, (G none j).coeff α ∈ A) → ∃ (r : ℕ) (L : Type) (_ : Field L) (_ : Algebra AlgebraicNumbersImpl L)
    (_ : Algebra E L) (_ : IsScalarTower AlgebraicNumbersImpl E L) (η : Fin r × Fin n → L) (D : Fin p ⊕ Fin r × Fin n → Derivation AlgebraicNumbersImpl L L)
    (ω : L) (x : Option H → Fin r → Fin N → L), IsFormImpl κ τ y η D ω ∧ (∀ h, ArithmeticHeightTransferCondition d (G h) (x h) D ω) ∧
      ∀ O : ValuationSubring L, Over AlgebraicNumbersImpl O → (∀ i, algebraMap E L (y i) ∈ O) → RangeValuationCondition (algebraMap E L) (G none) (x none) D 1 ω O

def DerivationSubalgebraCondition_3 (Q : ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    (n r m p _κ : ℕ) (_ : Fin p → E) (_ : Fin m → E) (_ : Subalgebra k E)
    (_ : Fin p ⊕ Fin r × Fin n → Derivation k L L) (_ : L), Prop) : Prop :=
  ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] [Fintype J] (n r m p κ : ℕ) (τ : Fin p → E) (δ : Fin p → Derivation k E E) (y : Fin m → E)
    (A : Subalgebra k E) η D ω, ElimInrCondition τ δ → SignTypeCondition_2 τ δ y A → IsFormImpl κ τ y η D ω → Q k E L J n r m p κ τ y A D ω

def ProjectiveVarietiesCondition_39 : Prop := DerivationSubalgebraCondition_3 fun _ E L J _ _ _ _ _ _ _ n r _ _ _ _ _ _ D ω => ∀ (N d : ℕ) (H : Type) [Fintype H]
  (G : H → J → AddSubmonoidSubmoduleCarrier N E) (x : H → Fin r → Fin N → L), (∀ h, ArithmeticHeightTransferCondition d (G h) (x h) D ω) →
  ∃ (N' d' q e q' : ℕ) (l : _) (S : _) (G' : Fin q' → AddSubmonoidSubmoduleCarrier N' E) (P : H → GenData ⟨N, n, d, N', d', r, q, e, l, S⟩ E)
    (z : Fin N' → L), ∀ h, DerivationSpecIdentityFilterData G' (P h) (x h) D ω z

def ProjectiveVarietiesCondition_58 (Q : ∀ (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (σ : DepTauCardDepData) (m p _κ : ℕ)
    (_ : Fin p → A) (_ : Fin m → A) (_ : J → AddSubmonoidSubmoduleCarrier σ.N A) (_ : J' → AddSubmonoidSubmoduleCarrier σ.N' A) (_ _ : GenData σ A) (_ : Prop), Prop) : Prop :=
  DerivationSubalgebraCondition_3 fun k E L J _ _ _ _ _ _ _ n r m p κ τ y A₀ D ω => ∀ (N d N' d' q e q' : ℕ) (l : _) (S : _) (G : J → AddSubmonoidSubmoduleCarrier N E)
    (x x₂ : Fin r → Fin N → L) (G' : Fin q' → AddSubmonoidSubmoduleCarrier N' E) (P P₂ : GenData ⟨N, n, d, N', d', r, q, e, l, S⟩ E) (z : Fin N' → L),
    ArithmeticHeightTransferCondition d G x D ω → DerivationSpecIdentityFilterData G' P x D ω z → DerivationSpecIdentityFilterData G' P₂ x₂ D ω z → ∃ T : Set E, T.Finite ∧
      ∀ (A : Subalgebra k E) (τ₁ : Fin p → A) (y₁ : Fin m → A) (G₁ : J → AddSubmonoidSubmoduleCarrier N A) (hScIdentity : Fin q' → AddSubmonoidSubmoduleCarrier N' A)
        (P₁ P₃ : GenData ⟨N, n, d, N', d', r, q, e, l, S⟩ A), A.FG → T ⊆ A → (∀ i, (τ₁ i : E) = τ i) →
        (∀ i, (y₁ i : E) = y i) → toAffinePoint (A.val : A →+* E) G₁ = G → toAffinePoint (A.val : A →+* E) hScIdentity = G' →
        P₁.toAffinePoint (A.val : A →+* E) = P → P₃.toAffinePoint (A.val : A →+* E) = P₂ → Q k A J (Fin q') _ m p κ τ₁ y₁ G₁ hScIdentity P₁ P₃
          ((∃ G₀ : J → AddSubmonoidSubmoduleCarrier N A₀, toAffinePoint (A₀.val : A₀ →+* E) G₀ = G ∧ IsHomogeneousGenCondition n d 0 0 G₀) ∧ ∀ O : ValuationSubring L, Over k O →
            (∀ i, algebraMap E L (y i) ∈ O) → RangeValuationCondition (algebraMap E L) G x D 1 ω O)

def ProjectiveVarietiesCondition_33 : Prop := ProjectiveVarietiesCondition_58 fun _ _ _ _ _ _ _ _ σ _ _ _ _ _ G G' P P₂ _ =>
  IsHomogeneousGenCondition (σ.r * σ.n) σ.d' 0 0 G' ∧ IsHomogeneousPtsSubringGenData G G' P ∧ SubringGenCondition_3 G' P P₂

def ProjectiveVarietiesCondition_34 : Prop := ProjectiveVarietiesCondition_58 fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' P _ _ => SubringGenCondition_5 k G' P

def ProjectiveVarietiesCondition_35 : Prop := ProjectiveVarietiesCondition_58 fun k _ _ _ _ _ _ _ _ _ _ κ τ y _ G' P _ _ => NNRealMeasurableSetCondition k κ τ y G' P

def SubmoduleMvPolynomialCondition : Prop := ∀ (k L ι κ : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Finite ι] [Finite κ] (y : ι → L)
  (f : L) (g : κ → L), (∀ O : ValuationSubring L, Over k O → (∀ i, y i ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)) →
  ∃ (B : ℝ) (c : ℕ), ∀ (C : Subalgebra k L) (φ : C →ₐ[k] ℂ) (y' : ι → C) (f' : C) (g' : κ → C) (R : ℝ),
    (∀ i, (y' i : L) = y i) → (f' : L) = f → (∀ j, (g' j : L) = g j) → 1 ≤ R → (∀ i, ‖φ (y' i)‖ ≤ R) →
      ∃ j, ‖φ f'‖ ≤ B * R ^ c * ‖φ (g' j)‖

def ProjectiveVarietiesCondition_19 : Prop := ProjectiveVarietiesCondition_58 fun k _ _ _ _ _ _ _ _ _ _ _ _ y G G' P _ h => h → SubringGenCondition_4 k y G G' P

end ProjectiveVarieties.B
