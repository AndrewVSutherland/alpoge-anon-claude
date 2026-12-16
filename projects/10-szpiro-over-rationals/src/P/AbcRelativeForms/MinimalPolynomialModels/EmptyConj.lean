module
public import P.AbcRelativeForms.MinimalPolynomialModels.MonotoneConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core MvPolynomial IntermediateField

def SubringProdCondition {K S : Type} [CommRing K] [CommRing S] (Γ : Subring (K × S)) : Prop := ∀ c, ((0 : K), c) ∈ Γ → c = 0

abbrev intermediateFieldInProof_38 {s : ℕ} (Θ : integralClosureIntermediateField s) : intermediateFieldInProof_17 s := (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯
open Classical in
def intermediateFieldElim {K : Type} [Field K] (a : K) : K := if a = 0 then 1 else a
section
variable {s : ℕ} {K : intermediateFieldInProof_17 s}
def elimRoot {subringMvPolynomial : Type} (v : subringMvPolynomial → K) (β : Fin s → Option subringMvPolynomial) (j : Fin s) : Option (Fin s) → K := fun o => o.elim (algebraMapMvPolynomial K j) (elimInProof_37 v β)
structure RootParPosEmptyData {subringMvPolynomial : Type} [DecidableEq subringMvPolynomial] (𝒟 : IntermediateFieldDerivationCoordData K) (v : subringMvPolynomial → K) (X b : ℕ) (S : Finset (Fin s → Option subringMvPolynomial)) where
  root : S
  par : S → S
  pos : S → Fin s
  P : S → MvPolynomial (Option (Fin s)) ℤ
  optionEquivLeftEqZero_2 : root.1 = fun _ => none
  matrixNeZero_3 : ∀ β : S, 𝒟.det (elimInProof_37 v β) ≠ 0 ∧ MatrixDerivationCondition X b (P β)
  edge : ∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧ aeval (elimRoot v β (pos β)) (P β) = 0 ∧
    aeval (elimRoot v β (pos β)) (pderiv none (P β)) ≠ 0 ∧ aeval (elimRoot v β (pos β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
    𝒟.det (elimInProof_37 v (par β)) * aeval (elimRoot v β (pos β)) (pderiv none (P β)) =
      -(aeval (elimRoot v β (pos β)) (pderiv (some (pos β)) (P β)) * 𝒟.det (elimInProof_37 v β))
  full : ∀ H : Fin s → subringMvPolynomial, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S
variable {d : ℕ} {S : Finset (Frame d s)}
def equivReflElim (ζ : K) (x : Fin d → K) (b : PermEquivPermData d) : K := intermediateFieldElim (b.val ζ x)
def equivRefl_3 (β : S) (i : Fin s) : ArithmeticSubmoduleMatrixCarrier_2 d s S := (false, (β.1 i).elim (.inl i) fun b => .inr (.inl b))
def inrInl_18 (i : Fin d) : ArithmeticSubmoduleMatrixCarrier_2 d s S := (false, .inr (.inr (.inr (.inl (i, false)))))
def inrInl_30 : ArithmeticSubmoduleMatrixCarrier_2 d s S := (false, .inr (.inr (.inr (.inr (.inr (.inl ()))))))
def inrFinsuppMembership (β : S) (k : Fin 3) : ArithmeticSubmoduleMatrixCarrier_2 d s S := (false, .inr (.inr (.inr (.inr (.inr (.inr (β, k)))))))
def RootParPosEmptyData.finsuppMembership {𝒟 : IntermediateFieldDerivationCoordData K} {ζ : K} {x : Fin d → K} {X b : ℕ} (𝒯 : RootParPosEmptyData 𝒟 (equivReflElim ζ x) X b S) (φ : ArithmeticSubmoduleMatrixCarrier_2 d s S) : K :=
  let a : K := φ.2.elim (algebraMapMvPolynomial K) <| Sum.elim (equivReflElim ζ x) <| Sum.elim (fun c => intermediateFieldElim (c.algebraMapIdentity ζ x)) <|
    Sum.elim (fun p => if p.2 then 1 - x p.1 else x p.1) <| Sum.elim (fun p => intermediateFieldElim (𝒟.D p.2 (x p.1))) <| Sum.elim (fun _ => ζ) fun p =>
      ![intermediateFieldElim (aeval (elimRoot (equivReflElim ζ x) p.1 (𝒯.pos p.1)) (pderiv none (𝒯.P p.1)))⁻¹,
        intermediateFieldElim (aeval (elimRoot (equivReflElim ζ x) p.1 (𝒯.pos p.1)) (pderiv (some (𝒯.pos p.1)) (𝒯.P p.1)))⁻¹,
        (∏ i, elimInProof_37 (equivReflElim ζ x) p.1 i) / 𝒟.det (elimInProof_37 (equivReflElim ζ x) p.1)] p.2
  if φ.1 then a⁻¹ else a
end
def MinpolyNatDegreeDerivationMinpoly.conj {X b s d t c} (𝔽 : MinpolyNatDegreeDerivationMinpoly X b s d t c) (i : Fin d) : intermediateFieldInProof_38 𝔽.Θ := ⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : intermediateFieldInProof_38 𝔽.Θ)
def MinpolyNatDegreeDerivationMinpoly.castZeroMapZeroEq {X b s d t c} (𝔽 : MinpolyNatDegreeDerivationMinpoly X b s d t c) : intermediateFieldInProof_38 𝔽.Θ := ⟨𝔽.ζ, 𝔽.hζ.1⟩
def ConjCondition (G : ℕ → ℕ) : Prop := ∀ (X b₀ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : MinpolyNatDegreeDerivationMinpoly X b₀ s d t c), 2 ≤ X → b₀ ≤ b → s ≤ b → d ≤ b →
  ∀ a : PermEquivPermData d, ArithmeticSubmoduleMatrixCondition X (G b) (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj a) ∧ ArithmeticSubmoduleMatrixCondition X (G b) (intermediateFieldElim (a.algebraMapIdentity 𝔽.castZeroMapZeroEq 𝔽.conj))
def IntermediateFieldFrameCondition (G : ℕ → ℕ) : Prop := ∀ (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : MinpolyNatDegreeDerivationMinpoly X b₀ s d t c) (𝒟 : IntermediateFieldDerivationCoordData (intermediateFieldInProof_38 𝔽.Θ))
  (S : Finset (Frame d s)) (𝒯 : RootParPosEmptyData 𝒟 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) X b₁ S), 2 ≤ X → b₀ ≤ b → b₁ ≤ b → s ≤ b → d ≤ b →
  (∀ i, c i ≠ 0 ∧ c i ≠ 1) → ∀ φ, 𝒯.finsuppMembership φ ≠ 0 ∧ ArithmeticSubmoduleMatrixCondition X (G b) (𝒯.finsuppMembership φ)
structure XIdentityGetCondition {X b s d : ℕ} {S : Finset (Frame d s)} {Θ : integralClosureIntermediateField s} {f : ArithmeticSubmoduleMatrixCarrier_2 d s S → intermediateFieldInProof_38 Θ} (R : PolynomialSmallMinpolyMinpolyData X b Θ f)
    (𝓜 : ModelInProof Empty s (ArithmeticSubmoduleMatrixCarrier_2 d s S) S) : Prop where
  dl : 𝓜.dl = rename .inr R.dl
  W : 𝓜.W = (minpoly (mvPolynomialFractionRing_2 s) Θ).map (rename .inr).toRingHom
  el : ∀ φ, 𝓜.el φ = (R.el φ).map (rename .inr).toRingHom
  mp : ∀ φ, 𝓜.mp φ = (minpoly (mvPolynomialFractionRing_2 s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
  index : 𝓜.fr = equivRefl_3 ∧ 𝓜.primrecGtUnpair_2 = fun β => inrFinsuppMembership β 2
def IntermediateFieldFrameCondition_2 : Prop := ∀ (X b₁ b₂ n s d : ℕ) (Θ : integralClosureIntermediateField s) (𝒟 : IntermediateFieldDerivationCoordData (intermediateFieldInProof_38 Θ)) (ζ : intermediateFieldInProof_38 Θ) (x : Fin d → intermediateFieldInProof_38 Θ) (S : Finset (Frame d s))
  (𝒯 : RootParPosEmptyData 𝒟 (equivReflElim ζ x) X b₁ S) (R : PolynomialSmallMinpolyMinpolyData X b₂ Θ 𝒯.finsuppMembership), 2 ≤ X → b₁ ≤ n → b₂ ≤ n → (∀ φ, 𝒯.finsuppMembership φ ≠ 0) →
  ∃ 𝓜 : ModelInProof Empty s (ArithmeticSubmoduleMatrixCarrier_2 d s S) S, ArithmeticSubmoduleMatrixCondition_8 X n 𝓜 ∧ 𝓜.ValuationConditionConjCondition Empty.elim ∧ XIdentityGetCondition R 𝓜
def NumberFieldAbelianVarietyCondition_2 : Prop := ∀ (X b₀ b n s d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (t : Fin s → ℚ)
  (𝔽 : MinpolyNatDegreeDerivationMinpoly X b₀ s d t fun i => σ i x₀) (S : Finset (Frame d s)) (f : ArithmeticSubmoduleMatrixCarrier_2 d s S → intermediateFieldInProof_38 𝔽.Θ) (R : PolynomialSmallMinpolyMinpolyData X b 𝔽.Θ f)
  (𝓜 : ModelInProof Empty s (ArithmeticSubmoduleMatrixCarrier_2 d s S) S), Module.finrank ℚ F = d → (b₀ + d).factorial ≤ n → XIdentityGetCondition R 𝓜 → 𝓜.ValuationConditionConjCondition Empty.elim →
  aeval t R.δ ≠ 0 → (∀ i, f (inrInl_18 i) = 𝔽.conj i) → f inrInl_30 = 𝔽.castZeroMapZeroEq →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ' : Fin d ≃ (F →ₐ[ℚ] L)) (ϑ : L) (Γ : Subring (intermediateFieldInProof_38 𝔽.Θ × L)),
    ModelEmptyNumberFieldPermData 𝓜 n t L ϑ ∧ SubringProdCondition Γ ∧ (∀ φ, (f φ, 𝓜.val Empty.elim t ϑ φ) ∈ Γ) ∧
    (∀ i, 𝓜.val Empty.elim t ϑ (inrInl_18 i) = σ' i x₀) ∧ IsPrimitiveRoot (𝓜.val Empty.elim t ϑ inrInl_30) d.factorial
def IntermediateFieldFrameCondition_3 : Prop := ∀ (X b s d : ℕ) (K : intermediateFieldInProof_17 s) (𝒟 : IntermediateFieldDerivationCoordData K) (ζ : K) (x : Fin d → K) (S : Finset (Frame d s))
  (𝒯 : RootParPosEmptyData 𝒟 (equivReflElim ζ x) X b S) (L : Type) [Field L] (Γ : Subring (K × L)) (w : ArithmeticSubmoduleMatrixCarrier_2 d s S → L),
  SubringProdCondition Γ → (∀ φ, 𝒯.finsuppMembership φ ≠ 0 ∧ (𝒯.finsuppMembership φ, w φ) ∈ Γ) → ζ ^ d.factorial = 1 → IsPrimitiveRoot (w inrInl_30) d.factorial →
  (∀ j, ∃ P : MvPolynomial (Fin d) ℤ, aeval x P = algebraMapMvPolynomial K j) →
  ∃ (g : Fin d → Fin s → L) (A : Fin s → Fin d), FilterCondition (w inrInl_30) (fun i => w (inrInl_18 i)) g ∧ (Matrix.of fun a => g (A a)).det ≠ 0 ∧
    ∀ H : Fin s → PermEquivPermData d, matrixDependent (w inrInl_30) (fun i => w (inrInl_18 i)) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
      (∀ a, w (equivRefl_3 β a) = (H (π a)).val (w inrInl_30) fun i => w (inrInl_18 i)) ∧
      (w (inrFinsuppMembership β 2) * matrixDependent (w inrInl_30) (fun i => w (inrInl_18 i)) g H) ^ 2 = 1
def AllDegreesFormCondition_2 : Prop := ∀ G : ℕ → ℕ, Monotone G → MaxDerivationCondition → MvPolynomialMaxCondition → NumberFieldLmulCharpolyCondition G → IntermediateFieldFiniteDimensional_7 → MinpolyNatDegreeCondition G → CardMinpolyCondition G →
  ConjCondition G → IntermediateFieldFrameCondition G → IntermediateFieldFrameCondition_2 → NumberFieldAbelianVarietyCondition_2 → IntermediateFieldFrameCondition_3 → MonotoneCondition_2 NumberFieldLmulCharpolyCondition_3

def MonotoneConditionConjCondition_2 : Prop :=
  MaxDerivationCondition → IntermediateFieldFiniteDimensional_7 → MonotoneCondition_2 IntermediateFieldFiniteDimensional_6 → MonotoneCondition_2 MvPolynomialAevalCondition_19 → MonotoneCondition_2 ConjCondition

def MonotoneConditionConjCondition : Prop :=
  MvPolynomialMaxCondition → MaxDerivationCondition → MonotoneCondition_2 IntermediateFieldFiniteDimensional_6 → MonotoneCondition_2 ConjCondition → MonotoneCondition_2 IntermediateFieldFrameCondition

def FilterConditionCondition_5 : Prop := NumberFieldPolynomialCondition_14 → NumberFieldAbelianVarietyCondition_2

def SubringConditionCondition_3 : Prop := DerivationMvPolynomialCondition_2 → SubringCondition_17 → CharZeroDerivationCondition_20 → SingleMatrixCondition → IntermediateFieldFrameCondition_3

end Arithmetic.WittVectorMethod.NumberFieldSide
