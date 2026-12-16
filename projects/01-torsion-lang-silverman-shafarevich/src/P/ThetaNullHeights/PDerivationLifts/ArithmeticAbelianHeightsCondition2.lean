module
public import P.ThetaNullHeights.PDerivationLifts.ConeCondition
public import P.ThetaNullHeights.PDerivationLifts.InfiniteConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open PDerivationLifts Matrix

variable {k E Θ : Type} [Field k] {𝒮 : UltrafilterTendstoTendstoCharZero k}

abbrev RankFuncCarrier (𝒮 : UltrafilterTendstoTendstoCharZero k) : Type := (Fin 𝒮.rank → 𝒮.Func) × (Option (Fin 𝒮.rank) → 𝒮.SubfieldWittVectorCondition)

section Model
variable {T : Type} [CommRing T] [Algebra k T] (M : ModelInProof 𝒮 T)

def evalEqUniv (l : RankFuncCarrier 𝒮) (ω : M.subgroupGtArithmeticAction.formsImpl) : T := (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
  M.funcDualNumber.form (l.2 i) (j.elim ω fun b => M.subgroupGtArithmeticAction.formsInProof (M.funcDualNumber.func (l.1 b)))).det

def baseInProof_6 (p : ℕ) (l : RankFuncCarrier 𝒮) (η : Fin 𝒮.dim → M.carrierInProof_5) (ϖ : Fin 𝒮.dim → M.subgroupGtArithmeticAction.formsImpl) : T :=
  ∑ a, M.subgroupGtArithmeticAction.base (η a) ^ p * evalEqUniv M l (ϖ a)

def FrameDimCondition_3 (p : ℕ) (η : E → Fin 𝒮.dim → M.carrierInProof_5) (P₀ : RankFuncCarrier 𝒮 → 𝒮.Frame → E → T)
    (P : RankFuncCarrier 𝒮 → 𝒮.Frame → E → 𝒮.Coord → T) : Prop :=
  ∃ (δ : M.carrierInProof_5 → T) (frameDim : 𝒮.Frame → Fin 𝒮.dim → M.subgroupGtArithmeticAction.formsImpl)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.subgroupGtArithmeticAction.formsImpl), MapAddDepMapMulLeftEqAddData p M.subgroupGtArithmeticAction.base 1 δ ∧
    (∀ f, M.subgroupGtArithmeticAction.BasePartCondition p (M.partDerivative f) δ (frameDim f) (ϖ f)) ∧
    ∀ l f e, P₀ l f e = baseInProof_6 M p l (η e) (frameDim f) ∧ ∀ i, P l f e i = baseInProof_6 M p l (η e) (ϖ f i)
end Model

def PrimeCharPCondition_94 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E T T' : Type) [Field k] [CharP k p] [CommRing T]
  [Algebra k T] [CommRing T'] [Nontrivial T'] [Algebra k T'] (𝒮 : UltrafilterTendstoTendstoCharZero k) (M : ModelInProof 𝒮 T) (M' : ModelInProof 𝒮 T')
  (φ : M.subgroupGtArithmeticAction.OnFunMatrixMatrixOnFunData M'.subgroupGtArithmeticAction) (η : E → _) (η' : E → Fin 𝒮.dim → M'.carrierInProof_5) (u v s : T') P₀ P δ' formsInProof_11,
  FrameDimCondition_3 M p η P₀ P → M.funcDualNumber.OnFunFuncCondition M'.funcDualNumber φ u v →
  (∀ e, φ.matrix *ᵥ (fun i => φ.mvPolynomialInProof_36 (M.subgroupGtArithmeticAction.base (η e i))) = fun i => s * M'.subgroupGtArithmeticAction.base (η' e i)) →
  MapAddDepMapMulLeftEqAddData p (φ.mvPolynomialInProof_36.comp M.subgroupGtArithmeticAction.base) 1 δ' → φ.AlgebraMapRedCondition p 1 δ' formsInProof_11 → ∀ l f e,
    φ.mvPolynomialInProof_36 (P₀ l f e) + ∑ i, φ.mvPolynomialInProof_36 (P l f e i) * δ' (algebraMap _ _ (𝒮.frame f i)) =
      u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * s ^ p * φ.mvPolynomialInProof_36 (M.coord (𝒮.red (𝒮.jacobian f))) ^ p * baseInProof_6 M' p l (η' e) formsInProof_11

def PrimeCharPCondition_109 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (ℓ : Fin g → ι → S),
  (∀ b c c', 𝒟.red (ℓ b c) - 𝒟.red (ℓ b c') ∈ 𝒟.overlap c c') → ∃ χ : Fin g → 𝒟.formsImpl,
    ∀ (D : Derivation ℤ B B) (v : Matrix (Fin g) (Fin g) B) (d : ι → Derivation ℤ S S),
      (∀ c b, d c (algebraMap B S b) = algebraMap B S (D b)) → (∀ c, ∀ z ∈ 𝒟.liftedAlgebraHsurj c, d c z ∈ 𝒟.liftedAlgebraHsurj c) →
      (∀ c z, d c z = d 𝒟.origin z - ∑ a, ∑ b, v a b • (ℓ b c * 𝒟.derivationInProof_7 a z)) →
        𝒟.AlgebraMapRedCondition p 0 (fun b => 𝒟.base (D b) ^ p) fun a => ∑ b, 𝒟.base (v a b) ^ p • χ b

variable [Fintype Θ] {𝒜 : GenIndexLocRedData 𝒮} {Λ : RedData 𝒮.Base E Θ 𝒮.dim}

def GenCoordCondition (η : BaseDimGenRedData 𝒜 Λ) (p : ℕ) (P₀ : RankFuncCarrier 𝒮 → 𝒮.Frame → E → 𝒮.Red)
    (P : RankFuncCarrier 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red) : Prop :=
  FrameDimCondition_3 𝒜.gen p η.gen.η (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) ∧
    ∀ a, FrameDimCondition_3 (𝒜.loc a) p (η.loc a).η (fun l f e => (𝒜.loc a).coord (P₀ l f e))
      fun l f e i => (𝒜.loc a).coord (P l f e i)

def PrimeCharPCondition_212 (Q : ∀ (_ : ℕ) {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : UltrafilterTendstoTendstoCharZero k}
    {𝒜 : GenIndexLocRedData 𝒮} {Λ : RedData 𝒮.Base E Θ 𝒮.dim}, BaseDimGenRedData 𝒜 Λ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E] [DecidableEq E] [Fintype Θ]
    (𝒮 : UltrafilterTendstoTendstoCharZero k) (𝒜 : GenIndexLocRedData 𝒮) (Λ : RedData 𝒮.Base E Θ 𝒮.dim) (η : BaseDimGenRedData 𝒜 Λ), p ≠ 2 → Q p η

def RankConditionInProof_4 : Prop := PrimeCharPCondition_212 fun p _ _ _ _ _ _ _ _ _ _ η => ∃ P₀ P, GenCoordCondition η p P₀ P
def RankConditionInProof_3 : Prop := PrimeCharPCondition_212 fun p _ _ _ _ _ _ _ 𝒮 _ _ η => ∀ P₀ P, GenCoordCondition η p P₀ P → ∀ b : ℕ,
  𝒮.rank * 𝒮.integerInProof_5 + (𝒮.rank + 1) * 𝒮.monicConditionFactorial = b → CoeffIsWeightedHomogeneousCondition_2 p b P₀ P
def ArithmeticAbelianHeightsCondition_105 : Prop := PrimeCharPCondition_212 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, GenCoordCondition η p P₀ P →
  RedUpdateCondition Λ p P₀ P ∧ RedBaseCondition_2 𝒜 p P₀ P
def ArithmeticAbelianHeightsCondition_446 : Prop := PrimeCharPCondition_212 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, GenCoordCondition η p P₀ P → RedBaseCondition 𝒜 Λ p P
def ArithmeticAbelianHeightsCondition_152 : Prop := PrimeCharPCondition_212 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, GenCoordCondition η p P₀ P → RedCoordCondition 𝒜 Λ P₀ P

def RankConditionCondition : Prop := PrimeCharPCondition_94 → RankConditionInProof_4
def RankConditionCondition_2 : Prop := PrimeCharPCondition_94 → RankConditionInProof_3
def ArithmeticAbelianHeightsCondition_185 : Prop := PrimeCharPCondition_109 → ArithmeticAbelianHeightsCondition_446

theorem arithmeticAbelianHeights_209 (h₁ : RankConditionInProof_4) (h₂ : RankConditionInProof_3) (h₃ : ArithmeticAbelianHeightsCondition_105) (h₄ : ArithmeticAbelianHeightsCondition_446)
    (h₅ : ArithmeticAbelianHeightsCondition_152) : PrimeCharPCondition_138 := fun p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ b hp η hb =>
  have ⟨P₀, P, h⟩ := h₁ p k E Θ 𝒮 𝒜 Λ η hp
  ⟨_, P₀, P, h₂ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h b hb, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).1, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).2,
    h₄ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h, h₅ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h⟩

end Arithmetic.AbelianHeights.ThetaNullHeight
