import P.EffectiveAbelianVarieties.ComplexUniformization.RelativeInequalityAt
import P.EffectiveAbelianVarieties.ComplexUniformization.OpensScheme

namespace ChartsAndUniformization

open CategoryTheory AlgebraicGeometry MvPolynomial AlgebraicNumberSetting AllData Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end

variable {K : Type} [Field K]

structure MulActionAlgebraicNumbersInjAddData (k : snocLast) {G ι : Type} [MulAction (DualCondition k) G] (x : G → ι → AlgebraicNumbers) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : AlgebraicNumbers), x a = c • x b → a = b
  smul : ∀ (g : DualCondition k) a, ∃ c : AlgebraicNumbers, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → AlgebraicNumbers, y ≠ 0 → (∀ p : MvPolynomial ι AlgebraicNumbers,
    (∀ a (c : AlgebraicNumbers), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : AlgebraicNumbers), y = c • x a
  vanishingIdealEqIdeal : ∀ p q : MvPolynomial ι AlgebraicNumbers, (∀ a (c : AlgebraicNumbers), eval (c • x a) (p * q) = 0) →
    (∀ a (c : AlgebraicNumbers), eval (c • x a) p = 0) ∨ ∀ a (c : AlgebraicNumbers), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure DimFinrankCondition (e : AlgebraicNumbers →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι] (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  imm : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  existsValuationSubringAlgebraMap : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → AlgebraicNumbers), f z = c • fun i => e (y i)

def AddSubgroupCondition_3 {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure DepCondition_6 (e : AlgebraicNumbers →+* ℂ) {k : snocLast} (A : OverSpecGrpGaloisData k) {ι : Type} (c : OverSpecOpensData A.X ι)
    (Λ : AddSubgroup E) (f : E → ι → ℂ) (u : E →+ Pt A (e.comp (algebraMap k AlgebraicNumbers))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.IsHomogeneousCoordsOf (u z).xIdentity_2 (f z)

end ChartsAndUniformization
