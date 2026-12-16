import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl
open Matrix
open Lie (colIdentity Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def CharZeroLieRingCondition (P : ∀ (F : Type) [Field F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤], Prop) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤] [FiniteDimensional F 𝔤], P F 𝔤
def LieAlgebraIsKillingCondition : Prop := CharZeroLieRingCondition fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ (V : Type) [AddCommGroup V] [Module F V]
  [LieRingModule 𝔤 V] [LieModule F 𝔤 V] [FiniteDimensional F V], ComplementedLattice (LieSubmodule F 𝔤 V)
def SubmoduleSpanCondition_45 : Prop := CharZeroLieRingCondition fun F _ 𝔤 _ _ => ∀ m (ρ : 𝔤 →ₗ⁅F⁆ FlipCondition m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
def NumberFieldValuationSubringCondition : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤]
  (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (x : 𝔤), (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple → ∃ w : List 𝔤,
    (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map fun e => ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤),
      (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j).prod x ∈ H
def DifferentiableBoundCondition : Prop := CharZeroLieRingCondition fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ FlipCondition m F), Function.Injective ρ →
  ∃ (s : Module.End F 𝔤) (q : ℚ), 0 < q ∧ LinearMap.det s = q ∧ ∀ x y, (ρ x * ρ y).trace = killingForm F 𝔤 (s x) y
section
variable {𝔲 : Type} [LieRing 𝔲] [LieAlgebra ℂ 𝔲] (𝔥 : LieSubalgebra ℂ 𝔲) (𝓜 : Set 𝔲)
def InjInjectivePadicValNatData {m : ℕ} (ρ : 𝔲 →ₗ⁅ℂ⁆ FlipCondition m ℂ) : Prop := ∀ μ ∈ 𝓜, ∀ x, ⁅μ, x⁆ = x ∨ ⁅μ, x⁆ = -x → ρ x ^ 2 = 0
structure SubmoduleCondition_10 : Prop where
  mem : 𝓜 ⊆ 𝔥
  gen : LieSubmodule.lieSpan ℂ 𝔲 𝓜 = ⊤
  differentiableOnIdentity : ∃ (m : ℕ) (ρ : 𝔲 →ₗ⁅ℂ⁆ FlipCondition m ℂ), InjInjectivePadicValNatData 𝓜 ρ ∧ Function.Injective ρ
  alg : ∀ m (ρ : 𝔲 →ₗ⁅ℂ⁆ FlipCondition m ℂ), InjInjectivePadicValNatData 𝓜 ρ → ∀ x, ρ x ∈ Algebra.adjoin ℂ (ρ '' 𝔥)
end
def NumberFieldSubringCondition : Prop := ∀ (𝔤 𝔲 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤] [LieRing 𝔲]
  [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [LieAlgebra.IsKilling ℂ 𝔲] (f : 𝔲 →ₗ⁅ℂ⁆ 𝔤) 𝔥 𝓜, SubmoduleCondition_10 𝔥 𝓜 →
  (∀ μ ∈ 𝓜, LieAlgebra.ad ℂ 𝔤 (f μ) ^ 3 = LieAlgebra.ad ℂ 𝔤 (f μ)) → ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅f x, a⁆ = 0) → ∀ x, ⁅f x, a⁆ = 0
def Zd {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (c : ℕ) (A : Matrix ι ι F) : Prop :=
  Polynomial.aeval A (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def CharZeroIsAlgClosedCondition_34 : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
  (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)), LieAlgebra.IsKilling F 𝔲 → 𝔱 ≤ 𝔥 → 𝔥 ≤ 𝔫 → 𝔫 ≤ 𝔲 →
  𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, Zd c x} → (∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) →
  (∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0) →
  (∀ γ ∈ Γ, (∀ x ∈ 𝔥, γ.1 * x * γ⁻¹.1 ∈ 𝔥) ∧ ∀ x ∈ 𝔫, γ.1 * x * γ⁻¹.1 ∈ 𝔫) →
  (∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
    ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) → 𝔥 = 𝔫 ∧ LieAlgebra.IsKilling F 𝔫

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] (O : ValuationSubring K)
abbrev subringInProof_5 (n : ℕ) (K : Type) [Field K] := Submodule K (MatrixMvPolynomialCondition n K)
def subalgebraInProof (a : MatrixMvPolynomialCondition n K) : Prop := ∀ i, a i ∈ O
def DiagonalMvPolynomialCondition {ι : Type} (A : Matrix ι ι K) : Prop := ∀ i j, A i j ∈ O
def CommuteIsHomogeneousCondition (a : MatrixMvPolynomialCondition n K) (V : subringInProof_5 n K) : Prop := ∀ b ∈ V, colIdentity L K a b = 0
def SubColIdentityCondition (V : subringInProof_5 n K) : Prop := Sub L V ∧ ∀ I ≤ V, (∀ a ∈ V, ∀ b ∈ I, colIdentity L K a b ∈ I) → (∀ a ∈ I, CommuteIsHomogeneousCondition L a I) → I = ⊥
def submonoidInProof_5 (β : K) (V : subringInProof_5 n K) : Prop := ∀ x ∈ V, (∀ a ∈ V, subalgebraInProof O a → x ⬝ᵥ isKillingDistinct L K *ᵥ a ∈ O) → subalgebraInProof O (β • x)
def DimFinrankCondition (β : K) (Z 𝔰 : subringInProof_5 n K) (e : Fin n → FlipCondition n K) : Prop := CompleteOrthogonalIdempotents e ∧ (∀ χ, DiagonalMvPolynomialCondition O (β • e χ)) ∧
  ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, CommuteIsHomogeneousCondition L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ad L K s ∈ Submodule.span K (Set.range e)
structure SubringIntSubmoduleIsKillingData (c : ℕ) (Z 𝔢 U 𝔰 : subringInProof_5 n K) : Prop where
  ssImpl : SubColIdentityCondition L 𝔢 ∧ SubColIdentityCondition L U ∧ SubColIdentityCondition L 𝔰 ∧ 𝔰 ≤ 𝔢 ⊔ U
  mvPolynomialNeAeval : (∀ a ∈ Z, CommuteIsHomogeneousCondition L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, CommuteIsHomogeneousCondition L a U
  int : Z ≤ Submodule.span K {z ∈ Z | Zd c (ad L K z)}
  fx : ∀ a, CommuteIsHomogeneousCondition L a (Z ⊔ 𝔢 ⊔ 𝔰) → CommuteIsHomogeneousCondition L a U
end
def CharZeroIsAlgClosedCondition_99 (P : ∀ (K : Type) [Field K], ValuationSubring K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (O : ValuationSubring K), P K O
def SubMembershipValuationCondition : Prop := ∀ n (L : LieLattice n), (pts L).Nonempty → CharZeroIsAlgClosedCondition_99 fun K _ O => (∀ q : ℚ, (q : K) ∈ O) → ∀ Z U 𝔰 : subringInProof_5 n K,
  SubColIdentityCondition L 𝔰 → submonoidInProof_5 L O 1 𝔰 → SubColIdentityCondition L U → 𝔰 ≤ U → (∀ a ∈ Z, CommuteIsHomogeneousCondition L a (Z ⊔ U)) →
  Z ≤ Submodule.span K {z ∈ Z | subalgebraInProof O z ∧ ∃ c, Zd c (ad L K z)} → (∀ a, CommuteIsHomogeneousCondition L a (Z ⊔ 𝔰) → CommuteIsHomogeneousCondition L a U) → submonoidInProof_5 L O 1 U
def IsCompactSpanBoundCondition : Prop := ∀ n (L : LieLattice n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (pts L).Nonempty → ∃ c : ℕ,
  CharZeroIsAlgClosedCondition_99 fun K _ O => ∀ β ∈ O, ∀ (Z 𝔢 U 𝔰 : subringInProof_5 n K) e (ρ : MatrixMvPolynomialCondition n K →ₗ[K] Matrix ι ι K) (Γ : Subgroup (GL (Fin n) K × GL ι K)),
  SubringIntSubmoduleIsKillingData L c₀ Z 𝔢 U 𝔰 → DimFinrankCondition L O β Z 𝔰 e → submonoidInProof_5 L O β 𝔢 → Set.InjOn ρ U →
  (∀ x ∈ U, (∀ x' ∈ U, ρ (colIdentity L K x x') = ⁅ρ x, ρ x'⁆) ∧ (subalgebraInProof O x → DiagonalMvPolynomialCondition O (β • ρ x)) ∧
    ((∀ a ∈ U, DiagonalMvPolynomialCondition O (ρ a) → (ρ x * ρ a).trace ∈ O) → DiagonalMvPolynomialCondition O (β • ρ x))) →
  (∀ γ ∈ Γ, DiagonalMvPolynomialCondition O γ.1.1 ∧ DiagonalMvPolynomialCondition O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1) →
  (∀ Γ' ≤ Γ, Γ'.relIndex Γ ≠ 0 → Γ'.relIndex Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ Γ, DiagonalMvPolynomialCondition O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, DiagonalMvPolynomialCondition O (ρ x) → β • ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))) →
  submonoidInProof_5 L O ((c.factorial * β) ^ c) U

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
def submoduleInProof_23 (g A : Matrix ι ι ℚ_[l]) : Prop := (∀ i j, ‖(g - 1) i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) ∧
  HasSum (fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1)) A
def evalIffFilter (A : Matrix ι ι ℂ) : ℕ := (spectrum ℂ A).ncard
end
def EncArrCondition : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℚ_[l] →+* ℂ),
  (∀ g : Matrix ι ι ℚ_[l], (∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) → ∃ A, submoduleInProof_23 g A) ∧
  (∀ g A : Matrix ι ι ℚ_[l], submoduleInProof_23 g A → Algebra.adjoin ℚ_[l] {g} = Algebra.adjoin ℚ_[l] {A} ∧ (∀ m : ℕ, submoduleInProof_23 (g ^ m) (m • A)) ∧
    Filter.Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) Filter.atTop (nhds A)) ∧
  ∀ (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ), (∀ g ∈ G, evalIffFilter (g.map j) ≤ m) →
    ∀ A ∈ Submodule.span ℂ {B | ∃ g ∈ G, ∃ A, submoduleInProof_23 g A ∧ B = A.map j}, evalIffFilter A ≤ m

end PureShimura.BinaryPolynomialImpl
