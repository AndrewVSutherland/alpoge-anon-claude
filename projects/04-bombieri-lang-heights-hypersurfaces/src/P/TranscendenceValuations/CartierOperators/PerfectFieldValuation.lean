import P.TranscendenceValuations.DualDerivationBases.UncurryL
set_option autoImplicit false

namespace UniformBoundedness.ReductionModP
open IntermediateField Filter ValuationHeightToolkit Submodule
noncomputable section
section
variable {k K L σ : Type} [Field k] [Field K] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ]
structure frameInProof (z : σ → L) (D : σ → Derivation k L L) : Prop where
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
  ind : AlgebraicIndependent k z
  fin : FiniteDimensional (adjoin k (Set.range z)) L
  sep : Algebra.IsSeparable (adjoin k (Set.range z)) L
def arithmeticEqMvPolynomial (D : σ → Derivation k L L) (h : σ → L) : L := (Matrix.of fun a b => D a (h b)).det
def letIToAlgebra (α : K →+* L) (g : L) : K := letI := α.toAlgebra; Algebra.trace K L g
structure GenLinMonPerfectFieldData (p : ℕ) (z : σ → L) (C : L →+ L) : Prop where
  gen : ∀ g, ∃ h : (σ → Fin p) → L, g = ∑ α, h α ^ p * ∏ i, z i ^ (α i).1
  lin : ∀ a b, C (a ^ p * b) = a * C b
  mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0
end
def UniformBoundsCondition (P : ∀ (_ : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ], (σ → L) → (σ → Derivation k L L) → Prop) :
    Prop := ∀ (p : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] [CharP k p] [PerfectField k] z D,
  p.Prime → frameInProof z D → P p k L σ z D
def DetConditionCharPCondition : Prop := UniformBoundsCondition fun p _ _ _ _ _ _ _ _ z _ => ∃ C, GenLinMonPerfectFieldData p z C
def DetCondition_2 : Prop := UniformBoundsCondition fun p _ _ _ _ _ _ _ _ z D => ∀ C h, GenLinMonPerfectFieldData p z C → arithmeticEqMvPolynomial D h ≠ 0 → ∃ C', GenLinMonPerfectFieldData p h C' ∧ ∀ g, C (g * arithmeticEqMvPolynomial D h) = C' g * arithmeticEqMvPolynomial D h
def MapsToBallCondition : Prop := ∀ (p : ℕ) (K L σ : Type) [Field K] [Field L] [Fintype σ] [DecidableEq σ] [CharP K p] (α : K →+* L) (z : σ → K) C C',
  p.Prime → GenLinMonPerfectFieldData p z C → GenLinMonPerfectFieldData p (α ∘ z) C' → (∀ a, C' (α a) = α (C a)) ∧ ∀ g, letIToAlgebra α (C' g) = C (letIToAlgebra α g)

structure matrixInProof_2 where (q κ M δ c d D : ℕ)
structure mvPowerSeries_3 (ν : matrixInProof_2) (Ω Y R : Type) [Field Ω] [Field R] [Algebra Ω R] where
  t : Fin ν.q → Ω
  y : Fin ν.κ → Y
  x : Fin (ν.M + 1) → R
  m : Fin ν.D → R
  φ : R →ₐ[Ω] R
  lam : R
  τ : R →ₗ[Ω] R
namespace mvPowerSeries_3
variable {ν : matrixInProof_2} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : mvPowerSeries_3 ν Ω Y R)
def V : Submodule Ω R := span Ω (Set.range S.x)
def P : Submodule Ω R := span Ω (insert 1 (Set.range (algebraMap Y R ∘ S.y)))
def submoduleInProof_109 : Submodule Ω R := span Ω (Set.range fun i => S.lam * S.φ (S.x i))
def z : Fin ν.q ⊕ Fin ν.κ → R := algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y
def T (a : ℕ) : R →ₗ[Ω] R := S.τ ∘ₗ LinearMap.mulLeft Ω (S.lam⁻¹ ^ a)
def E : ℕ → ℕ → Submodule Ω R
  | 0, a => S.V ^ (a - (ν.κ + 1))
  | n + 1, a => S.V ^ (a - (ν.κ + 1)) ⊔ (E n (a * ν.δ)).map (S.T a)
structure SubringLamCondition (k : Type) [Field k] [Algebra k Ω] [Algebra k Y] [Algebra k R] : Prop where
  tow : IsScalarTower Ω Y R ∧ IsScalarTower k Ω Y ∧ IsScalarTower k Y R
  two : 2 ≤ ν.δ
  fr : (∃ D, frameInProof (k := k) S.t D) ∧ (∃ D, frameInProof (k := k) (Sum.elim (algebraMap Ω Y ∘ S.t) S.y) D) ∧
    ∃ D, frameInProof (k := k) S.z D ∧ arithmeticEqMvPolynomial D (S.φ ∘ S.z) ≠ 0 ∧ ∀ g, S.τ g = letIToAlgebra (S.φ : R →+* R) (g / arithmeticEqMvPolynomial D (S.φ ∘ S.z))
  lin : insert 1 (Set.range (algebraMap Y R ∘ S.y)) ⊆ span k (Set.range S.x)
  top : adjoin Ω (Set.range S.y) = ⊤
  bas : LinearIndependent Y S.m ∧ span Y (Set.range S.m) = ⊤ ∧ ∀ l, S.m l ∈ S.V ^ ν.d
  int : S.V ^ (ν.c + 1) ≤ S.P * S.V ^ ν.c ∧ ∀ j ≤ ν.c, ∀ g ∈ S.V ^ j, algebraMap Y R (Algebra.trace Y R g) ∈ S.P ^ j
  mNePolynomial : S.lam ≠ 0 ∧ S.τ ≠ 0 ∧ S.submoduleInProof_109 ≤ S.V ^ ν.δ ∧ S.V ^ (ν.c + ν.δ) ≤ S.submoduleInProof_109 * S.V ^ ν.c
structure FullImpl (a n e : ℕ) : Prop where
  le : ν.κ + 1 ≤ a
  adjoinLeSubmodule : ∀ j ≤ ν.c, (S.V ^ ((a + j) * ν.δ - a) * S.E n a).map (S.T (a + j)) ≤ S.V ^ j * S.E n a
  del : ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧ ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1))
variable {L : Type} [Field L] [Algebra Ω L] {m : ℕ} (ι : Fin m → R →ₐ[Ω] L)
def Z : Fin ν.q ⊕ Fin m × Fin ν.κ → L := Sum.elim (algebraMap Ω L ∘ S.t) fun i => ι i.1 (algebraMap Y R (S.y i.2))
variable (k : Type) [Field k] [Algebra k L]
def G {l : ℕ} (X : Fin l → R) (j j' : ℕ) : Submodule k L :=
  span k (insert 1 (Set.range (algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span k (Set.range (ι i ∘ X)) ^ j'
end mvPowerSeries_3
def DerivationSubringCondition (ν : matrixInProof_2) (k : Type) [Field k] (P : ∀ {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
    [Algebra k Ω], mvPowerSeries_3 ν Ω Y R → Prop) : Prop := ∀ (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  [Algebra k Ω] [Algebra k Y] [Algebra k R] (S : mvPowerSeries_3 ν Ω Y R), S.SubringLamCondition k → P S
def MvPolynomialEvalCondition_4 : Prop := ∀ ν, DerivationSubringCondition ν ℚ fun S => ∃ a n e, S.FullImpl a n e ∧ S.FullImpl (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a
def RationalPointInProof {ν : matrixInProof_2} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : mvPowerSeries_3 ν Ω Y R) (p a n : ℕ) :
    Prop := ∀ C, GenLinMonPerfectFieldData p S.z C → (∀ g ∈ S.V ^ (a * p - (ν.κ + 1)), C g ∈ S.E n a) ∧ ∀ h ∈ S.E n a,
  ∃ g ∈ S.V ^ (a * p - (ν.κ + 1)), ∀ c : Ω, C (c • g) = C (c • ∏ i, algebraMap Y R (S.y i) ^ (p - 1)) * h
def MvPolynomialAnalyticOnNhdCondition : Prop := ∀ ν a n e, ∀ᶠ p in atTop, p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k],
  DerivationSubringCondition ν k fun S => S.FullImpl a n e → RationalPointInProof S p a n
def ValuationConditionSubCondition : Prop := ∀ ν (p a n : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k], DerivationSubringCondition ν k fun {Ω _ R _ _ _ _ _ _ _} S =>
  RationalPointInProof S p a n → ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R)
    (s c j r : ℕ) C, GenLinMonPerfectFieldData p (S.Z ι) C → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → p = s * j + r → c + ν.κ + 1 ≤ a * r →
      span Ω (C '' (S.G ι k X (ν.q * s) a ^ j * S.G ι k S.x (ν.q * r) (a * r - (ν.κ + 1)) :)) = ∏ i, (S.E n a).map (ι i).toLinearMap

section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) (W' : ValuationSubring K')
def ValuationSubringOverCondition : Type := IsLocalRing.ResidueField W
instance : Field (ValuationSubringOverCondition W) := inferInstanceAs (Field (IsLocalRing.ResidueField W))
open Classical in
def submoduleInProof_2 (a : K) : ValuationSubringOverCondition W := if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0
def matrixInProof_20 (α : K →+* K') (β : ValuationSubringOverCondition W →+* ValuationSubringOverCondition W') : Prop := W'.comap α = W ∧ ∀ a, β (submoduleInProof_2 W a) = submoduleInProof_2 W' (α a)
class subringMvPolynomial_3 [Algebra K K'] where
  β : ValuationSubringOverCondition W →+* ValuationSubringOverCondition W'
  boundedDegreeRename_2 : matrixInProof_20 W W' (algebraMap K K') β
instance [Algebra K K'] [o : subringMvPolynomial_3 W W'] : Algebra (ValuationSubringOverCondition W) (ValuationSubringOverCondition W') := o.β.toAlgebra
def grpOver [Algebra K K'] [subringMvPolynomial_3 W W'] (U : Submodule K K') : Submodule (ValuationSubringOverCondition W) (ValuationSubringOverCondition W') := span _ (submoduleInProof_2 W' '' U)
variable (K) in
class subringPadicAlgCl : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
  reg : ∀ a : K, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ K)
end
def filterInProof : Filter ℕ := atTop ⊓ principal {p | p.Prime}
abbrev Wf := ∀ (K : Type) [Field K], ℕ → ValuationSubring K
structure KillingFormToSubmoduleCondition (W : Wf) : Prop where
  charPIsLocalRing : ∀ᶠ p in filterInProof, (W ℚ p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [subringPadicAlgCl K] (a : K), ∀ᶠ p in filterInProof, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [subringPadicAlgCl K] [subringPadicAlgCl K'] (α : K →+* K'), ∀ᶠ p in filterInProof, (W K' p).comap α = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [subringPadicAlgCl K] [subringPadicAlgCl K'] [Algebra K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], LinearIndependent (ValuationSubringOverCondition (W K p)) (submoduleInProof_2 (W K' p) ∘ g)
  valuationBound_15 : ∀ (K ι : Type) [Field K] [subringPadicAlgCl K] [Finite ι] (z : ι → K), AlgebraicIndependent ℚ z →
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W ℚ p) (W K p)], AlgebraicIndependent (ValuationSubringOverCondition (W ℚ p)) (submoduleInProof_2 (W K p) ∘ z)
def CharZeroCardCondition : Prop := ∃ W, KillingFormToSubmoduleCondition W
def ProCondition (P : ∀ (_ : Wf) (K K' : Type) [Field K] [Field K'] [subringPadicAlgCl K] [subringPadicAlgCl K'] [Algebra K K'], Prop) : Prop :=
  ∀ W, KillingFormToSubmoduleCondition W → ∀ (K K' : Type) [Field K] [Field K'] [subringPadicAlgCl K] [subringPadicAlgCl K'] [Algebra K K'], P W K K'
def ProConditionCharPCondition : Prop := ProCondition fun W K K' _ _ _ _ _ => (∀ᶠ p in filterInProof, Nonempty (subringMvPolynomial_3 (W K p) (W K' p)) ∧ CharP (ValuationSubringOverCondition (W K p)) p ∧ PerfectField (ValuationSubringOverCondition (W ℚ p))) ∧
  (∀ p [subringMvPolynomial_3 (W K p) (W K' p)] U a, a ∈ grpOver (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ submoduleInProof_2 _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], grpOver (W K p) (W K' p) (span K s) = span _ (submoduleInProof_2 _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (ValuationSubringOverCondition (W K p)) (submoduleInProof_2 (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], grpOver (W K p) (W K' p) (U * U') = grpOver _ _ U * grpOver _ _ U' ∧
    grpOver (W K p) (W K' p) (U ⊔ U') = grpOver _ _ U ⊔ grpOver _ _ U' ∧ (grpOver (W K p) (W K' p) U ≤ grpOver _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in filterInProof, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (submoduleInProof_2 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ submoduleInProof_2 (W K' p) g' = submoduleInProof_2 _ g)
def ProConditionFiniteDimensional : Prop := ProCondition fun W K K' _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)],
    Module.finrank (ValuationSubringOverCondition (W K p)) (ValuationSubringOverCondition (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (ValuationSubringOverCondition (W K p)) _ (submoduleInProof_2 (W K' p) a) = submoduleInProof_2 _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, frameInProof (k := ℚ) z D → ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W ℚ p) (W K p)],
    ∃ D', frameInProof (k := ValuationSubringOverCondition (W ℚ p)) (submoduleInProof_2 (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (submoduleInProof_2 _ a) = submoduleInProof_2 _ (D i a)
def FullCondition_2 : Prop := ∀ W, KillingFormToSubmoduleCondition W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [subringPadicAlgCl Ω] [subringPadicAlgCl Y] [subringPadicAlgCl R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : mvPowerSeries_3 ν Ω Y R), S.SubringLamCondition ℚ → S.FullImpl a n e → ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)] [subringMvPolynomial_3 (W Ω p) (W Y p)] [subringMvPolynomial_3 (W Y p) (W R p)]
    [subringMvPolynomial_3 (W ℚ p) (W Ω p)] [subringMvPolynomial_3 (W ℚ p) (W Y p)] [subringMvPolynomial_3 (W ℚ p) (W R p)], ∃ S' : mvPowerSeries_3 ν (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W Y p)) (ValuationSubringOverCondition (W R p)),
      S'.SubringLamCondition (ValuationSubringOverCondition (W ℚ p)) ∧ S'.FullImpl a n e ∧ S'.t = submoduleInProof_2 _ ∘ S.t ∧ S'.y = submoduleInProof_2 _ ∘ S.y ∧ S'.x = submoduleInProof_2 _ ∘ S.x ∧ S'.E n a = grpOver _ _ (S.E n a)

section
variable {L σ : Type} [Field L] [subringPadicAlgCl L] [Fintype σ] [DecidableEq σ]
def ValuationCondition (W : Wf) (z : σ → L) (s : ℕ) (G : Submodule ℚ L) (I : Finset ℕ) (H : ℕ → Submodule ℚ L) (U : Set L) : Prop :=
  ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W ℚ p) (W L p)] C, GenLinMonPerfectFieldData p (submoduleInProof_2 (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ grpOver (W ℚ p) (W L p) G ^ j * grpOver _ _ (H r), C g ∈ submoduleInProof_2 (W L p) '' U
def Dv {L σ : Type} [Field L] [CharZero L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over ℚ O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} ℚ, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def SubmoduleCharZeroCondition (P : ∀ {L σ : Type} [Field L] [subringPadicAlgCl L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule ℚ L → Finset ℕ → (ℕ → Submodule ℚ L) →
    (Set L → Prop) → Prop) : Prop := ∀ W, KillingFormToSubmoduleCondition W → ∀ (L σ : Type) [Field L] [subringPadicAlgCl L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  frameInProof (k := ℚ) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (ValuationCondition W z s G I H)
def UniformBoundsGeneralPosition : Prop := SubmoduleCharZeroCondition fun {L _ _ _ _ _} _ _ _ _ _ TwoFamGenSymData => ∃ M : Submodule ℚ L, M.FG ∧ TwoFamGenSymData M
def FiniteDimensionalFinrankCondition_2 : Prop := SubmoduleCharZeroCondition fun {L _ _ _ _ _} z s G I H TwoFamGenSymData => ∀ (M : Submodule ℚ L) O u i D (w : L), M.FG → TwoFamGenSymData M → frameInProof (k := ℚ) u D → Dv O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * arithmeticEqMvPolynomial D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * arithmeticEqMvPolynomial D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, TwoFamGenSymData M'
def SubringContainsSpecialLinear : Prop := SubmoduleCharZeroCondition fun {L _ _ _ _ _} _ _ _ _ _ TwoFamGenSymData => ∀ (M : Submodule ℚ L) (Ω : Type) [Field Ω] [subringPadicAlgCl Ω] [Algebra Ω L] (U : Submodule Ω L),
  M.FG → U.FG → TwoFamGenSymData M → TwoFamGenSymData U → TwoFamGenSymData (M ∩ U)
def FrameValuationCondition : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, frameInProof (k := ℚ) u D → Dv O u i →
  O.valuation (arithmeticEqMvPolynomial D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (arithmeticEqMvPolynomial D z * u i) < 1)
def FullCondition_3 : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [subringPadicAlgCl Ω] [subringPadicAlgCl Y] [subringPadicAlgCl R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : mvPowerSeries_3 ν Ω Y R), S.SubringLamCondition ℚ → S.FullImpl a n e → ∀ (L : Type) [Field L] [subringPadicAlgCl L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, frameInProof (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → valueGroupInProof O S.x ^ s ≤ valueGroupInProof O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, frameInProof (k := ℚ) u D → Dv O u i →
    O.valuation (g * arithmeticEqMvPolynomial D (S.Z ι) * u i) ^ s < max 1 (valueGroupInProof O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, valueGroupInProof O (ι j ∘ X) ^ a
def FullConditionCharZeroCondition : Prop := DetConditionCharPCondition → MvPolynomialAnalyticOnNhdCondition → ValuationConditionSubCondition → CharZeroCardCondition → ProConditionCharPCondition → ProConditionFiniteDimensional → FullCondition_2 → UniformBoundsGeneralPosition → FiniteDimensionalFinrankCondition_2 → SubringContainsSpecialLinear → FrameValuationCondition → FullCondition_3
def ValuationCondition_8 : Prop := MvPolynomialEvalCondition_4 → FullCondition_3 → CharZeroFamCondition_3

end
end UniformBoundedness.ReductionModP
