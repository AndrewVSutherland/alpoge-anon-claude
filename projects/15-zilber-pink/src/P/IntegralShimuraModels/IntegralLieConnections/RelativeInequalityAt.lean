import P.IntegralShimuraModels.EtaleCompletions.AlgebraicNumbers
import P.PadicFrobeniusMethod.LocalFrobeniusData.ContainsSpecialLinearPolynomial
import P.PureShimuraVarieties.GaloisActionOnPoints.RTendstoUniformlyOn

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections
open Matrix MvPolynomial Filter Topology
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is AlgebraicNumbersImpl)
open matrixInProof_3 (DepTauCardDepData Frame FrameMatrixCondition AddSubgroupMonoEqZeroOfNegEqZeroOf idealEqFinrank)

section
variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] {N N' n : ℕ}
def continuousInProof_2 (c : Fin N → FlipCondition N A) (x : MatrixMvPolynomialCondition N A) : FlipCondition N A := ∑ i, x i • c i
def Lie (c : Fin N → FlipCondition N A) : Prop := (∀ i j k, c i k j = -c j k i) ∧ ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k
def constantCoeffEqAdd (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) : MvPolynomial (Fin N') B :=
  eval₂ (C.comp φ) (g.map C *ᵥ X) Q
variable (A N n) in
structure RangeIsAlgClosedCondition where
  t : Fin n → A
  d : Fin n → Derivation ℤ A A
  c : Fin N → FlipCondition N A
  h : MatrixMvPolynomialCondition N A
  Γ : Fin n → FlipCondition N A
  l : Matrix (Fin n) (Fin N) A
  τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A
namespace RangeIsAlgClosedCondition
variable (P : RangeIsAlgClosedCondition A N n) (φ : A →+* B)
def ad (x : MatrixMvPolynomialCondition N B) : FlipCondition N B := continuousInProof_2 (fun i => (P.c i).map φ) x
def supportMemIdeal (w : List (Fin n)) (b : Fin n) : MatrixMvPolynomialCondition N A := w.foldr (fun i r => P.d i ∘ r + r ᵥ* P.Γ i) (P.l b)
def isIntegralToSubring (d : Derivation ℤ B B) : FlipCondition N B := ∑ j, d (φ (P.t j)) • (P.Γ j).map φ
def affineHeightIdeal (d : Derivation ℤ B B) : Prop := ∀ a, d (φ a) = ∑ j, d (φ (P.t j)) * φ (P.d j a)
structure SubringLamCondition : Prop where
  dt : ∀ i j, P.d i (P.t j) = (if i = j then 1 else 0) ∧ ∀ a, P.d i (P.d j a) = P.d j (P.d i a)
  lie : Lie P.c
  grImpl : continuousInProof_2 P.c P.h ^ 3 = continuousInProof_2 P.c P.h ∧ P.l * continuousInProof_2 P.c P.h = -P.l
  aevalEqPolynomial : ∀ i j, P.Γ i * P.c j - P.c j * P.Γ i = (P.c j).map (P.d i) + continuousInProof_2 P.c ((P.Γ i)ᵀ j)
  evalEqZero_7 : ∀ i j, (P.Γ j).map (P.d i) - (P.Γ i).map (P.d j) = P.Γ i * P.Γ j - P.Γ j * P.Γ i
  flipCondition : ∀ i b, P.supportMemIdeal [i] b ⬝ᵥ P.h = if i = b then -1 else 0
  gen : Submodule.span A {r | ∃ w b, r = P.supportMemIdeal w b} = ⊤
structure EncPrimrecCondition (P' : RangeIsAlgClosedCondition A' N n) (φ' : A' →+* B) (D : Fin n → Derivation ℤ B B) (c : FlipCondition N B) : Prop where
  ext : ∀ i, (∀ a, D i (φ a) = φ (P.d i a)) ∧ P'.affineHeightIdeal φ' (D i)
  lie : IsUnit c ∧ ∀ x, c * P.ad φ x = P'.ad φ' (c *ᵥ x) * c
  linearMapIff : P'.ad φ' (φ' ∘ P'.h) *ᵥ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h
  flat : ∀ i, c.map (D i) + c * (P.Γ i).map φ = P'.isIntegralToSubring φ' (D i) * c
  jac : P'.l.map φ' * c = (of fun b i => D i (φ' (P'.t b))) * P.l.map φ
def mvPolynomialInProof_6 (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (P' : RangeIsAlgClosedCondition B N n) : Prop := P'.h = φ ∘ P.h ∧ P'.l = P.l.map φ ∧
  (∀ i, P'.c i = (P.c i).map φ) ∧ (∀ Q ∈ 𝒬, P'.τ Q = MvPolynomial.map φ (P.τ Q)) ∧
    ∀ i, P'.t i = φ (P.t i) ∧ P'.Γ i = (P.Γ i).map φ ∧ ∀ a, P'.d i (φ a) = φ (P.d i a)
end RangeIsAlgClosedCondition
def matrixMembership (s : DepTauCardDepData) (B : Type) [CommRing B] : FlipCondition s.N B := diagonal fun a => ((s.w a : ℕ) : B) - 1
variable {s : DepTauCardDepData} (P : RangeIsAlgClosedCondition A s.N n) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (φ : A →+* B) (g : FlipCondition s.N B)
def matrixSubmoduleZMod : Prop := IsUnit g ∧ (∀ x, g * P.ad φ x = ad s.L B (g *ᵥ x) * g) ∧ g * P.ad φ (φ ∘ P.h) = matrixMembership s B * g
def subsemiringDep : Prop := matrixSubmoduleZMod P φ g ∧ ∀ Q ∈ 𝒬, constantCoeffEqAdd (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q)
def addSubgroupLam (d : Derivation ℤ B B) (a : MatrixMvPolynomialCondition s.N B) : Prop := P.affineHeightIdeal φ d ∧ g.map d + g * P.isIntegralToSubring φ d = ad s.L B a * g
def PrimeIsAlgClosedCondition_13 : Prop := ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
  (x : A →+* k), (∀ a, x a ^ p ^ e = x a) → ∃ (R : Type) (_ : CommRing R) (ι : A →+* R) (g : FlipCondition s.N R) (y : R →+* k),
    ι.Etale ∧ subsemiringDep P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
end
def subfieldInProof_2 (s : DepTauCardDepData) (B : Type) [CommRing B] : Prop := IsUnit (2 : B) ∧ IsUnit (isKillingDistinct s.L B).det
def UniformBoundsCondition (Q : ∀ (s : DepTauCardDepData) {A B : Type} [CommRing A] [CommRing B], RangeIsAlgClosedCondition A s.N s.m → (A →+* B) → Prop) : Prop :=
  ∀ (s : DepTauCardDepData) (A B : Type) [CommRing A] [CommRing B] (P : RangeIsAlgClosedCondition A s.N s.m) (φ : A →+* B), P.SubringLamCondition → subfieldInProof_2 s B → Q s P φ
def IdealQuotientCondition_2 : Prop := UniformBoundsCondition fun s {_ B} _ _ P φ => ∀ (I : Ideal B) (g : FlipCondition s.N B), I * I = ⊥ →
  matrixSubmoduleZMod P ((Ideal.Quotient.mk I).comp φ) (g.map (Ideal.Quotient.mk I)) → ∃ g', matrixSubmoduleZMod P φ g' ∧ ∀ i j, (g' - g) i j ∈ I
def ClosureIsPreconnectedCondition : Prop := UniformBoundsCondition fun s {_ B} _ _ P φ => ∀ g, matrixSubmoduleZMod P φ g → (∀ d, P.affineHeightIdeal φ d → ∃! a, addSubgroupLam P φ g d a) ∧
  (∀ d d' a a', addSubgroupLam P φ g d a → addSubgroupLam P φ g d' a' → (∀ b, d (d' b) = d' (d b)) → d ∘ a' - d' ∘ a = ad s.L B a *ᵥ a') ∧
  ∀ (d : Fin s.m → Derivation ℤ B B) (a : Fin s.m → MatrixMvPolynomialCondition s.N B), (∀ i, addSubgroupLam P φ g (d i) (a i)) →
    IsUnit (of fun i j => d i (φ (P.t j))).det → IsUnit (of fun i j => a i (s.low j).1).det
def SubfieldCondition_2 : Prop := ∀ (s : DepTauCardDepData) (A A' B R : Type) [CommRing A] [CommRing A'] [CommRing B] [CommRing R] (P : RangeIsAlgClosedCondition A s.N s.m)
  (P' : RangeIsAlgClosedCondition A' s.N s.m) φ φ' D (c : FlipCondition s.N B) (β : B →+* R) g g', subfieldInProof_2 s R → P.EncPrimrecCondition φ P' φ' D c → matrixSubmoduleZMod P (β.comp φ) g →
    matrixSubmoduleZMod P' (β.comp φ') g' → AddSubgroupMonoEqZeroOfNegEqZeroOf (g' * c.map β * g⁻¹) ∧ FrameMatrixCondition s 1 (g' * c.map β * g⁻¹) ∧ ∀ d a a', addSubgroupLam P (β.comp φ) g d a →
      addSubgroupLam P' (β.comp φ') g' d a' → (∀ b, d (β b) = ∑ j, d (β (φ (P.t j))) * β (D j b)) →
        (g' * c.map β * g⁻¹).map d + g' * c.map β * g⁻¹ * ad s.L R a = ad s.L R a' * (g' * c.map β * g⁻¹)
def MvPolynomialTopCondition : Prop := ∀ (N n : ℕ) (A A' B : Type) [CommRing A] [CommRing A'] [CommRing B] (P : RangeIsAlgClosedCondition A N n) (P' : RangeIsAlgClosedCondition A' N n) φ φ' D
  (c : FlipCondition N B) (J : FlipCondition n B), P.SubringLamCondition → P'.SubringLamCondition → P.EncPrimrecCondition φ P' φ' D c → (of fun b i => D i (φ' (P'.t b))) * J = 1 →
    (∀ c', P.EncPrimrecCondition φ P' φ' D c' → c' = c) ∧ ∀ S : Subring B, φ.range ≤ S → φ'.range ≤ S → (∀ i, ∀ a ∈ S, D i a ∈ S) →
      (∀ i j, J i j ∈ S) → ∀ i j, c i j ∈ S ∧ c⁻¹ i j ∈ S
def ModelSequenceOfBlowupsCondition_2 : Prop := ∀ (N n : ℕ) (B : Type) [CommRing B] (P' : RangeIsAlgClosedCondition B N n) 𝒬, P'.SubringLamCondition → ∃ S : Finset B, ∀ (A : Type) [CommRing A]
  (φ : A →+* B), Function.Injective φ → (∀ a ∈ S, a ∈ φ.range) → (∀ i a, P'.d i (φ a) ∈ φ.range) → ∃ P : RangeIsAlgClosedCondition A N n, P.SubringLamCondition ∧ P.mvPolynomialInProof_6 φ 𝒬 P'
def IsAlgebraicInlIdentityCondition {N l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := (∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k],
    ChevalleyGroups.SubringLamCondition c (⊤ : Subring k) → ∀ g : FlipCondition N k, (g ∈ ChevalleyGroups.G H ⊤ ⊤ ↔ Lie.IsUnitCondition H.L g ∧
      ∀ Q ∈ 𝒬, constantCoeffEqAdd (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) ∧ ∀ μ, g ∈ ChevalleyGroups.G H (ChevalleyGroups.evalGt ⊤ μ) ⊤ ↔
        g ∈ ChevalleyGroups.G H ⊤ ⊤ ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ) ∧
  (∃ S : Finset (FlipCondition N ℚ), ∀ g, Lie.IsUnitCondition H.L g → ∃ δ ∈ S, ∃ k ∈ ChevalleyGroups.G H ⊤ ⊤, g = k * idealEqFinrank δ) ∧
  ∀ Z, ad H.L ℂ Z ^ 3 = 0 → Lie.expBound_7 H.L Z ∈ ChevalleyGroups.G H ⊤ ⊤
def SubalgebraStdCondition_3 : Prop := ∀ N l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l), ChevalleyGroups.Std H → ∃ 𝒬, IsAlgebraicInlIdentityCondition H 𝒬
structure submoduleInProof_7 (s : DepTauCardDepData) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop where
  hasFDerivAtIdentity : s.L = H.L ∧ ChevalleyGroups.Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ
  inv : IsAlgebraicInlIdentityCondition H 𝒬
def IsAlgClosedCharZeroCondition_5 (Q : ∀ (s : DepTauCardDepData) {A : Type} [CommRing A], RangeIsAlgClosedCondition A s.N s.m → Finset (MvPolynomial (Fin s.N) ℤ) → Prop) : Prop :=
  ∀ (s : DepTauCardDepData) l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) μ 𝒬 (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : RangeIsAlgClosedCondition A s.N s.m), submoduleInProof_7 s H μ 𝒬 → P.SubringLamCondition → (∀ ε : A →+* ℂ, ∃ g, subsemiringDep P 𝒬 ε g) → Q s P 𝒬
def BaseConditionContainsSpecialLinear : Prop := ∀ (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R], Algebra.Smooth A R → IsReduced R
def TorsionPointsIsOfFinAddOrder : Prop := IsAlgClosedCharZeroCondition_5 fun s {A} _ P 𝒬 => ∃ (N₀ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : FlipCondition s.N R), 0 < N₀ ∧ ι.Smooth ∧
  subsemiringDep P 𝒬 ι g₀ ∧ ∀ (k : Type) [Field k] (x : A →+* k), (N₀ : k) ≠ 0 → (IsAlgClosed k → ∃ g, subsemiringDep P 𝒬 x g) ∧
    ∀ g, subsemiringDep P 𝒬 x g → ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g
def CharPPrimeCondition : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] (ι : A →+* R) (y : R →+* k) (p e : ℕ) [CharP k p], p.Prime →
  0 < e → ι.Smooth → (∀ r, y r ^ p ^ e = y r) → ∃ (R' : Type) (_ : CommRing R') (ψ : R →+* R') (y' : R' →+* k),
    (ψ.comp ι).Etale ∧ y'.comp ψ = y ∧ ∀ r, y' r ^ p ^ e = y' r
def ContainsSpecialLinearSubmodule : Prop := IsAlgClosedCharZeroCondition_5 fun _ {_} _ P 𝒬 => PrimeIsAlgClosedCondition_13 P 𝒬
def SubalgebraLieCondition : Prop := ChevalleyGroups.ForAllDataIsLocalRingCondition_2 → TorsionPointsIsOfFinAddOrder → CharPPrimeCondition → ContainsSpecialLinearSubmodule
def LieTraceCondition : Prop := ∀ N (c : Fin N → FlipCondition N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 → continuousInProof_2 c h ^ 3 = continuousInProof_2 c h →
  (∀ z, continuousInProof_2 c z * continuousInProof_2 c h = 0 → z = 0) → ∃ (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l) (μ : Fin l → ℤ) (g : FlipCondition N ℂ), ChevalleyGroups.Std H ∧ IsUnit g ∧
    (∀ x, g * continuousInProof_2 c x = ad H.L ℂ (g *ᵥ x) * g) ∧ g * continuousInProof_2 c h = (diagonal fun i => ((-(H.wt i ⬝ᵥ μ) : ℤ) : ℂ)) * g
def MvPolynomialTotalDegreeCondition_3 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E] [StarModule ℂ E] (n : ℕ)
  (ρ Q : E → Fin n → ℂ) v, AnalyticAt ℂ ρ v → Differentiable ℂ Q → (∀ᶠ u in 𝓝 v, ρ u ⬝ᵥ Q (star u) = 0) → ∀ u, ρ v ⬝ᵥ Q u = 0

section
variable {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate)
def Val (A : Subgroup T.G) (x : T.X) (a : T.F) (c : ℂ) : Prop := ∃ j, ∃ f ∈ T.aevalEqU A, ∃ g ∈ T.aevalEqU A, T.matrixInProof_16 j f ∧ T.matrixInProof_16 j g ∧
  T.ev x g ≠ 0 ∧ T.φ a * T.ι g = T.ι f ∧ c * T.ev x g = T.ev x f
def PbImpl (g : T.G) (π : T.F →+* T.F) : Prop := ∀ a, T.φ (π a) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ a)
def AlgImpl (x : T.X) : Prop := ∀ a c, Val ⊥ x a c → IsAlgebraic ℚ c
structure subalgebraInProof_5 (n : ℕ) where
  I : Fin (T.n + 1) → m.κ
  hn : n = T.n
  t : Fin n → T.F
  d : Fin n → Derivation ℤ T.F T.F
  ht : ∀ b, T.φ (t b) = T.ι (m.z (I (b.cast hn).succ)) / T.ι (m.z (I 0)) ∧ ∀ i, d i (t b) = if i = b then 1 else 0
structure continuousOnFinsetSum (n : ℕ) extends subalgebraInProof_5 m n where
  e : ℕ
  u : T.R
  cs : Finset AlgebraicNumbersImpl
  A : Subring T.F
  hu : T.matrixInProof_16 e u ∧ ∃ c ∈ m.χ, ∃ u', u = m.z (I 0) * m.J I * m.optionEquivLeftEqZero c * u' ∧
    {u', m.J I} ⊆ (Subring.closure (algebraMap AlgebraicNumbersImpl T.R '' cs ∪ Set.range m.z) : Set T.R)
  hA : A.map T.φ = .closure (insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap AlgebraicNumbersImpl T.R q)) '' cs ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0))))
  st : ∀ i, ∀ a ∈ A, d i a ∈ A
variable {m} {n : ℕ}
def subalgebraInProof_5.subalgebraInProof (c : subalgebraInProof_5 m n) (x : T.X) : Prop := T.ev x (m.z (c.I 0) * m.J c.I) ≠ 0
def subalgebraInProof_5.SrcCompatAevalIffTgtData (c : subalgebraInProof_5 m n) {A : Subring T.F} {N : ℕ} (P : RangeIsAlgClosedCondition A N n) : Prop := ∀ b, P.t b = c.t b ∧ ∀ a, P.d b a = c.d b a
def continuousOnFinsetSum.RelativeInequalityAt (a : continuousOnFinsetSum m n) (x : T.X) (ε : a.A →+* ℂ) : Prop := T.ev x a.u ≠ 0 ∧ ∀ f : a.A, Val m.Γ x f (ε f)
end
def FiniteDimensionalFinrankCondition_2 : Prop := ∀ T : subgroupInProof, (∀ A x, ∃ (L : Subring T.F) (ε : L →+* ℂ), (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧
    ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L) ∧ (∀ g : T.G, ∃ π, PbImpl g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) ∧ ∀ (m : T.AlgebraicNumbersMatrixIntermediate) n,
  (n = T.n → ∀ x, ∃ c : subalgebraInProof_5 m n, c.subalgebraInProof x) ∧ ∀ c : subalgebraInProof_5 m n, (∀ (d : Derivation ℤ T.F T.F) a, d a = ∑ j, d (c.t j) * c.d j a) ∧
    ∀ x, c.subalgebraInProof x → ∀ i a z, Val m.Γ x a z → ∃ z', Val m.Γ x (c.d i a) z'
def SubgroupSubalgebraCondition_2 : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) n (c : subalgebraInProof_5 m n) x (S : Finset T.F), c.subalgebraInProof x → (∀ a ∈ S, ∃ z, Val m.Γ x a z) →
  ∃ a : continuousOnFinsetSum m n, a.tosubalgebraInProof_5 = c ∧ T.ev x a.u ≠ 0 ∧ ∀ f ∈ S, f ∈ a.A
def FamIsAlgClosedCondition : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) n, (∀ a : continuousOnFinsetSum m n, Algebra.FiniteType ℤ a.A ∧ (∀ x, T.ev x a.u ≠ 0 → ∃ ε, a.RelativeInequalityAt x ε) ∧
    (a.u ≠ 0 → ∀ ε : a.A →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.RelativeInequalityAt x (σ.toRingHom.comp ε))) ∧
  ∀ u : T.X → T.R, (∀ x, u x ∈ T.aevalEqU m.Γ ∧ T.ev x (u x) ≠ 0) → ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.aevalEqU m.Γ) ∧ m.optionEquivLeftEqZero c ^ k = ∑ j, b j * u (x j)

section
variable {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) {s : DepTauCardDepData} {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l)
  (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ)
structure submoduleInProof_22 extends continuousOnFinsetSum m s.m where
  P : RangeIsAlgClosedCondition A s.N s.m
  ok : P.SubringLamCondition ∧ tosubalgebraInProof_5.SrcCompatAevalIffTgtData P ∧ PrimeIsAlgClosedCondition_13 P 𝒬
  E : MatrixMvPolynomialCondition D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  fr : ∀ x ε, tocontinuousOnFinsetSum.RelativeInequalityAt x ε → (∃ g, subsemiringDep P 𝒬 ε g) ∧ (∀ g, matrixSubmoduleZMod P ε g → Frame s (o.pr x) (g * E (o.pr x)) ∧
      (subsemiringDep P 𝒬 ε g → ∃ k ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), g * E (o.pr x) = k * E₀)) ∧
    (∀ γ ∈ m.Γ, E (o.pr (γ • x)) * idealEqFinrank (o.mat γ) = E (o.pr x)) ∧
    (AlgImpl x → ∀ a, AdelicGaloisAction.HdImpl D (o.pr x) a → ∀ i, IsAlgebraic ℚ ((E (o.pr x) *ᵥ comapIdentity (isAdicCompleteIdeal a)) i))
  constantCoeffEqAlgebraMap : ∀ x w, T.ev x u ≠ 0 → D.MetricBallCondition w → w 0 = o.pr x → ∃ ε : ℂ → A →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), tocontinuousOnFinsetSum.RelativeInequalityAt (o.sec (w z)) (ε z) ∧
    (∀ a, HasDerivAt (ε · a) (∑ j, deriv (ε · (P.t j)) z * ε z (P.d j a)) z) ∧ ∀ i k, HasDerivAt (fun z => E (w z) i k)
      (((∑ j, deriv (ε · (P.t j)) z • (P.Γ j).map (ε z)) * E (w z)) i k) z
variable {o m H 𝒬 E₀}
def DenEqvCondition (a b : submoduleInProof_22 o m H 𝒬 E₀) : Prop := ∀ g π, PbImpl g π → ∃ c, a.P.EncPrimrecCondition a.A.subtype b.P (π.comp b.A.subtype) a.d c ∧
  ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) b.u ≠ 0 → ∃ c₀ : FlipCondition s.N ℂ, (∀ i j, Val ⊥ x (c i j) (c₀ i j)) ∧
    b.E (o.pr (g • x)) * idealEqFinrank (o.mat g) = c₀ * a.E (o.pr x)
end
def SubalgebraEndCondition (Q : ∀ {T : subgroupInProof} {D : Dt}, SubgroupMatRangeMatData T D → T.AlgebraicNumbersMatrixIntermediate → Prop) : Prop :=
  ∀ (T : subgroupInProof) (D : Dt) (o : SubgroupMatRangeMatData T D) (C : D.BaseBaseIsAlgebraicYData) m, Is o 1 C 3 m → Q o m
def spanSubmoduleZMod : Prop := SubalgebraEndCondition fun {T D} o m => ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l), ∃ μ 𝒬 E₀, ∃ (r : ℕ) (a : Fin r → submoduleInProof_22 o m H 𝒬 E₀),
  submoduleInProof_7 s H μ 𝒬 ∧ (∀ x, D.FiniteDimensionalStarCondition (o.pr x) → AlgImpl x) ∧ (∀ i j, DenEqvCondition (a i) (a j)) ∧ ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.aevalEqU m.Γ) ∧ m.optionEquivLeftEqZero c ^ k = ∑ j, b j * (a j).u

end PureShimura.IntegralLieConnections
