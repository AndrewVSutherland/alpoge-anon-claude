import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.IntegralShimuraModels.AutomorphicGradedModel.MvPolynomialAevalCondition
import P.IntegralShimuraModels.MaximalSpecialFiniteness.IsHomogeneousAevalCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius Matrix MvPolynomial
open matrixInProof_3 (valuationSubringInProof DenEqvCondition DimFinrankCondition isAlgebraicIff algebraicIndependentEqZero ActValidCondition MvPolynomialIsHomogeneousCondition_4 ValuationSubringIdealCondition lamInProof IntermediateFieldIsAlgebraic SubMembershipCoprimeRedUData)

def existsSingle_2 (b : ℕ) : dualNumber := .adjoin ℚ {z | IsAlgebraicSubringCondition b z}
def Bp (b : ℕ) (P : ∀ p, valuationSubringInProof p → Prop) : Prop := Ab b fun p V => ∀ h, P p ⟨V, h⟩
def BsImpl (b : ℕ) (P : ∀ p, valuationSubringInProof p → Prop) : Prop := Bp b fun p v => InjInjectivePadicValNatData (existsSingle_2 b) v.V p → P p v
section
variable {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (R : ℕ)
def inlEqPow (x : T.X) : m.κ → ℂ := fun i => T.ev x (m.z i)
def submoduleAddSubmonoid (f : T.R) : Prop := ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, matrixInProof_9 R P ∧ f = aeval m.z P
def SubringMonoCondition (f : T.R) : Prop := ∃ Q : Polynomial T.R, Q.Monic ∧ Q.natDegree ≤ R ∧ (∀ i, submoduleAddSubmonoid m R (Q.coeff i)) ∧ Q.eval f = 0
def modelInProof_2 : Prop := ContainsSpecialLinearImpl R ∧ Fintype.card m.κ ≤ R ∧ m.e ≤ R ∧ T.n ≤ R ∧ T.k ≤ R ∧ ElimCardValuationSubringCondition R (· ∈ Set.range (inlEqPow m))
def ModelElimCondition : Prop := modelInProof_2 m R ∧ ∀ I, submoduleAddSubmonoid m R (m.J I)
def elimInProof_4 (x : T.X) : Prop := MvPolynomialMatrixCondition ℂ R (inlEqPow m x)
def subgroupInProof_8 (m' : T.AlgebraicNumbersMatrixIntermediate) (g : T.G) : Prop := ∀ j, SubringMonoCondition m R (T.ρ g⁻¹ (m'.z j))
def GeneralPositionImpl (ξ : T.X) : Prop := Function.Injective (T.ev ξ)
def Ls {T₀ : subgroupInProof} (m₀ : T₀.AlgebraicNumbersMatrixIntermediate) (L : matrixInProof_25 T₀ T) : Prop := L.N ≤ R ∧ ∀ a i, SubringMonoCondition m R (L.lam a (m₀.z i))
end
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def CharZeroCondition_7 (P : ∀ T : subgroupInProof, T.AlgebraicNumbersMatrixIntermediate → ℕ → Prop) : Prop := ∀ T m R, modelInProof_2 m R → P T m R
def SubalgebraEndCondition_5 (P : ∀ T : subgroupInProof, T.AlgebraicNumbersMatrixIntermediate → ℕ → Prop) : Prop := ∀ T m R, ModelElimCondition m R → P T m R

def SubringMatrixCondition_5 : Prop := K.subringInProof_3 ℂ fun α β _ _ R => ∀ (a : α) (b : β) (c : ℂ), SubmoduleMatrixCondition ℂ R a b → SubmoduleMatrixCondition ℂ R (a, b) c → SubmoduleMatrixCondition ℂ (F R) a c
def CardConditionCardCondition : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (A : Matrix μ ν (MvPolynomial σ AlgebraicNumbersImpl)), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R →
  Fintype.card ν ≤ R → (∀ i j, matrixInProof_9 R (A i j)) → Ab (F R) fun _ V => ∀ L, existsSingle_2 R ≤ L → ∀ x, (∀ i a, ((A *ᵥ x) i).coeff a ∈ V.comap (algebraMap AlgebraicNumbersImpl ℂ) ∧
    (((A *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, A *ᵥ y = A *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L
def CardAlgebraicIndependentCondition : Prop := CharZeroCondition_7 fun T m R => (RingHom.ker (aeval m.z : MvPolynomial m.κ AlgebraicNumbersImpl →ₐ[AlgebraicNumbersImpl] T.R) = .span {P | matrixInProof_9 (F R) P ∧ aeval m.z P = 0}) ∧
  (∃ ξ : T.X, GeneralPositionImpl ξ) ∧ (∃ x, elimInProof_4 m (F R) x) ∧ ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ), (∀ i, |s i| ≤ F R ∧ ∀ b, |π b i| ≤ F R) ∧
    let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    AlgebraicIndependent AlgebraicNumbersImpl x ∧ ∀ i, IsIntegral (Algebra.adjoin AlgebraicNumbersImpl (Set.range x)) (m.z i) ∧ ∃ D ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range x), D ≠ 0 ∧
      D * m.z i ∈ Algebra.adjoin AlgebraicNumbersImpl (insert (∑ i, s i • m.z i) (Set.range x))
def GeneralPositionMatrixCondition : Prop := CharZeroCondition_7 fun T m R => ∀ f, (∀ ξ, GeneralPositionImpl ξ → SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (T.ev ξ f) → SubringMonoCondition m (F R) f) ∧ (SubringMonoCondition m R f →
  (∀ x, SubmoduleMatrixCondition ℂ (F R) (inlEqPow m x) (T.ev x f)) ∧ (Ab R fun _ V => f ∈ m.B V ⊥) ∧ (∀ j ≤ R, T.matrixInProof_16 j f → f ∈ T.aevalEqU m.Γ → submoduleAddSubmonoid m (F R) f) ∧
    ∃ A, HeckeFrobenius.subringInProof m A ∧ f ∈ T.aevalEqU A ∧ A.relIndex m.Γ ∣ R.factorial)
def AddSubgroupMatrixCondition_2 : Prop := CharZeroCondition_7 fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R), Fintype.card ι ≤ R → (∀ i, SubringMonoCondition m R (u i)) →
  ElimCardValuationSubringCondition (F R) (· ∈ Set.range fun x => (inlEqPow m x, fun i => T.ev x (u i)))
def intermediateFieldAlgebraicNumbers_2 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) {ι : Type} (a : ι → T.R) (f : T.R) : Prop :=
  ∃ q ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z ∪ Set.range a), q ≠ 0 ∧ q * f ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z ∪ Set.range a)
def IsAlgClosedCharZeroCondition_5 (P : ∀ (T : subgroupInProof) (_ : T.AlgebraicNumbersMatrixIntermediate) (_ : ℕ) (ι : Type) [Fintype ι], (ι → T.R) → Prop) : Prop := CharZeroCondition_7 fun T m R =>
  ∀ (ι : Type) [Fintype ι] (a : ι → T.R), Fintype.card ι ≤ R → (∀ i, SubringMonoCondition m R (a i) ∧ ∃ j ≤ R, T.matrixInProof_16 j (a i)) → P T m R ι a
def DetCardCondition : Prop := IsAlgClosedCharZeroCondition_5 fun T m R _ _ a => ∃ s : Finset T.R, s.card ≤ F R ∧ (∀ u ∈ s, intermediateFieldAlgebraicNumbers_2 m a u ∧ SubringMonoCondition m (F R) u ∧ ∃ j ≤ F R, T.matrixInProof_16 j u) ∧
  ∀ f, intermediateFieldAlgebraicNumbers_2 m a f → f ∈ Submodule.span (m.A ⊤ ⊤) (s : Set T.R)
def SubringAnalyticOnNhdCondition : Prop := IsAlgClosedCharZeroCondition_5 fun T m R ι _ a => ∀ (u : ι → T.R), ∀ j ≤ R, a ≠ 0 → (∀ i, T.matrixInProof_16 j (u i) ∧ intermediateFieldAlgebraicNumbers_2 m a (u i) ∧ ∀ l, u i * a l = u l * a i) →
  (∀ x, ∃ i, T.ev x (u i) ≠ 0) → ∃ c : AlgebraicNumbersImpl, c ≠ 0 ∧ ∀ i, SubringMonoCondition m (F R) (c • u i)
def SubmoduleAnalyticOnNhdCondition : Prop := CharZeroCondition_7 fun T m R => ∀ ξ (e : T.Ω →+* ℂ) (t t' : Fin T.n → T.F), GeneralPositionImpl ξ → (∀ f, e (T.ι f) = T.ev ξ f) →
  SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (fun b => (e (T.φ (t b)), e (T.φ (t' b)))) → SubmoduleMatrixCondition ℂ (F R) (inlEqPow m ξ) (e (T.integralIdentity t' / T.integralIdentity t))

def SubgroupSubmoduleCondition : Prop := SubalgebraEndCondition_5 fun T m R => ∃ π s d D, d ≤ F R ∧ T.matrixInProof_16 d D ∧ ∀ b, F R ≤ b → m.submoduleInProof_43 (existsSingle_2 b) ∧ Ab (F b) fun p V => m.ValuationCondition V (existsSingle_2 b) π s p ∧
  ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), IntegralExpansions.mvPowerSeries r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, mvPowerSeries_7 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.matrixInProof_16 (d + j) a.1 ∧ r D' * b = r a
def FullCondition_2 : Prop := CharZeroCondition_7 fun T m R => (∀ m' g, modelInProof_2 m' R → subgroupInProof_8 m R m' g → subgroupInProof_8 m' (F R) m g⁻¹ ∧ (∀ f, SubringMonoCondition m' R f → SubringMonoCondition m (F R) (T.ρ g⁻¹ f)) ∧
  (∀ x, elimInProof_4 m R x → elimInProof_4 m' (F R) (g • x)) ∧ Ab (F R) fun _ V => m.subsemiringDep V m' g) ∧ (∀ x, elimInProof_4 m R x → Ab R fun _ V => m.Pt V x) ∧
    (m.DifferentiableExpCondition_2 ⊤ → Ab (F R) fun _ V => m.DifferentiableExpCondition_2 V)
def IsAlgClosedMvPolynomialCondition : Prop := CharZeroCondition_7 fun T m R => ∀ (ι : Type) [Fintype ι] (f : T.R) (u : ι → T.R), Fintype.card ι ≤ R → SubringMonoCondition m R f → (∀ i, SubringMonoCondition m R (u i)) →
  ∀ P : ℕ → ValuationSubring ℂ → Prop, (P = fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))) → PrimeValuationSubringCondition P → Ab (F R) P
def ElimMatrixCondition : Prop := CharZeroCondition_7 fun T m R => ∀ d ≤ R, ∀ X : Set T.X, (∀ x ∈ X, elimInProof_4 m R x) →
  (∀ f ∈ T.aevalEqU m.Γ, T.matrixInProof_16 d f → (∀ x ∈ X, T.ev x f = 0) → f = 0) → Ab (F R) fun _ V => MatrixValuationCondition m V d X
def CharZeroMatrixCondition_2 : Prop := CharZeroCondition_7 fun T m R => Ab (F R) fun _ V => ∀ x (k : dualNumber) (σ : ℂ ≃+* ℂ), m.Pt V x → m.RationalPointInProof k x →
  (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ a ∈ existsSingle_2 (F R), σ a = a) → σ ∘ inlEqPow m x = inlEqPow m x →
    ∀ f, SubringMonoCondition m R f → σ (T.ev x f) = T.ev x f
def MvPolynomialSubgroupCondition : Prop := CharZeroCondition_7 fun T₁ m₁ R => ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) (L : matrixInProof_25 T T₁), modelInProof_2 m R → Ls m₁ R m L → Ab (F R) fun _ V =>
  (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧ ∀ y, m₁.Pt V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.Pt V (t • L.l y)
def ForAllDataIsOpenCondition : Prop := CharZeroCondition_7 fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ w : List T.G, (∀ g ∈ w, g ∈ E) → subgroupInProof_8 m (F (R + w.length)) m w.prod) →
  (∀ j, ∀ f ∈ T.aevalEqU m.Γ, T.matrixInProof_16 j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.aevalEqU m.Γ, T.matrixInProof_16 j f →
    (∀ w : List T.G, w.length ≤ mvPolynomialPolynomial (casesZero F) R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0

structure subalgebraInProof (R : ℕ) {T : subgroupInProof} {D D' : Dt} (o : SubgroupMatRangeMatData T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.BaseBaseIsAlgebraicYData) (M : ℕ) (m : T.AlgebraicNumbersMatrixIntermediate) : Prop where
  sz : mvPowerSeries_3 D R ∧ mvPowerSeries_3 D' R ∧ subringInProof M R ∧ ModelElimCondition m R ∧ ∃ d, DenEqvCondition D D' d α
  is : Is o α C M m
  dimEqDim : ∀ σ y y' u, (∀ a ∈ existsSingle_2 R, σ a = a) → C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) 1 → ∃ Φ, T.AlgebraicNumbersAlgebraMapCondition σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.subMembership N, α * o.mat g = isAlgebraicIff γ.1 * α → g ∈ A) → ∀ x x' v,
      C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α (o.pr x)) (algebraicIndependentEqZero α (o.pr x')) v → expSym (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.SubgroupEquivSubmoduleCondition σ Φ A x (s • x')
def MatrixMatrixCondition_3 : Prop := ∀ (D : Dt) R (l : ℕ) (D' : Fin l → Dt) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ), 0 < l → l ≤ R → mvPowerSeries_3 D R →
  (∀ i, (∃ d, DenEqvCondition D (D' i) d (α i)) ∧ mvPowerSeries_3 (D' i) R ∧ subringInProof (M i) R) →
    ∃ (T : subgroupInProof) (o : SubgroupMatRangeMatData T D), ∀ i, ∃ m, subalgebraInProof (F R) o (α i) (S.C (D' i)) (M i) m
def SubsemiringDepMatrixCondition_3 : Prop := ∀ R T D D' (o : SubgroupMatRangeMatData T D) α M m, subalgebraInProof R o α (S.C D') M m → (∀ D'' β M' m' g (η : Matrix (Fin (Dt.n D'')) (Fin (Dt.n D')) ℚ), subalgebraInProof R o β (S.C D'') M' m' → subalgebraInProof_3 R η →
  η * α = β * o.mat g → subgroupInProof_8 m (F R) m' g) ∧ ∀ y, D'.FiniteDimensionalStarCondition y → MvPolynomialMatrixCondition ℝ R y → ∃ x, algebraicIndependentEqZero α (o.pr x) = y ∧ elimInProof_4 m (F R) x
def IsTranscendenceBasisSubringCondition (P : ∀ (D : Dt) (_ : ℕ) (T : subgroupInProof), SubgroupMatRangeMatData T D → T.AlgebraicNumbersMatrixIntermediate → ℕ → Prop) : Prop := ∀ D M T o m R, subalgebraInProof R o 1 (S.C D) M m → P D M T o m R
def ValuationSubringOverCondition {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} (ρ : IntegralExpansions.SubmoduleMatrixCondition D 𝔱) (R : ℕ) : Prop := One D 𝔱 ∧ AdelicGaloisAction.SubmoduleSpanCondition 𝔱 R ∧ (∀ i, MvPolynomialMatrixCondition ℂ R (ρ.e i)) ∧ subalgebraInProof_3 R (isAlgebraicIff ρ.ω)
def KerIsOfFinAddOrderRangeKerData (D : Dt) (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) (R : ℕ) : Prop := mvPowerSeries_3 D R ∧ matrixInProof_3.ContainsSpecialLinearImpl D c 𝔱 ∧ MvPolynomialMatrixCondition ℝ R c ∧ AdelicGaloisAction.SubmoduleSpanCondition 𝔱 R
def SubalgebraTopCondition : Prop := IsTranscendenceBasisSubringCondition S fun D _ T o m R => ∀ D₁ M₁ T₁ (o₁ : SubgroupMatRangeMatData T₁ D₁) m₁ α (z : MatrixMvPolynomialCondition D.n ℝ), subalgebraInProof R o₁ 1 (S.C D₁) M₁ m₁ → subalgebraInProof_3 R α → MvPolynomialMatrixCondition ℝ R z →
  Top.KInProof D₁ D α z → submoduleInProof_31 D₁ D α z → ∃ (T' : subgroupInProof) (m' : T'.AlgebraicNumbersMatrixIntermediate) (e : Ext m₁ m') (L : matrixInProof_25 T T'), T'.EvalIsCompactCondition ∧ ModelElimCondition m' R ∧ Ls m' (F R) m L ∧
    (∀ y, o.pr (L.l y) = matrixInProof_4 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.matrixInProof_16 j f → D₁.OpensDifferentiableAtToMulData fun y => T'.ev (e.x.symm (o₁.sec y)) f
def ValuationSubringOneCondition : Prop := ∀ D 𝔱 (ρ : IntegralExpansions.SubmoduleMatrixCondition D 𝔱) M r (w : valuationSubringInProof r) (δ : Fin ρ.r → FlipCondition D.n ℚ) f, One D 𝔱 → 0 < M → 3 ∣ M → r.Prime →
  (∀ σ, DimFinrankCondition w 𝔱 M (ρ.e (σ, 1)) (δ σ)) → D.OpensDifferentiableAtToMulData f →
  (∀ t ∈ Submonoid.closure (Set.range δ), ∀ γ ∈ D.subMembership M, f (algebraicIndependentEqZero t (arithmeticAction γ D.y₀)) = 0) → ∀ y ∈ D.X, f y = 0
def RationalPointAlgebraicNumbers_2 : Prop := IsTranscendenceBasisSubringCondition S fun D _ T o m R => ∀ 𝔱 (ρ : IntegralExpansions.SubmoduleMatrixCondition D 𝔱), ValuationSubringOverCondition ρ R → ∃ x, o.pr x = D.y₀ ∧ elimInProof_4 m (F R) x ∧ ∀ d ≤ R, ∀ f ∈ T.aevalEqU m.Γ,
  T.matrixInProof_16 d f → (∀ g, subalgebraInProof_3 (F R) (o.mat g) → Commute (o.mat g) (isAlgebraicIff ρ.ω) → T.ev (g • x) f = 0) → f = 0
def ContainsSpecialLinearUnivCondition : Prop := ∀ D c 𝔱 R, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → ∃ s : Finset (FlipCondition D.n ℚ), s.card ≤ F R ∧ (∀ a ∈ s, subalgebraInProof_3 (F R) a ∧ ∃ d, DenEqvCondition D D d a) ∧
  Bp (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → DenEqvCondition D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * matrixInProof_3.idealEqFinrank g⁻¹ * matrixInProof_3.idealEqFinrank a * D.pm c +
    (1 - D.pm c) * matrixInProof_3.idealEqFinrank g⁻¹ * matrixInProof_3.idealEqFinrank a * (1 - D.pm c)).det = 1
def ValuationSubringPrimeCondition_6 : Prop := ∀ D c 𝔱 R r (w : valuationSubringInProof r) m h δ, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → r.Prime → r ≤ R → DenEqvCondition D D r δ → DimFinrankCondition w 𝔱 m h δ → subalgebraInProof_3 (F R) δ
def ValuationPrimesSubmoduleCondition : Prop := ∀ (D : Dt) M R, mvPowerSeries_3 D R → subringInProof M R → D.valuationPrimes ⊤ D.y₀ → ∀ i, ∃ (s : Finset (memPts D.n)) (c : memPts D.n → ℚ),
  (∀ γ ∈ s, γ ∈ D.subMembership M ∧ IsAlgebraicSubringCondition (F R) (c γ)) ∧ ad D.L ℚ (Pi.single i 1) = ∑ γ ∈ s, c γ • algebraMapIffMul γ
open NumberField in
def ContainsSpecialLinearElimCard_2 : Prop := ∀ R (L : dualNumber) [NumberField L] [IsTotallyComplex L] (m : ℕ), ContainsSpecialLinearImpl R → L ≤ existsSingle_2 R → 0 < m → m ≤ R → BsImpl (F R) fun p _ =>
  ∀ w : Ideal (𝓞 L), w.IsMaximal → (p : 𝓞 L) ∈ w → ∃ a, Ideal.span {a} = w ∧ (m : 𝓞 L) ∣ a - 1
def TorsionPointsIsOfFinAddOrder : Prop := ∀ D c 𝔱 m R, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → 0 < m → m ≤ R → BsImpl (F R) fun _ v => ∀ h, Cc 𝔱 h → ∃ δ, DimFinrankCondition v 𝔱 m h δ
def ContainsSpecialLinearExistsSingle : Prop := ∀ R, ContainsSpecialLinearImpl R → (Bp (F R) fun p v => (∀ a ∈ existsSingle_2 R, v.V.valuation a < 1 → a / p ∈ v.V) ∧
  ∀ σ, IsAlgebraicCoeffCondition v.V 1 σ ∨ (InjInjectivePadicValNatData (existsSingle_2 R) v.V p ∧ IsAlgebraicCoeffCondition v.V p σ) → ∀ a ∈ existsSingle_2 R, σ a = a) ∧ ∃ (r : ℕ) (w : valuationSubringInProof r), r.Prime ∧ R < r ∧ r ≤ F R ∧ InjInjectivePadicValNatData (existsSingle_2 R) w.V r
def SubringExistsSingleCondition : Prop := ∀ (D : Dt) c M R, mvPowerSeries_3 D R → subringInProof M R → D.FiniteDimensionalStarCondition c → MvPolynomialMatrixCondition ℝ R c → ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ existsSingle_2 (F R), σ a = a) →
  σ ((S.C D).ζ 3) = (S.C D).ζ 3 ∧ (∃ u, (S.C D).SrcTgtCoreConditionToRData σ c c u) ∧ ∀ u, (S.C D).SrcTgtCoreConditionToRData σ c c u → expSym M (u M) 1
def SubMembershipSubalgebraCondition_2 : Prop := ∀ (D : Dt) q R β, mvPowerSeries_3 D R → q ≤ R → DenEqvCondition D D q β → ∃ γ ∈ D.subMembership 3, subalgebraInProof_3 (F R) (isAlgebraicIff γ.1 * β)

def PrimeValuationSubringCondition_2 : Prop := ∀ D D' R, mvPowerSeries_3 D R → mvPowerSeries_3 D' R → Bp (F R) fun p v =>
  (∀ M ∈ ActValidCondition D.n p, lamInProof v (S.C D) (3 * M) 0 ∧ ∀ d ∈ ActValidCondition D.n p, IntermediateFieldIsAlgebraic v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, DenEqvCondition D D' d α → MvPolynomialIsHomogeneousCondition_4 v (S.C D) y → MvPolynomialIsHomogeneousCondition_4 v (S.C D') (algebraicIndependentEqZero α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → MvPolynomialIsHomogeneousCondition_4 v (S.C D) y
def ValuationConditionLieCondition : Prop := ∀ D c 𝔱 m R, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → 0 < m → m ≤ R → (Bp (F R) fun p v => ∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧
  BsImpl (F R) fun r _ => BsImpl (F (R + r)) fun _ v => ∃ δ, SubMembershipCoprimeRedUData v (S.C D) r (3 * m) c 𝔱 δ
open matrixInProof_3 in
def CharZeroCardCondition (Z : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K N}, ℕ → Set (DomIsDomainIsUnitSubringData C s K N) → Prop) : Prop := ∀ D c 𝔱 m R, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → 0 < m → m ≤ R →
  ∃ (s : DepTauCardDepData) (l : ℕ) (H : PureShimura.SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ) (r N₀ : ℕ) (K : dualNumber) (𝒢 : Set (DomIsDomainIsUnitSubringData (S.C D) s K N₀)), MulSemiringActionCarrier.SubalgebraStdCondition_2 s H μ ∧ MatrixDerivationCondition s.L (F R) ∧
    r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ N₀ ≤ F R ∧ K ≤ existsSingle_2 (F R) ∧ Z (F R) 𝒢 ∧ placeMax (S.C D) s 𝒢 ∧
    ∀ (p : ℕ) [Fact p.Prime], F R < p → ∀ v : valuationSubringInProof p, (∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧ (InjInjectivePadicValNatData K v.V p →
      ∃ δ, SubMembershipCoprimeRedUData v (S.C D) r (3 * m) c 𝔱 δ ∧ (PosLinMonLinData v → ∃ 𝒜 Φ, IntermediateFieldPhiIsDomainXData v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end PureShimuraBounds.M
