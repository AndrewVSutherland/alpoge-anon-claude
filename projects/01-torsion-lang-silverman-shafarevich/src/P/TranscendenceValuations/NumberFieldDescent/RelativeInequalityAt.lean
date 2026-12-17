import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
set_option autoImplicit false

namespace SmallPointsDescent.M
end SmallPointsDescent.M
namespace SmallPointsDescentNumberField.M
open SmallPointsDescent SmallPointsDescent.M
variable [matrixInProof_40]
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm
open EffectiveElimination.C (vEqZero EqvAddSubmonoidCondition SubringMvPolynomialCarrier)
open Fintype (card)
noncomputable section
abbrev matrixInProof_7 (N d : ℕ) := Fin (N + 1) → Fin (d + 1)
section
variable {M κ δ : ℕ} {K : Type} [Field K]
def detIsHomogeneous : subringInProof_4 (κ + 1) K →ₐ[K] subringInProof_4 κ K := bind₁ (Fin.cons 1 X)
def inlGtInr (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) : subringInProof_4 (κ + 1) K →ₐ[K] subringInProof_4 M K :=
  bind₁ (Fin.cons (X (e 0)) (Fin.cons (∑ i, C (n i) * X i) fun j => X (e j.succ)))
structure IdealIndRenameBindData (I : Ideal (subringInProof_4 M K)) (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) (H : subringInProof_4 (κ + 1) K)
    (A : Fin (M + 1) → subringInProof_4 (κ + 1) K) : Prop where
  ind : ∀ P : subringInProof_4 κ K, rename e P ∈ I → P = 0
  vanishingIdealEqIdeal : Irreducible (detIsHomogeneous H)
  key : ∀ R m, R.IsHomogeneous m → (inlGtInr e n R ∈ I ↔ detIsHomogeneous H ∣ detIsHomogeneous R)
  eq : ∀ i, inlGtInr e n (A i) * X (e 0) - inlGtInr e n (A (e 0)) * X i ∈ I
  off : inlGtInr e n (A (e 0)) ∉ I
end
structure submoduleInProof_7 (M κ δ : ℕ) where
  (s d t : ℕ)
  e : Fin (κ + 1) ↪ Fin (M + 1)
  n : Fin (M + 1) → Fin s
  h : matrixInProof_7 (κ + 1) d → Fin s
  a : Fin (M + 1) → matrixInProof_7 (κ + 1) d → Fin s
  f : Fin (M + 1) → matrixInProof_7 M δ → Fin s
  c : Fin (M + 1) → Fin (M + 1) → matrixInProof_7 M t → Fin s
  μ : matrixInProof_7 (κ + 1) d
  deg : ∑ i, (μ i : ℕ) = d
  pos : (μ 1 : ℕ) ≠ 0
namespace submoduleInProof_7
variable {M κ δ : ℕ} (σ : submoduleInProof_7 M κ δ) {K : Type} [Field K] (b : Fin σ.s → K)
def Le (g : ℕ) : Prop := M + δ + σ.s + σ.d + σ.t ≤ g
abbrev H : subringInProof_4 (κ + 1) K := vEqZero (b ∘ σ.h)
abbrev A (i : Fin (M + 1)) : subringInProof_4 (κ + 1) K := vEqZero (b ∘ σ.a i)
abbrev F (i : Fin (M + 1)) : subringInProof_4 M K := vEqZero (b ∘ σ.f i)
abbrev π : subringInProof_4 (κ + 1) K →ₐ[K] subringInProof_4 M K := inlGtInr σ.e (b ∘ σ.n)
abbrev subalgebraMatrix (i : Fin (M + 1)) : subringInProof_4 M K := X i ^ (σ.t + δ) - ∑ l, vEqZero (b ∘ σ.c i l) * σ.F b l
def SubalgebraCondition (P : subringInProof_4 M K) : Prop := detIsHomogeneous (σ.H b) ∣ bind₁ (fun i => detIsHomogeneous (σ.A b i)) P
structure filterInProof_5 : Prop where
  one : b (σ.h σ.μ) = 1
  vanishingIdealEqIdeal : Irreducible (detIsHomogeneous (σ.H b))
  del : ¬ σ.SubalgebraCondition b (X (σ.e 0))
  isTranscendenceBasisEqTrdeg : ∀ j : Fin κ, detIsHomogeneous (σ.H b) ∣ detIsHomogeneous (σ.A b (σ.e j.succ)) - detIsHomogeneous (σ.A b (σ.e 0)) * X j.succ
  on : σ.SubalgebraCondition b (bind₁ (σ.F b) (σ.π b (σ.H b)))
  eq : ∀ i, σ.SubalgebraCondition b (bind₁ (σ.F b) (σ.π b (σ.A b i) * X (σ.e 0) - σ.π b (σ.A b (σ.e 0)) * X i))
  off : ¬ σ.SubalgebraCondition b (bind₁ (σ.F b) (X (σ.e 0) * σ.π b (σ.A b (σ.e 0))))
  submoduleFgSpanIffFgSpanFinset : ∀ i, σ.SubalgebraCondition b (σ.subalgebraMatrix b i)
def Ab : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L], σ.filterInProof_5 (algebraMap K L ∘ b)
def idealMvPolynomial_6 (I : Ideal (subringInProof_4 M K)) : Prop := Hom I ∧ ∀ P m, P.IsHomogeneous m → (P ∈ I ↔ σ.SubalgebraCondition b P)
def ImageOfHypersurfacePoint (z : Fin (M + 1) → K) : Prop := ∃ w, eval w (detIsHomogeneous (σ.H b)) = 0 ∧ eval w (detIsHomogeneous (σ.A b (σ.e 0))) ≠ 0 ∧
  ∀ i, eval w (detIsHomogeneous (σ.A b i)) = eval w (detIsHomogeneous (σ.A b (σ.e 0))) * z i
end submoduleInProof_7

def MatrixIsHomogeneousCondition : Prop := ∀ (K : Type) [Field K] N d, (∀ u : matrixInProof_7 N d → K, (vEqZero u).IsHomogeneous d ∧ (∀ (L : Type) [Field L] (φ : K →+* L),
  MvPolynomial.map φ (vEqZero u) = vEqZero (φ ∘ u))) ∧ (∀ P : subringInProof_4 N K, P.IsHomogeneous d → ∃ u : matrixInProof_7 N d → K, vEqZero u = P) ∧
  (∀ P : subringInProof_4 N K, P.totalDegree ≤ d → ∃ u : matrixInProof_7 (N + 1) d → K, detIsHomogeneous (vEqZero u) = P) ∧ ∀ u : matrixInProof_7 (N + 1) d → K, (detIsHomogeneous (vEqZero u)).totalDegree ≤ d ∧
    (∀ μ : matrixInProof_7 (N + 1) d, ∑ i, (μ i : ℕ) = d → (detIsHomogeneous (vEqZero u)).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i.succ) = u μ) ∧
    ∀ α ∈ (detIsHomogeneous (vEqZero u)).support, ∃ μ : matrixInProof_7 (N + 1) d, ∑ i, (μ i : ℕ) = d ∧ ∀ i, α i = μ i.succ
def SubfieldSubringCondition : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] κ (χ : subringInProof_4 κ K) (w : Fin (κ + 1) → L), Irreducible χ →
  (AlgebraicIndependent K fun j : Fin κ => w j.succ) → aeval w χ = 0 → ∀ P, aeval w P = 0 → χ ∣ P
def InjectiveCoeffCondition : Prop := ∀ (R K : Type) [CommRing R] [CommRing K] (φ : R →+* K) κ (χ P : subringInProof_4 κ R) α, Function.Injective φ → χ.coeff α = 1 →
  MvPolynomial.map φ χ ∣ MvPolynomial.map φ P → χ ∣ P

def IsHomogeneousAevalCondition : Prop := DerivationSubringCondition fun {M κ _} D k _ => ∃ (L : Type) (_ : Field L) (_ : Algebra AlgebraicClosureCarrier L) (x : Fin (M + 1) → L) (e : Fin (κ + 1) ↪ Fin (M + 1)),
  (∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I)) ∧ (∀ P : subringInProof_4 κ AlgebraicClosureCarrier, rename e P ∈ D.I → P = 0) ∧ x (e 0) = 1 ∧
    AlgebraicIndependentCardCondition AlgebraicClosureCarrier (T 9 k) (fun j : Fin κ => x (e j.succ)) x
def SubringContainsSpecialLinear_3 : Prop := DerivationSubringCondition fun {M κ _} D k _ => ∃ d ≤ T 20 k, ∃ (e : _) (n : Fin (M + 1) → ℕ) (u : matrixInProof_7 (κ + 1) d → AlgebraicClosureCarrier)
  (a : Fin (M + 1) → matrixInProof_7 (κ + 1) d → AlgebraicClosureCarrier) (μ : matrixInProof_7 (κ + 1) d), (∀ i, n i ≤ d) ∧ IdealIndRenameBindData D.I e (fun i => n i) (vEqZero u) (fun i => vEqZero (a i)) ∧
    ∑ i, (μ i : ℕ) = d ∧ (μ 1 : ℕ) ≠ 0 ∧ u μ ≠ 0
def idealMvPolynomial_2 (U : ℝ) {ι : Type} (q : ι → NumberFieldFinrankCarrier) : Prop := ∀ i, ProjectiveDynamics.varLocalHeight ![1, q i] ≤ U
def MvPolynomialCardCondition_5 : Prop := (∀ (γ : Type) [Fintype γ] g (R : MvPolynomial γ ℤ) (c : γ → NumberFieldFinrankCarrier) (U : ℝ), card γ ≤ g → Bounded g R → 1 ≤ U → idealMvPolynomial_2 U c →
  ProjectiveDynamics.varLocalHeight ![1, aeval c R] ≤ (T 6 g : ℕ) * U) ∧ (∀ a b : NumberFieldFinrankCarrier, ProjectiveDynamics.varLocalHeight ![1, a / b] ≤ ProjectiveDynamics.varLocalHeight ![1, a] + ProjectiveDynamics.varLocalHeight ![1, b]) ∧ ∀ n : ℕ, ProjectiveDynamics.varLocalHeight ![1, (n : NumberFieldFinrankCarrier)] ≤ n
def CardCondition_2 : Prop := ∀ (α ι V : Type) [Fintype ι] [AddCommGroup V] [Module AlgebraicClosureCarrier V] (v : α → ι → NumberFieldFinrankCarrier) (φ : (ι → AlgebraicClosureCarrier) →ₗ[AlgebraicClosureCarrier] V) (u : ι → AlgebraicClosureCarrier)
  (U : ℝ), 1 ≤ U → (∀ a, idealMvPolynomial_2 U (v a)) → (∀ a, ∑ l, u l * v a l = 0) → φ u ≠ 0 → ∃ u' : ι → NumberFieldFinrankCarrier, idealMvPolynomial_2 ((T 10 (card ι) : ℕ) * U) u' ∧
    (∀ a, ∑ l, u' l * v a l = 0) ∧ φ (fun l => u' l) ≠ 0 ∧ ∀ l, u l = 0 → u' l = 0
def SubmoduleCondition_6 : Prop := DerivationSubringCondition fun {M _ _} D k G => k ≤ G → ∀ U : ℝ, D.SubmoduleCondition 1 U → D.MvPolynomialIsHomogeneousCondition_2 G {x | D.I ≤ colLeSpan AlgebraicClosureCarrier x ∧ ∃ (p q : Fin (M + 1) → NumberFieldFinrankCarrier) (c : AlgebraicClosureCarrier),
  idealMvPolynomial_2 U p ∧ idealMvPolynomial_2 U q ∧ c ≠ 0 ∧ (x = fun i => (p i : AlgebraicClosureCarrier)) ∧ c • eNNRealIdentity D.F x = fun i => (q i : AlgebraicClosureCarrier)}
structure SubmoduleParSubalgebraMatrixBindData {M κ δ : ℕ} (D : IsSymmSubCondition M κ δ) (σ : submoduleInProof_7 M κ δ) (b : Fin σ.s → AlgebraicClosureCarrier) : Prop where
  one : b (σ.h σ.μ) = 1
  par : IdealIndRenameBindData D.I σ.e (b ∘ σ.n) (σ.H b) (σ.A b)
  sp : ∃ a : AlgebraicClosureCarrier, a ≠ 0 ∧ ∀ i, σ.F b i - C a * D.F i ∈ D.I ∧ σ.subalgebraMatrix b i ∈ D.I
def SubmoduleFilterCondition : Prop := DerivationSubringCondition fun {M κ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.SubmoduleCondition 1 U → ∃ (σ : submoduleInProof_7 M κ δ) (b : Fin σ.s → NumberFieldFinrankCarrier),
  σ.Le (T 30 k) ∧ idealMvPolynomial_2 ((T 40 k : ℕ) * U) b ∧ SubmoduleParSubalgebraMatrixBindData D σ fun i => b i
def FilterIsHomogeneousCondition : Prop := ∀ M κ δ (D : IsSymmSubCondition M κ δ) σ b, SubmoduleParSubalgebraMatrixBindData D σ b → σ.filterInProof_5 b ∧ (σ.π b (σ.A b (σ.e 0))).IsHomogeneous σ.d ∧
  ∀ z, D.I ≤ colLeSpan AlgebraicClosureCarrier z → z (σ.e 0) = 1 → eval z (σ.π b (σ.A b (σ.e 0))) ≠ 0 → σ.ImageOfHypersurfacePoint b z

def SpecialisesMvPolynomialCondition {ι K F : Type} [Field K] [Field F] (g : ℕ) (β : ι → K) (b : ι → F) : Prop :=
  Specialises β b ∧ ∀ R : MvPolynomial ι ℤ, Bounded g R → aeval b R = 0 → aeval β R = 0
def CardAlgOfSizeCondition : Prop := ∀ (ι : Type) [Fintype ι] (b : ι → NumberFieldFinrankCarrier) (S : Finset ι) k G, 2 * card ι ≤ k → T 2 k ≤ G →
  (∀ i, AlgOfSize k (fun t : S => b t) (b i)) → ¬ Exceptional (T 10 G) (fun t : S => b t) → ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω)
    (β : ι → Ω), adjoin ℚ (Set.range β) = ⊤ ∧
      B.FamImpl (T 2 k) (fun t : S => β t) β ∧ SpecialisesMvPolynomialCondition G β b
def CharZeroIsAlgClosedCondition_3 : Prop := ∀ (ι K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g (β : ι → K) (b : ι → F)
  (P : SubringMvPolynomialCarrier ι), SpecialisesMvPolynomialCondition (T 8 g) β b → EqvAddSubmonoidCondition g P → (P K β ↔ P F b)
def SubmoduleCharZeroCondition_7 : Prop := ∀ M κ δ (σ : submoduleInProof_7 M κ δ) (K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g
  (β : Fin σ.s → K) (b : Fin σ.s → F), σ.Le g → SpecialisesMvPolynomialCondition (T 20 g) β b → σ.filterInProof_5 b → σ.filterInProof_5 β

def SubmoduleCharZeroCondition (P : ∀ {M κ δ : ℕ} (σ : submoduleInProof_7 M κ δ) (Ω : Type) [Field Ω] [CharZero Ω], (Fin σ.s → Ω) → Prop) : Prop :=
  ∀ M κ δ (σ : submoduleInProof_7 M κ δ) (Ω : Type) [Field Ω] [CharZero Ω] β, σ.Ab β → P σ Ω β
def IdealMvPolynomialCondition_8 : Prop := SubmoduleCharZeroCondition fun {M κ _} σ Ω _ _ β => ∃ I : Ideal (subringInProof_4 M Ω), σ.idealMvPolynomial_6 β I ∧
  (∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime) ∧
  Algebra.trdeg Ω (subringInProof_4 M Ω ⧸ I) = (κ + 1 : ℕ) ∧ (∀ P ∈ I, bind₁ (σ.F β) P ∈ I) ∧ ∀ i, σ.subalgebraMatrix β i ∈ I
def FamIsAlgClosedCondition : Prop := SubmoduleCharZeroCondition fun {M κ _} σ Ω _ _ β => ∀ I, σ.idealMvPolynomial_6 β I → ∀ q (S : Fin q → Fin σ.s) j m, σ.Le j → B.FamImpl j (β ∘ S) β →
  ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), AlgebraicIndependentIntermediate I κ x ∧
    (∀ i, x i (σ.e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (σ.e p.2.succ)) ∧
    (∀ i l, AlgOfSize (T 25 j) (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (σ.e p.succ)) (x i l)) ∧
    ∀ (b : Fin σ.s → AlgebraicClosureCarrier) (z : Fin m → SubmoduleSubringCarrier M), Specialises β b → (∀ i, σ.ImageOfHypersurfacePoint b (z i)) →
      Specialises (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim b z.uncurry)
def SubmoduleCondition_51 : Prop := B.MonotoneCharZeroCondition → SubmoduleFilterCondition → FilterIsHomogeneousCondition → CardAlgOfSizeCondition → SubmoduleCharZeroCondition_7 → IdealMvPolynomialCondition_8 → FamIsAlgClosedCondition → AlgebraicNumbersIsAlgebraicCondition

end
end SmallPointsDescentNumberField.M
