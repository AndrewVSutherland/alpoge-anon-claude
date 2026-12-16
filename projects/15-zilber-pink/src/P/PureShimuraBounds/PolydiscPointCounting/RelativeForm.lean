import P.PureShimuraVarieties.LieLattices.LieLattice

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura MvPolynomial

def iteratedTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iteratedTower k x

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def MatrixDerivationCondition (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def Index (s : ℕ) : Prop := (∀ γ ∈ Γ, ArithmeticActionCondition_2 L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, ArithmeticActionCondition_2 L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def Comp (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm L J₀ Γ k f) ∧
    V = {J ∈ hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def OptimalBound (C : ℕ → ℕ) : Prop := ∀ V, Closed L J₀ Γ V → (∃ δ, CutOutInWeight L J₀ Γ δ V) ∧ ∀ δ, CutOutInWeight L J₀ Γ δ V →
  {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, Optimal L J₀ Γ V W → ∃ Z, CutOutInWeight L J₀ Γ (C δ) Z ∧ Comp L J₀ Γ W Z

def congruenceSubgroup (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | ArithmeticActionCondition_2 L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def TotalDegreeCondition {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

def cone (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IsFrame L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

structure ModelInProof (M R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm L J₀ (congruenceSubgroup L J₀ M) k (θ i)) ∧
    ∀ j f, IsForm L J₀ (congruenceSubgroup L J₀ M) (k * j) f → ∀ x ∈ cone L J₀ θ (hermitianDomain L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, IsFrame L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ cone L J₀ θ (hermitianDomain L J₀)
  sep : ∀ J ∈ hermitianDomain L J₀, ∀ J' ∈ hermitianDomain L J₀, cone L J₀ θ {J} = cone L J₀ θ {J'} → ∃ γ ∈ congruenceSubgroup L J₀ M, J' = arithmeticAction γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ TotalDegreeCondition R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, TotalDegreeCondition R P) ∧ cone L J₀ θ (hermitianDomain L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def CutOutOverField (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ hermitianDomain L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone L J₀ θ {J}, eval x P = 0}

def FinitelyGeneratedOfDegree (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def ComplexityAtMost (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (ad L ℚ x) y ∈ U) ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ existsSurjectiveMapRingHom L J₀ U, J = arithmeticAction γ J'}

def FewOptimal (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | Optimal L J₀ Γ V W}.Finite ∧ ({W | Optimal L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal L J₀ Γ V W → (∃ Z, CutOutOverField L J₀ θ K ω Z ∧ Comp L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost L J₀ Γ ω' S

def NumberFieldFinrankCondition_5 (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), congruenceSubgroup L J₀ M ≤ Γ → Γ ≤ congruenceSubgroup L J₀ 1 → ∀ V, Closed L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ CutOutOverField L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree D K → ζ ∈ K → CutOutOverField L J₀ θ K δ V →
      FewOptimal L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def ackermannBound (s : ℕ) : ℕ := ack 20 (s + 9)
def towerBound (n κ δ e : ℕ) : ℕ := iteratedTower (n ^ 2 + 99) (δ + e + κ)

def ForAllData (P : ∀ {n : ℕ} (_ : LieLattice n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (M s : ℕ), J₀ ∈ pts L → MatrixDerivationCondition L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

def UniformImpl : Prop := ForAllData fun L J₀ M _ => ∃ (R r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ C κ,
  ModelInProof L J₀ θ M R ζ ∧ NumberFieldFinrankCondition_5 L J₀ θ M ζ C κ
def ExplicitConstantsFormImpl : Prop := ForAllData fun {n} L J₀ M _ => ∃ (κ r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
  ModelInProof L J₀ θ M κ ζ ∧ NumberFieldFinrankCondition_5 L J₀ θ M ζ (towerBound n κ) κ
def RelativeFormImpl : Prop := ForAllData fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ) ζ,
  ModelInProof L J₀ θ M s ζ → NumberFieldFinrankCondition_5 L J₀ θ M ζ (towerBound n (ackermannBound s)) (ackermannBound s)
def ForAllDataFrameCondition_3 : Prop := ForAllData fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ, ModelInProof L J₀ θ M (ackermannBound s) ζ
def ComputableNumberFieldCondition : Prop := ForAllData fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
  ModelInProof L J₀ θ M (ackermannBound s) ζ ∧ NumberFieldFinrankCondition_5 L J₀ θ M ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s))
def EffectiveBound : Prop := ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ pts L → MatrixDerivationCondition L s → Index L J₀ Γ s → OptimalBound L J₀ Γ fun δ => ack 22 (δ + s + 1)
def SubgroupPtsCondition_2 : Prop := ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
  J₀ ∈ pts L → DimCondition L J₀ Γ → ∃ C, OptimalBound L J₀ Γ C

theorem sBound_7 (s : ℕ) : s ≤ ackermannBound s := (Nat.le_add_right s 9).trans (lt_ack_right 20 _).le

theorem schemeSettingTop (a : RelativeFormImpl) (b : ForAllDataFrameCondition_3) : ComputableNumberFieldCondition := fun n L J₀ M s h₀ h₁ h₂ h₃ h₄ => by
  obtain ⟨r, θ, ζ, h⟩ := b n L J₀ M s h₀ h₁ h₂ h₃ h₄
  exact ⟨r, θ, ζ, h, a n L J₀ M (ackermannBound s) h₀ ⟨h₁.1.trans (sBound_7 s), fun i j k => (h₁.2 i j k).trans (by exact_mod_cast sBound_7 s)⟩
    h₂ h₃ (h₄.trans (sBound_7 s)) r θ ζ h⟩

end PureShimuraBounds
