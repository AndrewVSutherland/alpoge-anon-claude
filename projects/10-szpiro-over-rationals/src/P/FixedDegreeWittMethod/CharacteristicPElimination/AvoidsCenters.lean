module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsArg
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrixCondition2
public import P.AbcRelativeForms.GrowthFunctionSizes.NumberFieldMvPolynomialCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.RationalPointInProof
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev MatrixCoeffCarrier (ι : Type) : Type := idealMvPowerSeries K fun _ : ι => n
def mvPolynomialWittVector {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S := eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : MatrixCoeffCarrier K n σ →ₐ[K] MatrixCoeffCarrier K n ι := ev K _ fun s => aevalIdentity p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : Pt p β (MatrixCoeffCarrier K n (α ⊕ β)) := fun l =>
  mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) den * aevalIdentity p _ K (.inr l) - mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) (num l)
def aevalIdentityInl : MatrixCoeffCarrier K n (α ⊕ β) := (mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)
def EvalCondition (A : MatrixCoeffCarrier K n (α ⊕ β)) : Prop := ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (α ⊕ β) S),
  (mvPolynomialWittVector p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, mvPolynomialWittVector p K (x ∘ .inl) den * x (.inr l) = mvPolynomialWittVector p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def maximalIdealIdentity {ι κ : Type} (t : ℝ) (k : ℕ) (r : Pt p κ (MatrixCoeffCarrier K n ι)) : Submodule K (MatrixCoeffCarrier K n ι) :=
  (submoduleDep_3 p (fun _ : κ => n) K 1 t ⊓ submoduleDep p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def WittVectorCoeffCondition : Prop := ∀ {ι : Type} (c : ℕ) (Dv : WittVector p (MatrixCoeffCarrier K n ι)), 0 < n → Dv.coeff 0 ≠ 0 →
  (∀ j < n, Dv.coeff j ∈ submoduleDep p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (MatrixCoeffCarrier K n ι)), WittVector.map (algebraMap _ _) Dv * E = 1 → ∀ j < n,
    ∃ B ∈ submoduleDep p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (Dv.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
def CharZeroIsAlgClosedCondition_16 [Fintype α] [Fintype β] : Prop := ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  aevalIdentityInl p K n (β := β) den ≠ 0 → ∃ T : MatrixCoeffCarrier K n (α ⊕ β) →ₗ[K] MatrixCoeffCarrier K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 = aevalIdentityInl p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ submoduleDep p _ K τ γ →
      T A ∈ submoduleDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ submoduleDep p _ K 1 b → EvalCondition p K n den num A →
      aevalIdentityInl p K n den ^ (n * (b - t)) * T A ∈ maximalIdealIdentity p K n t b (rel p K n den num) * submoduleDep p _ K 1 (b + n * c * b : ℕ)
def MvPolynomialWittVectorCondition : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : ProjectiveVarietiesCondition fun _ : ι => n) (A : MatrixCoeffCarrier K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ maximalIdealIdentity p K n t k (fun i => mvPolynomialWittVector p K (aevalIdentity p _ K) (F i)) * submoduleDep p _ K 1 b →
  D p K I A ∈ maximalIdealIdentity p K n (t - asIdealEqP p 1 I) k (fun i => mvPolynomialWittVector p K (aevalIdentity p _ K) (F i)) * submoduleDep p _ K 1 (b + c * k)
def MvPolynomialWittVectorCondition_2 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : MatrixCoeffCarrier K n ι)
  (I : ProjectiveVarietiesCondition fun _ : ι => n), 0 < n → F.totalDegree ≤ c → asIdealEqP p 1 I < e →
  let g := (mvPolynomialWittVector p K (aevalIdentity p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', asIdealEqP p 1 I' ≤ asIdealEqP p 1 I ∧ x = D p K I' (g * A)} * submoduleDep p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ submoduleDep p _ K 1 b → D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * submoduleDep p _ K 1 (b + c * e)
def InjectiveSubmoduleDepCondition : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ submoduleDep p _ K (τ ∘ e) γ → pull p K n e A ∈ submoduleDep p _ K τ γ) ∧
  (∀ I, ∃ I', asIdealEqP p 1 I' = asIdealEqP p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : Pt p ι S) A, ev K _ x (pull p K n e A) = ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (grpOver p _ K h) = grpOver p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : Pt p κ (MatrixCoeffCarrier K n σ)) (r' : Pt p κ' (MatrixCoeffCarrier K n ι)) (k : ℕ), Function.Injective e' →
    (∀ i, rowInProof n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (submoduleInProof_15 p K n k r).map (pull p K n e).toLinearMap ≤ submoduleInProof_15 p K n k r'
def AvoidsCenters : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : MatrixCoeffCarrier K n ζ), 0 < n → R ∈ submoduleDep p _ K 1 k →
  ∃ R' : MatrixCoeffCarrier K n (Option ζ), R' ∈ submoduleDep_2 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S), (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def aevalIdentityInl_2 (a : α) : MatrixCoeffCarrier K n (α ⊕ β) := (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
structure DegSubmoduleDepLocDenData {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ) (P : MatrixCoeffCarrier K n (α ⊕ β)) : Prop where
  deg : P ∈ submoduleDep p _ K 1 k
  loc : ∀ f, ∃ R ∈ submoduleDep p _ K 1 k, EvalCondition p K n den num (P - aevalIdentityInl_2 p K n (u f) * R)
  top : ∃ (Q : MatrixCoeffCarrier K n σ) (γ : ℝ) (A : MatrixCoeffCarrier K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧ Q ∈ submoduleDep_2 p _ K 1 γ ∧ γ ≤ k ∧ A ∈ submoduleDep p _ K 1 k ∧
    EvalCondition p K n den num (aevalIdentityInl p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P)
structure SubmoduleDegSubmoduleDepDenData {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ) (P : MatrixCoeffCarrier K n (α ⊕ β))
    (𝒳 : Submodule K (MatrixCoeffCarrier K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ submoduleDep p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ submoduleDep p _ K τ γ → 𝒳 ≤ submoduleDep p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ submoduleDep p _ K 1 k', aevalIdentityInl_2 p K n (u f) ^ a * B ∈ submoduleDep p _ K 1 k' ∧
    aevalIdentityInl p K n den ^ E * (X - aevalIdentityInl_2 p K n (u f) ^ a * B) ∈ submoduleInProof_15 p K n k' (rel p K n den num) * submoduleDep p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    aevalIdentityInl p K n den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ submoduleInProof_15 p K n k' (rel p K n den num)) * submoduleDep p _ K 1 k'
end

def PrimeCharPCondition_148 : Prop := ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatrixCoeffCarrier K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    aevalIdentityInl p K n (β := β) den ≠ 0 → DegSubmoduleDepLocDenData p K n den num e u k P → ∃ 𝒳, SubmoduleDegSubmoduleDepDenData p K n den num e u a t κ E k' P 𝒳

abbrev up (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) : MvPolynomial α (WittVector p (ResidueGeometry.PrimeFieldClosure p)) :=
  MvPolynomial.map (Int.castRingHom _) F
def NumberFieldFinrankCondition_6 : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, intLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → CharZeroCondition k Q J den → (∀ l, CharZeroCondition k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, intLogHeight (z (.inl (u f))) / J → M ≠ 0 → intLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) τ γ,
        DegSubmoduleDepLocDenData p (ResidueGeometry.PrimeFieldClosure p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroCondition κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def BallEtaleSizedIteratesData : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)),
    CharZeroIsAlgClosedCondition_16 p K n den num) ∧ MvPolynomialWittVectorCondition p K n ∧ MvPolynomialWittVectorCondition_2 p K n ∧ InjectiveSubmoduleDepCondition p K n ∧ AvoidsCenters p K n
def CardConditionSubmoduleSubmodule : Prop := BallEtaleSizedIteratesData → PrimeCharPCondition_148
def BirationalDataCondition : Prop := CardCondition_11 → NumberFieldLogCondition_5 → BallEtaleSizedIteratesData → PrimeCharPCondition_148 → NumberFieldFinrankCondition_6
def SubmoduleSubmoduleCondition_5 : Prop := BallEtaleSizedIteratesData → NumberFieldFinrankCondition_6 → submoduleSubmodule_2

end Arithmetic.WittVectorMethod.RationalPointInProof
