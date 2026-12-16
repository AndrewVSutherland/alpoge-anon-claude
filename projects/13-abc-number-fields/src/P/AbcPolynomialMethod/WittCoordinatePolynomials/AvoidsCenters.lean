import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg
import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Core
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField IsDedekindDomain

abbrev PrImpl (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def valuationIdentity (w : PrImpl L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : PrImpl L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def pMemIdeal (w : PrImpl L) (q : ℕ) (y : L) : ℝ := (valuationIdentity w y : ℝ) / (valuationIdentity w (q : L) : ℝ)
def ValuationCondition_2 (w : PrImpl L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def ValuationSubringIdealCondition (w : PrImpl L) (y : L) : Prop := ∀ g, ValuationCondition_2 w g → g y = y
end

def polynomialAlgebraicNumbers {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def subInProof_4 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (polynomialAlgebraicNumbers c x) Θ
def rowInProof {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def ValuationSubmonoidCondition {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ CharZeroCondition κ m J H ∧ aeval t H = 0

structure AlgImpl (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  polynomialMvPolynomial : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  idealMvPolynomial : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  zzImpl : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  multiplicityLeMul : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (idealMvPolynomial f i).Monic
namespace AlgImpl
variable {γ σ ν η ζ φ : Type} (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def ValuationConditionConjCondition : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (polynomialAlgebraicNumbers c x 𝒜.D) →
    subInProof_4 c x Θ 𝒜.W = 0 →
  IsUnit (subInProof_4 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i,
      subInProof_4 c x (subInProof_4 c x Θ (𝒜.polynomialMvPolynomial f i)) (𝒜.idealMvPolynomial f i) = 0
def SubfieldWittVectorCondition (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n)
    (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S)
      (Y : η → S)
    (Z : Pt p ζ S) (β : S), IsUnit ((polynomialAlgebraicNumbers c x 𝒜.D).coeff 0) → rowInProof n (subInProof_4 c x Θ 𝒜.W) 0 →
    (∀ i, (polynomialAlgebraicNumbers c x 𝒜.D).coeff 0 * Y i = (subInProof_4 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, rowInProof n (polynomialAlgebraicNumbers c x 𝒜.D * Z i) (subInProof_4 c x (subInProof_4 c x Θ (𝒜.polynomialMvPolynomial f i)) (𝒜.zzImpl f i))) →
    (polynomialAlgebraicNumbers c x 𝒜.D).coeff 0 * β = (subInProof_4 c x Θ (𝒜.be f)).coeff 0 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _
          (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
end AlgImpl
structure ModelInProof (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  primrecGtUnpair_2 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace ModelInProof
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def ValuationConditionConjCondition : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S),
    IsUnit (polynomialAlgebraicNumbers c T 𝓜.dl) →
  subInProof_4 c T Θ 𝓜.W = 0 → (∀ f, polynomialAlgebraicNumbers c T 𝓜.dl * v f = subInProof_4 c T Θ (𝓜.el f)) →
  IsUnit (subInProof_4 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ subInProof_4 c T (subInProof_4 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair_2 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, polynomialAlgebraicNumbers c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * polynomialAlgebraicNumbers c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * polynomialAlgebraicNumbers c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.primrecGtUnpair_2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair_2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  subInProof_4 c (fun i => (t i : L)) ϑ (𝓜.el f) / polynomialAlgebraicNumbers c (fun i => (t i : L)) 𝓜.dl
open Classical in
def inlEqOne (t : Fin s → ℚ) (ϑ : L) (w : PrImpl L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end ModelInProof
end Arithmetic.WittVectorMethod.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Core
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem nullBound_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c)
        (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, submoduleDep p (fun _ : ν => n) K 1 k ≤ submoduleDep p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, submoduleDep p (fun _ : ι => n) K τ x ≤
      submoduleDep p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine depIffSupport.2 fun a ha => ?_
    have e : asIdealEqP p (fun l => τ l / c) a = asIdealEqP p τ a / c := by
      simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (depIffSupport.1 h a ha) hc.le
  have rel : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))

end Arithmetic.WittVectorMethod.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.RationalPointInProof
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev MatrixCoeffCarrier (ι : Type) : Type := idealMvPowerSeries K fun _ : ι => n
def mvPolynomialWittVector {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
        eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : MatrixCoeffCarrier K n σ →ₐ[K] MatrixCoeffCarrier K n ι := ev K _ fun s => aevalIdentity p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : Pt p β (MatrixCoeffCarrier K n (α ⊕ β)) := fun l =>
  mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) den * aevalIdentity p _ K (.inr l) - mvPolynomialWittVector p K
      (fun a => aevalIdentity p _ K (.inl a)) (num l)
def aevalIdentityInl : MatrixCoeffCarrier K n (α ⊕ β) := (mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) den).coeff
    0 ^ p ^ (n - 1)
def EvalCondition (A : MatrixCoeffCarrier K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (α ⊕ β) S),
  (mvPolynomialWittVector p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, mvPolynomialWittVector p K (x ∘ .inl) den * x (.inr l) = mvPolynomialWittVector p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def maximalIdealIdentity {ι κ : Type} (t : ℝ) (k : ℕ) (r : Pt p κ (MatrixCoeffCarrier K n ι)) : Submodule K (MatrixCoeffCarrier K n ι) :=
  (submoduleDep_3 p (fun _ : κ => n) K 1 t ⊓ submoduleDep p (fun _ : κ => n) K 1 k).map
      (ev K (fun _ : κ => n) r).toLinearMap

def CharZeroIsAlgClosedCondition_16 [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  aevalIdentityInl p K n (β := β) den ≠ 0 → ∃ T : MatrixCoeffCarrier K n (α ⊕ β) →ₗ[K] MatrixCoeffCarrier K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 =
        aevalIdentityInl p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ submoduleDep p _ K τ γ →
      T A ∈ submoduleDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ submoduleDep p _ K 1 b → EvalCondition p K n den num A →
      aevalIdentityInl p K n den ^ (n * (b - t)) * T A ∈ maximalIdealIdentity p K n t b (rel p K n den num) * submoduleDep p _ K 1
          (b + n * c * b : ℕ)
def MvPolynomialWittVectorCondition : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : ProjectiveVarietiesCondition fun _ : ι => n) (A : MatrixCoeffCarrier K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ maximalIdealIdentity p K n t k (fun i => mvPolynomialWittVector p K (aevalIdentity p _ K) (F i)) * submoduleDep p _ K 1 b →
  D p K I A ∈ maximalIdealIdentity p K n (t - asIdealEqP p 1 I) k (fun i => mvPolynomialWittVector p K (aevalIdentity p _ K) (F i)) * submoduleDep p _ K 1
      (b + c * k)
def MvPolynomialWittVectorCondition_2 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ)
    (A : MatrixCoeffCarrier K n ι)
  (I : ProjectiveVarietiesCondition fun _ : ι => n), 0 < n → F.totalDegree ≤ c → asIdealEqP p 1 I < e →
  let g := (mvPolynomialWittVector p K (aevalIdentity p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', asIdealEqP p 1 I' ≤ asIdealEqP p 1 I ∧ x = D p K I' (g * A)} *
      submoduleDep p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ submoduleDep p _ K 1 b →
      D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * submoduleDep p _ K 1 (b + c * e)
def InjectiveSubmoduleDepCondition : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ submoduleDep p _ K (τ ∘ e) γ → pull p K n e A ∈ submoduleDep p _ K τ γ) ∧
  (∀ I, ∃ I', asIdealEqP p 1 I' = asIdealEqP p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : Pt p ι S) A, ev K _ x (pull p K n e A) =
      ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (grpOver p _ K h) = grpOver p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : Pt p κ (MatrixCoeffCarrier K n σ)) (r' : Pt p κ' (MatrixCoeffCarrier K n ι)) (k : ℕ),
      Function.Injective e' →
    (∀ i, rowInProof n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (submoduleInProof_15 p K n k r).map (pull p K n e).toLinearMap ≤ submoduleInProof_15 p K n k r'
def AvoidsCenters : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : MatrixCoeffCarrier K n ζ), 0 < n → R ∈ submoduleDep p _ K 1 k →
  ∃ R' : MatrixCoeffCarrier K n (Option ζ), R' ∈ submoduleDep_2 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S),
        (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' =
          ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def aevalIdentityInl_2 (a : α) : MatrixCoeffCarrier K n (α ⊕ β) := (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
end

def BallEtaleSizedIteratesData : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)),
    CharZeroIsAlgClosedCondition_16 p K n den num) ∧ MvPolynomialWittVectorCondition p K n ∧ MvPolynomialWittVectorCondition_2 p K n ∧ InjectiveSubmoduleDepCondition p K n ∧ AvoidsCenters p K n
end Arithmetic.WittVectorMethod.RationalPointInProof

end

end
