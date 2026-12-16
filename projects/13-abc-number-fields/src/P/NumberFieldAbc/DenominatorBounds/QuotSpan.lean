import P.NumberFieldAbc.WittAuxiliaryPolynomials.Bounded

section

noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial

structure FieldCharZeroCharZeroQuotData : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y

attribute [instance] FieldCharZeroCharZeroQuotData.field FieldCharZeroCharZeroQuotData.charZero FieldCharZeroCharZeroQuotData.fintype

def FieldCharZeroCharZeroQuotData.FamImpl (E : FieldCharZeroCharZeroQuotData) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, AlgOfSize g E.y (w l)

abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

namespace SizeCalculus
variable (G : ℕ → ℕ)

def AlgOfSizeNatAbsCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (a b : E.K), AlgOfSize g E.y a → AlgOfSize g E.y b →
  AlgOfSize (G g) E.y (a + b) ∧ AlgOfSize (G g) E.y (a * b) ∧ AlgOfSize (G g) E.y (-a) ∧
      AlgOfSize (G g) E.y a⁻¹ ∧
    (∀ i, AlgOfSize (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) E.y (m : E.K)

def AlgOfSizeQuotOfSizeCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, AlgOfSize g E.y (w l)) → QuotOfSize g w x →
      AlgOfSize (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g →
      (∀ i j, AlgOfSize g E.y (M i j)) →
    AlgOfSize (G g) E.y M.det

def InrInlCarrier : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.FamImpl g z →
  ¬ AlgebraicIndependent ℚ z → Exceptional (G g) z

def FamAlgebraicIndependentCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K),
  E.FamImpl g c → E.FamImpl g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ,
      Bounded (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def MatrixMvPolynomialCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι]
    (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ AlgOfSize g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧
      AlgOfSize g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def Quot : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.FamImpl g w →
  AlgOfSize g E.y x → x ∈ gen w → QuotOfSize (G g) w x

def Span : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K) (x : E.K),
  E.FamImpl g c → E.FamImpl g z → AlgOfSize g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ AlgOfSize (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def SubmoduleColIdentityCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (x : E.K), AlgOfSize g E.y x → ∃ P :
    MvPolynomial (Option E.τ) ℤ,
  Bounded (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def DerivationFamCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K),
    E.FamImpl g (fun i => D (E.y i)) →
  AlgOfSize g E.y x → AlgOfSize (G g) E.y (D x)

def MvPolynomialAlgOfSizeCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι)
    (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, AlgOfSize g E.y (w l)) → Bounded g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧
      Bounded (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def CharZeroMvPolynomialCondition_2 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, Bounded g (ρ i)) →
      AevalPderivCondition T ρ x →
    ∀ l, AlgOfSize (G g) (fun t : T => x t) (x l)

def Integral : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K)
  (x : E.K), E.FamImpl g c → E.FamImpl g z → AlgOfSize g E.y x →
      IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, AlgOfSize (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def FamIsAlgebraicCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (w : ι → E.K),
  E.FamImpl g c → E.FamImpl g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, AlgOfSize (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l,
        w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def ModelCondition : Prop := AlgOfSizeNatAbsCondition G ∧ AlgOfSizeQuotOfSizeCondition G ∧ InrInlCarrier G ∧ FamAlgebraicIndependentCondition_2 G ∧ Quot G ∧ Span G ∧
    SubmoduleColIdentityCondition G ∧ DerivationFamCondition G ∧
  MvPolynomialAlgOfSizeCondition G ∧ CharZeroMvPolynomialCondition_2 G ∧ Integral G ∧ FamIsAlgebraicCondition G

end SizeCalculus
end Arithmetic.V.EffectiveForm
