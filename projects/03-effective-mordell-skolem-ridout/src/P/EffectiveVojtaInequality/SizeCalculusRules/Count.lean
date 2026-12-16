module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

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
  AlgOfSize (G g) E.y (a + b) ∧ AlgOfSize (G g) E.y (a * b) ∧ AlgOfSize (G g) E.y (-a) ∧ AlgOfSize (G g) E.y a⁻¹ ∧
    (∀ i, AlgOfSize (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) E.y (m : E.K)

def AlgOfSizeQuotOfSizeCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, AlgOfSize g E.y (w l)) → QuotOfSize g w x → AlgOfSize (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g → (∀ i j, AlgOfSize g E.y (M i j)) →
    AlgOfSize (G g) E.y M.det

def CountImpl : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.FamImpl g z →
  Fintype.card E.τ < Fintype.card ι → Exceptional (G g) z

def InrInlCarrier : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.FamImpl g z →
  ¬ AlgebraicIndependent ℚ z → Exceptional (G g) z

def FamAlgebraicIndependentCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.FamImpl g c → E.FamImpl g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ, Bounded (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def PolynomialMvPolynomialCondition_21 : Prop := ∀ (g : ℕ) (τ : Type) [Fintype τ] (W : Polynomial (MvPolynomial τ ℤ)) (q : MvPolynomial τ ℤ),
  Fintype.card τ ≤ g → W.Monic → NatDegreeBoundedDegreeCondition g W → W.eval q = 0 → Bounded (G g) q

def CardGenCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (x : E.K), Fintype.card E.τ ≤ g → x ∈ gen E.y → AlgOfSize g E.y x →
  QuotOfSize (G g) E.y x

def MatrixMvPolynomialCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι] (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ AlgOfSize g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧ AlgOfSize g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def IntermediateFieldFamCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (L : IntermediateField ℚ E.K) (ι : Type) [Fintype ι] (z : ι → E.K)
  (x : E.K), (∀ i, E.y i ∈ L) → E.FamImpl g z → AlgOfSize g E.y x → x ∈ Submodule.span L (Set.range z) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ x = ∑ j, c j * z j

def Quot : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.FamImpl g w →
  AlgOfSize g E.y x → x ∈ gen w → QuotOfSize (G g) w x

def Span : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K),
  E.FamImpl g c → E.FamImpl g z → AlgOfSize g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ AlgOfSize (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def SubmoduleColIdentityCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (x : E.K), AlgOfSize g E.y x → ∃ P : MvPolynomial (Option E.τ) ℤ,
  Bounded (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def DerivationFamCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K), E.FamImpl g (fun i => D (E.y i)) →
  AlgOfSize g E.y x → AlgOfSize (G g) E.y (D x)

def MvPolynomialAlgOfSizeCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι) (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, AlgOfSize g E.y (w l)) → Bounded g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧ Bounded (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def MvPolynomialCardCondition_48 : Prop := ∀ (g : ℕ) (ι : Type) [Fintype ι] (f : Option ι → MvPolynomial ι ℤ), Fintype.card ι ≤ g →
  (∀ o, Bounded g (f o)) → Exceptional (G g) f

def PrimeCharPCondition_26 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (h : MvPolynomial ι ℤ) (g : ℕ), AevalPderivCondition T ρ x →
  Exceptional g (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) →
    AlgOfSize g (fun t : T => x t) (aeval x h)

def CharZeroMvPolynomialCondition_2 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, Bounded g (ρ i)) → AevalPderivCondition T ρ x →
    ∀ l, AlgOfSize (G g) (fun t : T => x t) (x l)

def FamAlgebraicIndependentCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.FamImpl g c → E.FamImpl g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.FamImpl (G g) (fun k => ∑ i, ℓ k i * z i) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def MvPolynomialAlgebraicIndependent_2 : Prop := ∀ (κ K ι : Type) [Field κ] [Field K] [Algebra κ K] [Finite ι] (z : ι → K) (x : K) (g : ℕ)
  (P : MvPolynomial (Option ι) κ), AlgebraicIndependent κ z → IsIntegral (Algebra.adjoin κ (Set.range z)) x → P ≠ 0 →
  P.totalDegree ≤ g → aeval (fun o : Option ι => o.elim x z) P = 0 →
    ∃ W : Polynomial (MvPolynomial ι κ), W.Monic ∧ W.natDegree ≤ g ∧ (∀ k, (W.coeff k).totalDegree ≤ g) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def Integral : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K)
  (x : E.K), E.FamImpl g c → E.FamImpl g z → AlgOfSize g E.y x → IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, AlgOfSize (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def FamIsAlgebraicCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K),
  E.FamImpl g c → E.FamImpl g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, AlgOfSize (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def ModelCondition : Prop := AlgOfSizeNatAbsCondition G ∧ AlgOfSizeQuotOfSizeCondition G ∧ InrInlCarrier G ∧ FamAlgebraicIndependentCondition_2 G ∧ Quot G ∧ Span G ∧ SubmoduleColIdentityCondition G ∧ DerivationFamCondition G ∧
  MvPolynomialAlgOfSizeCondition G ∧ CharZeroMvPolynomialCondition_2 G ∧ Integral G ∧ FamIsAlgebraicCondition G

def LiftCountCondition_6 : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCondition G'
def LiftCountCondition_2 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → AlgOfSizeNatAbsCondition G → AlgOfSizeQuotOfSizeCondition G'
def LiftCountCondition : Prop := ∀ G G', Lift G G' → CountImpl G'
def LiftCountCondition_3 : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCondition G → CountImpl G → InrInlCarrier G'
def LiftCondition_100 : Prop := ∀ G G', Lift G G' → InrInlCarrier G → FamAlgebraicIndependentCondition_2 G'
def LiftCondition_114 : Prop := ∀ G G', Lift G G' → PolynomialMvPolynomialCondition_21 G'
def LiftQuotCondition_2 : Prop := ∀ G G', Lift G G' → PolynomialMvPolynomialCondition_21 G → CardGenCondition G'
def LiftQuotCondition : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCondition G → AlgOfSizeQuotOfSizeCondition G → MatrixMvPolynomialCondition_2 G'
def LiftQuotCondition_3 : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCondition G → MatrixMvPolynomialCondition_2 G → IntermediateFieldFamCondition G'
def LiftQuotCondition_4 : Prop := ∀ G G', Lift G G' → AlgOfSizeQuotOfSizeCondition G → InrInlCarrier G → CardGenCondition G → IntermediateFieldFamCondition G → Quot G'
def FactorialConditionMonicCondition : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCondition G → AlgOfSizeQuotOfSizeCondition G → InrInlCarrier G → MatrixMvPolynomialCondition_2 G → IntermediateFieldFamCondition G → Quot G → Span G'
def LiftCountCondition_5 : Prop := ∀ G G', Lift G G' → SubmoduleColIdentityCondition G'
def LiftCountCondition_4 : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCondition G → AlgOfSizeQuotOfSizeCondition G → SubmoduleColIdentityCondition G → DerivationFamCondition G'
def LiftCountCondition_7 : Prop := ∀ G G', Lift G G' → AlgOfSizeQuotOfSizeCondition G → MvPolynomialAlgOfSizeCondition G'
def LiftCountCondition_8 : Prop := ∀ G G', Lift G G' → CountImpl G → MvPolynomialCardCondition_48 G'
def LiftSpanCondition_3 : Prop := ∀ G G', Lift G G' → PrimeCharPCondition_26 → MvPolynomialCardCondition_48 G → CharZeroMvPolynomialCondition_2 G'
def LiftSpanCondition_2 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → AlgOfSizeNatAbsCondition G → FamAlgebraicIndependentCondition_2 G → FamAlgebraicIndependentCondition G'
def LiftSpanCondition : Prop := ∀ G G', Lift G G' → MvPolynomialAlgebraicIndependent_2 → AlgOfSizeQuotOfSizeCondition G → FamAlgebraicIndependentCondition_2 G → Span G →
  FamAlgebraicIndependentCondition G → Integral G'
def LiftCondition_120 : Prop := ∀ G G', Lift G G' → AlgOfSizeQuotOfSizeCondition G → FamAlgebraicIndependentCondition_2 G → FamIsAlgebraicCondition G'

def LiftConditionCondition_5 : Prop := LiftCountCondition_6 → LiftCountCondition_2 → LiftCountCondition → LiftCountCondition_3 → LiftCondition_100 → LiftCondition_114 → LiftQuotCondition_2 →
  LiftQuotCondition → LiftQuotCondition_3 → LiftQuotCondition_4 → FactorialConditionMonicCondition → LiftCountCondition_5 → LiftCountCondition_4 → LiftCountCondition_7 → LiftCountCondition_8 → PrimeCharPCondition_26 → LiftSpanCondition_3 →
  LiftSpanCondition_2 → MvPolynomialAlgebraicIndependent_2 → LiftSpanCondition → LiftCondition_120 → ∀ G G', ClosedConditionDimCondition 3 G G' → ModelCondition G'

end SizeCalculus
end Arithmetic.V.EffectiveForm
