import P.TranscendenceValuations.MordellLangCurves.MvPolynomial
import P.TranscendenceValuations.CurvePlaces.Place
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter
noncomputable section

def algebraicIndependentEqZero (κ : Type) {Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (s : Set Ω) : Cardinal := Algebra.trdeg κ (adjoin κ s)

def totalDegreeEqAeval {ι Ω : Type} [Field Ω] (y : ι → Ω) : Set Ω := {a | ∃ i j, a = y i / y j}

def colLeSpan (k : Type) {ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (y : ι → Ω) : Ideal (MvPolynomial ι k) :=
  RingHom.ker (aeval y : MvPolynomial ι k →ₐ[k] Ω)

def Over (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) : Prop :=
  ∀ c : k, algebraMap k Ω c ∈ O

def OverValuationCondition {k ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : Prop :=
  Over k O ∧ (∀ i, y i ∈ O) ∧ ∀ P, P ∈ D ↔ O.valuation (aeval y P) < 1

def ValuationCondition_18 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (E' E : Set Ω) : Prop :=
  ∀ a ∈ E', ∃ b ∈ E, O.valuation a = O.valuation b

def valueGroupInProof {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω) : O.ValueGroup :=
  Finset.univ.sup fun i => O.valuation (y i)

def CompletionCondition (s : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((s ∩ Set.Iio n).ncard : ℝ) / n) (hyperfilter ℕ) (nhds 0)

structure TwoLeIdealMvPolynomialTrdegData (k : Type) [Field k] where
  n : ℕ
  M : ℕ
  d : ℕ
  two_le : 2 ≤ d
  I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k)
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin n ⊕ Fin M) k ⧸ I)
  indep : ∀ P : MvPolynomial (Fin n) k, rename Sum.inl P ∈ I → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) k), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j)) ∈ I
  F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  pole : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : Fin n ⊕ Fin M → Ω) (O : ValuationSubring Ω), Over k O →
    I ≤ colLeSpan k y → max 1 (valueGroupInProof O fun i => aeval y (F (.inl i))) = max 1 (valueGroupInProof O fun i => y (.inl i)) ^ d

namespace TwoLeIdealMvPolynomialTrdegData
variable {k : Type} [Field k] (S : TwoLeIdealMvPolynomialTrdegData k) {Ω : Type} [Field Ω] [Algebra k Ω]

abbrev ι : Type := Fin S.n ⊕ Fin S.M
abbrev R : Type := MvPolynomial S.ι k
def subringInProof_3 (y : S.ι → Ω) : Prop := S.I ≤ colLeSpan k y
def GeneralPositionImpl (y : S.ι → Ω) : Prop := colLeSpan k y = S.I
def eNNRealIdentity (y : S.ι → Ω) : S.ι → Ω := fun i => aeval y (S.F i)
def detIdentity_2 (y : S.ι → Ω) : IntermediateField k Ω := adjoin k (Set.range y)
def push (D : Ideal S.R) : Ideal S.R := D.comap (bind₁ S.F)
def IsPrimeTrdegCondition (D : Ideal S.R) : Prop := D.IsPrime ∧ S.I ≤ D ∧ Algebra.trdeg k (S.R ⧸ D) + 1 = S.n
def LeadInlCarrier (C : Set (Ideal S.R)) (D : Ideal S.R) : Prop := ∀ j, ∀ c ∈ C, S.push^[j] c ≠ D
def PushLamCondition (D : Ideal S.R) : Prop := {D' | S.IsPrimeTrdegCondition D' ∧ ∃ j, S.push^[j] D' = D}.Finite
def lamInProof : Prop := ∀ (p : ℕ), p.Prime → (p : k) = 0 → ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω), S.GeneralPositionImpl y →
  (adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.detIdentity_2 y) * S.d ^ S.n < p
def isOpenMemTarget (O : ValuationSubring Ω) (l : ℕ) (y : S.ι → Ω) : Set (S.ι → Ω) :=
  {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = S.eNNRealIdentity^[l] y ∧ ∀ i, O.valuation (y' i - y i) < 1}
def Loc (l : ℕ) (D : Ideal S.R) (e : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω), S.GeneralPositionImpl y → OverValuationCondition O y D → (S.isOpenMemTarget O l y).ncard = e
def LocGeneralPositionCondition (D : Ideal S.R) : Prop := ¬ S.Loc 1 D 1
def GeneralPositionIdealCondition (y : ℤ → S.ι → Ω) : Prop := (∀ b, S.GeneralPositionImpl (y b)) ∧ ∀ b, S.eNNRealIdentity (y (b + 1)) = y b
def ValuationSubringValuationCondition_16 (C : Set (Ideal S.R)) (y y' : ℤ → S.ι → Ω) : Prop := ∀ b (O : ValuationSubring Ω) D D', S.IsPrimeTrdegCondition D →
  OverValuationCondition O (y b) D → OverValuationCondition O (y' b) D' → S.LeadInlCarrier C D → S.LeadInlCarrier C D' →
    ValuationCondition_18 O (S.detIdentity_2 (y' b)) (S.detIdentity_2 (y b)) ∧ ValuationCondition_18 O (S.detIdentity_2 (y b)) (S.detIdentity_2 (y' b))
def SubDegLowFlagData (y y' : ℤ → S.ι → Ω) : Prop := ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ b (O : ValuationSubring Ω) D D', S.IsPrimeTrdegCondition D →
  OverValuationCondition O (y b) D → OverValuationCondition O (y' b) D' → S.LeadInlCarrier C D → S.LeadInlCarrier C D' → ValuationCondition_18 O (S.detIdentity_2 (y' b)) (S.detIdentity_2 (y b))
structure ValuationSubringMvPolynomial (y y' : ℤ → S.ι → Ω) : Prop where
  trdegInProof : S.GeneralPositionIdealCondition y
  trdegInProof_2 : S.GeneralPositionIdealCondition y'
  meet : ∃ a, y a = y' a
  exact : ∃ C : Set (Ideal S.R), C.Finite ∧ S.ValuationSubringValuationCondition_16 C y y'
def SubringEvalCondition_3 (z : S.ι → k) : Prop := ∀ P ∉ S.I, ∃ (j : ℕ) (z' : S.ι → k), S.subringInProof_3 z' ∧ S.eNNRealIdentity^[j] z' = z ∧ eval z' P ≠ 0
end TwoLeIdealMvPolynomialTrdegData

def Hom {k ι : Type} [Field k] (I : Ideal (MvPolynomial ι k)) : Prop := ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I

structure EvenAevalIdentityValuationData (k : Type) [Field k] extends TwoLeIdealMvPolynomialTrdegData k where
  pos : 0 < n
  hom : Hom I
  isHomogeneousInProof : ∀ i, (F i).IsHomogeneous d

namespace EvenAevalIdentityValuationData
variable {k : Type} [Field k] (S : EvenAevalIdentityValuationData k)
def OverValuationCondition_2 (x : S.ι → k) : Prop := S.subringInProof_3 x ∧ ∀ (a b m : ℕ) (P : S.R), 0 < b → P.IsHomogeneous m → P ∉ S.I →
  ∃ j, eval (S.eNNRealIdentity^[a + b * j] x) P ≠ 0
def IsHomogeneousEvalCondition_2 : Prop := ∀ x, S.OverValuationCondition_2 x → ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I →
  {n | eval (S.eNNRealIdentity^[n] x) P = 0}.Finite
end EvenAevalIdentityValuationData

structure Quot {k : Type} [Field k] (S : EvenAevalIdentityValuationData k) where
  T : EvenAevalIdentityValuationData k
  b : ℕ
  m : ℕ
  b_pos : 0 < b
  deg : T.d = S.d ^ b
  dim : T.n + m = S.n
  D : Ideal (MvPolynomial (S.ι ⊕ T.ι) k)
  prime : D.IsPrime
  left : D.comap (rename Sum.inl) = S.I
  right : D.comap (rename Sum.inr) = T.I
  scale : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω) (c c' : Ω),
    D ≤ colLeSpan k (Sum.elim y q) → D ≤ colLeSpan k (Sum.elim (c • y) (c' • q))
  trdeg : Algebra.trdeg k (MvPolynomial (S.ι ⊕ T.ι) k ⧸ D) = S.n + 1
  step : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), colLeSpan k (Sum.elim y q) = D →
    colLeSpan k (Sum.elim (S.eNNRealIdentity^[b] y) (T.eNNRealIdentity q)) = D ∧ totalDegreeEqAeval q ⊆ adjoin k (totalDegreeEqAeval y ∪ totalDegreeEqAeval (T.eNNRealIdentity q))
  gEqInl : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (q : T.ι → Ω), S.subringInProof_3 y →
    D ≤ colLeSpan k (Sum.elim (S.eNNRealIdentity^[b] y) q) → ∃ q', D ≤ colLeSpan k (Sum.elim y q') ∧ T.eNNRealIdentity q' = q
  fibre : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), D ≤ colLeSpan k (Sum.elim y q) → q ≠ 0 →
    algebraicIndependentEqZero (adjoin k (totalDegreeEqAeval q)) (totalDegreeEqAeval y) ≤ m

end
end ValuationHeightToolkit
