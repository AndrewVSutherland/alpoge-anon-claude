import P.TranscendenceValuations.ProjectiveEndomorphisms.BindFlat
import P.TranscendenceValuations.CurveOrbitPoints.PullIsRelPrime
import P.TranscendenceValuations.ProjectiveEndomorphisms.Transfer
import P.TranscendenceValuations.ProjectiveEndomorphisms.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ValuationHeightToolkit (affineHeightImpl UltrafilterTendstoAtTopRepData)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition CharZeroValuationSubringCondition_3 IsAlgClosedMvPolynomialCondition_2 AnalyticOnNhdMapsToCondition)
noncomputable section

structure CardSubMembershipCondition (δ n : ℕ) : Type 1 where
  K : Type
  [detIdentity_2 : Field K]
  [existsNumberFieldFinrank : NumberField K]
  f : MvPolynomialIsHomogeneousAlgebraic K δ
  σ : K →+* AlgebraicClosureCarrier
  (D J : ℕ)
  C : StepBindBindData f σ n D (n * (finrank ℚ K * D) ^ n) (3 * J)
  g : GL (Fin 3) AlgebraicClosureCarrier
  (U τ : ℝ)
  factorialBound : n * D ^ n ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : Flat f σ g U
  low : ∀ j ≤ 3 * J, SubmoduleCondition τ (C.X j)
  supportLeLog : ¬ ∃ g', Flat f σ g' (n * (D : ℝ) ^ n * (τ + U / (δ : ℝ) ^ J))
attribute [instance] CardSubMembershipCondition.detIdentity_2 CardSubMembershipCondition.existsNumberFieldFinrank
structure SequenceOfBlowups_2 (δ : ℕ) : Type 1 where
  two : 2 ≤ δ
  d : ∀ n, CardSubMembershipCondition δ n
  j₀ : ℕ → ℕ
  subInProof : ∀ i, ∀ᶠ n in filterInProof_6, i ≤ j₀ n ∧ j₀ n + i ≤ 2 * (d n).J ∧ (d n).C.m (j₀ n + i) ≤ δ * (d n).C.m (j₀ n)

abbrev aevalEqPolynomial_2 : UltrafilterTendstoAtTopRepData := ⟨ℕ, hyperfilter ℕ, fun n => n,
  tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)⟩
abbrev Q : Type := aevalEqPolynomial_2.Q
instance : Algebra AlgebraicClosureCarrier Q := (fun σ : UltrafilterTendstoAtTopRepData => (inferInstance : Algebra AlgebraicClosureCarrier σ.Q)) aevalEqPolynomial_2
def AffineHeightSubfieldCondition (D : ℕ → ℕ) (w : ℕ → ℝ) (a : Q) : Prop := ∃ c : ℕ, ∀ᶠ n in filterInProof_6, affineHeightImpl ![1, residueEqZero a n] ≤ c * (D n : ℝ) ^ c * w n
def relIndexIdentity (D : ℕ → ℕ) (w : ℕ → ℝ) : Subfield Q := Subfield.closure {a | AffineHeightSubfieldCondition D w a}
abbrev colIdentityMemValuationSubring : Type := Projectivization AlgebraicClosureCarrier (Fin 2 → AlgebraicClosureCarrier)
abbrev valuationSubringInProof : Type := Germ filterInProof_6 colIdentityMemValuationSubring
def valuationSubringInProof.at (a : valuationSubringInProof) (n : ℕ) : colIdentityMemValuationSubring := residueEqZero a n
def EvalPderivCondition_2 (G : addSubmonoidInProof AlgebraicClosureCarrier 1) (t : Fin 2 → AlgebraicClosureCarrier) : Prop := eval t G = 0 ∧ ∀ i, eval t (pderiv i G) = 0

namespace SequenceOfBlowups_2
variable {δ : ℕ} (S : SequenceOfBlowups_2 δ)
def subMembership (n : ℕ) (j : ℤ) : ℕ := (S.j₀ n + j).toNat
def m (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.m (S.subMembership n j)
def ι (n : ℕ) (j : ℤ) (i : Fin 3) : addSubmonoidInProof AlgebraicClosureCarrier 1 := map (S.d n).σ (((S.d n).C.C (S.subMembership n j)).ι i)
def mvPolynomialInProof : Subfield Q := Subfield.closure {a | ∀ᶠ n in filterInProof_6, residueEqZero a n ∈ (S.d n).σ.range}
abbrev AlgebraicClosureMvPolynomialCarrier : Type := algebraicClosure S.mvPolynomialInProof Q
instance : IsAlgClosed S.AlgebraicClosureMvPolynomialCarrier := (algebraicClosure.isAlgClosure S.mvPolynomialInProof Q).isAlgClosed
def subfieldInProof_5 : Subfield S.AlgebraicClosureMvPolynomialCarrier :=
  (relIndexIdentity (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J).comap (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q)
def comapIffValuation_2 {τ : Type} (n : ℕ) (A : MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier) : MvPolynomial τ AlgebraicClosureCarrier := aevalIdentity_5 n (map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) A)
def SubMembershipInlIdentityCondition (f : FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 2) : Prop := f.d = δ ∧ ∀ᶠ n in filterInProof_6, ∀ i, S.comapIffValuation_2 n (f.F i) = map (S.d n).σ ((S.d n).f.F i)
def Y (j : ℤ) : Set (ContainsSpecialLinearCardCondition_6 → S.AlgebraicClosureMvPolynomialCarrier) := {z | ∀ᶠ n in filterInProof_6, ∃ t ∈ (S.d n).C.X (S.subMembership n j),
  inlIdentity n (fun i => (z i : Q)) = Sum.elim (mvPolynomialEqAeval (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)}
def p (j : ℤ) (a : valuationSubringInProof) (i : Fin 3) : Q := ((fun n => mvPolynomialEqAeval (S.ι n j) (a.at n).rep i : ℕ → AlgebraicClosureCarrier) : Q)
def φ (j : ℤ) (a : valuationSubringInProof) : valuationSubringInProof := ((fun n => Projectivization.mk AlgebraicClosureCarrier _
  ((((S.d n).C.φ (S.subMembership n j)).map (S.d n).σ).arithmeticActionNeZero (a.at n).rep_nonzero) : ℕ → colIdentityMemValuationSubring) : valuationSubringInProof)
def N (j : ℤ) (s : Set valuationSubringInProof) : Prop :=
  ∀ c : ℕ, ∃ T : ℕ → Finset colIdentityMemValuationSubring, (∀ᶠ n in filterInProof_6, c * (T n).card ≤ S.m n j) ∧ ∀ a ∈ s, ∀ᶠ n in filterInProof_6, a.at n ∈ T n
def Z₂ (j : ℤ) (A : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2) : Set valuationSubringInProof := {a | ∀ᶠ n in filterInProof_6, EvalPderivCondition_2 (bind₁ (S.ι n j) (S.comapIffValuation_2 n A)) (a.at n).rep}
def TendstoAtTopCondition_2 : Prop := Tendsto (fun n => S.m n 0) filterInProof_6 atTop
end SequenceOfBlowups_2

def SequenceOfBlowupsCondition (P : ∀ {δ : ℕ} (S : SequenceOfBlowups_2 δ), FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 2 → Prop) : Prop := ∀ δ (S : SequenceOfBlowups_2 δ) f, S.SubMembershipInlIdentityCondition f → P S f

def SequenceOfBlowupsSubfieldCondition : Prop := ∀ δ, 2 ≤ δ → (∀ n, Nonempty (CardSubMembershipCondition δ n)) → ∃ (S : SequenceOfBlowups_2 δ) (f : FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 2), S.SubMembershipInlIdentityCondition f
def SubfieldAddSubmonoidCondition : Prop := SequenceOfBlowupsCondition fun S f => IsAlgebraicSubfieldCondition S.subfieldInProof_5 ∧ ¬ CharZeroValuationSubringCondition_3 S.subfieldInProof_5 f.d f.F
def AddSubmonoidTotalDegreeCondition_3 : Prop := SequenceOfBlowupsCondition fun S f => ∀ j, NumberFieldSubringCondition f (S.Y j)
def AddSubmonoidTotalDegreeCondition_2 : Prop := ∀ δ b, 2 ≤ δ → ∃ c : ℕ, ∀ n (d : CardSubMembershipCondition δ n), c ≤ n → ∀ (q : addSubmonoidInProof AlgebraicClosureCarrier 2) (H : ℝ) (j r : ℕ) (t : MvPolynomialCarrier AlgebraicClosureCarrier 1),
  SubfieldWittVectorCondition q → q.totalDegree ≤ b → (∀ y, eval (d.g.1 *ᵥ y) q = 0 → eval (d.g.1 *ᵥ d.f.up d.σ y) q = 0) →
  affineHeightImpl (fun α : q.support => q.coeff α) ≤ H → r ≤ b → j + b ≤ 2 * d.J →
  eval (d.g.1 *ᵥ (d.f.up d.σ)^[r] ((d.C.C j).mvPolynomialEqAeval t)) q = 0 → affineHeightImpl t ≤ c * (d.D : ℝ) ^ c * (d.τ + (d.U + H) / (δ : ℝ) ^ d.J)
def SubmoduleSubfieldCondition : Prop := SequenceOfBlowupsCondition fun S f => submoduleInProof_26 f S.subfieldInProof_5 (S.Y 0)
def SubfieldAddSubmonoidCondition_2 : Prop := SequenceOfBlowupsCondition fun S f => (S.TendstoAtTopCondition_2 → SubmoduleCondition_10 (S.Y 0)) ∧ (¬ S.TendstoAtTopCondition_2 → ∃ b m ι q φ, lamInProof_5 f S.subfieldInProof_5 b m ι q φ fun j => S.Y j)
def AddSubmonoidTendstoCondition_2 : Prop := ∀ s : Finset Q, ∃ C : ℕ, ∀ (m : ℕ → ℕ) (ι : ℕ → Fin 3 → addSubmonoidInProof AlgebraicClosureCarrier 1) (q : ℕ → addSubmonoidInProof AlgebraicClosureCarrier 2),
  (∀ n, PrImpl (m n) (ι n) (q n)) → Tendsto m filterInProof_6 atTop → ∀ A : addSubmonoidInProof Q 2, SubfieldWittVectorCondition A → subalgebraInProof (Subfield.closure s) A →
  (∀ B, SubfieldWittVectorCondition B → subalgebraInProof (Subfield.closure s) B → IsRelPrime A B → ∀ᶠ n in filterInProof_6, ∃ T : Finset colIdentityMemValuationSubring, T.card ≤ C * m n ∧
    ∀ a : colIdentityMemValuationSubring, eval (mvPolynomialEqAeval (ι n) a.rep) (aevalIdentity_5 n A) = 0 → eval (mvPolynomialEqAeval (ι n) a.rep) (aevalIdentity_5 n B) = 0 → a ∈ T) ∧
  (Squarefree A → ∀ᶠ n in filterInProof_6, ∃ T : Finset colIdentityMemValuationSubring, T.card ≤ C * m n ∧ ∀ a : colIdentityMemValuationSubring, EvalPderivCondition_2 (bind₁ (ι n) (aevalIdentity_5 n A)) a.rep → a ∈ T)
def AevalCondition_17 : Prop := SequenceOfBlowupsCondition fun S f => S.TendstoAtTopCondition_2 → ∃ e, MatrixIntermediateFieldCondition_6 f S.p S.φ e S.N S.Z₂
def AevalCondition_15 : Prop := SequenceOfBlowupsCondition fun S f => S.TendstoAtTopCondition_2 → ∃ O, MatrixSymCondition f {A | ∀ j, S.N j {a | aeval (S.p j a) A = 0}} O

def AevalConditionCondition_8 : Prop := ProjectiveLineBounds.PreperiodicPolyBound → AddSubmonoidTotalDegreeCondition_3
def AevalConditionCondition_6 : Prop := SpanAdjoinCondition → AddSubmonoidTotalDegreeCondition_2
def AevalConditionCondition_2 : Prop := IsAlgClosedPrimeCondition_6 → IsAlgClosedMvPolynomialCondition_2 → AnalyticOnNhdMapsToCondition → AddSubmonoidTotalDegreeCondition_2 → SubmoduleSubfieldCondition
def AevalConditionCondition : Prop := SpanAdjoinCondition → AddSubmonoidTotalDegreeCondition_3 → SubfieldAddSubmonoidCondition_2
def AevalConditionCondition_4 : Prop := DerivationIsAlgebraicCondition → SpanAdjoinCondition → AddSubmonoidTendstoCondition_2
def AevalConditionCondition_9 : Prop := IsAlgClosedPrimeCondition_6 → SpanAdjoinCondition → AddSubmonoidTendstoCondition_2 → AevalCondition_17
def AevalConditionCondition_5 : Prop := SpanAdjoinCondition → AevalCondition_15

theorem pushNotInProof_21 (w : SequenceOfBlowupsSubfieldCondition) (e : SubfieldAddSubmonoidCondition) (fx : AddSubmonoidTotalDegreeCondition_3) (t : SubmoduleSubfieldCondition) (b : SubfieldAddSubmonoidCondition_2) (n : AevalCondition_17) (s : AevalCondition_15) (h7 : PolynomialIdentityDistIdentity_2) (g : SubfieldSubringCondition) (p : NumberFieldSubfieldCondition)
    (h6Impl : PolynomialIdentityDistIdentity) : NumberFieldFinrankCondition_271 := fun δ h2 => by
  by_contra h
  push Not at h
  obtain ⟨S, f, hf⟩ := w δ h2 fun n => by
    obtain ⟨K, _, _, f, σ, D, J, C, g, U, τ, a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := h n n
    exact ⟨⟨K, f, σ, D, J, C, g, U, τ, a1, ⟨a2, a3⟩, a4Impl, ackBound_2, fun ⟨g', h⟩ => ackBound_3 g' h⟩⟩
  have d2 : 2 ≤ f.d := h2.trans_eq hf.1.symm
  obtain ⟨c, e⟩ := e δ S f hf
  by_cases u : S.TendstoAtTopCondition_2
  · obtain ⟨_, n⟩ := n δ S f hf u
    obtain ⟨_, s⟩ := s δ S f hf u
    exact e (h7 _ _ f d2 _ _ _ _ _ _ _ _ _ n s c ((b δ S f hf).1 u) (t δ S f hf) (fx δ S f hf 0))
  · obtain ⟨_, _, _, _, _, b⟩ := (b δ S f hf).2 u
    obtain ⟨Ω, _, _, _, _, _, _, _, _, g⟩ := g _ f d2 _ _ _ _ _ _ _ c b
    obtain ⟨_, p⟩ := p _ Ω f d2 _ _ _ _ _ _ _ g
    exact e (h6Impl _ Ω f d2 _ _ _ _ _ _ _ _ c g p)

end
end ProjectiveDynamics.CurveOrbitUltraproduct
