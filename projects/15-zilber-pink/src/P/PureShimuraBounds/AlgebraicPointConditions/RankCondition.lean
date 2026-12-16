import Mathlib
import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U.idealMvPowerSeries
open PureShimura Matrix

section
variable {n : ℕ}

theorem rankEqTrace_2 (A : Matrix (Fin n) (Fin n) ℝ) (h : A ^ 3 = -A) : (A.rank : ℝ) = -(A ^ 2).trace := by
  set E : Matrix (Fin n) (Fin n) ℝ := -(A ^ 2) with hE
  have hEAImpl : E * A = A := by
    rw [hE, neg_mul, ← pow_succ, h, neg_neg]
  have hIntegrableGtMul_2 : A * -A = E := by rw [hE, mul_neg, ← sq]
  have hidImpl : E * E = E := by
    calc E * E = -(A ^ 2) * E := rfl
      _ = -(A * (A * E)) := by rw [sq, neg_mul, mul_assoc]
      _ = -(A * A) := by
        rw [show A * E = -(A ^ 3) by rw [hE, mul_neg, ← pow_succ']]
        rw [h, neg_neg]
      _ = E := by rw [hE, sq]
  have hr : A.rank = E.rank := by
    apply le_antisymm
    · calc A.rank = (E * A).rank := by rw [hEAImpl]
        _ ≤ E.rank := Matrix.rank_mul_le_left _ _
    · calc E.rank = (A * -A).rank := by rw [hIntegrableGtMul_2]
        _ ≤ A.rank := Matrix.rank_mul_le_left _ _
  have hi : IsIdempotentElem E.mulVecLin := by
    show E.mulVecLin * E.mulVecLin = E.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hidImpl]
  have ht : LinearMap.trace ℝ _ E.mulVecLin = (E.rank : ℝ) := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  have ht2Impl : LinearMap.trace ℝ _ E.mulVecLin = E.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [hr, ← ht, ht2Impl, hE, Matrix.trace_neg]

variable (L : LieLattice n)

theorem traceGt_2 : Continuous fun J : Fin n → ℝ => -((ad L ℝ J) ^ 2).trace := by
  unfold ad
  fun_prop

theorem connectedComponentInEqEq {J J' : Fin n → ℝ} (h : J' ∈ hermitianDomain L J) : hermitianDomain L J' = hermitianDomain L J :=
  (connectedComponentIn_eq h).symm

theorem isPreconnectedIsPreconnectedEq {J J' : Fin n → ℝ} (h : J' ∈ hermitianDomain L J) : complexDimension L J' = complexDimension L J := by
  have hs : IsPreconnected (hermitianDomain L J) := isPreconnected_connectedComponentIn
  have hJImpl : J ∈ hermitianDomain L J := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨J', h⟩)
  have key : ∀ a ∈ hermitianDomain L J, ∀ b ∈ hermitianDomain L J, (ad L ℝ a).rank ≤ (ad L ℝ b).rank := by
    intro a ha b hb
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have hf := (traceGt_2 L).continuousOn (s := hermitianDomain L J)
    have hvImpl : ∀ p ∈ hermitianDomain L J, -((ad L ℝ p) ^ 2).trace = ((ad L ℝ p).rank : ℝ) := fun p hp =>
      (rankEqTrace_2 _ (connectedComponentIn_subset _ _ hp).1).symm
    have hmem : ((ad L ℝ b).rank : ℝ) + 1 / 2 ∈ Set.Icc (-((ad L ℝ b) ^ 2).trace) (-((ad L ℝ a) ^ 2).trace) := by
      rw [hvImpl b hb, hvImpl a ha]
      constructor
      · linarith
      · have : ((ad L ℝ b).rank : ℝ) + 1 ≤ (ad L ℝ a).rank := by exact_mod_cast hlt
        linarith
    obtain ⟨p, hp, hpvImpl⟩ := hs.intermediate_value hb ha hf hmem
    dsimp only at hpvImpl
    rw [hvImpl p hp] at hpvImpl
    have h2 : ((2 * (ad L ℝ p).rank : ℕ) : ℝ) = ((2 * (ad L ℝ b).rank + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 := Nat.cast_injective h2
    omega
  unfold complexDimension
  rw [le_antisymm (key J' h J hJImpl) (key J hJImpl J' h)]

end

section
variable {n : ℕ} (L : LieLattice n)

def OfRealMatrixCondition (TrdegOverCondition : Set (Fin n → ℝ)) (d : ℕ) (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ TrdegOverCondition ∧ (ad L ℝ J).map Complex.ofReal * Matrix.of B = Complex.I • Matrix.of B ∧ (Matrix.of B).rank = d

def AnalyticOnMatrixCondition (TrdegOverCondition : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop :=
  AnalyticOn ℂ f {B | ∃ J, OfRealMatrixCondition L TrdegOverCondition d J B} ∧
  (∀ J B, OfRealMatrixCondition L TrdegOverCondition d J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B) ∧
  (∀ γ ∈ Γ, ∀ J B, OfRealMatrixCondition L TrdegOverCondition d J B → f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B) ∧
  ∃ C : ℝ, ∀ J B, OfRealMatrixCondition L TrdegOverCondition d J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * isKillingDistinct L ℂ * Matrix.of B).det‖ ^ k ≤ C

theorem isFormIff {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ} {f : FrameMatrix L J₀ → ℂ} :
    IsForm L J₀ Γ k f ↔ AnalyticOnMatrixCondition L (hermitianDomain L J₀) (complexDimension L J₀) Γ k f :=
  ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

def RankConditionInProof_5 (TrdegOverCondition : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k, AnalyticOnMatrixCondition L TrdegOverCondition d Γ k f) ∧
    W = {J ∈ TrdegOverCondition | ∀ f ∈ T, ∀ B, OfRealMatrixCondition L TrdegOverCondition d J B → f B = 0}

theorem closedIff_2 {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)} :
    Closed L J₀ Γ W ↔ RankConditionInProof_5 L (hermitianDomain L J₀) (complexDimension L J₀) Γ W :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (isFormIff L).1 hk⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (isFormIff L).2 hk⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : hermitianDomain L J' = hermitianDomain L J) (h2 : complexDimension L J' = complexDimension L J)
include h1 h2

theorem closedIdentity_4 : Closed L J' = Closed L J := by
  funext Γ W
  apply propext
  rw [closedIff_2, closedIff_2, h1, h2]

theorem closedConditionIdentity_5 : Subvariety L J' = Subvariety L J := by
  funext Γ W
  unfold Subvariety
  rw [closedIdentity_4 h1 h2]

theorem monotoneIdentity_8 : chains L J' = chains L J := by
  funext Γ W
  unfold chains
  rw [closedConditionIdentity_5 h1 h2]

theorem dimIdentity_27 : PureShimura.dim L J' = PureShimura.dim L J := by
  funext Γ W
  unfold PureShimura.dim
  rw [monotoneIdentity_8 h1 h2]

omit h2 in
theorem unfoldEqInProof_20 : existsSurjectiveMapRingHom L J' = existsSurjectiveMapRingHom L J := by
  funext U
  unfold existsSurjectiveMapRingHom
  rw [h1]

omit h2 in
theorem unfoldUnfoldEqEq : Special L J' = Special L J := by
  funext Γ S
  unfold Special
  rw [unfoldEqInProof_20 h1]

theorem unfoldDimIdentityEq : defect L J' = defect L J := by
  funext Γ W
  unfold defect
  rw [unfoldUnfoldEqEq h1, dimIdentity_27 h1 h2]

theorem unfoldEqInProof_4 : Optimal L J' = Optimal L J := by
  funext Γ V W
  unfold Optimal
  rw [closedConditionIdentity_5 h1 h2, unfoldDimIdentityEq h1 h2]

omit h2 in
theorem unfoldEqInProof_7 : ArithmeticActionCondition_2 L J' = ArithmeticActionCondition_2 L J := by
  funext γ
  unfold ArithmeticActionCondition_2
  rw [h1]

end

section
variable {n : ℕ} (L : LieLattice n)
open MvPolynomial

def rankInProof_3 (TrdegOverCondition : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (W : Set (Fin n → ℝ)) :
    Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, OfRealMatrixCondition L TrdegOverCondition d J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def MvPolynomialIsHomogeneousCondition_20 (TrdegOverCondition : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ)) {r : ℕ}
    (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M R : ℕ) (ζ : ℂ) : Prop :=
  r ≤ R ∧
  (∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, AnalyticOnMatrixCondition L TrdegOverCondition d (lv M) k (θ i)) ∧
    ∀ j f, AnalyticOnMatrixCondition L TrdegOverCondition d (lv M) (k * j) f → ∀ x ∈ rankInProof_3 L TrdegOverCondition d θ TrdegOverCondition, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, OfRealMatrixCondition L TrdegOverCondition d J B → f B * eval (θ · B) Q = eval (θ · B) P) ∧
  0 ∉ rankInProof_3 L TrdegOverCondition d θ TrdegOverCondition ∧
  (∀ J ∈ TrdegOverCondition, ∀ J' ∈ TrdegOverCondition, rankInProof_3 L TrdegOverCondition d θ {J} = rankInProof_3 L TrdegOverCondition d θ {J'} → ∃ γ ∈ lv M, J' = arithmeticAction γ J) ∧
  (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ PureShimuraBounds.TotalDegreeCondition R P ∧ aeval (fun _ => ζ) P = 0) ∧
  ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, PureShimuraBounds.TotalDegreeCondition R P) ∧ rankInProof_3 L TrdegOverCondition d θ TrdegOverCondition =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

theorem modelIffSubMembership_2 {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → FrameMatrix L J₀ → ℂ} {M R : ℕ} {ζ : ℂ} :
    PureShimuraBounds.ModelInProof L J₀ θ M R ζ ↔ MvPolynomialIsHomogeneousCondition_20 L (hermitianDomain L J₀) (complexDimension L J₀) (PureShimuraBounds.congruenceSubgroup L J₀) θ M R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (isFormIff L).1 (c i), fun j f hf => e j f ((isFormIff L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
     ⟨a, ⟨k, b, c, fun i => (isFormIff L).2 (e i), fun j f hf => g j f ((isFormIff L).1 hf)⟩, p, q, s, t⟩⟩

def MvPolynomialTotalDegreeCondition_55 (TrdegOverCondition : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (K : Set ℂ) (δ : ℝ)
    (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ TrdegOverCondition | ∀ P ∈ 𝒢, ∀ x ∈ rankInProof_3 L TrdegOverCondition d θ {J}, eval x P = 0}

def NcardIsLeastCondition (TrdegOverCondition : Set (Fin n → ℝ)) (d : ℕ) (NcardUnivCondition SubringMapsCondition : Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (subMembershipSubalgebra : Set (Fin n → ℝ) → Prop) (ContainsSpecialLinearIntermediate_2 : ℝ → Set (Fin n → ℝ) → Prop) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ)
    (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | NcardUnivCondition V W}.Finite ∧ ({W | NcardUnivCondition V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, NcardUnivCondition V W → (∃ Z, MvPolynomialTotalDegreeCondition_55 L TrdegOverCondition d θ K ω Z ∧ SubringMapsCondition W Z) ∧
      ∃ S, IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S ∧ ContainsSpecialLinearIntermediate_2 ω' S

def SubgroupIntermediateFieldCondition (TrdegOverCondition : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ))
    (submoduleResidueField : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop)
    (NcardUnivCondition SubringMapsCondition : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (subMembershipSubalgebra : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop) (ContainsSpecialLinearIntermediate_2 : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop)
    {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), lv M ≤ Γ → Γ ≤ lv 1 → ∀ V, submoduleResidueField Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), PureShimuraBounds.FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ MvPolynomialTotalDegreeCondition_55 L TrdegOverCondition d θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → PureShimuraBounds.FinitelyGeneratedOfDegree D K → ζ ∈ K → MvPolynomialTotalDegreeCondition_55 L TrdegOverCondition d θ K δ V →
      NcardIsLeastCondition L TrdegOverCondition d (NcardUnivCondition Γ) (SubringMapsCondition Γ) (subMembershipSubalgebra Γ) (ContainsSpecialLinearIntermediate_2 Γ) θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

theorem subMembershipIff_5 {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → FrameMatrix L J₀ → ℂ} {M : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ} :
    PureShimuraBounds.NumberFieldFinrankCondition_5 L J₀ θ M ζ C κ ↔ SubgroupIntermediateFieldCondition L (hermitianDomain L J₀) (complexDimension L J₀) (PureShimuraBounds.congruenceSubgroup L J₀) (Closed L J₀) (Optimal L J₀)
      (PureShimuraBounds.Comp L J₀) (Special L J₀) (PureShimuraBounds.ComplexityAtMost L J₀) θ M ζ C κ := Iff.rfl

theorem existsRank {TrdegOverCondition existsRankNatAbs : Set (Fin n → ℝ)} {d d' : ℕ} {lv natAbsInProof_2 : ℕ → Subgroup (GL (Fin n) ℤ)}
    {submoduleResidueField subgroupInProof_128 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {NcardUnivCondition subgroupInProof_130 SubringMapsCondition subgroupInProof_131 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop}
    {subMembershipSubalgebra setInProof_3 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {ContainsSpecialLinearIntermediate_2 subgroupInProof_132 : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop}
    (e1 : existsRankNatAbs = TrdegOverCondition) (e2 : d' = d) (e3Impl : natAbsInProof_2 = lv) (e4 : subgroupInProof_128 = submoduleResidueField) (e5 : subgroupInProof_130 = NcardUnivCondition) (e6 : subgroupInProof_131 = SubringMapsCondition)
    (e7Impl : setInProof_3 = subMembershipSubalgebra) (e8 : subgroupInProof_132 = ContainsSpecialLinearIntermediate_2) {r M R : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ}
    (θ' : Fin r → (Fin n → Fin d' → ℂ) → ℂ) (hm : MvPolynomialIsHomogeneousCondition_20 L existsRankNatAbs d' natAbsInProof_2 θ' M R ζ)
    (hb : SubgroupIntermediateFieldCondition L existsRankNatAbs d' natAbsInProof_2 subgroupInProof_128 subgroupInProof_130 subgroupInProof_131 setInProof_3 subgroupInProof_132 θ' M ζ C κ) :
    ∃ θ : Fin r → (Fin n → Fin d → ℂ) → ℂ, MvPolynomialIsHomogeneousCondition_20 L TrdegOverCondition d lv θ M R ζ ∧ SubgroupIntermediateFieldCondition L TrdegOverCondition d lv submoduleResidueField NcardUnivCondition SubringMapsCondition subMembershipSubalgebra ContainsSpecialLinearIntermediate_2 θ M ζ C κ := by
  subst e1 e2 e3Impl e4 e5 e6 e7Impl e8
  exact ⟨θ', hm, hb⟩

def RankConditionInProof_2 (TrdegOverCondition : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k ≤ δ, AnalyticOnMatrixCondition L TrdegOverCondition d Γ k f) ∧
    V = {J ∈ TrdegOverCondition | ∀ f ∈ T, ∀ B, OfRealMatrixCondition L TrdegOverCondition d J B → f B = 0}

theorem cutOutInWeightIff {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {δ : ℕ} {V : Set (Fin n → ℝ)} :
    PureShimuraBounds.CutOutInWeight L J₀ Γ δ V ↔ RankConditionInProof_2 L (hermitianDomain L J₀) (complexDimension L J₀) Γ δ V :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (isFormIff L).1 hk'⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (isFormIff L).2 hk'⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : hermitianDomain L J' = hermitianDomain L J) (h2 : complexDimension L J' = complexDimension L J)
include h1 h2

theorem cutOutInWeightIdentity : PureShimuraBounds.CutOutInWeight L J' = PureShimuraBounds.CutOutInWeight L J := by
  funext Γ δ V
  apply propext
  rw [cutOutInWeightIff, cutOutInWeightIff, h1, h2]

theorem unfoldEqInProof_5 : PureShimuraBounds.Comp L J' = PureShimuraBounds.Comp L J := by
  funext Γ W Z
  unfold PureShimuraBounds.Comp
  rw [closedConditionIdentity_5 h1 h2]

omit h2 in
theorem unfoldUnfoldEqEq_2 : PureShimuraBounds.ComplexityAtMost L J' = PureShimuraBounds.ComplexityAtMost L J := by
  funext Γ ω S
  unfold PureShimuraBounds.ComplexityAtMost
  rw [unfoldEqInProof_20 h1]

omit h2 in
theorem subMembershipIdentity_4 : PureShimuraBounds.congruenceSubgroup L J' = PureShimuraBounds.congruenceSubgroup L J := by
  funext M
  unfold PureShimuraBounds.congruenceSubgroup
  rw [unfoldEqInProof_7 h1]

end

theorem hJUnfold : PtsCardCarrierCondition := by
  intro n L J hJImpl J' hJ'
  have h1 := connectedComponentInEqEq L hJ'
  have h2 := isPreconnectedIsPreconnectedEq L hJ'
  refine ⟨fun Γ s c => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · unfold PureShimuraBounds.Index at h ⊢
    rw [unfoldEqInProof_7 h1]
    exact h
  · unfold PureShimuraBounds.OptimalBound at h ⊢
    rw [closedIdentity_4 h1 h2, cutOutInWeightIdentity h1 h2, unfoldEqInProof_4 h1 h2, unfoldEqInProof_5 h1 h2] at h
    exact h
  · intro M R r θ' ζ c k hm hb
    obtain ⟨θ, a, b⟩ := existsRank L h1 h2 (subMembershipIdentity_4 h1) (closedIdentity_4 h1 h2) (unfoldEqInProof_4 h1 h2)
      (unfoldEqInProof_5 h1 h2) (unfoldUnfoldEqEq h1) (unfoldUnfoldEqEq_2 h1) θ' ((modelIffSubMembership_2 L).1 hm) hb
    exact ⟨θ, (modelIffSubMembership_2 L).2 a, b⟩

end PureShimuraBounds.U.idealMvPowerSeries
