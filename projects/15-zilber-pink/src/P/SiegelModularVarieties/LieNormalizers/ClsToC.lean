import P.SiegelModularVarieties.LieNormalizers.Closed
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Sub (r : ℕ) := Submodule ℚ (Matrix (Fin r) (Fin r) ℚ)
def rankLeMinpoly (T : Pt (g + r)) : Pt g := T.submatrix (Fin.castAdd r) (Fin.castAdd r)
def coeffMembership {R : Type} (A : matrixSymplecticGroup (g + r) R) : matrixSymplecticGroup g R :=
  A.submatrix (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r))
def vEqZero (T : Pt (g + r)) : matrixSymplecticGroup (g + r) ℂ := fromCols (matrixInProof_37 T) (Matrix.of fun a =>
  Fin.addCases (fun i => star (matrixInProof_37 T a (Fin.castAdd r i))) fun j => low ℂ g j a)
def grImpl (T : Pt (g + r)) : matrixSymplecticGroup (g + r) ℂ := vEqZero T * fromBlocks (I • 1) 0 0 (-I • 1) * (vEqZero T)⁻¹
def toC {G : ℕ} (A : matrixSymplecticGroup G ℚ) : matrixSymplecticGroup G ℂ := A.map (Rat.cast : ℚ → ℂ)
def integralBound {G : ℕ} (𝔩 : Lie G) : Submodule ℂ (matrixSymplecticGroup G ℂ) := Submodule.span ℂ (toC '' (𝔩 : Set (matrixSymplecticGroup G ℚ)))
def LowLieCondition (A : matrixSymplecticGroup (g + r) ℚ) : Prop := SubringIsHomogeneousOneData A ∧ ∃ c : ℚ, ∀ j, A *ᵥ low ℚ g j = c • low ℚ g j
def SubSubmoduleCondition (𝔩 : Lie (g + r)) (T : Pt (g + r)) : Prop :=
  T ∈ detEqUniv g r ∧ (∀ A ∈ 𝔩, LowLieCondition A) ∧ ∀ A ∈ 𝔩, grImpl T * toC A - toC A * grImpl T ∈ integralBound 𝔩
def IntegralIdentityLogCondition (𝔥 : Lie (g + r)) (T : Pt (g + r)) : Prop := T ∈ detEqUniv g r ∧ (∀ A ∈ 𝔥, LowLieCondition A) ∧ grImpl T ∈ integralBound 𝔥
def submoduleSubmodule (𝔩 : Lie (g + r)) (T₀ : Pt (g + r)) : Set (Pt (g + r)) := {T ∈ detEqUniv g r | grImpl T - grImpl T₀ ∈ integralBound 𝔩}
def minpolyIdentity {G : ℕ} (𝔩 : Lie G) (T : Pt G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => matrixInProof_36 T * toC A * matrixInProof_37 T) '' (𝔩 : Set (matrixSymplecticGroup G ℚ))))
def subDep (T : Pt (g + r)) : Lie (g + r) := sInf {𝔥 | grImpl T ∈ integralBound 𝔥}
def detNeAlgebraMap (g : ℕ) (𝔲 : Sub r) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _
  {A | ∃ S ∈ 𝔲, A = fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0}
def lieInProof_2 (𝔲 : Sub r) (T : Pt (g + r)) : Lie (g + r) := subDep T ⊔ detNeAlgebraMap g 𝔲
def sMemEval (𝔥 : Lie (g + r)) : Set (matrixSymplecticGroup (g + r) ℚ) :=
  {A ∈ 𝔥 | coeffMembership A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = coeffMembership (A * B - B * A)}}
def TotalDegreeCondition (𝔥 : Lie (g + r)) (N : ℕ) : Prop := ∃ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ ∧ 𝔥.toSubmodule ≤ Submodule.span ℚ
  {A ∈ 𝔥 | ∃ B : matrixSymplecticGroup (g + r) ℤ, (∀ i j, |B i j| ≤ N) ∧ derivationInProof B = derivationInProof γ.1 * A * derivationInProof γ⁻¹.1}

def linearIndependentEqInl (T : Pt (g + r)) (y : idealMvPowerSeries_2 (g + r) → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin (g + r) → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin (g + r) → ℂ := fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + a j
    let b : Fin (g + r) → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
abbrev elimAddCases (g r M : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2} × toLexInProof g M
def co (M : ℕ) (T : Pt (g + r)) (k : elimAddCases g r M) : ℂ := linearIndependentEqInl T (Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j =>
    k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0))
def subgroupInProof_5 (g r M : ℕ) : Subgroup (submoduleAddSubmonoid (g + r)) :=
  Subgroup.closure {γ | baseVarInProof γ ∧ ∀ T ∈ detEqUniv g r, IdealIndRenameBindData (co M T) (co M (arithmeticActionImpl γ.1 T))}
def optionEquivLeftEqZero {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') : ℂ := (α i).prod fun k e => x k ^ e
def inlIdentity (o : Option {p : Fin r × Fin r // p.1 ≤ p.2}) (j : Fin r) : ℚ :=
  o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def DegreeSumCondition {M : ℕ} (𝔲 : Sub r) (β β' : elimAddCases g r M →₀ ℕ) : Prop := β.degree = β'.degree ∧ ∀ S ∈ 𝔲,
  (β.sum fun k e => (e : ℚ) * (inlIdentity k.1 ⬝ᵥ S *ᵥ inlIdentity k.1)) = β'.sum fun k e => (e : ℚ) * (inlIdentity k.1 ⬝ᵥ S *ᵥ inlIdentity k.1)
structure distLeAdd (g r M : ℕ) (𝔲 : Sub r) where
  n : ℕ
  α : Fin n → elimAddCases g r M →₀ ℕ
  𝒯 : Finset (Finset (Fin n))
  symm : ∀ S ∈ 𝔲, S.IsSymm
  model : F.ModelInProof (detEqUniv g r) (fun T => optionEquivLeftEqZero α (co M T)) 𝒯
  sep : ∀ T ∈ detEqUniv g r, ∀ T' ∈ detEqUniv g r,
    IdealIndRenameBindData (optionEquivLeftEqZero α (co M T)) (optionEquivLeftEqZero α (co M T')) ↔ T' ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule (detNeAlgebraMap g 𝔲) T)
  perm : ∀ π : toLexInProof g M ≃ toLexInProof g M, ∀ i, ∃ i', α i' = (α i).mapDomain (Prod.map id π)
  hom : ∀ i i', DegreeSumCondition 𝔲 (α i) (α i')
  gen : ∀ T ∈ detEqUniv g r, ∀ s : Finset (elimAddCases g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, DegreeSumCondition 𝔲 β β') →
    ∃ (γ : elimAddCases g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
      ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l)
namespace distLeAdd
variable {M : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲)
def θ (T : Pt (g + r)) : Fin D.n → ℂ := optionEquivLeftEqZero D.α (co M T)
abbrev isHomogeneousIdentity := F.isHomogeneousIdentity D.θ
def subMembershipSubalgebra (_ : distLeAdd g r M 𝔲) (S : Set (Pt (g + r))) : Prop :=
  ∃ 𝔥 T, IntegralIdentityLogCondition 𝔥 T ∧ detNeAlgebraMap g 𝔲 ≤ 𝔥 ∧ S = fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)
def aevalIdentity_2 (_ : distLeAdd g r M 𝔲) (T : Pt (g + r)) : Set (Pt (g + r)) := fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule (lieInProof_2 𝔲 T) T)
def EncArrTopEncData (_ : distLeAdd g r M 𝔲) (S : Set (Pt (g + r))) (N : ℕ) : Prop :=
  ∃ 𝔥 T, IntegralIdentityLogCondition 𝔥 T ∧ TotalDegreeCondition 𝔥 N ∧ S = fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)
def detLog (K : Subfield ℂ) (T : Pt (g + r)) := F.detLog (detEqUniv g r) D.θ K T
def aevalLeMul (T : Pt (g + r)) : ℕ := F.dim (detEqUniv g r) D.isHomogeneousIdentity (D.detLog F.AlgebraicNumbersImpl T)
def aevalIdentitySubfield (W : Set (Pt (g + r))) : ℤ := F.defect (detEqUniv g r) D.isHomogeneousIdentity D.subMembershipSubalgebra W
def ClosedConditionDimCondition (V : Set (Pt (g + r))) (T : Pt (g + r)) : Prop := F.ClosedConditionDimCondition (detEqUniv g r) D.θ D.aevalIdentity_2 V T
def subfieldInProof_3 (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → Pt (g + r)) (q : Pt (g + r)) : Prop :=
  q ∈ detEqUniv g r ∧ ∀ f ∈ F.mvPolynomialIsHomogeneous_3 D.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
end distLeAdd
structure SrcTgtPureClsData (σ : ℂ ≃+* ℂ) (T T' : Pt (g + r)) (u : ℕ → matrixSymplecticGroup (g + r) ℤ) : Prop where
  src : T ∈ detEqUniv g r
  tgt : T' ∈ detEqUniv g r
  pure : SrcTgtCoreConditionToRData σ (rankLeMinpoly T) (rankLeMinpoly T') fun N => coeffMembership (u N)
  zModIdentity : ∀ N N', 0 < N' → N ∣ N' → CoreCondition N (u N) (u N')
  row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    CoreCondition N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : idealMvPowerSeries_2 (g + r) → ℤ,
    σ (linearIndependentEqInl T fun i => (y i : ℚ) / N) = κ * linearIndependentEqInl T' fun i => ((u N' *ᵥ y) i : ℚ) / N
structure LieSubNormalizerClsData (𝔮 𝔟 lieInProof_139 : Lie (g + r)) (𝔲 : Sub r) : Prop where
  le : 𝔟 ≤ 𝔮 ∧ 𝔮 ≤ 𝔟.normalizer ∧ lieInProof_139 ≤ 𝔮 ∧ detNeAlgebraMap g 𝔲 ≤ lieInProof_139 ⊓ 𝔟
  ex : ∀ T, IntegralIdentityLogCondition 𝔮 T → ∃ T' ∈ submoduleSubmodule 𝔟 T, IntegralIdentityLogCondition lieInProof_139 T' ∧ minpolyIdentity (lieInProof_139 ⊓ 𝔟) T' = Module.finrank ℚ 𝔲
def elimBoxEq (g₁ r₁ g r : ℕ) : Fin (g₁ + r₁) ⊕ Fin (g + r) ≃ Fin ((g₁ + g) + (r₁ + r)) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)
def boundedDegreeMembership {g₁ r₁ : ℕ} (s : Pt (g₁ + r₁)) (T : Pt (g + r)) : Pt ((g₁ + g) + (r₁ + r)) :=
  reindex (elimBoxEq g₁ r₁ g r) (elimBoxEq g₁ r₁ g r) (fromBlocks s 0 0 T)
def MetricBallCondition_3 (T : ℂ → Pt (g + r)) : Prop := OpensDifferentiableAtToMulData (existsNeZeroInjective T) ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ detEqUniv g r
def SubmoduleSpanCondition_34 (g r M : ℕ) (𝔲 : Sub r) (V : Set (Pt (g + r))) : Prop := ∃ j₀ : Fin r,
  𝔲 = Submodule.span ℚ {single j₀ j₀ 1} ∧
    V ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) {T ∈ detEqUniv g r | ∀ j ≠ j₀, ∀ a ≠ Fin.natAdd g j, T a (Fin.natAdd g j) = 0}
abbrev MvPolynomialSubringCondition := ∀ g r _M : ℕ, Sub r → Set (Pt (g + r)) → Prop
def ForAllDataInProof : MvPolynomialSubringCondition := fun _ _ _ _ _ => True
def subringInProof_10 (P : ∀ (g r M : ℕ) (𝔲 : Sub r), distLeAdd g r M 𝔲 → Prop) : Prop :=
  ∀ g, PrimesPminLogPminData fun M => ∀ r 𝔲 D, P g r M 𝔲 D

def SubIsSymmCondition_2 : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (distLeAdd g r M 𝔲)
def CoeffMembershipSingleCondition : Prop := ∀ g r σ (T : Pt (g + r)) τ' u₀, T ∈ detEqUniv g r → SrcTgtCoreConditionToRData σ (rankLeMinpoly T) τ' u₀ → ∀ L, 0 < L →
  ∃ T' u, SrcTgtPureClsData σ T T' u ∧ rankLeMinpoly T' = τ' ∧ (∀ N, coeffMembership (u N) = u₀ N) ∧
    ∀ j, u L *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1
def SubIsSymmCondition : Prop := ∀ g r σ (T T' : Pt (g + r)) u (𝔲 : Sub r), SrcTgtPureClsData σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
  minpolyIdentity (lieInProof_2 𝔲 T') T' = minpolyIdentity (lieInProof_2 𝔲 T) T ∧ SupportMonomialCondition u (sMemEval (lieInProof_2 𝔲 T)) (sMemEval (lieInProof_2 𝔲 T'))
def SubringSpecCondition : Prop := subringInProof_10 fun g r M 𝔲 D => F.Spec (detEqUniv g r) D.θ D.subMembershipSubalgebra D.aevalIdentity_2 D.EncArrTopEncData (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, IntegralIdentityLogCondition 𝔥 T → detNeAlgebraMap g 𝔲 ≤ 𝔥 →
    F.dim (detEqUniv g r) D.isHomogeneousIdentity (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)) + Module.finrank ℚ 𝔲 = minpolyIdentity 𝔥 T
def MetricBallCondition_6 : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r (T : ℂ → Pt (g + r)) (c₀ : elimAddCases g r M), MetricBallCondition_3 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, SubSubmoduleCondition 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ submoduleSubmodule 𝔩 (T 0)) ∧
    ∀ a b, MvPolynomialMetricCondition a (existsNeZeroInjective T) → MvPolynomialMetricCondition b (fun t => F.totalDegreeEqAeval (co M) c₀ (T t)) → minpolyIdentity 𝔩 (T 0) + 1 ≤ a + b
def SubringClosedCondition_2 : Prop := subringInProof_10 fun g r _ 𝔲 D => ∀ V (T : ℂ → Pt (g + r)), F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity V → MetricBallCondition_3 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → MvPolynomialMetricCondition 1 (existsNeZeroInjective T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ submoduleSubmodule (detNeAlgebraMap g 𝔲) (T 0)) → D.ClosedConditionDimCondition V (T 0)
def ClosedConditionLieCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r (W : Set (Pt (g + r))), F.Subvariety (detEqUniv g r) (F.isHomogeneousIdentity (co M)) W →
  ∃ (B : Set (Pt (g + r))) (h : Pt (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.isHomogeneousIdentity (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) B) ∧
    (∀ T ∈ B, SubSubmoduleCondition 𝔩 T ∧ B ⊆ submoduleSubmodule 𝔩 T ∧ ∀ lieInProof_138, B ⊆ submoduleSubmodule lieInProof_138 T → 𝔩 ≤ lieInProof_138) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → submoduleAddSubmonoid (g + r)),
      (∀ i, γ i ∈ subgroupInProof_5 g r M ∧ ∀ T ∈ B, arithmeticActionImpl (γ i).1 T ∈ B) ∧ ∀ Y, LowLieCondition Y →
        A * Y - Y * A = ∑ i, c i • (derivationInProof (γ i).1 * Y * derivationInProof (γ i)⁻¹.1 - Y)
def SubringClosedCondition : Prop := subringInProof_10 fun g r _ _ D => ∀ (g₁ r₁ : ℕ) V (ε : ℝ), F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ detEqUniv g₁ r₁, ∀ (k N : ℕ) (S : Finset (Pt (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (detEqUniv g r) D.isHomogeneousIdentity (D.aevalIdentity_2 p) = k ∧ ∃ 𝔥, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s p) ∧ TotalDegreeCondition 𝔥 N ∧
      ∀ T ∈ detEqUniv g r, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s T) → T ∈ D.aevalIdentity_2 p) →
    (∀ p ∈ S, ∀ q ∈ S, IdealIndRenameBindData (D.θ p) (D.θ q) → p = q) → C * (N : ℝ) ^ ε < S.card → ∃ p ∈ S, D.ClosedConditionDimCondition V p

def SL : Prop := ∀ g r (𝔮 𝔟 : Lie (g + r)) (𝔲 : Sub r) T, IntegralIdentityLogCondition 𝔮 T → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → detNeAlgebraMap g 𝔲 ≤ 𝔟 →
  ∃ lieInProof_139 subInProof_23, 𝔲 ≤ subInProof_23 ∧ LieSubNormalizerClsData 𝔮 𝔟 lieInProof_139 subInProof_23 ∧ ((∀ A ∈ 𝔮, ∀ B ∈ 𝔮, IsNilpotent A → IsNilpotent B → coeffMembership A = 0 →
    coeffMembership B = 0 → A * B - B * A ∈ detNeAlgebraMap g 𝔲) → subInProof_23 = 𝔲)
def IntermediateFieldDisjointCondition : Prop := subringInProof_10 fun g r M 𝔲 D => ∀ (𝔮 : Lie (g + r)) (𝒰 : Ultrafilter ℕ) (p : ℕ → Pt (g + r)) (z : ℕ),
  detNeAlgebraMap g 𝔲 ≤ 𝔮 → 0 < z → (∀ m, IntegralIdentityLogCondition 𝔮 (p m) ∧ D.aevalLeMul (p m) = z) → ∃ 𝔟 q, detNeAlgebraMap g 𝔲 ≤ 𝔟 ∧ 𝔟 ≤ 𝔮 ∧
    IntegralIdentityLogCondition (𝔮 ⊓ 𝔟.normalizer) q ∧ D.subfieldInProof_3 F.AlgebraicNumbersImpl 𝒰 p q ∧ Module.finrank ℚ 𝔲 < minpolyIdentity 𝔟 q ∧
    ∀ lieInProof_139 subInProof_23 (D₁ : distLeAdd g r M subInProof_23), LieSubNormalizerClsData (𝔮 ⊓ 𝔟.normalizer) 𝔟 lieInProof_139 subInProof_23 → ∃ (a a' : ℕ → Pt (g + r)), ∃ q' ∈ submoduleSubmodule 𝔟 q,
      IntegralIdentityLogCondition lieInProof_139 q' ∧ D₁.subfieldInProof_3 F.AlgebraicNumbersImpl 𝒰 a' q' ∧ ∀ᶠ m in (𝒰 : Filter ℕ), D.detLog F.AlgebraicNumbersImpl (a m) = D.detLog F.AlgebraicNumbersImpl (p m) ∧
        a' m ∈ submoduleSubmodule 𝔟 (a m) ∧ SubSubmoduleCondition 𝔟 (a m) ∧ IntegralIdentityLogCondition lieInProof_139 (a' m) ∧ D₁.aevalLeMul (a' m) = 0 ∧
        minpolyIdentity 𝔟 q + D₁.aevalLeMul q' + z ≤ minpolyIdentity (𝔟 ⊓ lieInProof_2 𝔲 (a m)) (a m) + D.aevalLeMul q
def SubringPullCondition (cls : MvPolynomialSubringCondition) : Prop := subringInProof_10 fun g r M 𝔲 D => ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → Pt (g + r)) q,
  (∀ m, p m ∈ detEqUniv g r) → D.subfieldInProof_3 F.AlgebraicNumbersImpl 𝒰 p q → cls g r M 𝔲 (D.detLog F.AlgebraicNumbersImpl q) →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.aevalIdentitySubfield (D.detLog F.AlgebraicNumbersImpl q) ≤ D.aevalIdentitySubfield (D.detLog F.AlgebraicNumbersImpl (p m))
def UnivSubgroupCondition (cls : MvPolynomialSubringCondition) : Prop := subringInProof_10 fun g r M 𝔲 D => ∀ V, F.Subvariety (detEqUniv g r) D.isHomogeneousIdentity V → cls g r M 𝔲 V →
  {W | F.Optimal (detEqUniv g r) D.isHomogeneousIdentity D.subMembershipSubalgebra V W}.Finite

def NumberFieldMvPolynomialCondition_34 (cls : MvPolynomialSubringCondition) : Prop := subringInProof_10 fun g r M 𝔲 D => ∀ (E : Subfield ℂ) V, FiniteDimensional ℚ E →
  ex (1 / (2 * M ^ 2)) ∈ E → F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 D.θ E) V → cls g r M 𝔲 V → ∃ c k : ℕ,
    ∀ d, ∀ p ∈ V, F.IntermediateFieldFiniteDimensional E d (D.θ p) → ¬ D.ClosedConditionDimCondition V p → D.EncArrTopEncData (D.aevalIdentity_2 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : Pt (g + r)) (𝔫 : Lie (g + r)), (∀ y ∈ E, σ y = y) ∧ F.ClosedConditionDimCondition_2 (detEqUniv g r) D.θ σ p p' ∧
        SubSubmoduleCondition 𝔫 p' ∧ detNeAlgebraMap g 𝔲 ≤ 𝔫 ∧ submoduleSubmodule 𝔫 p' ⊆ submoduleSubmodule (lieInProof_2 𝔲 p') p' ∧ Module.finrank ℚ 𝔲 < minpolyIdentity 𝔫 p' ∧ TotalDegreeCondition 𝔫 c
def SequenceOfBlowupsSubmoduleCondition : Prop := (NumberFieldMvPolynomialCondition_34 SubmoduleSpanCondition_34 → SubgroupAevalIdentityCondition) ∧ (NumberFieldMvPolynomialCondition_34 ForAllDataInProof → SubgroupCondition_4 ∧ SubgroupAevalIdentityCondition)

theorem closedIdentity_5 {A : Type} : @OptimalSubvarieties.Closed A = @F.ClosedImpl A := rfl
theorem subgroupSpanBoundEq {A : Type} : @OptimalSubvarieties.ClosedConditionCondition_2 A = @F.ClosedConditionCondition_2 A := rfl
theorem spanBoundSubgroupEq {A : Type} : @OptimalSubvarieties.AtypFinite A = @F.AtypFinite A := rfl
end OptimalSubvarieties
