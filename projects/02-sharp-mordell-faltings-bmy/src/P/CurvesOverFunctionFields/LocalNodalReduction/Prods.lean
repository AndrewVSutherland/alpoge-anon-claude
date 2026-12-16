import P.CurvesOverFunctionFields.LocalNodalReduction.OrderOneCentersIsolated
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

structure BallEtaleSizedIteratesData : Prop where
  evalEqPow : SchemeBranchSmoothCurveIntegralData
  loc : ValuationSubringOverCondition_2
  laurent : LocalImpl.TranscendentalSubfieldCondition
  gauge : VertexZpowNeZeroTheory.ProjectiveVarietiesCondition_2
  integerInProof_11 : SkelParTheory.AlgebraMapRedCondition_2
  integerInProof_10 : SkelParTheory.RangeBoundCutOutInWeightCondition
  placeInlInr_3 : SkelParTheory.CutOutInWeightCondition_2
  integerInProof_13 : SkelParTheory.CutOutInWeightEtaleCoordinates
  arithmeticCondition_94 : SkelParTheory.ArithmeticCondition_294
  arithmeticCondition_96 : SkelParTheory.ArithmeticCondition_211
  placeInlInr_2 : SkelParTheory.ArithmeticCondition_270
  drop : SkelParTheory.IsAlgebraicCondition
  rings : NodalReduction.CharZeroDerivationCondition
  one : NodalReduction.OverValuationIdentityCondition_2
  deg : NodalReduction.IdealCondition_4
  mul : NodalReduction.ArithmeticCondition_204
  integerInProof_3 : NodalReduction.GenRangeBoundCondition
  matrixLogMemV : NodalReduction.TopPlaceCondition
  val : Val.ModelCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def tailGt (n : ℕ) : Set F := {q | q ∈ X.R n 0 ∧ sSupInProof X n b q ≤ 1}

def tailGt_2 : Set F := {φ | ∃ a ∈ tailGt X b 7, ∃ a' ∈ tailGt X b 7, φ = a * X.D a' - a' * X.D a}

def prodsImpl (A B : Set F) : Set F := {φ | ∃ a ∈ A, ∃ a' ∈ B, φ = a * a'}

variable {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S)

def ParTopCondition (β : S.endInProof) (a : F) : Prop := ∃ a₁ ∈ M.idealMvPowerSeries β, ∃ a₂ ∈ M.idealMvPowerSeries β, a = M.par β * a₁ + M.par (S.topInProof β) * a₂

def idealIdentity_6 (n : ℕ) (β : S.endInProof) (q : F) : S.K β.1 := M.red β.1 (q * M.gen X β ^ n)

def CosSinDistCondition (β : S.endInProof) (y : S.K β.1) : Prop := y ≠ 0 ∧ β.2.valuationIdentity y = if β ∈ S.rangeBound then 1 else 0

def SubDegLowFlagData (S : FintFieldAlgRedData L) (E : Finset S.endInProof) : Prop := E ⊆ S.topIdentity ∧ ∀ β ∈ S.topIdentity, β ∈ E ↔ S.signIdentity β ∉ E

structure ConstVarSaturationData (T : Set S.ι) (l : ℝ) : Prop where
  integerInProof_12 : S.SmallGenusMatrixNewData T
  two : ∀ i ∈ T, S.val i = 2
  heightConjectureIffRoot : S.GenusCondition_4
  alt : ∀ γ ∈ S.rangeBound, γ.1 ∉ T → (S.d γ.1 = 0 ↔ 0 < S.d (S.next T γ).1)
  one : ∀ γ ∈ S.rangeBound, ∀ γ' ∈ S.rangeBound, γ ≠ γ' → γ.1 = γ'.1 → γ.1 ∉ T → S.d γ.1 = 0 →
    ((S.topInProof γ).1 ∈ T ↔ (S.topInProof γ').1 ∉ T)
  len : ∀ γ ∈ S.topIdentity, if (S.topInProof γ).1 ∈ T then l < M.lengthInProof γ else M.lengthInProof γ = l

structure PolynomialNatDegreeCondition_2 (E : Finset S.endInProof) (μ : Ω) : Prop where
  primInProof : S.GenusRangeBoundCondition
  mulMemOfReal : SubDegLowFlagData S E
  small : μ ≠ 0 ∧ b μ < 1
  len : ∀ β ∈ E, M.lengthInProof (S.signIdentity β) = logLeNatAbs (b μ) ∧ logLeNatAbs (b μ) < M.lengthInProof β

structure BranchPointsPointsDimData (E : Finset S.endInProof) (k : ℕ) (s t : F) : Prop where
  mem : s ∈ tailGt X b k ∧ t ∈ tailGt X b k ∧ s ≠ 0
  node : ∀ β ∈ S.rangeBound, ParTopCondition M β (s * M.gen X β ^ k) ∧ ParTopCondition M β (t * M.gen X β ^ k)
  long : ∀ β ∈ E, β.2.valuationIdentity (idealIdentity_6 X M k β s) = 1 ∧ β.2.oneLeFinrank 2 (idealIdentity_6 X M k β t)
  short : ∀ β ∈ S.topIdentity, β ∉ E → β.2.valuationIdentity (idealIdentity_6 X M k β s) = 1 ∧ β.2.valuationIdentity (idealIdentity_6 X M k β t) = 1
  smooth : ∀ β ∉ S.rangeBound, 0 < S.d β.1 → β.2.val (idealIdentity_6 X M k β s) ≠ 0 ∨ β.2.val (idealIdentity_6 X M k β t) ≠ 0

def SmoothMatrixMembershipCondition (β : S.endInProof) (k : ℕ) (s t a : F) : Prop :=
  ∃ u ∈ M.idealMvPowerSeries β, ∃ v ∈ M.idealMvPowerSeries β, a = s * M.gen X β ^ k * u + t * M.gen X β ^ k * v

omit [Algebra L Ω] in
theorem tailGtIff_2 (P : Finset S.endInProof) (η : F) :
    η ∈ sSupGen X b M P ↔ η ∈ tailGt X b 2 ∧ ∀ β ∈ P, ParTopCondition M β (η * M.gen X β ^ 2) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

section BotStepLinesCases

variable {b} {A B : Set F}

theorem submoduleIdentity_36 (A : Set F) : gramEqDet (logHeightLeFinrank_2 b) A = Submodule.span b.integer A := by
  ext φ
  rw [SetLike.mem_coe, Submodule.mem_span_set']
  constructor
  · rintro ⟨n, c, q, h, rfl⟩
    exact ⟨n, fun i => ⟨c i, by exact_mod_cast (h i).2⟩, fun i => ⟨q i, (h i).1⟩, rfl⟩
  · rintro ⟨n, c, q, rfl⟩
    exact ⟨n, fun i => c i, fun i => q i, fun i => ⟨(q i).2, by exact_mod_cast (c i).2⟩, rfl⟩

theorem aMembership_8 {a : F} (h : a ∈ A) : a ∈ gramEqDet (logHeightLeFinrank_2 b) A := by
  rw [submoduleIdentity_36]; exact Submodule.subset_span h

theorem combEqZero : (0 : F) ∈ gramEqDet (logHeightLeFinrank_2 b) A := by
  rw [submoduleIdentity_36]; exact Submodule.zero_mem _

theorem addIdentity_7 {a a' : F} (h : a ∈ gramEqDet (logHeightLeFinrank_2 b) A) (h' : a' ∈ gramEqDet (logHeightLeFinrank_2 b) A) : a + a' ∈ gramEqDet (logHeightLeFinrank_2 b) A := by
  rw [submoduleIdentity_36] at *; exact Submodule.add_mem _ h h'

theorem spanIdentityEq {a : F} {c : Ω} (hc : b c ≤ 1) (h : a ∈ gramEqDet (logHeightLeFinrank_2 b) A) : c • a ∈ gramEqDet (logHeightLeFinrank_2 b) A := by
  rw [submoduleIdentity_36] at *; exact Submodule.smul_mem _ (⟨c, hc⟩ : b.integer) h

theorem sumIdentity_53 {ι : Type} (s : Finset ι) (a : ι → F) (h : ∀ i ∈ s, a i ∈ gramEqDet (logHeightLeFinrank_2 b) A) :
    ∑ i ∈ s, a i ∈ gramEqDet (logHeightLeFinrank_2 b) A := by
  rw [submoduleIdentity_36] at *; exact Submodule.sum_mem _ h

theorem submoduleIdentitySubmodule (p : F → Prop) (h0 : p 0) (hA : ∀ a ∈ A, p a) (haddImpl : ∀ a a', p a → p a' → p (a + a'))
    (hs : ∀ (c : Ω) a, b c ≤ 1 → p a → p (c • a)) {a : F} (h : a ∈ gramEqDet (logHeightLeFinrank_2 b) A) : p a := by
  rw [submoduleIdentity_36] at h
  induction h using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => exact h0
  | add x y _ _ hx hy => exact haddImpl x y hx hy
  | smul c x _ hx => exact hs c x c.2 hx

theorem affinePoint (f : F →ₗ[Ω] F) (hf : ∀ a ∈ A, f a ∈ gramEqDet (logHeightLeFinrank_2 b) B) {a : F} (h : a ∈ gramEqDet (logHeightLeFinrank_2 b) A) :
    f a ∈ gramEqDet (logHeightLeFinrank_2 b) B :=
  submoduleIdentitySubmodule (fun a => f a ∈ gramEqDet (logHeightLeFinrank_2 b) B) (by simpa using combEqZero) hf
    (fun _ _ h h' => by simpa using addIdentity_7 h h') (fun _ _ hc h => by simpa using spanIdentityEq hc h) h

theorem affinePointSubset (hAB : A ⊆ gramEqDet (logHeightLeFinrank_2 b) B) : gramEqDet (logHeightLeFinrank_2 b) A ⊆ gramEqDet (logHeightLeFinrank_2 b) B := fun _ h => affinePoint .id hAB h

end BotStepLinesCases

end Arithmetic.Parshin.Loc
