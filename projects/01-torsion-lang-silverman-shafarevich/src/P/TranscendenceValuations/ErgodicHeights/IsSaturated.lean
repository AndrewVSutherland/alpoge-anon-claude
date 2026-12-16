import P.TranscendenceValuations.MordellLangCurves.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.W
open MvPolynomial IntermediateField ValuationHeightToolkit Filter

def isAlgClosedIsLocalRing {Ω : Type} [Field Ω] [Algebra ℂ Ω] (X : Set Ω) : IntermediateField ℂ Ω := (algebraicClosure (adjoin ℂ X) Ω).restrictScalars ℂ
structure AlgebraicNumbersMatrixIntermediate {Ω : Type} [Field Ω] [Algebra ℂ Ω] (s : Ω ≃ₐ[ℂ] Ω) (d : ℕ) (K : IntermediateField ℂ Ω) where
  b : ℕ
  S : EvenAevalIdentityValuationData ℂ
  y : S.ι → Ω
  deg : 0 < b ∧ S.d = d ^ b
  on : S.subringInProof_3 y ∧ y ≠ 0 ∧ algebraicIndependentEqZero ℂ (totalDegreeEqAeval y) + 1 = S.n ∧ isAlgClosedIsLocalRing (totalDegreeEqAeval y) = K
  step : ∃ c : Ω, (s ^ b) ∘ y = c • S.eNNRealIdentity y
structure submoduleInProof_6 where
  Ω : Type
  [detIdentity_2 : Field Ω]
  [alg : Algebra ℂ Ω]
  [acl : IsAlgClosed Ω]
  s : Ω ≃ₐ[ℂ] Ω
  d : ℕ
  factorialBound : Nonempty (AlgebraicNumbersMatrixIntermediate s d ⊤)
attribute [instance] submoduleInProof_6.detIdentity_2 submoduleInProof_6.alg submoduleInProof_6.acl
abbrev submoduleInProof_6.F (W : submoduleInProof_6) := IntermediateField ℂ W.Ω
abbrev submoduleInProof_6.V (W : submoduleInProof_6) := ValuationSubring W.Ω
abbrev matrixInProof_38 := ∀ (ι : Type) [Fintype ι], (ι → ℂ) → ℝ
section
variable {W : submoduleInProof_6} (h : matrixInProof_38) (O : W.V) (K T : W.F)
def PderivGtCondition : Prop := isAlgClosedIsLocalRing (K : Set W.Ω) = K ∧ ∃ b, 0 < b ∧ ∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K
def aevalLeMul : ℕ := (Algebra.trdeg ℂ K).toNat
def TrdegOverCondition_2 {ι : Type} (y : ι → W.Ω) (D : Ideal (MvPolynomial ι ℂ)) : Prop := ∃ j, y j ≠ 0 ∧ OverValuationCondition O (fun i => y i / y j) D
def TrdegOverCondition (j : ℕ) : Prop := ∀ (m : AlgebraicNumbersMatrixIntermediate W.s W.d K) D, TrdegOverCondition_2 O m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) = j
def OverValuationCondition_2 : Prop := Over ℂ O ∧ ∀ Z : Finset W.Ω, 0 ∉ Z → ∀ b, 0 < b → ∃ j, ∀ a ∈ Z, O.valuation ((W.s ^ (b * j)) a) = 1
def EvalAtTopCondition {K : W.F} (m : AlgebraicNumbersMatrixIntermediate W.s W.d K) : Prop := ∀ D, TrdegOverCondition_2 O m.y D → ∀ ε > (0 : ℝ), ∀ g ∉ D, ∃ x : m.S.ι → ℂ,
  D ≤ colLeSpan ℂ x ∧ eval x g ≠ 0 ∧ ∀ᶠ l in atTop, h _ (m.S.eNNRealIdentity^[l] x) ≤ ε * m.S.d ^ l
def MatrixDerivationCondition : Prop := OverValuationCondition_2 O ∧ ∀ (K : W.F) (m : AlgebraicNumbersMatrixIntermediate W.s W.d K), EvalAtTopCondition h O m
def IsSaturatedImpl : Prop := ∃ j j', TrdegOverCondition O K j ∧ TrdegOverCondition O T j' ∧ j' + aevalLeMul K = j + aevalLeMul T
def IsSaturatedIdealCondition : Prop := PderivGtCondition K ∧ PderivGtCondition T ∧ K < T ∧ ∀ K', PderivGtCondition K' → K < K' → ¬ K' < T
def IsSaturatedIdealCondition_2 : Prop := ∀ K, PderivGtCondition K → K < T → ¬ IsSaturatedImpl O K T
def IdealTrdegCondition {T : W.F} (m : AlgebraicNumbersMatrixIntermediate W.s W.d T) : Prop := ∀ Z : Finset W.Ω, 0 ∉ Z → ↑Z ⊆ (T : Set W.Ω) → ∃ (V : W.V) (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ) (D : Ideal m.S.R),
  (∀ a ∈ K, a ∈ V ∧ σ a = a) ∧ (∀ a ∈ totalDegreeEqAeval m.y, σ ((W.s ^ (m.b * n)) a) = (W.s ^ (m.b * n)) a) ∧ TrdegOverCondition_2 V m.y D ∧
    Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1 ∧ V.valuation (σ a) = 1) ∧
      ¬ ValuationCondition_18 V (adjoin ℂ (totalDegreeEqAeval m.y)) (adjoin ℂ (totalDegreeEqAeval (σ ∘ m.y)))
def SubalgebraInsertCondition_2 : Prop := ∀ m : AlgebraicNumbersMatrixIntermediate W.s W.d T, IdealTrdegCondition K m
def SubalgebraInsertCondition (F : W.F) (b : ℕ) : Prop := F.FG ∧ 0 < b ∧ ∀ a ∈ F, (W.s ^ b) a ∈ F
def subalgebraInProof_8 : Prop := PderivGtCondition K ∧ PderivGtCondition T ∧ ∃ u ∉ K, T = isAlgClosedIsLocalRing (insert u K) ∧ ∃ b, (∃ F, SubalgebraInsertCondition F b ∧ u ∈ F) ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K
end
abbrev MvPolynomialIsHomogeneousCondition := ∀ W : submoduleInProof_6, W.F → Prop
variable (H : MvPolynomialIsHomogeneousCondition) (h : matrixInProof_38)
def AclCondition {W : submoduleInProof_6} (K T : W.F) : Prop := PderivGtCondition K ∧ K ≤ T ∧ H W K ∧ ∀ K' ≤ T, H W K' → K' ≤ K

def CharZeroCardCondition : Prop := ∀ (W : submoduleInProof_6) (K F : W.F) (b : ℕ), PderivGtCondition K → F ≤ K → F.FG → 0 < b → (∀ a ∈ F, (W.s ^ b) a ∈ F) →
  ∀ (n : ℕ) (K' : Fin n → W.F) (m' : ∀ i, AlgebraicNumbersMatrixIntermediate W.s W.d (K' i)), (∀ i, K' i ≤ K) →
  ∃ m : AlgebraicNumbersMatrixIntermediate W.s W.d K, b ∣ m.b ∧ F ≤ adjoin ℂ (totalDegreeEqAeval m.y) ∧ ∀ i, (m' i).b ∣ m.b ∧ ∀ (V : W.V) D, TrdegOverCondition_2 V m.y D → ∃ (e : ℕ) (P : (m' i).S.ι → m.S.R) (c : W.Ω), (∀ j, (P j).IsHomogeneous e) ∧
    (∃ j, P j ∉ D) ∧ (m' i).y = c • fun j => aeval m.y (P j)
def SubmoduleCondition_11 : Prop := ∀ (W : submoduleInProof_6) (K T : W.F), PderivGtCondition K → PderivGtCondition T → (K < T → aevalLeMul K < aevalLeMul T) ∧ ∀ O, OverValuationCondition_2 O → (∃! j, TrdegOverCondition O K j) ∧
  (K ≤ T → ∀ j j', TrdegOverCondition O K j → TrdegOverCondition O T j' → j ≤ j' ∧ j' + aevalLeMul K ≤ j + aevalLeMul T)
def SubmoduleCountableCondition : Prop := ∀ (W : submoduleInProof_6) (K T : W.F) (m : AlgebraicNumbersMatrixIntermediate W.s W.d T), PderivGtCondition K → K ≤ T → IdealTrdegCondition K m → SubalgebraInsertCondition_2 K T
def IsAlgClosedIdealCondition : Prop := ∀ W : submoduleInProof_6, {K : W.F | PderivGtCondition K}.Countable
def SubmoduleSubalgebraCondition_6 : Prop := ∀ (W : submoduleInProof_6) (T : W.F), PderivGtCondition T → ∃ K, AclCondition H K T
def SubmoduleSubalgebraCondition_7 : Prop := ∀ (W : submoduleInProof_6) (K T : W.F), H W K → subalgebraInProof_8 K T → H W T
def submoduleField : Prop := ∀ W : submoduleInProof_6, H W ⊥ ∧ ∀ K, H W K → PderivGtCondition K
def AddSubgroupMatrixCondition : Prop := ∀ (W : submoduleInProof_6) (K T : W.F), IsSaturatedIdealCondition K T → ¬ SubalgebraInsertCondition_2 K T → (∀ K' ≤ T, H W K' → K' ≤ K) → subalgebraInProof_8 K T
def SubmoduleSubalgebraCondition_10 : Prop := ∀ (W : submoduleInProof_6) (K T : W.F), subalgebraInProof_8 K T → ∃ (u : W.Ω) (b n : ℕ) (a a' : Fin n → W.Ω), u ∉ K ∧ T = isAlgClosedIsLocalRing (insert u K) ∧ 0 < b ∧ a ≠ 0 ∧ a' ≠ 0 ∧
  (∀ i, a i ∈ K ∧ a' i ∈ K) ∧ (∀ x, (W.s ^ b) x ∈ K ↔ x ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K ∧ ∀ V : W.V, Over ℂ V →
    V.valuation ((W.s ^ b) u) * valueGroupInProof V ((W.s ^ b) ∘ a') * valueGroupInProof V a ^ W.d ^ b = (V.valuation u * valueGroupInProof V a') ^ W.d ^ b * valueGroupInProof V ((W.s ^ b) ∘ a)
def SubmoduleCondition_6 : Prop := ∀ (W : submoduleInProof_6) (O : W.V) (T : W.F), MatrixDerivationCondition h O → PderivGtCondition T → TrdegOverCondition O T 0 → aevalLeMul T = 0
def SubmoduleIsSaturatedCondition : Prop := ∀ (W : submoduleInProof_6) (O : W.V) (K₀ K T : W.F), MatrixDerivationCondition h O → IsSaturatedIdealCondition K T → AclCondition H K₀ K → IsSaturatedImpl O K₀ K → IsSaturatedIdealCondition_2 O T → ¬ SubalgebraInsertCondition_2 K T
def SubmoduleIsSaturatedCondition_2 (n : ℕ) : Prop := ∀ (W : submoduleInProof_6) (O : W.V) (K₀ T : W.F), MatrixDerivationCondition h O → PderivGtCondition T → aevalLeMul T = n → AclCondition H K₀ T → IsSaturatedImpl O K₀ T
def EtaleCoordinatesDifferentiableOn : Prop := ∀ (W : submoduleInProof_6) (O : W.V) (K' K T : W.F), MatrixDerivationCondition h O → subalgebraInProof_8 K' K → subalgebraInProof_8 K T → IsSaturatedImpl O K' K → ¬ IsSaturatedIdealCondition_2 O T
def IsStrictTotalOrderCondition : Prop := SubmoduleIsSaturatedCondition H h → ∀ (W : submoduleInProof_6) (O : W.V) (K' K T : W.F), (∀ n < aevalLeMul T, SubmoduleIsSaturatedCondition_2 H h n) → MatrixDerivationCondition h O → IsSaturatedIdealCondition K' K → SubalgebraInsertCondition_2 K' K →
  (∀ K₁ ≤ K, H W K₁ → K₁ ≤ K') → subalgebraInProof_8 K T → IsSaturatedImpl O K' K → ¬ IsSaturatedIdealCondition_2 O T

section join
variable {H h} (weierstrassPIdentity : SubmoduleCondition_11) {W : submoduleInProof_6} {O : W.V} (o : OverValuationCondition_2 O)
include weierstrassPIdentity
theorem kBound_22 {K T : W.F} (k : PderivGtCondition K) (t : PderivGtCondition T) (l : K < T) : ∃ K', K ≤ K' ∧ IsSaturatedIdealCondition K' T := by
  obtain ⟨_, ⟨K', ⟨a, b, c⟩, rfl⟩, m⟩ := Set.exists_max_image (aevalLeMul '' {K' | PderivGtCondition K' ∧ K ≤ K' ∧ K' < T}) id
    ((Set.finite_lt_nat (aevalLeMul T)).subset (by rintro _ ⟨x, ⟨a, -, c⟩, rfl⟩; exact (weierstrassPIdentity W x T a t).1 c)) ⟨_, K, ⟨k, le_rfl, l⟩, rfl⟩
  exact ⟨K', b, a, t, c, fun x p q r => (m _ ⟨x, ⟨p, b.trans q.le, r⟩, rfl⟩).not_gt ((weierstrassPIdentity W K' x a p).1 q)⟩
include o
theorem IsSaturatedImpl.trans {A B C : W.F} (b : PderivGtCondition B) : IsSaturatedImpl O A B → IsSaturatedImpl O B C → IsSaturatedImpl O A C := by
  rintro ⟨i, j, p, q, e⟩ ⟨j', k, q', r, e'⟩
  obtain rfl := ((weierstrassPIdentity W B B b b).2 O o).1.unique q q'
  exact ⟨i, k, p, r, by omega⟩
theorem IsSaturatedImpl.up {A B C : W.F} (a : PderivGtCondition A) (b : PderivGtCondition B) (c : PderivGtCondition C) (differentiableOnIdentity : A ≤ B) (toAffinePoint : B ≤ C) : IsSaturatedImpl O A C → IsSaturatedImpl O B C := by
  rintro ⟨i, k, p, r, e⟩
  obtain ⟨j, q⟩ := ((weierstrassPIdentity W B B b b).2 O o).1.exists
  have := ((weierstrassPIdentity W A B a b).2 O o).2 differentiableOnIdentity i j p q
  have := ((weierstrassPIdentity W B C b c).2 O o).2 toAffinePoint j k q r
  exact ⟨j, k, q, r, by omega⟩
end join

theorem rangeEqIdeal (weierstrassPIdentity : SubmoduleCondition_11) (elimBound_2 : SubmoduleSubalgebraCondition_6 H) (mapDomainEqDegree : SubmoduleSubalgebraCondition_7 H) (g : AddSubgroupMatrixCondition H) (st : SubmoduleIsSaturatedCondition H h) (ackBound_5 : EtaleCoordinatesDifferentiableOn h) (aclInProof : IsStrictTotalOrderCondition H h) (n : ℕ) : SubmoduleIsSaturatedCondition_2 H h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro W O K₀ T smImpl t rfl ⟨mvPolynomialInProof, le, h0, valuationBound⟩
  by_cases u : IsSaturatedIdealCondition_2 O T
  swap
  · simp only [IsSaturatedIdealCondition_2, not_forall, not_not] at u
    obtain ⟨K, k, l, s⟩ := u
    obtain ⟨K₁, q⟩ := elimBound_2 W K k
    exact ((ih _ ((weierstrassPIdentity W K T k t).1 l) W O K₁ K smImpl k rfl q).trans weierstrassPIdentity smImpl.1 k s).up weierstrassPIdentity smImpl.1 q.1 mvPolynomialInProof t
      (valuationBound _ (q.2.1.trans l.le) q.2.2.1) le
  rcases le.eq_or_lt with rfl | lt
  · obtain ⟨j, q⟩ := ((weierstrassPIdentity W K₀ K₀ t t).2 O smImpl.1).1.exists
    exact ⟨j, j, q, q, rfl⟩
  obtain ⟨K, l, m⟩ := kBound_22 weierstrassPIdentity mvPolynomialInProof t lt
  have q : AclCondition H K₀ K := ⟨mvPolynomialInProof, l, h0, fun x a b => valuationBound x (a.trans m.2.2.1.le) b⟩
  have s := ih _ ((weierstrassPIdentity W K T m.1 t).1 m.2.2.1) W O K₀ K smImpl m.1 rfl q
  have idealIdentity := g W K T m (st W O K₀ K T smImpl m q s u) fun x a b => (valuationBound x a b).trans l
  rcases l.eq_or_lt with rfl | nonnegativeLtOne
  · exact absurd (valuationBound T le_rfl (mapDomainEqDegree W _ T h0 idealIdentity)) lt.not_ge
  obtain ⟨K', l', m'⟩ := kBound_22 weierstrassPIdentity mvPolynomialInProof m.1 nonnegativeLtOne
  have s' := s.up weierstrassPIdentity smImpl.1 mvPolynomialInProof m'.1 m.1 l' m'.2.2.1.le
  have hh : ∀ K₁ ≤ K, H W K₁ → K₁ ≤ K' := fun x a b => (q.2.2.2 x a b).trans l'
  by_cases r : SubalgebraInsertCondition_2 K' K
  · exact absurd u (aclInProof st W O K' K T ih smImpl m' r hh idealIdentity s')
  · exact absurd u (ackBound_5 W O K' K T smImpl (g W K' K m' r hh) idealIdentity s')

end ErgodicHeights.W
