import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymFromBlocks

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.C
open SiegelModularVarieties Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
open SiegelOptimalBounds (E iteratedTower ContainsSpecialLinearImpl mvPowerSeries valuationSubringInProof SubmoduleCardCondition_3 StdElimCondition submoduleExt Ext ContDiffSubmoduleExtCondition matrixInProof_43)
open SiegelOptimalBounds.P (expSym ExpExpSymCondition smImpl inrInl intermediateFieldInProof powerSeries intermediateFieldPowerSeries prodMemF primrecGtUnpair_2 inlInr_2 ez submoduleInProof_23)
open OptimalSubvarieties (detEqUniv rankLeMinpoly zzImpl elimAddCases)
open MaxSynthPendingDepthDifferentiableTheory (submoduleInProof_4 subringInProof_5 SubringPullCondition_3)
variable {g r : ℕ}

def IsSymmMatrixCondition_3 (τ : Pt g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν
def aevalEqZero (i : Option (Fin g)) (u : expSym g) : ℂ := i.elim 1 u
abbrev subringInProof_17 (g M : ℕ) := toLexInProof g M × Option (Fin g) × Option (Fin g)
def finsuppAntidiagIffDegree (M : ℕ) (a : subringInProof_17 g M) (p : submoduleInProof_9 g × expSym g) : ℂ :=
  inrInl M a.1 (fun u => aevalEqZero a.2.1 u * aevalEqZero a.2.2 u * ez p.2 u) p.1 / powerSeries M p.1
def inlInrSubmodule (M : ℕ) : inlInr_2 g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g → submoduleInProof_9 g → ℂ :=
  Sum.elim (primrecGtUnpair_2 M) (Sum.elim (fun p v => intermediateFieldPowerSeries M v p.1 p.2) fun p v => prodMemF M v p.1 p.2)
def JdImpl (g M : ℕ) : Set (submoduleInProof_9 g × expSym g) := {p | p.1 ∈ mvPowerSeries g ∧ intermediateFieldInProof M 0 0 (ez p.2) p.1 ≠ 0}
def diagonalFMembership (M : ℕ) {ν : Type} (φ : ν → submoduleInProof_9 g × expSym g → ℂ) (b : ℕ) (f : submoduleInProof_9 g × expSym g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ p ∈ JdImpl g M, f p = MvPolynomial.eval (fun a => φ a p) P
def prodEqMul (M : ℕ) : subringInProof_17 g M ⊕ subringInProof_17 g M → submoduleInProof_9 g × expSym g → ℂ := Sum.elim (fun a p => finsuppAntidiagIffDegree M a (p.1, 0)) (finsuppAntidiagIffDegree M)
def natDegreeEqQ (τ : submoduleInProof_9 g) (z : expSym g) (w : ℂ) : submoduleInProof_9 (g + 1) := isTranscendenceBasisEqTrdeg (of fun i j =>
  Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i)
def submoduleInProof_190 (I : Type) [Fintype I] : List (submoduleInProof_4 I) := Finset.univ.toList.map fun l x => (√(1 + x l * x l))⁻¹
def valuationStrictBound (o : Option (matrixInProof_34 r)) (j : Fin r) : ℂ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def wbImpl (T : Pt (g + r)) : Pt r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)
def submoduleInProof_39 (T : Pt (g + r)) : Prop := T.IsSymm ∧ IsSymmMatrixCondition_3 (rankLeMinpoly T) ∧ (∀ i j, |(T i j).re| ≤ (g + 2) ^ 2) ∧
  ∃ α : Matrix (Fin g) (Fin r) ℝ, (∀ i j, |α i j| ≤ 3 / 2) ∧ (zzImpl T).map im = (rankLeMinpoly T).map im * α

def SubmoduleValuationSubringCondition_3 : Prop := ∀ g M, submoduleInProof_23 g M → ∀ (c : toLexInProof g M) i j k l,
  valuationSubringInProof (inlInrSubmodule M) 100 fun v => inrInl M c (fun u => aevalEqZero i u * aevalEqZero j u * aevalEqZero k u * aevalEqZero l u) v / powerSeries M v
def SubmoduleSymCondition_3 : Prop := (∀ g (v : submoduleInProof_9 g), IsSymmMatrixCondition_3 (sym v) → v ∈ mvPowerSeries g) ∧ ∀ g M b, SiegelOptimalBounds.ValuationCondition g M b →
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (L : List (submoduleInProof_4 Λ)) (T : (Λ → ℝ) → submoduleInProof_9 g),
    Fintype.card Λ = 2 * Fintype.card (matrixInProof_34 g) ∧ SubmoduleCardCondition_3 L 10 (E 3 b) ∧ (∀ f ∈ L, subringInProof_5 f) ∧
    (∀ t, T t ∈ mvPowerSeries g ∧ Function.Injective (fderiv ℝ T t)) ∧ (∀ v, IsSymmMatrixCondition_3 (sym v) → v ∈ Set.range T) ∧
    (∀ p, StdElimCondition L (E 3 b) fun t => T t p) ∧ ∀ a, StdElimCondition L (E 4 b) fun t => finsuppAntidiagIffDegree M a (T t, 0)
def EqvSymCondition : Prop := ∀ g r, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (Y : (I → ℝ) → Pt (g + r)),
  Fintype.card I ≤ 2 * (g + r) ^ 2 ∧ SubringPullCondition_3 4 (submoduleInProof_190 I) ∧ Function.Injective Y ∧
  (∀ i j, StdElimCondition (submoduleInProof_190 I) (3 * g + 9) fun x => Y x i j) ∧ (∀ x, submoduleInProof_39 (Y x)) ∧
  ∀ b, iteratedTower 3 (g + 8) ≤ b → ∀ T, CondSuccCondition b T → T ∈ Set.range Y
def CardAlgOfSizeCondition : Prop := ∀ g (τ : submoduleInProof_9 g) (z : expSym g) (w : ℂ) (α : Fin g → ℝ),
  (sym (natDegreeEqQ τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (natDegreeEqQ τ z w) i.castSucc (Fin.last g) = z i ∧
    sym (natDegreeEqQ τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (natDegreeEqQ τ z w) i.castSucc j.castSucc = sym τ i j) ∧
  (IsSymmMatrixCondition_3 (sym τ) → (∀ i, |(z i).re| ≤ 3 / 4) → |w.re| ≤ 3 / 4 → (∀ i, (g + 1) * |α i| ≤ 3 / 4) →
    (fun i => (z i).im) = (sym τ).map im *ᵥ α → 2 * ∑ i, ∑ j, |matrixInProof_43 τ i j| + 1 ≤ w.im → IsSymmMatrixCondition_3 (sym (natDegreeEqQ τ z w)))
def SubmoduleExpSymCondition : Prop := ∀ g Λ (a b : Fin g → ℝ) F (p : submoduleInProof_9 g × expSym g), 0 < Λ → ExpExpSymCondition F → p.1 ∈ submoduleInProof_11 g →
  AnalyticAt ℂ (fun p : submoduleInProof_9 g × expSym g => smImpl Λ a b (fun u => F u * ez p.2 u) p.1) p ∧
  ∀ ξ, fderiv ℂ (fun p : submoduleInProof_9 g × expSym g => smImpl Λ a b (fun u => F u * ez p.2 u) p.1) p ξ =
    smImpl Λ a b (fun u => (Real.pi * I * (u ⬝ᵥ sym ξ.1 *ᵥ u) + u ⬝ᵥ ξ.2) * F u * ez p.2 u) p.1
def subgroupInProof_19 : Prop := ∀ g M, submoduleInProof_23 g M → ∀ v ∈ mvPowerSeries g, ∀ (z : expSym g) (α : Fin g → ℝ), (∀ j, |α j| ≤ 3) →
  (fun i => (z i).im) = (sym v).map im *ᵥ α → intermediateFieldInProof M 0 0 (ez ((2 * Real.pi * I) • z)) v ≠ 0
def TailGtPolynomialCondition : Prop := ∀ g r M (T : Pt (g + r)) (k : elimAddCases g r M), T.IsSymm → OptimalSubvarieties.co M T k =
  ex (valuationStrictBound k.1 ⬝ᵥ wbImpl T *ᵥ valuationStrictBound k.1 / 2) * inrInl M k.2 (ez ((2 * Real.pi * I) • zzImpl T *ᵥ valuationStrictBound k.1)) (isTranscendenceBasisEqTrdeg (rankLeMinpoly T))
def SubmoduleDenCondition_2 : Prop := ∀ g M, submoduleInProof_23 g M → ∃ (ν : Type) (_ : Fintype ν) (den : ν → submoduleInProof_9 g × expSym g → ℂ),
  Fintype.card ν ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2 ∧ (∀ a, diagonalFMembership M (prodEqMul M) (g + 1) (den a) ∧ ∀ p ∈ JdImpl g M, den a p ≠ 0) ∧
  ∀ a, AnalyticOnNhd ℂ (Sum.elim (prodEqMul M) (fun a p => (den a p)⁻¹) a) (JdImpl g M) ∧ ∀ ξ,
    diagonalFMembership M (Sum.elim (prodEqMul M) fun a p => (den a p)⁻¹) M fun p => fderiv ℂ (Sum.elim (prodEqMul M) (fun a p => (den a p)⁻¹) a) p ξ
def IntermediateFieldCondition : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (ι : Type) (c : ι → ℂ) (ℓ : ι → V →L[ℂ] ℂ)
  (j : ι → ℕ) (v : V) (s ρ : ℝ), 0 < s → 0 < ρ → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + s * ‖ℓ n‖) * ρ ^ j n) →
  ContDiffAt ℂ 1 (fun p : V × ℂ => ∑' n, c n * exp (ℓ n p.1) * p.2 ^ j n) (v, 0)
def SubmoduleCardCondition_2 : Prop := ∀ g M (K : ℕ), submoduleInProof_23 (g + 1) M → 2 * K < M → ∀ a : subringInProof_17 g M,
  ∃ (Φ : submoduleInProof_9 (g + 1) × ℝ → ℂ) (c : subringInProof_17 (g + 1) M → ℂ), ∀ τ z w,
    (τ ∈ mvPowerSeries g → (∃ l : ℝ, natDegreeEqQ τ z (w + l * I) ∈ submoduleInProof_11 (g + 1)) → ContDiffAt ℝ 1 Φ (natDegreeEqQ τ z w, 0) ∧
      Φ (natDegreeEqQ τ z w, 0) = ex (K ^ 2 * w / 2) * finsuppAntidiagIffDegree M a (τ, (2 * Real.pi * I * K) • z)) ∧
    ∀ l : ℝ, natDegreeEqQ τ z (w + l * I) ∈ submoduleInProof_11 (g + 1) → Φ (natDegreeEqQ τ z w, Real.exp (-(Real.pi * l))) =
      Real.exp (Real.pi * l * K ^ 2) * ∑ d, c d * finsuppAntidiagIffDegree M d (natDegreeEqQ τ z (w + l * I), 0)
def SubringCharZeroCondition_2 : Prop := ∀ (I Λ N B ν : Type) [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Fintype N] [Fintype B]
  [Fintype ν] (L : List (submoduleInProof_4 Λ)) (L' : List (submoduleInProof_4 I)) (c b : ℕ) (T : (Λ → ℝ) → B → ℂ) (Y : ℝ → N → (I → ℝ) → B → ℂ)
  (f : ℝ → ν → (B → ℂ) → ℂ) (φ : N × ν → submoduleExt I) (Φ : N × ν → (I → ℝ) × ℝ → ℂ), 16 ≤ b → SubmoduleCardCondition_3 L c b → (∀ u ∈ L, subringInProof_5 u) →
  Fintype.card I ≤ b → Fintype.card N ≤ b → Fintype.card Λ ≤ b → Fintype.card Λ = 2 * Fintype.card B →
  (∀ j, StdElimCondition L b fun t => T t j) → (∀ t, Function.Injective (fderiv ℝ T t)) → (∀ q k j, StdElimCondition (submoduleInProof_190 I) b fun x => Y q k x j) →
  (∀ q a, (StdElimCondition L b fun t => f q a (T t)) ∧ ∀ t, DifferentiableAt ℝ (f q a) (T t)) → (∀ a, ContDiffSubmoduleExtCondition (φ a)) →
  (∀ a x, ContDiffAt ℝ 1 (Φ a) (x, 0) ∧ Φ a (x, 0) = φ a x) →
  (∀ x₀, ∀ᶠ p in 𝓝 ((x₀, 0) : (I → ℝ) × ℝ), 0 < p.2 → ∀ k, Y p.2 k p.1 ∈ Set.range T ∧
    ∀ a, Φ (k, a) p = f p.2 a (Y p.2 k p.1)) → Ext (submoduleInProof_190 I) φ L' → SubmoduleCardCondition_3 L' (c + 3) b
def SubmoduleSubmoduleExtCondition_3 (g r M b b' : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (submoduleInProof_4 I)) (K : MaxSynthPendingDepthDifferentiableTheory.MvPolynomialSubringCondition 14)
  (Y : (I → ℝ) → Pt (g + r)) (s : submoduleExt I), Fintype.card I ≤ b' ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b' ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (MaxSynthPendingDepthDifferentiableTheory.pull e))) ∧ Continuous Y ∧ Function.Injective Y ∧ (∀ t, Y t ∈ detEqUniv g r ∧ s t ≠ 0) ∧
  (∀ p, CondSuccCondition b p → p ∈ Set.range Y) ∧ (∀ i j, StdElimCondition L b' fun t => Y t i j) ∧ ∀ k, StdElimCondition L b' fun t => s t * OptimalSubvarieties.co M (Y t) k
def GroundNumberFieldCondition_5 : Prop := ∀ g r M b R, SiegelOptimalBounds.ValuationCondition (g + 1) M b → b ≤ R → g + r ≤ R → SubmoduleSubmoduleExtCondition_3 g r M R (E 8 R)
def SubgroupSubringCondition_2 : Prop := SubmoduleSymCondition_3 → EqvSymCondition → CardAlgOfSizeCondition → subgroupInProof_19 → TailGtPolynomialCondition → SubmoduleDenCondition_2 → SubmoduleCardCondition_2 → SubringCharZeroCondition_2 → GroundNumberFieldCondition_5
def InfDistCondition : Prop := (∀ g M, subringInProof 5 g M → SiegelOptimalBounds.ValuationCondition g M (E 20 M)) → TailGtPolynomialCondition → SubmoduleExpSymCondition → GroundNumberFieldCondition_5 → SubringMvPolynomialCondition_5

end MixedSiegelBounds.C
