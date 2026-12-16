import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.FderivContDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MaxSynthPendingDepthDifferentiableTheory

open Filter Topology Set

noncomputable section

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def natDegreeBound (v : ι → submoduleInProof_4 ι) (f : submoduleInProof_4 ι) : submoduleInProof_4 ι := ∑ j, v j * pderivEqTotalDegree j f
def subringInProof_5 (f : submoduleInProof_4 ι) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def subringInProof_7 (v : ι → submoduleInProof_4 ι) (s : submoduleInProof_4 ι) (γ : ℝ → ι → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, s (γ t) ≠ 0 ∧ HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t
def SubringPullCondition_3 (α : ℕ) (L : List (submoduleInProof_4 ι)) : Prop := ∀ φ ∈ L, subringInProof_5 φ ∧ ∀ j, pderivEqTotalDegree j φ ∈ W L ^ α
end
def pull {ι κ : Type} (e : ι → κ) (f : submoduleInProof_4 ι) : submoduleInProof_4 κ := fun x => f (x ∘ e)

structure MvPolynomialSubringCondition (c : ℕ) where
  ok : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℕ → List (submoduleInProof_4 ι) → Prop
  two : 2 ≤ c
  out : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ} {L : List (submoduleInProof_4 ι)}, ok S L →
    16 ≤ S ∧ Fintype.card ι ≤ S ∧ SubringPullCondition_3 S L ∧ (∀ S', S ≤ S' → ok S' L) ∧
    ok (ι := Option (ι ⊕ ι)) (2 * S + 1) (L.map (pull (some ∘ .inl)) ++ L.map (pull (some ∘ .inr))) ∧
    ∀ (H : ι → submoduleInProof_4 ι) (P : Finset (ι → ℝ)), (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ CoeffEvalCondition H p) →
      P.card ≤ iteratedTower c S

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def EvenAevalIdentityValuationData {c : ℕ} (K : MvPolynomialSubringCondition c) {A : Type} (S : ℕ) (L : List (submoduleInProof_4 ι)) (H : ι → submoduleInProof_4 ι) (IdealIndRenameBindData : Finset ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  K.ok S L ∧ (∀ i, H i ∈ W L ^ S) ∧ ∀ a ∈ P, (∀ i, i ∉ IdealIndRenameBindData → H i (pt a) = 0) ∧ CoeffEvalCondition H (pt a)
def Bd {A μ : Type} [Fintype μ] (S : ℕ) (L : List (submoduleInProof_4 ι)) (F : μ → submoduleInProof_4 ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  Fintype.card μ ≤ S ∧ (∀ l, F l ∈ W L ^ S) ∧ ∀ a ∈ P, ∀ l, |F l (pt a)| < 1
end
def CardSubmoduleCondition_3 {A : Type} (K : ℝ) (P P' : Finset A) : Prop := P' ⊆ P ∧ (P.card : ℝ) ≤ K * P'.card
def SubmoduleFinrankCondition_6 {A μ : Type} (r : ℕ) (ε : ℝ) (y : A → μ → ℝ) (P : Finset A) : Prop :=
  ∃ V : Submodule ℝ (μ → ℝ), Module.finrank ℝ V ≤ r ∧ ∀ a ∈ P, ∃ v ∈ V, ∀ l, |y a l - v l| ≤ ε

def CharZeroFamCondition : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (submoduleInProof_4 ι)) (α D : ℕ),
    (∀ D', D ≤ D' → W L ^ D ≤ W L ^ D') ∧ (∀ L', W L ^ D ≤ W (L ++ L') ^ D ∧ W L' ^ D ≤ W (L ++ L') ^ D) ∧
    (∀ (κ : Type) (e : ι → κ), ∀ f ∈ W L ^ D, pull e f ∈ W (L.map (pull e)) ^ D) ∧
    (∀ φ, ∀ f ∈ W (φ :: L) ^ D, ∃ f' ∈ W (L.map (pull some)) ^ D, ∀ x, f x = f' fun o => o.elim (φ x) x) ∧
    (∀ G : MvPolynomial ι ℝ, G.totalDegree ≤ D → (fun x => MvPolynomial.eval x G) ∈ W L ^ D) ∧
    (∀ (v : ι → submoduleInProof_4 ι) (f : submoduleInProof_4 ι) x, natDegreeBound v f x = fderiv ℝ f x fun j => v j x) ∧
    (MvPolynomialReflMoveIntegerCases α L → SubringPullCondition_3 α L ∧ (∀ α', α ≤ α' → MvPolynomialReflMoveIntegerCases α' L) ∧ (∀ L', MvPolynomialReflMoveIntegerCases α L' → MvPolynomialReflMoveIntegerCases α (L ++ L')) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : ι → κ), MvPolynomialReflMoveIntegerCases α (L.map (pull e))) ∧
    (SubringPullCondition_3 α L → (∀ f ∈ W L ^ D, subringInProof_5 f ∧ ∀ j, pderivEqTotalDegree j f ∈ W L ^ (D + α)) ∧
      ∀ (H : ι → submoduleInProof_4 ι) (a : ι), (∀ i, i ≠ a → H i ∈ W L ^ D) → ∃ v : ι → submoduleInProof_4 ι,
        (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → natDegreeBound v (H i) = 0) ∧
        ∀ f x, (CoeffEvalCondition (Function.update H a f) x ↔ natDegreeBound v f x ≠ 0))) ∧
  (∀ (A B : Type) (P : Finset A) (Q : Finset B) (r : A → B → Prop), (∀ a ∈ P, ∃ b ∈ Q, r a b) → P.Nonempty →
    ∃ b ∈ Q, ∃ P', CardSubmoduleCondition_3 Q.card P P' ∧ ∀ a ∈ P', r a b) ∧
  ∀ a b x y : ℕ, iteratedTower a (iteratedTower b x) = iteratedTower (a + b) x ∧ (a ≤ b → x ≤ y → iteratedTower a x ≤ iteratedTower b y) ∧ (16 ≤ x → x ^ 4 ≤ 2 ^ x)

def SubmoduleSubringCondition_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → submoduleInProof_4 ι), (∀ j, subringInProof_5 (v j)) →
    (∀ (s : submoduleInProof_4 ι) (γ γ' : ℝ → ι → ℝ) (a b : ℝ), subringInProof_5 s → subringInProof_7 v s γ a b → subringInProof_7 v s γ' a b → γ b = γ' b → a ≤ b → γ a = γ' a) ∧
    ∀ (κ : Type) [Fintype κ] (h : κ → submoduleInProof_4 ι) (f : submoduleInProof_4 ι) (P : Finset (ι → ℝ)), (∀ k, subringInProof_5 (h k)) → subringInProof_5 f →
      Bornology.IsBounded {x | ∀ k, 0 < h k x} → (∀ x, (∀ k, 0 < h k x) → natDegreeBound v f x ≠ 0) → (∀ p ∈ P, ∀ k, 0 < h k p) →
      ∃ η, 0 < η ∧ ∀ p ∈ P, ∃ (γ : ℝ → ι → ℝ) (a b : ℝ), a < 0 ∧ 0 < b ∧ γ 0 = p ∧ subringInProof_7 v (natDegreeBound v f) γ a b ∧
        (∀ t ∈ Ioo a b, ∀ k, η < h k (γ t)) ∧ ∀ t, t = a ∨ t = b → ∃ k, h k (γ t) = η ∧ natDegreeBound v (h k) (γ t) ≠ 0

def existsSingle_2 (N q D B : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (submoduleInProof_4 ι)) (H : ι → submoduleInProof_4 ι) (P : Finset (ι → ℝ)),
    Fintype.card ι = N → L.length = q → MvPolynomialReflMoveIntegerCases D L → (∀ i, H i ∈ W L ^ D) →
      (∀ p ∈ P, (∀ i, H i p = 0) ∧ CoeffEvalCondition H p) → P.card ≤ B
def CutOutInWeightRowCondition : Prop := ∀ N D : ℕ, existsSingle_2 N 0 D ((2 * (N + 1) * (D + 1)) ^ ((N + 1) * N))
def ExistsSingleCondition : Prop := ∀ N q D B : ℕ, existsSingle_2 (N + 1) q (4 * (N + 2) * (D + 1)) B → existsSingle_2 N (q + 1) D (6 * (N + 1) * B)

def LamIooCondition : Prop :=
  ∀ (κ : ℕ) (φ : ℕ → ℝ → ℝ) (lam : ℝ), 0 < lam → lam ≤ 1 → (∀ i, ∀ t ∈ Ioo (-lam) lam, HasDerivAt (φ i) (φ (i + 1) t) t) →
    (∀ t ∈ Ioo (-lam) lam, |φ 0 t| ≤ 1) →
    ((∀ t ∈ Ioo (-lam) lam, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-lam) lam, φ (κ + 2) t ≤ 1) → ∀ t, |t| ≤ lam / 2 →
      (∀ i ≤ κ + 1, |φ i t| * lam ^ i ≤ 2 ^ ((κ + 5) ^ 2)) ∧
      |φ 0 0 - ∑ i ∈ Finset.range (κ + 1), φ i t * (-t) ^ i / i.factorial| ≤ 2 ^ ((κ + 5) ^ 2) * (|t| / lam) ^ (κ + 1)

def SubmoduleIsSaturatedCondition : Prop :=
  ∀ (c : ℕ) (K : MvPolynomialSubringCondition c) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (submoduleInProof_4 ι)) (H : ι → submoduleInProof_4 ι)
    (IdealIndRenameBindData : Finset ι) (F : μ → submoduleInProof_4 ι) (pt : A → ι → ℝ) (P : Finset A), EvenAevalIdentityValuationData K S L H IdealIndRenameBindData pt P → Bd S L F pt P →
    IdealIndRenameBindData.Nonempty → κ < S → 0 < ρ → ρ ≤ 1 / 2 → P.Nonempty →
    ∃ (L' : List (submoduleInProof_4 (Option (ι ⊕ ι)))) (H' : Option (ι ⊕ ι) → submoduleInProof_4 (Option (ι ⊕ ι))) (finiteSet_12 : Finset (Option (ι ⊕ ι)))
      (F' : Fin (κ + 1) × μ → submoduleInProof_4 (Option (ι ⊕ ι))) (pt' : A → Option (ι ⊕ ι) → ℝ) (P' : Finset A),
      CardSubmoduleCondition_3 (iteratedTower 2 S / ρ ^ 2) P P' ∧ EvenAevalIdentityValuationData K (2 ^ S) L' H' finiteSet_12 pt' P' ∧ Bd (2 ^ S) L' F' pt' P' ∧ finiteSet_12.card + 1 = IdealIndRenameBindData.card ∧
      ∀ a ∈ P', ∃ b : Fin (κ + 1) → ℝ, ∑ i, |b i| ≤ iteratedTower 2 S ∧
        ∀ l, |F l (pt a) - ∑ i, b i * F' (i, l) (pt' a)| ≤ iteratedTower 2 S * ρ ^ (κ + 1)

def SubmoduleCardCondition_2 : Prop :=
  ∀ (c : ℕ) (K : MvPolynomialSubringCondition c) (m : ℕ) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (submoduleInProof_4 ι)) (H : ι → submoduleInProof_4 ι)
    (IdealIndRenameBindData : Finset ι) (F : μ → submoduleInProof_4 ι) (pt : A → ι → ℝ) (P : Finset A), EvenAevalIdentityValuationData K S L H IdealIndRenameBindData pt P → Bd S L F pt P →
    IdealIndRenameBindData.card = m → κ < S → 0 < ρ → ρ ≤ 1 / 2 → ∃ P', CardSubmoduleCondition_3 (iteratedTower (m + c) S ^ (m + 1) / ρ ^ (2 * m)) P P' ∧
      SubmoduleFinrankCondition_6 ((κ + 1) ^ m) ((2 * iteratedTower (m + c) S) ^ m * ρ ^ (κ + 1)) (fun a l => F l (pt a)) P'

def CardFiniteDimensionalCondition : Prop :=
  ∀ (A μ : Type) [Fintype μ] (r : ℕ) (ε U : ℝ) (y : A → μ → ℝ) (w : μ → ℝ) (P : Finset A), SubmoduleFinrankCondition_6 r ε y P →
    2 * r ≤ Fintype.card μ → 0 < Fintype.card μ → (∀ l, 1 ≤ w l ∧ w l ≤ U) →
    (∀ a ∈ P, ∀ l, |y a l| ≤ 1 ∧ ∃ k : ℤ, y a l * w l = k) → ε * (4 * Fintype.card μ * U) ^ 2 < 1 →
      ∃ c : μ → ℝ, c ≠ 0 ∧ ∀ a ∈ P, ∑ l, c l * y a l = 0

def IsOfFinAddOrderLinearIndependent : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : submoduleInProof_4 ι) (IdealIndRenameBindData : Finset ι) (P : Finset (ι → ℝ)) (δ : ℝ), subringInProof_5 g →
    (∀ x, 0 ≤ g x) → 0 < δ → (∀ p ∈ P, g p = 0 ∧ ∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ IdealIndRenameBindData, x i = p i) → x = p) →
      ∃ (c : ι → ℝ) (pt : (ι → ℝ) → ι → ℝ), ∀ p ∈ P, dist (pt p) p < δ ∧ (∀ i, i ∉ IdealIndRenameBindData → pderivEqTotalDegree i g (pt p) = c i) ∧
        CoeffEvalCondition (fun i x => if i ∈ IdealIndRenameBindData then x i else pderivEqTotalDegree i g x - c i) (pt p)

def MvPolynomialTotalDegreeCondition_21 {ι : Type} (D : ℕ) (J : Finset ι) (P : Finset (ι → ℝ)) : Prop :=
  ∃ G : MvPolynomial ι ℝ, G ≠ 0 ∧ G.totalDegree ≤ D ∧ (∀ i ∈ G.vars, i ∈ J) ∧ ∀ p ∈ P, MvPolynomial.eval p G = 0

def CountUniformBoundsCondition : Prop :=
  ∀ (c : ℕ) (K : MvPolynomialSubringCondition c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (submoduleInProof_4 ι)) (g : submoduleInProof_4 ι) (IdealIndRenameBindData : Finset ι) (l : ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → (∀ x, 0 ≤ g x) → 1 ≤ T → l ∉ IdealIndRenameBindData → 1 ≤ e →
    (2 * e) ^ (IdealIndRenameBindData.card + 1) ^ 2 ≤ S →
    (∀ p ∈ P, g p = 0 ∧ (∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ IdealIndRenameBindData, x i = p i) → x = p) ∧
      ∀ i ∈ insert l IdealIndRenameBindData, |p i| ≤ T ∧ ∃ k : ℤ, p i = k) →
      ∃ P', CardSubmoduleCondition_3 (iteratedTower (IdealIndRenameBindData.card + c + 3) S * T ^ (8 * (IdealIndRenameBindData.card + 1 : ℝ) ^ 2 / e)) P P' ∧
        MvPolynomialTotalDegreeCondition_21 ((2 * e) ^ (IdealIndRenameBindData.card + 1)) (insert l IdealIndRenameBindData) P'

def SubmoduleSubsemiringDepCondition : Prop :=
  ∀ (c : ℕ) (K : MvPolynomialSubringCondition c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (submoduleInProof_4 ι)) (g : submoduleInProof_4 ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ subsemiringDep g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ iteratedTower (Λ.card + c + 9) S * T ^ (1 / (S : ℝ))

structure SubmoduleMatrixFrameData : Prop where
  alg : CharZeroFamCondition
  exit : SubmoduleSubringCondition_2
  cardMemIdeal : CharZeroFamCondition → CutOutInWeightRowCondition
  inlSubDep : CharZeroFamCondition → SubmoduleSubringCondition_2 → ExistsSingleCondition
  hMap : CharZeroFamCondition → CutOutInWeightRowCondition → ExistsSingleCondition → NormedAddCommGroupNormedSpace_4
  lan : LamIooCondition
  step : CharZeroFamCondition → SubmoduleSubringCondition_2 → LamIooCondition → SubmoduleIsSaturatedCondition
  degreeEqPow : CharZeroFamCondition → SubmoduleIsSaturatedCondition → SubmoduleCardCondition_2
  det : CardFiniteDimensionalCondition
  reg : IsOfFinAddOrderLinearIndependent
  hyp : CharZeroFamCondition → SubmoduleCardCondition_2 → CardFiniteDimensionalCondition → IsOfFinAddOrderLinearIndependent → CountUniformBoundsCondition
  hMap_213 : CharZeroFamCondition → IsOfFinAddOrderLinearIndependent → CountUniformBoundsCondition → SubmoduleSubsemiringDepCondition
  logLeFinrank : CharZeroFamCondition → NormedAddCommGroupNormedSpace_4 → SubmoduleSubsemiringDepCondition → BinaryPolynomialTopCondition

theorem hyperbolicGtAck (l : SubmoduleMatrixFrameData) : NormedAddCommGroupNormedSpace_4 ∧ BinaryPolynomialTopCondition ∧ SubmoduleSubsemiringDepCondition :=
  have k := l.hMap l.alg (l.cardMemIdeal l.alg) (l.inlSubDep l.alg l.exit)
  have c := l.hMap_213 l.alg l.reg (l.hyp l.alg (l.degreeEqPow l.alg (l.step l.alg l.exit l.lan)) l.det l.reg)
  ⟨k, l.logLeFinrank l.alg k c, c⟩

end

end MaxSynthPendingDepthDifferentiableTheory
