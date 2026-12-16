import P.EllipticTranscendence.PfaffianZeroCounting.ExitAlg

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds
open MaxSynthPendingDepthDifferentiableTheory

abbrev submoduleExt (ι : Type) := (ι → ℝ) → ℂ
section
variable {I : Type} [Fintype I] [DecidableEq I]
def StdElimCondition (L : List (submoduleInProof_4 I)) (D : ℕ) (f : submoduleExt I) : Prop :=
  (fun x => (f x).re) ∈ W L ^ D ∧ (fun x => (f x).im) ∈ W L ^ D
def Ext {ν : Type} (L : List (submoduleInProof_4 I)) (F : ν → submoduleExt I) (L' : List (submoduleInProof_4 I)) : Prop :=
  ∀ f ∈ L', f ∈ L ∨ ∃ a, f = (fun x => (F a x).re) ∨ f = fun x => (F a x).im
def isRelPrimeBind {κ : Type} {n : ℕ} (e : Fin n × I ↪ κ) (L : List (submoduleInProof_4 I)) : List (submoduleInProof_4 κ) :=
  (List.finRange n).flatMap fun i => L.map (pull fun j => e (i, j))
def SubmoduleCardCondition_3 (L : List (submoduleInProof_4 I)) (c b : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) (e : Fin n × I ↪ κ) (S : ℕ) (H : κ → submoduleInProof_4 κ) (P : Finset (κ → ℝ)),
    b ≤ S → Fintype.card κ ≤ S → n ≤ S → (∀ i, H i ∈ W (isRelPrimeBind e L) ^ S) →
    (∀ p ∈ P, (∀ i, H i p = 0) ∧ CoeffEvalCondition H p) → P.card ≤ iteratedTower c S
def ContDiffSubmoduleExtCondition (f : submoduleExt I) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def submoduleExt_4 (j : I) (f : submoduleExt I) : submoduleExt I := fun x => fderiv ℝ f x (Pi.single j 1)
end

def SubmoduleSubmoduleExtCondition_2 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (submoduleInProof_4 I)) (b : ℕ), 16 ≤ b → L.length ≤ b →
  MvPolynomialReflMoveIntegerCases b L → SubmoduleCardCondition_3 L 4 b
def OneTraceCondition : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (submoduleInProof_4 I)) (c b : ℕ) (ν : Type) [Fintype ν]
  (φ : ν → submoduleExt I) (q : ν → ℕ → submoduleExt I), 16 ≤ b → SubmoduleCardCondition_3 L c b → (∀ f ∈ L, subringInProof_5 f) → Fintype.card ν ≤ b → (∀ a, ContDiffSubmoduleExtCondition (φ a)) →
  (∀ a k, StdElimCondition L b (q a k)) → (∀ a x, ∑ k ∈ Finset.range (b + 1), q a k x * φ a x ^ k = 0) →
  (∀ a, Dense {x | ∑ k ∈ Finset.range b, (k + 1) * q a (k + 1) x * φ a x ^ k ≠ 0}) → Ext L φ L' → SubmoduleCardCondition_3 L' (c + 1) b
def CardCondition_2 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (submoduleInProof_4 I)) (c b : ℕ) (r μ : Type) [Fintype r]
  [DecidableEq r] [Fintype μ] (G G' : (I → ℝ) → Matrix r r ℂ) (Ω : I → (I → ℝ) → Matrix r r ℂ) (ψ : μ → submoduleInProof_4 I),
  16 ≤ b → 2 ≤ c → SubmoduleCardCondition_3 L c b → SubringPullCondition_3 b L → Fintype.card r ≤ b → Fintype.card μ ≤ b →
  (∀ a a', ContDiffSubmoduleExtCondition fun x => G x a a') → (∀ j a a', StdElimCondition L b fun x => Ω j x a a') →
  (∀ j x a a', submoduleExt_4 j (fun y => G y a a') x = (G x * Ω j x) a a') →
  (∀ x, G x * G' x = 1 ∧ ∀ a a', ‖G x a a'‖ ≤ b ∧ ‖G' x a a'‖ ≤ b) →
  (∀ l, ψ l ∈ W L ^ b ∧ ∀ x, |ψ l x| ≤ b) →
  (∀ x ξ a a', ‖fderiv ℝ (fun y => G y a a') x ξ‖ ≤ b * ∑ l, |fderiv ℝ (ψ l) x ξ|) →
  Ext L (fun (p : r × r) x => G x p.1 p.2) L' → SubmoduleCardCondition_3 L' (c + 4) b
def SubringNumberFieldCondition : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (submoduleInProof_4 I)) (c b : ℕ), 16 ≤ b → 2 ≤ c → SubringPullCondition_3 b L →
  SubmoduleCardCondition_3 L c b → ∃ K : MvPolynomialSubringCondition c, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (pull e))
def SubmoduleSubmoduleExtCondition : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (submoduleInProof_4 I)) (D D' : ℕ) (f f' : submoduleExt I),
  (∀ z : ℂ, StdElimCondition L D fun _ => z) ∧ (∀ u ∈ W L ^ D, StdElimCondition L D fun x => (u x : ℂ)) ∧
  (StdElimCondition L D f → (D ≤ D' → StdElimCondition L D' f) ∧ (StdElimCondition L D f' → StdElimCondition L D (f + f')) ∧ (StdElimCondition L D' f' → StdElimCondition L (D + D') (f * f')) ∧
    (fun x => ‖f x‖ ^ 2) ∈ W L ^ (2 * D) ∧ (∀ L', (∀ u ∈ L, u ∈ L') → StdElimCondition L' D f) ∧
    ∀ α, SubringPullCondition_3 α L → ContDiffSubmoduleExtCondition f ∧ ∀ j, StdElimCondition L (D + α) (submoduleExt_4 j f)) ∧
  (∀ (ν : Type) (F : ν → submoduleExt I) (P : MvPolynomial ν ℂ), (∀ a, StdElimCondition L D (F a)) → P.totalDegree ≤ D' →
    StdElimCondition L (D' * D) fun x => MvPolynomial.eval (fun a => F a x) P) ∧
  ∀ (ν : Type) [Fintype ν] (F : ν → submoduleExt I), ∃ L', Ext L F L' ∧ (∀ u ∈ L, u ∈ L') ∧ (∀ a, StdElimCondition L' 1 (F a)) ∧
    (SubringPullCondition_3 D L → (∀ a, ContDiffSubmoduleExtCondition (F a) ∧ ∀ j, StdElimCondition L' D (submoduleExt_4 j (F a))) → SubringPullCondition_3 D L')

end SiegelOptimalBounds
