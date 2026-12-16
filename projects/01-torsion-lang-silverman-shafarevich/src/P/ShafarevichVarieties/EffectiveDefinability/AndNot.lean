import Mathlib
set_option autoImplicit false

namespace NatPairUnpairPairTheory
variable {σ : Type} (AnalyticOnNhdBallMapsToKroneckerData : σ → Type)
structure AddBoundPderivGtSubmoduleAndData : Type 1 where
  T : σ → Type
  ap : ∀ {a b c : σ}, (AnalyticOnNhdBallMapsToKroneckerData a → AnalyticOnNhdBallMapsToKroneckerData b → AnalyticOnNhdBallMapsToKroneckerData c) → T a → T b → T c
  addBound_2 : ∀ {a : σ}, AnalyticOnNhdBallMapsToKroneckerData a → T a
  pderivGt : ∀ {a b : σ}, (AnalyticOnNhdBallMapsToKroneckerData a → AnalyticOnNhdBallMapsToKroneckerData b → Prop) → T a → T b → Prop
def submoduleInProof_24 : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData := ⟨AnalyticOnNhdBallMapsToKroneckerData, fun f => f, fun c => c, fun r => r⟩
variable {AnalyticOnNhdBallMapsToKroneckerData}
def padicAlgCl (M : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData) : List σ → Type
  | [] => Unit
  | s :: Γ => M.T s × padicAlgCl M Γ
inductive matrixInProof_24 : (Γ : List σ) → (s : σ) → (∀ M : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData, padicAlgCl M Γ → M.T s) → Prop
  | hd (Γ s) : matrixInProof_24 (s :: Γ) s fun _ e => e.1
  | tendstoGtCoeff {Γ s t} (s') : matrixInProof_24 Γ s t → matrixInProof_24 (s' :: Γ) s fun M e => t M e.2
  | addBound_2 (Γ s) (c : AnalyticOnNhdBallMapsToKroneckerData s) : matrixInProof_24 Γ s fun M _ => M.addBound_2 c
  | ap {Γ a b c t u} (f : AnalyticOnNhdBallMapsToKroneckerData a → AnalyticOnNhdBallMapsToKroneckerData b → AnalyticOnNhdBallMapsToKroneckerData c) : matrixInProof_24 Γ a t → matrixInProof_24 Γ b u → matrixInProof_24 Γ c fun M e => M.ap f (t M e) (u M e)
inductive MatrixPderivGtNotAndCases : (Γ : List σ) → (∀ M : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData, padicAlgCl M Γ → Prop) → Prop
  | eq {Γ s t u} : matrixInProof_24 Γ s t → matrixInProof_24 Γ s u → MatrixPderivGtNotAndCases Γ fun M e => t M e = u M e
  | pderivGt {Γ a b t u} (r : AnalyticOnNhdBallMapsToKroneckerData a → AnalyticOnNhdBallMapsToKroneckerData b → Prop) : matrixInProof_24 Γ a t → matrixInProof_24 Γ b u → MatrixPderivGtNotAndCases Γ fun M e => M.pderivGt r (t M e) (u M e)
  | not {Γ φ} : MatrixPderivGtNotAndCases Γ φ → MatrixPderivGtNotAndCases Γ fun M e => ¬ φ M e
  | and {Γ φ ψ} : MatrixPderivGtNotAndCases Γ φ → MatrixPderivGtNotAndCases Γ ψ → MatrixPderivGtNotAndCases Γ fun M e => φ M e ∧ ψ M e
  | all {Γ s φ} : MatrixPderivGtNotAndCases (s :: Γ) φ → MatrixPderivGtNotAndCases Γ fun M e => ∀ x : M.T s, φ M (x, e)
def subringInProof_10 (P : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData → Prop) : Prop := ∃ φ, MatrixPderivGtNotAndCases [] φ ∧ φ (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) () ∧ ∀ M, φ M () → P M
theorem subringInProof_10.depGt {P Q : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData → Prop} : subringInProof_10 P → subringInProof_10 Q → subringInProof_10 fun M => P M ∧ Q M
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.and a', ⟨b, b'⟩, fun M h => ⟨c M h.1, c' M h.2⟩⟩
theorem subringInProof_10.mono {P Q : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData → Prop} (h : subringInProof_10 P) (i : ∀ M, P M → Q M) : subringInProof_10 Q :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun M m => i M (h.2.2 M m)⟩
def AddBoundPderivGtSubmoduleAndData.ackBound (M : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData) {n : σ} (z : AnalyticOnNhdBallMapsToKroneckerData n) (sc : AnalyticOnNhdBallMapsToKroneckerData n → AnalyticOnNhdBallMapsToKroneckerData n → AnalyticOnNhdBallMapsToKroneckerData n) (k : ℕ) : M.T n := (fun x => M.ap sc x x)^[k] (M.addBound_2 z)
def SubringPderivGtCondition_2 : Prop := ∀ (σ : Type) (AnalyticOnNhdBallMapsToKroneckerData : σ → Type) [∀ s, Nonempty (AnalyticOnNhdBallMapsToKroneckerData s)] (n : σ) (z : AnalyticOnNhdBallMapsToKroneckerData n) (sc : AnalyticOnNhdBallMapsToKroneckerData n → AnalyticOnNhdBallMapsToKroneckerData n → AnalyticOnNhdBallMapsToKroneckerData n)
  (lt supportLeLog : AnalyticOnNhdBallMapsToKroneckerData n → AnalyticOnNhdBallMapsToKroneckerData n → Prop), (subringInProof_10 fun M : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData => ∀ k B, (∀ j, M.pderivGt lt (M.ackBound z sc j) B) → ¬ M.pderivGt supportLeLog (M.ackBound z sc k) B) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k B, (∀ j ≤ G k, lt ((submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData).ackBound z sc j) B) → ¬ supportLeLog ((submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData).ackBound z sc k) B

end NatPairUnpairPairTheory
