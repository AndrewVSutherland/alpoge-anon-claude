module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.PiFinsetIcc

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_4
open Module MvPolynomial UnivConditionCondition

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def comapEqValuation {n g : ℕ} (s : Fin n → Fin g) (j : Fin n) (a : Fin g) : k := if a = s j then 1 else 0

theorem sumIdentity_243 {n g : ℕ} (s : Fin n → Fin g) (e : Fin n → Fin g → k)
    (he : ∀ i j, e i (s j) = if i = j then 1 else 0) (j m : Fin n) :
    ∑ a, comapEqValuation s j a * e m a = if j = m then 1 else 0 := by
  simp only [comapEqValuation, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, he m j]
  exact if_congr eq_comm rfl rfl

def matrixDet_9 (Φ : ω.DerivDerivationVolumeMinorData o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def LamMatrixDetCondition (Φ : ω.DerivDerivationVolumeMinorData o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, piFinsetIcc ω lam ξ b β (J m) (τ m)) *
      matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m))

theorem lamSucc [CharZero k] (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (hlam : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) : LamMatrixDetCondition Φ lam 1 u₀ Fin.succ :=
  fun b β hb hβ => lamGtEncodeBound_2 hρ Φ lam hlam hb β hβ (u₀ b β)

theorem lamEqSucc [CharZero k] (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (hlam : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) (u : K) (i : Fin Φ.n) :
    LamMatrixDetCondition Φ lam (Φ.D i u / u) (fun _ _ => u) fun m => if m = i then 0 else m.succ :=
  fun b β hb hβ => lamGtEncodeBound hρ Φ lam hlam hb β hβ u i

end Corollaries.LogCotangent.GCondition_4
