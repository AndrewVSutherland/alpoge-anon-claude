module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition2
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.MvPolynomialEqAlgebraMap

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UnivConditionCondition
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K]

theorem ofAlgebraMapEq [CharZero k] : IsScalarTower ℚ k K :=
  IsScalarTower.of_algebraMap_eq fun q => by simp

theorem isIntegralDistinct_2 {n g : ℕ} (e : Fin n → Fin g → k) (he : LinearIndependent k e) :
    ∃ lam : Fin n → Fin g → k, ∀ j m, ∑ a, lam j a * e m a = if j = m then 1 else 0 := by
  classical
  let f : (Fin n → k) →ₗ[k] (Fin g → k) := Fintype.linearCombination k e
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact funext (Fintype.linearIndependent_iff.1 he c (by simpa [f, Fintype.linearCombination_apply] using hc))
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨fun j a => G (Pi.single a 1) j, fun j m => ?_⟩
  have hem : e m = ∑ a, e m a • (Pi.single a 1 : Fin g → k) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : G (e m) = Pi.single m 1 := by
    have : f (Pi.single m 1) = e m := by simp [f, Fintype.linearCombination_apply_single]
    rw [← this, ← LinearMap.comp_apply, hG, LinearMap.id_apply]
  have h2 := congrFun h1 j
  rw [hem, map_sum] at h2
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

def sizeZMod (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  bif β l then 1 + ξ l / ξ b else ξ l / ξ b

def algebraMapLam {n : ℕ} (ω : LogForms ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) (b : Fin (r + 1))
    (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) : K :=
  ∑ a, algebraMap k K (lam j a) * aeval (fun i => ξ i / ξ b) (ω.c a b l) *
    if l ∈ ω.Λ b then 1 else sizeZMod ξ b β l

def encodeBound (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (u₀ : K) : Fin (r + 2) → K :=
  Fin.cons u₀ (sizeZMod ξ b β)

def piFinsetIcc {n : ℕ} (ω : LogForms ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) (b : Fin (r + 1))
    (β : Fin (r + 1) → Bool) : Fin (n + 1) → Fin (r + 2) → K :=
  Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (algebraMapLam ω lam ξ b β j)

variable {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem algebraMapEqLam_3 {n : ℕ} (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (lam : Fin n → Fin ω.g → k)
    {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false)
    (D : Derivation k K K) (j : Fin n) :
    ∑ a, algebraMap k K (lam j a) * ω.value a o ξ D =
      ∑ l, algebraMapLam ω lam ξ b β j l * (D (sizeZMod ξ b β l) / sizeZMod ξ b β l) := by
  have key : ∀ l, (if l ∈ ω.Λ b then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
      (if l ∈ ω.Λ b then 1 else sizeZMod ξ b β l) * (D (sizeZMod ξ b β l) / sizeZMod ξ b β l) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · simp [hl, sizeZMod, hβ l hl]
    · rw [if_neg hl, if_neg hl]
      have hD : D (sizeZMod ξ b β l) = D (ξ l / ξ b) := by
        unfold sizeZMod
        cases β l <;> simp
      by_cases h0 : sizeZMod ξ b β l = 0
      · rw [← hD, h0]
        simp
      · rw [mul_comm, div_mul_cancel₀ _ h0, hD]
  simp_rw [LogForms.valueEqAeval hρ Φ.mvPolynomialInProof_35 hb, key, Finset.mul_sum, algebraMapLam, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem lamIdentity_77 {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (u₀ : K)
    (D : K → K) :
    ∑ l, piFinsetIcc ω lam ξ b β 0 l * (D (encodeBound ξ b β u₀ l) / encodeBound ξ b β u₀ l) = D u₀ / u₀ := by
  simp [Fin.sum_univ_succ, piFinsetIcc, encodeBound]

theorem lamEqAlgebraMap_7 {n : ℕ} (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (lam : Fin n → Fin ω.g → k)
    {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K)
    (D : Derivation k K K) (j : Fin n) :
    ∑ l, piFinsetIcc ω lam ξ b β j.succ l * (D (encodeBound ξ b β u₀ l) / encodeBound ξ b β u₀ l) =
      ∑ a, algebraMap k K (lam j a) * ω.value a o ξ D := by
  rw [algebraMapEqLam_3 hρ Φ lam hb β hβ D j, Fin.sum_univ_succ]
  simp [piFinsetIcc, encodeBound]

theorem lamIdentity_109 (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (hlam : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K) (j t : Fin Φ.n) :
    ∑ l, piFinsetIcc ω lam ξ b β j.succ l * (Φ.D t (encodeBound ξ b β u₀ l) / encodeBound ξ b β u₀ l) =
      if j = t then 1 else 0 := by
  rw [lamEqAlgebraMap_7 hρ Φ lam hb β hβ u₀ (Φ.D t) j]
  simp_rw [Φ.integrableEqExp t, ← map_mul, ← map_sum, hlam j t]
  split_ifs <;> simp

theorem lamGtEncodeBound_2 [CharZero k] (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (hlam : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K) :
    (1 : K) = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, piFinsetIcc ω lam ξ b β m.succ (τ m)) *
      (Matrix.of fun m t => Φ.D t (encodeBound ξ b β u₀ (τ m)) / encodeBound ξ b β u₀ (τ m)).det := by
  classical
  haveI := ofAlgebraMapEq (k := k) (K := K)
  let aevalEqPolynomial : Fin Φ.n → Derivation ℚ K K := fun t => (Φ.D t).restrictScalars ℚ
  have hderImpl : ∀ t x, aevalEqPolynomial t x = Φ.D t x := fun _ _ => rfl
  have h := CorollariesLogCotangentCondition.matrixGtDet_2 aevalEqPolynomial
    (fun s D => ∑ l, piFinsetIcc ω lam ξ b β s l * (D (encodeBound ξ b β u₀ l) / encodeBound ξ b β u₀ l)) 1
    (piFinsetIcc ω lam ξ b β) (encodeBound ξ b β u₀) (fun _ _ => by rw [one_mul]) Fin.succ
  simp only [one_pow, one_mul, hderImpl] at h
  rw [← h]
  have hmat : (Matrix.of fun (m t : Fin Φ.n) => ∑ l, piFinsetIcc ω lam ξ b β m.succ l *
      (Φ.D t (encodeBound ξ b β u₀ l) / encodeBound ξ b β u₀ l)) = 1 := by
    ext m t
    rw [Matrix.of_apply, lamIdentity_109 hρ Φ lam hlam hb β hβ u₀ m t, Matrix.one_apply]
  rw [hmat, Matrix.det_one]

theorem lamGtEncodeBound [CharZero k] (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (hlam : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u : K) (i : Fin Φ.n) :
    Φ.D i u / u = ∑ τ : Fin Φ.n → Fin (r + 2),
      (∏ m, piFinsetIcc ω lam ξ b β (if m = i then 0 else m.succ) (τ m)) *
      (Matrix.of fun m t => Φ.D t (encodeBound ξ b β u (τ m)) / encodeBound ξ b β u (τ m)).det := by
  classical
  haveI := ofAlgebraMapEq (k := k) (K := K)
  let aevalEqPolynomial : Fin Φ.n → Derivation ℚ K K := fun t => (Φ.D t).restrictScalars ℚ
  have hderImpl : ∀ t x, aevalEqPolynomial t x = Φ.D t x := fun _ _ => rfl
  have h := CorollariesLogCotangentCondition.matrixGtDet_2 aevalEqPolynomial
    (fun s D => ∑ l, piFinsetIcc ω lam ξ b β s l * (D (encodeBound ξ b β u l) / encodeBound ξ b β u l)) 1
    (piFinsetIcc ω lam ξ b β) (encodeBound ξ b β u) (fun _ _ => by rw [one_mul])
    (fun m => if m = i then 0 else m.succ)
  simp only [one_pow, one_mul, hderImpl] at h
  rw [← h]
  have hmat : (Matrix.of fun (m t : Fin Φ.n) => ∑ l, piFinsetIcc ω lam ξ b β (if m = i then 0 else m.succ) l *
      (Φ.D t (encodeBound ξ b β u l) / encodeBound ξ b β u l)) =
      (1 : Matrix (Fin Φ.n) (Fin Φ.n) K).updateRow i (fun t => Φ.D t u / u) := by
    ext m t
    by_cases hm : m = i
    · subst hm
      rw [Matrix.of_apply, if_pos rfl, lamIdentity_77, Matrix.updateRow_self]
    · rw [Matrix.of_apply, if_neg hm, lamIdentity_109 hρ Φ lam hlam hb β hβ u m t,
        Matrix.updateRow_ne hm, Matrix.one_apply]
  rw [hmat, ← Matrix.transpose_one, Matrix.updateRow_transpose, Matrix.det_transpose, ← Matrix.cramer_apply,
    Matrix.cramer_one]
  rfl

end Corollaries.LogCotangent.UnivConditionCondition
