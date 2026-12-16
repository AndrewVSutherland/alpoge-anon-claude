import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.SubfieldCarrier
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.DepWeight
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.MatrixIsUnit

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

variable {p : ℕ} [Fact p.Prime]
section eqZeroOrEqSucc_4
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem subfieldMemSubmoduleDep_7 (hL : PrimeWittVectorCondition_8) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => explicitBounds_10 N q t + 1} {γ : ℝ}
    (hP : P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 γ) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1) (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P ∈
      submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 γ := by
  have h := depMemSubmoduleDep_4 (fun _ : Fin N => explicitBounds_10 N q t + 1)
      (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
    (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) zero_le_one (fun l j hj => depIffSupport.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (ResidueGeometry.PrimeFieldClosure p) _ (explicitBounds_10 N q t + 1) (Fin (N - 1)) a
          (fun b => (InrCarrier.y b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem oneIdentity_108 {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

theorem grpOverMemSubmodule_8 (hL : PrimeWittVectorCondition_8) (hS : PrimeCharPCondition_32) (hF : PrimeCharPCondition_30)
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finiteIndexInProof_15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => explicitBounds_10 N q t + 1) (γ : ℝ)
    (hdetImpl : (σ i (B (finiteIndexInProof_15 ρ₀)).det).coeff 0 ≠ 0) (hPMemSubmoduleDep_2 : P ∈ submoduleDep_2 p _ (ResidueGeometry.PrimeFieldClosure p) 1 γ)
    (hValueNonneg_24 : 0 ≤ γ)
    (hγ : γ ≤ explicitBounds_27 N q d t) (realInProof_148 : (W : ℝ) = γ * (p : ℝ) ^ explicitBounds_10 N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (z : Pt p (Fin N) S) (x : S),
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1) z P)
    (hcnImpl : (explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t + explicitBounds_8 N q d t ≤ cn ρ₀)
    (hsum : ∑ ρ, cn ρ = eD N q d t * explicitBounds_8 N q d t) :
    (∏ ρ, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.epImpl ρ, i)) ^ cn ρ) *
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                (X (InrCarrier.polynomialMvPolynomial, i)) ^ explicitBounds_8 N q d t *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1) (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P -
      subfieldCarrier_4 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀ cn W a P ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) *
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (explicitBounds_35 N q d t) := by
  classical
  have isPreconnectedInProof_12 : explicitBounds_8 N q d t ≤ cn ρ₀ := by omega
  have hWleImpl : (explicitBounds_10 N q t + 1) * W ≤ p ^ explicitBounds_10 N q t * (cn ρ₀ - explicitBounds_8 N q d t) := by
    have h1 : (W : ℝ) ≤ explicitBounds_27 N q d t * (p : ℝ) ^ explicitBounds_10 N q t := by
      rw [realInProof_148]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have h1Impl : W ≤ explicitBounds_27 N q d t * p ^ explicitBounds_10 N q t := by exact_mod_cast h1
    have h2 : (explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t ≤ cn ρ₀ - explicitBounds_8 N q d t := by omega
    calc (explicitBounds_10 N q t + 1) * W ≤ (explicitBounds_10 N q t + 1) * (explicitBounds_27 N q d t * p ^ explicitBounds_10 N q t) :=
          Nat.mul_le_mul_left _ h1Impl
      _ = p ^ explicitBounds_10 N q t * ((explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t) := by ring
      _ ≤ p ^ explicitBounds_10 N q t * (cn ρ₀ - explicitBounds_8 N q d t) := Nat.mul_le_mul_left _ h2
  have eqnsInProof_3 : grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.epImpl ρ₀, i)) =
      X (elimInr_43 N q d t (InrCarrier.epImpl ρ₀, i)) ^ p ^ explicitBounds_10 N q t := grpOverEqSuccPos_2 _ _
  have hexpImpl : p ^ explicitBounds_10 N q t * cn ρ₀ = (p ^ explicitBounds_10 N q t * (cn ρ₀ - explicitBounds_8 N q d t) - (explicitBounds_10 N q t + 1) * W) +
      (explicitBounds_10 N q t + 1) * W + p ^ explicitBounds_10 N q t * explicitBounds_8 N q d t := by
    rw [Nat.sub_add_cancel hWleImpl, ← Nat.mul_add, Nat.sub_add_cancel isPreconnectedInProof_12]
  have hsplit : (∏ ρ, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
      (X (InrCarrier.epImpl ρ, i)) ^ cn ρ) *
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                (X (InrCarrier.polynomialMvPolynomial, i)) ^ explicitBounds_8 N q d t *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1) (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
          (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.epImpl ρ, i)) ^ cn ρ) *
        X (elimInr_43 N q d t (InrCarrier.epImpl ρ₀, i)) ^ (p ^ explicitBounds_10 N q
            t * (cn ρ₀ - explicitBounds_8 N q d t) - (explicitBounds_10 N q t + 1) * W)) *
      ((grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.epImpl ρ₀, i)) *
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                (X (InrCarrier.polynomialMvPolynomial, i))) ^ explicitBounds_8 N q d t *
      (X (elimInr_43 N q d t (InrCarrier.epImpl ρ₀, i)) ^ ((explicitBounds_10 N q t + 1) * W) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1)
            (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, eqnsInProof_3, ← pow_mul,
        ← pow_mul, hexpImpl,
      pow_add, pow_add]
    ring
  have hchain := elimInrEqSubfield N q d t hF σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀ hdetImpl a P W hWs
  have hQeq := subfieldMemSubmoduleDep_2 hS (subfieldMemSubmoduleDep_4 hL (matrixWittVector_2 p N q d σ B i (finiteIndexInProof_15 ρ₀)) hPMemSubmoduleDep_2)
  have hKBound_4 : ((explicitBounds_10 N q t : ℝ) + 1) * γ ≤ primeWittVector N q d t u := by
    have h1 : (((explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t : ℕ) : ℝ) ≤ primeWittVector N q d t u := by
      exact_mod_cast addBound_398 N q d t u
    push_cast at h1
    nlinarith
  have hClosedBallMembership : ∀ j, ∀ l < explicitBounds_10 N q t + 1, (subfieldCarrier_3 p N q d t i ρ₀ a j).coeff l ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (explicitBounds_10 N q t + 1))) := by
    intro j l hl
    have h := subfieldCarrierCoeff N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [oneIdentity_108] at h
  have hE : ∀ j, ∀ l < explicitBounds_10 N q t + 1, (subfieldCarrier p N q d t i ρ₀ a j).coeff l ∈
      submoduleDep_2 p _ (ResidueGeometry.PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (explicitBounds_10 N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [subfieldCarrier, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [subfieldCarrier, Fin.cases_succ]
      exact depIffSupport_2.2 fun a' ha' =>
        (hL p (ResidueGeometry.PrimeFieldClosure p) _ (explicitBounds_10 N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : InrCarrierCarrier_3 N q d), i)) l hl a' ha').2
  have hZModIdentity_7 : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin (N + 1) => explicitBounds_10 N q t + 1)
      (subfieldCarrier_3 p N q d t i ρ₀ a + subfieldCarrier_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀ a)
        (subfieldInProof_28 p N q d t σ B i (finiteIndexInProof_15 ρ₀) P) - insertRange_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀ a P ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) *
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (1 * (((explicitBounds_10 N q t : ℝ) + 1) * γ)) :=
    supportLtMonomial (subfieldInProof_28 p N q d t σ B i (finiteIndexInProof_15 ρ₀) P) hQeq hKBound_4 zero_le_one
      (subfieldCarrier_3 p N q d t i ρ₀ a) (subfieldCarrier_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀ a)
      (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) (subfieldCarrier p N q d t i ρ₀ a) hClosedBallMembership hE
          (fun _ => rfl)
  have hidImpl : (∏ ρ, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
      (X (InrCarrier.epImpl ρ, i)) ^ cn ρ) *
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                (X (InrCarrier.polynomialMvPolynomial, i)) ^ explicitBounds_8 N q d t *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1) (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P -
      subfieldCarrier_4 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
          (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.epImpl ρ, i)) ^ cn ρ) *
        X (elimInr_43 N q d t (InrCarrier.epImpl ρ₀, i)) ^ (p ^ explicitBounds_10 N q
            t * (cn ρ₀ - explicitBounds_8 N q d t) - (explicitBounds_10 N q t + 1) * W)) *
      ((((grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.epImpl ρ₀, i)) *
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                (X (InrCarrier.polynomialMvPolynomial, i))) ^ explicitBounds_8 N q d t -
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.n' ρ₀, i)) ^
          explicitBounds_8 N q d t)) *
      (X (elimInr_43 N q d t (InrCarrier.epImpl ρ₀, i)) ^ ((explicitBounds_10 N q t + 1) * W) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1)
            (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
          (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.epImpl ρ, i)) ^ cn ρ) *
        X (elimInr_43 N q d t (InrCarrier.epImpl ρ₀, i)) ^ (p ^ explicitBounds_10 N q
            t * (cn ρ₀ - explicitBounds_8 N q d t) - (explicitBounds_10 N q t + 1) * W)) *
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.n' ρ₀, i)) ^
          explicitBounds_8 N q d t) *
      (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin (N + 1) => explicitBounds_10 N q t + 1)
        (subfieldCarrier_3 p N q d t i ρ₀ a + subfieldCarrier_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀ a)
          (subfieldInProof_28 p N q d t σ B i (finiteIndexInProof_15 ρ₀) P) - insertRange_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀ a
              P) := by
    rw [hsplit, subfieldCarrier_4, ← hchain]
    ring
  rw [hidImpl]
  have hk1Impl := powEqAdd_3 realInProof_148 isPreconnectedInProof_12 hWleImpl
  have logNonneg_4 : (∏ ρ ∈ Finset.univ.erase ρ₀, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
      (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.epImpl ρ, i)) ^ cn ρ) *
      X (elimInr_43 N q d t (InrCarrier.epImpl ρ₀, i)) ^ (p ^ explicitBounds_10 N q t * (cn ρ₀ - explicitBounds_8 N q d t) - (explicitBounds_10 N q t + 1) * W) ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (((eD N q d t * explicitBounds_8 N q d t : ℕ) : ℝ) - explicitBounds_8 N q d
              t - ((explicitBounds_10 N q t : ℝ) + 1) * γ) := by
    have h1 := prodMemSubmoduleDep_2 (K := ResidueGeometry.PrimeFieldClosure p) 1 (Finset.univ.erase ρ₀)
      (fun ρ => grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          (X (InrCarrier.epImpl ρ, i)))
      cn (fun _ => 1) (fun ρ _ => grpOverMemSubmoduleDep_6 (explicitBounds_10 N q t) 1 _)
    have h2 := succPosMemSubmoduleDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrier N q d × Fin d)
        (explicitBounds_10 N q t) 1 (InrCarrier.epImpl ρ₀, i)
      (p ^ explicitBounds_10 N q t * (cn ρ₀ - explicitBounds_8 N q d t) - (explicitBounds_10 N q t + 1) * W)
    refine qMemSubmoduleDep_6 (le_of_eq ?_) (mulMemDep h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
        ((eD N q d t * explicitBounds_8 N q d t : ℕ) : ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
          ((eD N q d t * explicitBounds_8 N q d t : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ explicitBounds_10 N q t * (cn ρ₀ - explicitBounds_8 N q d t) - (explicitBounds_10 N q t + 1) * W : ℕ) : ℝ) *
        ((1 : InrCarrier N q d × Fin d → ℝ) (InrCarrier.epImpl ρ₀, i) / (p : ℝ) ^ explicitBounds_10 N q t) =
        (cn ρ₀ : ℝ) - explicitBounds_8 N q d t - ((explicitBounds_10 N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, hk1Impl]
    rw [e1]
    simp only [mul_one, hs]
    try push_cast
    try ring
  have hValuedStrictBound := addBound_419 N q d t
  have hArithmeticRothIdentity : (explicitBounds_8 N q d t : ℝ) * (eD N q d t + 1) + explicitBounds_27 N q d t + 1 ≤ explicitBounds_35 N q d t := by
    exact_mod_cast hValuedStrictBound
  have coefficientNormInProof : (1 : ℝ) ≤ explicitBounds_8 N q d t := by
    have := addBound_299 N q d t
    have h4 : 1 ≤ explicitBounds_8 N q d t := by omega
    exact_mod_cast h4
  have hIndepGt_2 : ((eD N q d t * explicitBounds_8 N q d t : ℕ) : ℝ) = (eD N q d t : ℝ) * explicitBounds_8 N q d t := by
    push_cast; ring
  refine add_mem ?_ ?_
  · have hx : grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.epImpl ρ₀, i)) *
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.polynomialMvPolynomial, i)) ∈
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 2 := by
      have h := mulMemDep (grpOverMemSubmoduleDep_6 (p := p) (K := ResidueGeometry.PrimeFieldClosure p)
          (ι := InrCarrier N q d × Fin d) (explicitBounds_10 N q t) 1 (InrCarrier.epImpl ρ₀, i))
        (grpOverMemSubmoduleDep_6 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrier N q d × Fin d) (explicitBounds_10 N q t) 1
            (InrCarrier.polynomialMvPolynomial, i))
      refine qMemSubmoduleDep_6 (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy : grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.n' ρ₀, i)) ∈
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 2 :=
      qMemSubmoduleDep_6 (by simp only [Pi.one_apply]; norm_num)
          (grpOverMemSubmoduleDep_6 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrier N q d × Fin d)
              (explicitBounds_10 N q t) 1 _)
    have hEImpl : X (elimInr_43 N q d t (InrCarrier.epImpl ρ₀, i)) ^ ((explicitBounds_10 N q t + 1) * W) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1) (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P ∈
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (((explicitBounds_10 N q t : ℝ) + 1) * γ + γ) := by
      refine qMemSubmoduleDep_6 (le_of_eq ?_) (mulMemDep
          (succPosMemSubmoduleDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrier N q d × Fin d) (explicitBounds_10 N q t) 1
        (InrCarrier.epImpl ρ₀, i) ((explicitBounds_10 N q t + 1) * W)) (subfieldMemSubmoduleDep_7 N q d t hL i a
            (pMemSubmoduleDep hPMemSubmoduleDep_2)))
      have hp : (p : ℝ) ^ explicitBounds_10 N q t ≠ 0 := pow_ne_zero _
          (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, realInProof_148]
      push_cast
      field_simp
    have hrel : grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.epImpl ρ₀, i)) *
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.polynomialMvPolynomial, i)) -
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.n' ρ₀, i)) ∈
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (grpOverMemSubmodule N q d t u σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀)
    have h := mulMemSubmoduleDep_2 (powMemSubmoduleDep_2 (by norm_num) hx hy hEImpl hrel
        (explicitBounds_8 N q d t)) logNonneg_4
    refine pMemDep ?_ h
    nlinarith [hIndepGt_2, hArithmeticRothIdentity, hγ, coefficientNormInProof]
  · have hSubfieldIdentity_19 := powMemDep (grpOverMemSubmoduleDep_6 (p := p) (K := ResidueGeometry.PrimeFieldClosure p)
        (ι := InrCarrier N q d × Fin d) (explicitBounds_10 N q t) 1 (InrCarrier.n' ρ₀, i)) (explicitBounds_8 N q d t)
    have h := mulMemSubmoduleDep_2 hZModIdentity_7 (mulMemDep logNonneg_4 hSubfieldIdentity_19)
    refine pMemDep ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [hIndepGt_2, hArithmeticRothIdentity, hγ, coefficientNormInProof]
end eqZeroOrEqSucc_4

section main

theorem submoduleDepMembership_8 {m N : ℕ} {P' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ submoduleDep_2 p _ (ResidueGeometry.PrimeFieldClosure p) 1 D)
    (hfr : ∀ k, P' ∈ submoduleDep_3 p _ (ResidueGeometry.PrimeFieldClosure p) (valuationLtOne_2 {k}) L) (hD : D ≤ N * L + S0)
    (hc1 : ∀ k, c k ≤ 1) :
    P' ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine depIffSupport.2 fun b hb => ?_
  have hd : ∀ k, L ≤ asIdealEqP p (valuationLtOne_2 {k}) b := fun k => depIffSupport_3.1 (hfr k) b hb
  have hSumIdentity_18 : ∑ k, asIdealEqP p (valuationLtOne_2 {k}) b = D := by
    rw [← depIffSupport_2.1 hP' b hb, sumIdentity_63 1 b]
    simp
  rw [sumIdentity_63]
  have hk : ∀ k, (w + c k) * asIdealEqP p (valuationLtOne_2 {k}) b ≤
      w * asIdealEqP p (valuationLtOne_2 {k}) b + (c k * L + (asIdealEqP p (valuationLtOne_2 {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSumIdentity_18, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib,
    hSumIdentity_18, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem hhSubmodule (hL : PrimeWittVectorCondition_8) (hS : PrimeCharPCondition_32) (hR : PrimeWittVectorCondition_9)
    (hT : PrimeSubmoduleDepCondition)
    (hF : PrimeCharPCondition_30) : PrimeWittVectorCondition_38 := by
  intro N q d t u hN hd p _ hpk R _ σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hdetImpl c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, subfieldInProof_10, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, realInProof_148, hWs⟩ := hT p (ResidueGeometry.PrimeFieldClosure p) N (explicitBounds_10 N q t) P γ hP
  have realInProof_148 := realInProof_148 hP0
  have hValueNonneg_24 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← depIffSupport_2.1 hP b hb]
    exact degreeNonneg (fun _ => zero_le_one) b
  have hcnt : ∀ f : Fin (eD N q d t * explicitBounds_8 N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card = eD N q d t * explicitBounds_8 N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have hKeysEqBy : ∀ f : Fin (eD N q d t * explicitBounds_8 N q d t) → Fin d, ∃ ρ,
      (explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t + explicitBounds_8 N q d t ≤ (Finset.univ.filter fun k => f k = ρ).card := by
    intro f
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ eqZeroOrEqSucc_2 : Fin d, ((explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t + explicitBounds_8 N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [hcnt f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mulEqAdd_43] at h1
    exact lt_irrefl _ h1
  choose ρ₀ hOneBound_25 using hKeysEqBy
  have he1 := oneBound_176 N q t hd
  have heR : (0 : ℝ) < eD N q d t := by exact_mod_cast he1
  have hcoordEach_2 : (4 : ℝ) + 4 * d * N ≤ explicitBounds_8 N q d t := by exact_mod_cast addBound_299 N q d t
  have hValuedStrictBound := addBound_419 N q d t
  have hArithmeticRothIdentity : (explicitBounds_8 N q d t : ℝ) * (eD N q d t + 1) + explicitBounds_27 N q d t + 1 ≤ explicitBounds_35 N q d t := by
    exact_mod_cast hValuedStrictBound
  have hCardIdentity_18 : γ ≤ explicitBounds_27 N q d t := hγ
  have hAddIdentity_84 : (explicitBounds_27 N q d t : ℝ) = N * (kappa9 N q t + kappa8 N q) * explicitBounds_8 N q d t := by
    unfold explicitBounds_27; push_cast; ring
  refine ⟨∑ f, subfieldCarrier_4 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have hlowImpl := insertRangeMemSubmoduleDep N q d t hL hR σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i (ρ₀ f) a P 1 1 (fun _ => 1) 2 1 1
      (((explicitBounds_10 N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num)
          (by norm_num)
      (by norm_num) (fun l => by rw [oneIdentity_108]; simp) (by norm_num)
      (by rw [oneIdentity_108]; exact pMemSubmoduleDep
            (subfieldMemSubmoduleDep_2 hS (subfieldMemSubmoduleDep_4 hL _ hP)))
    have h := subfieldCarrierMemSubmoduleDep N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _
        (fun _ => rfl) rfl hlowImpl (hcnt f)
    refine qMemSubmoduleDep_6 ?_ h
    have isPreconnectedInProof_12 : explicitBounds_8 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := hOneBound_25 f; omega
    have hWleImpl : (explicitBounds_10 N q t + 1) * W ≤ p ^ explicitBounds_10 N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - explicitBounds_8 N q d t) := by
      have h1 : (W : ℝ) ≤ explicitBounds_27 N q d t * (p : ℝ) ^ explicitBounds_10 N q t := by
        rw [realInProof_148]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h1Impl : W ≤ explicitBounds_27 N q d t * p ^ explicitBounds_10 N q t := by exact_mod_cast h1
      have h2 : (explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - explicitBounds_8 N q d t := by
        have := hOneBound_25 f; omega
      calc (explicitBounds_10 N q t + 1) * W ≤ (explicitBounds_10 N q t + 1) * (explicitBounds_27 N q d t * p ^ explicitBounds_10 N q t) :=
            Nat.mul_le_mul_left _ h1Impl
        _ = p ^ explicitBounds_10 N q t * ((explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hk1Impl := powEqAdd_3 realInProof_148 isPreconnectedInProof_12 hWleImpl
    have e1 : ((p ^ explicitBounds_10 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - explicitBounds_8 N q d t) - (explicitBounds_10 N
        q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ explicitBounds_10 N q t) = ((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - explicitBounds_8
            N q d t -
          ((explicitBounds_10 N q t : ℝ) + 1) * γ := by rw [mul_one_div, hk1Impl]
    rw [e1]
    push_cast
    nlinarith [hArithmeticRothIdentity, hCardIdentity_18, hValueNonneg_24]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((kappa11 N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (eD N q d t : ℝ)) with ht0Impl
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ kappa11 N q d t := by unfold kappa11; omega
      rw [hA]; exact_mod_cast h
    have hMulEqFieldSimp_8 : t0 * eD N q d t = 1 / 2 := by rw [ht0Impl]; field_simp
    have hEqZeroOrEqSucc : 0 < t0 := by rw [ht0Impl]; positivity
    set basisDim : ℝ := ((explicitBounds_10 N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((kappa9 N q t : ℝ) * explicitBounds_8 N q d t * ∑ k, c (ρ₀ f) k + N * kappa8 N q * explicitBounds_8 N q d t) with hIsCoprimeEqOfMulLeftRight
    have hP' := subfieldMemSubmoduleDep_4 hL (matrixWittVector_2 p N q d σ B i (finiteIndexInProof_15 (ρ₀ f))) hP
    have hAevalEqZero_2 : subfieldInProof_28 p N q d t σ B i (finiteIndexInProof_15 (ρ₀ f)) P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p)
        (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) basisDim := by
      refine subfieldMemSubmoduleDep_3 hS _ ?_
      have hw : (fun k : Fin N => (explicitBounds_10 N q t :
          ℝ) * (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
          Fin (N + 1) → ℝ) 0 + (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
              Fin (N + 1) → ℝ) k.succ) =
          fun k => ((explicitBounds_10 N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := submoduleDepMembership_8 (w := ((explicitBounds_10 N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (kappa9 N q t : ℝ) * explicitBounds_8 N q d t) (S0 := N * kappa8 N q * explicitBounds_8 N q d t)
        (fun k => by have := hfr (finiteIndexInProof_15 (ρ₀ f)) k; push_cast at this; exact this)
        (by rw [hAddIdentity_84] at hCardIdentity_18; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine qMemSubmoduleDep_6 (le_of_eq ?_) h
      rw [hIsCoprimeEqOfMulLeftRight]
      try ring
    have hlowImpl := insertRangeMemSubmoduleDep N q d t hL hR σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i (ρ₀ f) a P
      (fun x => inlInr_25 N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0)
          (2 * A + t0 + 2) 2
      (2 * A + t0 - 2 * d * N) basisDim rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith
              [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) hAevalEqZero_2
    have h := subfieldCarrierMemSubmoduleDep N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i (ρ₀ f) _ W a P
        (fun x => inlInr_25 N q d t c h' x.1)
      (2 * A + t0) (3 * A - ((kappa9 N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * kappa8 N q) + t0) _
          (fun _ => rfl) rfl hlowImpl (hcnt f)
    refine qMemSubmoduleDep_6 ?_ h
    rw [addIdentity_525 N q t u hd h']
    have isPreconnectedInProof_12 : explicitBounds_8 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := hOneBound_25 f; omega
    have hWleImpl : (explicitBounds_10 N q t + 1) * W ≤ p ^ explicitBounds_10 N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - explicitBounds_8 N q d t) := by
      have h1 : (W : ℝ) ≤ explicitBounds_27 N q d t * (p : ℝ) ^ explicitBounds_10 N q t := by
        rw [realInProof_148]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h1Impl : W ≤ explicitBounds_27 N q d t * p ^ explicitBounds_10 N q t := by exact_mod_cast h1
      have h2 : (explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - explicitBounds_8 N q d t := by
        have := hOneBound_25 f; omega
      calc (explicitBounds_10 N q t + 1) * W ≤ (explicitBounds_10 N q t + 1) * (explicitBounds_27 N q d t * p ^ explicitBounds_10 N q t) :=
            Nat.mul_le_mul_left _ h1Impl
        _ = p ^ explicitBounds_10 N q t * ((explicitBounds_10 N q t + 1) * explicitBounds_27 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hk1Impl := powEqAdd_3 realInProof_148 isPreconnectedInProof_12 hWleImpl
    have e1 : ((p ^ explicitBounds_10 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - explicitBounds_8 N q d t) - (explicitBounds_10 N
        q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ explicitBounds_10 N q t) =
            (((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - explicitBounds_8 N q d t -
          ((explicitBounds_10 N q t : ℝ) + 1) * γ) * (2 * A + t0) := by rw [← hk1Impl]; ring
    rw [e1, hIsCoprimeEqOfMulLeftRight, ← hA]
    push_cast
    have hIndepGt_2 : (eD N q d t : ℝ) * explicitBounds_8 N q d t * t0 = explicitBounds_8 N q d t / 2 := by
      rw [mul_comm (eD N q d t : ℝ), mul_assoc, mul_comm (eD N q d t : ℝ) t0, hMulEqFieldSimp_8]; ring
    linarith [hIndepGt_2, hcoordEach_2]
  · have hZImpl : (∑ ρ, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.epImpl ρ, i))) ^ (eD N q d t * explicitBounds_8 N q d t) =
        ∑ f : Fin (eD N q d t * explicitBounds_8 N q d t) → Fin d, ∏ ρ,
            grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
          (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.epImpl ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have hidImpl : subfieldInProof_10 p N q d t (explicitBounds_10 N q t + 1) i a P - ∑ f,
        subfieldCarrier_4 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i (ρ₀ f)
        (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (X (InrCarrier.maxLeRange, i)) ^ explicitBounds_8 N q d t -
          ((∑ ρ, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
              (X (InrCarrier.epImpl ρ, i))) ^
            eD N q d t * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
              (X (InrCarrier.polynomialMvPolynomial, i))) ^ explicitBounds_8 N q d t) *
          ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1)
              (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P +
        ∑ f : Fin (eD N q d t * explicitBounds_8 N q d t) → Fin d,
          ((∏ ρ, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (X (InrCarrier.epImpl ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card) *
            grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.polynomialMvPolynomial, i)) ^
              explicitBounds_8 N q d t *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1)
                (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P -
          subfieldCarrier_4 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i (ρ₀ f)
              (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hZImpl, subfieldInProof_10, mul_pow, ← pow_mul]
      ring
    rw [hidImpl]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ =>
        grpOverMemSubmodule_8 N q d t u hL hS hF σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i
      (ρ₀ f) _ W a P γ (hdetImpl i (finiteIndexInProof_15 (ρ₀ f))) hP hValueNonneg_24 hγ realInProof_148 hWs (hOneBound_25 f) (hcnt f))
    have hx : grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.maxLeRange, i)) ∈
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 ((eD N q d t : ℝ) + 1) :=
      qMemSubmoduleDep_6 (by simp only [Pi.one_apply]; linarith)
          (grpOverMemSubmoduleDep_6 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrier N q d × Fin d)
              (explicitBounds_10 N q t) 1 _)
    have hs : ∑ ρ, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.epImpl ρ, i)) ∈
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 1 := Submodule.sum_mem _ fun ρ _ =>
      qMemSubmoduleDep_6 (by simp only [Pi.one_apply]; rfl)
          (grpOverMemSubmoduleDep_6 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrier N q d × Fin d)
              (explicitBounds_10 N q t) 1 _)
    have hy : (∑ ρ, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.epImpl ρ, i))) ^ eD N q d t *
          grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.polynomialMvPolynomial, i)) ∈
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 ((eD N q d t : ℝ) + 1) :=
      qMemSubmoduleDep_6 (by simp only [Pi.one_apply, mul_one]; rfl)
        (mulMemDep (powMemDep hs (eD N q d t)) (grpOverMemSubmoduleDep_6 (p := p) (K := ResidueGeometry.PrimeFieldClosure p)
            (ι := InrCarrier N q d × Fin d) (explicitBounds_10 N q t) 1 (InrCarrier.polynomialMvPolynomial, i)))
    have h := powMemSubmoduleDep_2 (by positivity) hx hy
        (subfieldMemSubmoduleDep_7 N q d t hL i a (pMemSubmoduleDep hP))
      (grpOverMemSubmodule_2 N q d t u σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i) (explicitBounds_8 N q d t)
    refine pMemDep ?_ h
    nlinarith [hArithmeticRothIdentity, hCardIdentity_18, hValueNonneg_24]
end main

theorem hhSubmoduleRangeDsimp_2 : PrimeWittVectorCondition_38 :=
  hhSubmodule rangeDsimp keySucc keyInProof_2 keySupport_2
      matrixIsUnit


end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
