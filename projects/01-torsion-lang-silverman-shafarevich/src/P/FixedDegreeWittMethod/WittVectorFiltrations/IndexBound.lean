import P.FixedDegreeWittMethod.WittVectorFiltrations.ErwWittVector
import P.FixedDegreeWittMethod.WittVectorFiltrations.Specialise

noncomputable section
namespace Arithmetic.FixedDegree.MapCoeffCoeffXTheory
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

private def submoduleInProof_277 (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section wittVector_128
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem submoduleUnfold (p m : ℕ) (μ : Type) :
    SubmoduleMonoMonotoneErwData (mvPolynomialInProof_29 (μ := μ) p m (submoduleInProof_277 K S)) := by
  apply mvPolynomialInProof_188
  · intro U a b hab
    unfold submoduleInProof_277
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [submoduleInProof_277]
  · intro a b U U'
    unfold submoduleInProof_277
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem fMemSubmodule_9 {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : idealMvPowerSeries S fun _ : μ => m + 1) : f ∈ mvPolynomialInProof_29 p m (submoduleInProof_277 K S) n := by
  refine fun d => ?_
  unfold submoduleInProof_277
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem finsuppNonneg_2 {p m : ℕ} {μ : Type} {n : ℤ} {f : idealMvPowerSeries S fun _ : μ => m + 1}
    (hf : f ∈ mvPolynomialInProof_29 p m (submoduleInProof_277 K S) n) {d : ProjectiveVarietiesCondition fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : elimInr fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold submoduleInProof_277 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem addMemSubmodule_5 {p m : ℕ} {μ : Type} (w : elimInr fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : idealMvPowerSeries S fun _ : μ => m + 1) ∈ mvPolynomialInProof_29 p m (submoduleInProof_277 K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold submoduleInProof_277
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end wittVector_128

private theorem finsuppEqIndex_3 {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    Finsupp.weight (fun w : elimInr fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, mapDomainEqDegree p I a : ℕ) : ℤ) := by
  simp only [index, mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem mulEqIndex {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : elimInr fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, mapDomainEqDegree p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem indexBound [DecidableEq σ] [DecidableEq ν] (hSub : PhaseSurjectiveSurjectivePhaseData) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1)
    (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) (d : ProjectiveVarietiesCondition fun _ : ν × A => m + 1)
    (h : ((ev (idealMvPowerSeries S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (elimWittVector_2 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, mapDomainEqDegree p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, mapDomainEqDegree p I a +
      Finsupp.weight (fun q : elimInr fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (idealMvPowerSeries S fun _ : ν × A => m + 1) := mvPolynomialInProof_29 p m (submoduleInProof_277 K S)
  have hΦ : SubmoduleMonoMonotoneErwData Φ := submoduleUnfold p m (ν × A)
  let ω : (elimInr fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (idealMvPowerSeries S fun _ : ν × A => m + 1),
      submoduleCompletion p m Φ ω 0 (WittVector.map (C : _ →+* ArithmeticFixedDegreeCarrier_3 m S ν κ A) s) := fun s =>
    submoduleCompletion.algebraMapIdentity_31 s fun j _ => fMemSubmodule_9 (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, submoduleCompletion p m Φ ω 0 (WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (idealMvPowerSeries S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, submoduleCompletion p m Φ ω 0 (WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (idealMvPowerSeries S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hSubmoduleCompletionEqBy : ∀ a ∈ A, submoduleCompletion p m Φ ω Γ (aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine submoduleCompletion.aevalIdentity hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have hSubmoduleCompletionEqBy_2 : ∀ a ∉ A, submoduleCompletion p m Φ ω (Γ + 1) (aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine submoduleCompletion.aevalIdentity hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have eReal_12 : ∀ a, submoduleCompletion p m Φ ω Γ (aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact hSubmoduleCompletionEqBy a ha
    · exact submoduleCompletion.mono hΦ (by omega) (hSubmoduleCompletionEqBy_2 a ha)
  have hClosedBallCons : ∀ l, submoduleCompletion p m Φ ω Γ (wittVector_51 v A l) := by
    intro l
    refine submoduleCompletion.mprInProof hSub hΦ _ _ fun a _ => ?_
    exact submoduleCompletion.mono hΦ (by omega) (submoduleCompletion.mul hSub hΦ (hS (v l a)) (eReal_12 a))
  have hx : ∀ l, submoduleCompletion p m Φ ω 0 (WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (x l)) := fun l => hS _
  have hSubmoduleCompletionWitt : ∀ q, submoduleCompletion p m Φ ω 1 (WittVector.map (C : _ →+* ArithmeticFixedDegreeCarrier_3 m S ν κ A)
      (wittVector_49 (m := m) ρ x v A q)) := by
    intro q
    refine submoduleCompletion.algebraMapIdentity_31 _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [wittVector_49, WittVector.coeff_mk, dif_pos hj']
    refine addMemSubmodule_5 _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have hEvalGtElim : ∀ l, submoduleCompletion p m Φ ω (γ l) (elimWittVector_2 ρ x v A l) := by
    rintro (s | i)
    · exact hClosedBallCons (.inl s)
    · have hT := (submoduleCompletion.aevalIdentity_10 hSub hΦ (WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (x l)) (wittVector_51 v A) hK hx
        (Int.natCast_nonneg Γ) hClosedBallCons (ρ i)).2
      show submoduleCompletion p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (submoduleCompletion.add hSub hΦ (submoduleCompletion.add hSub hΦ (submoduleCompletion.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine submoduleCompletion.mprInProof hSub hΦ _ _ fun a ha => ?_
        have h0 : submoduleCompletion p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (v l a)) :=
          submoduleCompletion.mprInProof hSub hΦ _ _ fun l _ =>
            submoduleCompletion.mono hΦ (by omega) (submoduleCompletion.mul hSub hΦ (submoduleCompletion.eval hSub hΦ _ _ hK hx _) (hS _))
        exact submoduleCompletion.mono hΦ (by omega) (submoduleCompletion.mul hSub hΦ h0 (hSubmoduleCompletionEqBy_2 a (Finset.mem_compl.1 ha)))
      · refine submoduleCompletion.mprInProof hSub hΦ _ _ fun a _ => ?_
        exact submoduleCompletion.mono hΦ (by omega) (submoduleCompletion.mul hSub hΦ (hSubmoduleCompletionWitt (i, a)) (hSubmoduleCompletionEqBy a a.2))
  have hM := submoduleCompletion.monomialMemFinsupp hSub hΦ γ (elimWittVector_2 ρ x v A) hEvalGtElim I' I
  have h0 := finsuppNonneg_2 hM h
  rw [finsuppEqIndex_3 hΓ A I, mulEqIndex hΓ I'] at h0
  omega

end Arithmetic.FixedDegree.MapCoeffCoeffXTheory
