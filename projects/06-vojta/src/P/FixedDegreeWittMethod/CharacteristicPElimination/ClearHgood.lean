module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PNeTotalDegree
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharPCondition
public import P.AbcPolynomialMethod.DerivativeIdealElimination.DepSingleLeSum2

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
namespace LiftFacCondition
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.WittTaylorExpansion Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory Arithmetic.V.WittTaylorExpansion.Affine
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.WittVectorMethod.CharPElimination (PrimeCharPCondition_46)
open Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl (maxInProof_25 depSingleLeSum_2)

theorem mvPolynomialNeTotalDegree_4 {s n k κ : ℕ} (clear : PrimeCharPCondition_8) (hn : 0 < n)
    (hκ : PrimeCharPCondition_46 ((s + 1) * (n - 1)) (n * k) κ) (p : ℕ) [Fact p.Prime] (hp : κ + 2 * (s + 1) * n < p) (K : Type)
    [Field K] [CharP K p] [Infinite K] (Q : MatrixCoeffCarrier K n (Fin s)) (hAevalGtElim : Q ≠ 0) (realInProof_53 : Q ∈ submoduleDep p _ K 1 k) :
    ∃ (m : ℕ) (J : Fin m → ProjectiveVarietiesCondition fun _ : Fin s => n) (A : Fin m → MatrixCoeffCarrier K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ κ + 2 * (s + 1) * n ∧ grpOver p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, asIdealEqP p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ submoduleDep p _ K 1 (κ + 2 * (s + 1) * n : ℕ) := by
  classical
  obtain ⟨Qs, hClear, hclImpl⟩ := clear p K (Fin s) n k Q hn realInProof_53
  have algebraMapInProof_167 : ev K _ (elimAevalIdentity p K s n) Qs = Q := by
    have h1 := hclImpl (MatrixCoeffCarrier K n (Fin s)) 1 (aevalIdentity p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, depEqQ] at h1
    exact h1
  have hQsNeMapZero : Qs ≠ 0 := fun h => hAevalGtElim (by rw [← algebraMapInProof_167, h, map_zero])
  obtain ⟨h, δ, listHeightLog, hhom, hMulBound_30, valuationSubringInProof_116⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) hQsNeMapZero hClear le_rfl
  have hspanImpl := rMemSubmodule hClear (grpOverMemSubmoduleDep (fun _ => hn) hhom) valuationSubringInProof_116
  obtain ⟨T, hT⟩ : ∃ T : Set (MatrixCoeffCarrier K n (Fin s)), T = {x | ∃ J : ProjectiveVarietiesCondition fun _ : Fin s => n,
      asIdealEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : ProjectiveVarietiesCondition fun _ : Option (Fin s) => n, asIdealEqP p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ submoduleDep p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (elimAevalIdentity p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : asIdealEqP p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := finsuppLePow (p := p) hn hI'
    obtain ⟨t, c, hexpImpl, hc⟩ := finsuppBound_4 (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) hclImpl I (by push_cast at hw ⊢; linarith)
    rw [map_mul, hexpImpl, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : c J = 0
    · rw [hcJ, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J hcJ
    have hA' : A ∈ submoduleDep p _ K 1 (κ : ℝ) := depIffSupport.2 fun a ha => (depIffSupport.1 hA a ha).trans (by exact_mod_cast hMulBound_30)
    have h1 : c J ∈ submoduleDep p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := fMemSubmoduleDep hn hcF (hJI.trans hw)
    have h2 := mulMemDep h1 (submoduleDepMembership_5 hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (cBound_3 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (elimAevalIdentity p K s n) A, depIffSupport.2 fun a ha => (depIffSupport.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (elimAevalIdentity p K s n) (grpOver p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (elimAevalIdentity p K s n)).toLinearMap)).2 ?_ hspanImpl
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [grpOverIdentity_9 hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : ProjectiveVarietiesCondition fun _ : Fin s => n, asIdealEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : MatrixCoeffCarrier K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J hJImpl A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, pNeTotalDegree K s h, aevalNeZero_7 hhom listHeightLog,
    (totalDegreeBound_7 hhom).trans (hMulBound_30.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hJImpl i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

variable {G : ℕ → ℕ}

theorem idealLeValuationBound (hG : ValuationCondition G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem bLePow (hG : ValuationCondition G) (d b : ℕ) : b ≤ G^[d] b := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have := idealLeValuationBound hG (G^[d] b)
    nlinarith

theorem powBoundInProof_6 (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + i := ⟨j - i, by omega⟩
  rw [Function.iterate_add_apply]
  exact bLePow hG d _

theorem maxLePow_18 (hG : ValuationCondition G) (S N : ℕ) : maxInProof_25 S N ≤ G^[S] N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    have hN : (N + 1) * N ≤ G N := by
      have := idealLeValuationBound hG N
      nlinarith
    show max N (maxInProof_25 S ((N + 1) * N)) ≤ G^[S + 1] N
    rw [Function.iterate_succ_apply]
    exact max_le ((bLePow hG (S + 1) N).trans_eq (Function.iterate_succ_apply G S N))
      ((ih _).trans (hG.1.iterate S hN))

theorem maxLeJump (hG : ValuationCondition G) (s n k : ℕ) :
    maxInProof_25 ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n ≤ jump G (s + n + k) := by
  set b := s + n + k with hb
  set S := (s + 1) * (n - 1) with hS
  have hBaseMembership := idealLeValuationBound hG b
  have hnk : n * k ≤ G b := by
    have : n * k ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hx : maxInProof_25 S (n * k) ≤ G^[S + 2] b := by
    refine (maxLePow_18 hG S _).trans ((hG.1.iterate S hnk).trans ?_)
    rw [← Function.iterate_succ_apply]
    exact powBoundInProof_6 hG (by omega) b
  have hy : 2 * (s + 1) * n ≤ G^[S + 2] b := by
    have h1 : 2 * (s + 1) * n ≤ 2 * G b := by
      have : (s + 1) * n ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have h2 := idealLeValuationBound hG (G b)
    have h3 : G (G b) ≤ G^[S + 2] b := powBoundInProof_6 hG (i := 2) (by omega) b
    exact (h1.trans (by nlinarith)).trans h3
  have hsum : maxInProof_25 S (n * k) + 2 * (s + 1) * n ≤ G^[S + 3] b := by
    have h2 := idealLeValuationBound hG (G^[S + 2] b)
    rw [Function.iterate_succ_apply']
    nlinarith
  have frameInProof_2 : S + 3 ≤ G^[99] b := by
    have : S ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
    refine le_trans ?_ (powBoundInProof_6 hG (i := 1) (by omega) b)
    show S + 3 ≤ G b
    nlinarith
  exact hsum.trans (powBoundInProof_6 hG frameInProof_2 b)

end LiftFacCondition

open LiftFacCondition in
theorem clearHgood : LiftFacCondition := by
  intro clear G G' hJImpl s n k hn
  refine ⟨Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.maxInProof_25 ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n,
    (maxLeJump hJImpl.1 s n k).trans (hJImpl.2 _), ?_⟩
  intro p _ hp K _ _ _ Q hAevalGtElim realInProof_53
  exact mvPolynomialNeTotalDegree_4 clear hn (fun p _ hp' => Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.depSingleLeSum_2 _ _ p hp') p hp K Q hAevalGtElim realInProof_53

end Arithmetic.V.EffectiveForm.ModelProximityRelations
