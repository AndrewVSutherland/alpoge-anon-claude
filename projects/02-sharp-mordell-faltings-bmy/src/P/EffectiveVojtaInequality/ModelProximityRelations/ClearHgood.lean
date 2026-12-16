module

public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PNeTotalDegree
public import P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory Arithmetic.V.WittTaylorExpansion.Affine
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

section elimination
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
private theorem depIdentity_4 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWeightTheory.numberFieldEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWeightTheory.aevalIdentityEqZero (p := p) (FinsuppWeightTheory.numberFieldEqOne h0 l)]
  rfl

private theorem hNeIsHomogeneous_3 [Finite ι] (h1 : ∀ l, dep l = 1) {Q : idealMvPowerSeries K dep} {γ : ℝ}
    (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDep_2 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      grpOver p dep K h = Q := by
  have := Fintype.ofFinite ι
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWeightTheory.supportIdentity_3 (depIdentity_4 (p := p) h0) (R := Q) fun b _ =>
    FinsuppWeightTheory.neZeroLeLog (fun l l' hl => congrArg (fun w : elimInr dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl
        (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hNeInProof : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdegImpl : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← FinsuppWeightTheory.depFinsupp (p := p) h0]
    exact depIffSupport_2.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hNeInProof
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hNeInProof, fun b hb => ?_, hdegImpl a ha, hh⟩
  exact_mod_cast (hdegImpl b (mem_support_iff.2 hb)).trans (hdegImpl a ha).symm

private theorem submoduleDepDistinct_3 [Finite ι] [DecidableEq ι] [CharP K p] [Infinite K] {l : ι}
    (hl : 2 ≤ dep l) {Q : idealMvPowerSeries K dep} {γ : ℝ} {N : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDep_2 p dep K 1 γ)
    (hN : γ ≤ N) (hp : N < p) :
    ∃ (Q' : idealMvPowerSeries K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleDep_2 p _ K 1 γ' ∧
      γ' ≤ ((N + 1) * N : ℕ) ∧ depInProof_49 p dep _ K Q' ∈ idealDep p 2 Q := by
  have := Fintype.ofFinite ι
  let y : elimInr dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hSymplecticGroupMembership, hle₁, hPowBound_73, hs₁⟩ :=
    depDistinct hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := submoduleDepDistinct hy hy0 hQ₁ hSymplecticGroupMembership hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := FinsuppWeightTheory.valueNonneg_67 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact idealDepBound_2 hPowBound_73 hD'

end elimination

private theorem hNeIsHomogeneous_5 (S N : ℕ) (p : ℕ) [Fact p.Prime] (hp : (N + 1) ^ 2 ^ S < p)
    (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] (dep : ι → ℕ)
    (Q : idealMvPowerSeries K dep) (γ : ℝ) (h0 : ∀ l, 1 ≤ dep l) (hS : ∑ l, (dep l - 1) ≤ S) (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleDep_2 p dep K 1 γ) (hN : γ ≤ N) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ (N + 1) ^ 2 ^ S ∧
      grpOver p dep K h ∈ idealDep p (2 * S) Q := by
  classical
  induction S generalizing N dep Q γ with
  | zero =>
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomogeneous_3 h1 hQ hγ
    refine ⟨h, δ, hh, hδ, ?_, FinsuppWeightTheory.qMemIdealDep (by positivity) _⟩
    have : δ ≤ N := Nat.cast_le.1 (hLe_74.trans_le hN)
    simp only [pow_zero, pow_one]
    omega
  | succ S ih =>
    have hNle : N + 1 ≤ (N + 1) ^ 2 ^ (S + 1) := Nat.le_self_pow (by positivity) _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomogeneous_3 h1 hQ hγ
      have : δ ≤ N := Nat.cast_le.1 (hLe_74.trans_le hN)
      exact ⟨h, δ, hh, hδ, by omega, FinsuppWeightTheory.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Impl : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := submoduleDepDistinct_3 hl2Impl hQ hγ hN (by omega)
    obtain ⟨hle, h0Impl, hS'⟩ := FinsuppWeightTheory.updateLeS h0 hl2Impl hS
    have hstepImpl : ((N + 1) * N + 1) ^ 2 ^ S ≤ (N + 1) ^ 2 ^ (S + 1) := by
      rw [pow_succ', pow_mul]
      exact Nat.pow_le_pow_left (by rw [sq]; nlinarith [Nat.zero_le N]) _
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ :=
      ih ((N + 1) * N) (hstepImpl.trans_lt hp) _ Q' γ' h0Impl hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, hMulBound_30.trans hstepImpl, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Impl h, h2]
    exact idealDepBound_2 hD (depMemIdealDep hle hb)

private theorem powLeJump_6 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : G^[3] b ≤ jump G b := by
  have hidImpl : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 x
    change x ≤ G x
    omega
  have hmono := Function.monotone_iterate_of_id_le hidImpl
  refine hmono ?_ b
  have h1 : G^[1] b ≤ G^[99] b := hmono (by norm_num) b
  have h2 : 2 ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 := hG.2 b
  simp only [Function.iterate_one] at h1
  omega

private theorem mulLeFactorial {G : ℕ → ℕ} (hG : ValuationCondition G) (s n k : ℕ) :
    (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) + 2 * (s + 1) * n ≤ G^[3] (s + n + k) := by
  set b := s + n + k
  set y := G b
  set z := G y
  have hy : (b + 2) ^ (b + 2) ≤ y := hG.2 b
  have hz : (y + 2) ^ (y + 2) ≤ z := hG.2 y
  have hw : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have hb2 : (b + 2) ^ 2 ≤ y := (Nat.pow_le_pow_right (by omega) (by omega)).trans hy
  have hyz : 2 ^ y ≤ z := (Nat.pow_le_pow_left (by omega) _).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hz)
  have hy2 : (y + 2) ^ 2 ≤ z := (Nat.pow_le_pow_right (by omega) (by omega)).trans hz
  have hsq : ∀ u v, u ≤ b + 2 → v ≤ b + 2 → u * v ≤ y := fun u v hu hvImpl =>
    (Nat.mul_le_mul hu hvImpl).trans ((sq (b + 2)).symm.le.trans hb2)
  have hS : (s + 1) * (n - 1) ≤ y := hsq _ _ (by omega) (by omega)
  have hN : n * k ≤ y := hsq _ _ (by omega) (by omega)
  have hsn : (s + 1) * n ≤ y := hsq _ _ (by omega) (by omega)
  have hpowImpl : (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) ≤ (z + 1) ^ z :=
    (Nat.pow_le_pow_left (by nlinarith) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.pow_le_pow_right (by omega) hS).trans hyz))
  have hAddEqBy_93 : 2 * (s + 1) * n ≤ z := by
    have h1 : 2 * (s + 1) * n = 2 * ((s + 1) * n) := by ring
    have h2 : 2 * y ≤ (y + 2) ^ 2 := by nlinarith
    omega
  have hlast : (z + 1) ^ z + z ≤ (z + 2) ^ (z + 2) := by
    have h1 : (z + 1) ^ z ≤ (z + 2) ^ z := Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ (z + 2) ^ z := Nat.one_le_pow _ _ (by omega)
    calc (z + 1) ^ z + z ≤ (z + 2) ^ z + (z + 2) ^ z * z :=
          add_le_add h1 (Nat.le_mul_of_pos_left z h2)
      _ = (z + 2) ^ z * (z + 1) := by ring
      _ ≤ (z + 2) ^ z * (z + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (z + 2) ^ (z + 2) := by ring
  exact (show _ ≤ (z + 2) ^ (z + 2) by omega).trans hw

theorem clearHgood : LiftFacCondition := by
  intro clear G G' hG s n k hn
  have hgood : ValuationCondition G := hG.1
  set κ := (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1))
  refine ⟨κ + 2 * (s + 1) * n, (mulLeFactorial hgood s n k).trans
    ((powLeJump_6 hgood _).trans (hG.2 _)), fun p _ hp K _ _ _ Q hAevalGtElim realInProof_53 => ?_⟩
  classical
  obtain ⟨Qs, hClear, hclImpl⟩ := clear p K (Fin s) n k Q hn realInProof_53
  have algebraMapInProof_167 : ev K _ (elimAevalIdentity p K s n) Qs = Q := by
    have h1 := hclImpl (MatrixCoeffCarrier K n (Fin s)) 1 (aevalIdentity p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, depEqQ] at h1
    exact h1
  have hQsNeMapZero : Qs ≠ 0 := fun h => hAevalGtElim (by rw [← algebraMapInProof_167, h, map_zero])
  obtain ⟨h, δ, listHeightLog, hhom, hMulBound_30, valuationSubringInProof_116⟩ := hNeIsHomogeneous_5 ((s + 1) * (n - 1)) (n * k) p
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ)
    (fun _ => hn) (by simp) hQsNeMapZero hClear le_rfl
  have hspanImpl := rMemSubmodule hClear (grpOverMemSubmoduleDep (fun _ => hn) hhom) valuationSubringInProof_116
  obtain ⟨T, hT⟩ : ∃ T : Set (MatrixCoeffCarrier K n (Fin s)), T = {x | ∃ J : ProjectiveVarietiesCondition fun _ : Fin s => n,
      asIdealEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} :=
    ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : ProjectiveVarietiesCondition fun _ : Option (Fin s) => n, asIdealEqP p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ submoduleDep p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (elimAevalIdentity p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : asIdealEqP p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := finsuppLePow (p := p) hn hI'
    obtain ⟨t, c, hexpImpl, hc⟩ := finsuppBound_4 (k := k)
      (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1) (Nat.succ_pos _) hclImpl I
      (by push_cast at hw ⊢; linarith)
    rw [map_mul, hexpImpl, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : c J = 0
    · rw [hcJ, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J hcJ
    have hA' : A ∈ submoduleDep p _ K 1 (κ : ℝ) :=
      depIffSupport.2 fun a ha => (depIffSupport.1 hA a ha).trans (by exact_mod_cast hMulBound_30)
    have h1 : c J ∈ submoduleDep p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) :=
      fMemSubmoduleDep hn hcF (hJI.trans hw)
    have h2 := mulMemDep h1 (submoduleDepMembership_5 hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (cBound_3 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (elimAevalIdentity p K s n) A,
      depIffSupport.2 fun a ha => (depIffSupport.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (elimAevalIdentity p K s n) (grpOver p (fun _ : Option (Fin s) => n) K h) ∈
      Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (elimAevalIdentity p K s n)).toLinearMap)).2 ?_ hspanImpl
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [grpOverIdentity_9 hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : ProjectiveVarietiesCondition fun _ : Fin s => n, asIdealEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : MatrixCoeffCarrier K n (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J hJImpl A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, pNeTotalDegree K s h, aevalNeZero_7 hhom listHeightLog,
    (totalDegreeBound_7 hhom).trans (hMulBound_30.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hJImpl i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end Arithmetic.V.EffectiveForm.ModelProximityRelations
