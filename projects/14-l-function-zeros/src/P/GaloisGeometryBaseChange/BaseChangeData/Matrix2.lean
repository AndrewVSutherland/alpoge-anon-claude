module

public import P.GaloisGeometryBaseChange.BaseChangeData.SubDeg
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DegBound2

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {κ : Type} [Fintype κ] [DecidableEq κ]

namespace ClogOfOneLtClogOneRightTheory_2

def matrixInProof_886 (κ : Type) (a b : ℕ) : Matrix (Fin a × κ) (Fin (a + b) × κ) ℚ :=
  ArithmeticProofFramework.selImpl ℚ fun p : Fin a × κ => (Fin.castAdd b p.1, p.2)

def matrixInProof_771 (κ : Type) (a b : ℕ) : Matrix (Fin b × κ) (Fin (a + b) × κ) ℚ :=
  ArithmeticProofFramework.selImpl ℚ fun p : Fin b × κ => (Fin.natAdd a p.1, p.2)

omit [Fintype κ] in
theorem matrixInProof_708 {m : ℕ} (j : Fin m) : matrixInProof_488 (κ := κ) j = ArithmeticProofFramework.selImpl ℚ fun k : κ => (j, k) := by
  ext k q
  simp only [matrixInProof_488, ArithmeticProofFramework.selImpl, Matrix.of_apply]
  by_cases h : q = (j, k) <;> simp [h]

theorem valueEqZero_1220 {m : ℕ} {G : A.M.Sub (Fin m × κ)} {j : ℕ} {x : Fin m × κ → A.M.W} :
    x ∈ (subInProof_134 G j).1 ↔ x ∈ G.1 ∧ ∀ p : Fin m × κ, (p.1 : ℕ) < j → x p = 0 := by
  have key : ∀ p : Fin m × κ, ArithmeticProofFramework.arithmeticAction A.M.W (Matrix.of fun p q : Fin m × κ =>
      if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) x p = if (p.1 : ℕ) < j then x p else 0 := by
    intro p
    rw [ArithmeticProofFramework.arithmeticActionEqSum, Finset.sum_eq_single p]
    · by_cases hp : (p.1 : ℕ) < j <;> simp [hp]
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  unfold subInProof_134
  rw [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot, funext_iff]
  refine and_congr Iff.rfl (forall_congr' fun p => ?_)
  rw [key, Pi.zero_apply]
  by_cases hp : (p.1 : ℕ) < j <;> simp [hp]

theorem clogInProof {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.IsStepGenerated G) (j : ℕ) : A.IsStepGenerated (subInProof_134 G j) :=
  ArithmeticGaussianGeometry.submoduleSystemInf hG (ArithmeticGaussianGeometry.comapSubmoduleSub _ ArithmeticGaussianGeometry.subInProof_21)

theorem gIdentity_49 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : subInProof_134 G 0 = G := by
  refine SubmoduleSystem.Sub.ext fun x => ?_
  rw [valueEqZero_1220]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩⟩

theorem botIdentity_46 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : subInProof_134 G m = ⊥ := by
  refine SubmoduleSystem.Sub.ext fun x => ?_
  rw [valueEqZero_1220, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot]
  constructor
  · rintro ⟨-, h⟩
    funext p
    exact h p p.1.isLt
  · rintro rfl
    exact ⟨zero_mem _, fun _ _ => rfl⟩

theorem submoduleSystemSub_35 {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : Fin m) :
    subInProof_134 G j ⊓ SubmoduleSystem.Sub.comap (matrixInProof_488 (κ := κ) j) ⊥ = subInProof_134 G ((j : ℕ) + 1) := by
  refine SubmoduleSystem.Sub.ext fun x => ?_
  rw [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, valueEqZero_1220, valueEqZero_1220, matrixInProof_708,
    SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨hx, h0⟩, h1⟩
    refine ⟨hx, fun p hp => ?_⟩
    rcases Nat.lt_or_ge (p.1 : ℕ) j with h | h
    · exact h0 p h
    · have e : p = (j, p.2) := Prod.ext (Fin.ext (show (p.1 : ℕ) = j by omega)) rfl
      rw [e]
      exact congrFun h1 p.2
  · rintro ⟨hx, h0⟩
    exact ⟨⟨hx, fun p hp => h0 p (by omega)⟩,
      funext fun k => h0 (j, k) (show (j : ℕ) < j + 1 by omega)⟩

theorem matrixIdentity_1119 {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) {j : ℕ} (hj : j ≤ a) :
    (subInProof_134 G j).map (matrixInProof_886 κ a b) = subInProof_134 (G.map (matrixInProof_886 κ a b)) j := by
  refine SubmoduleSystem.Sub.ext fun y => ?_
  rw [matrixInProof_886, SubmoduleSystem.Sub.selIff, valueEqZero_1220, SubmoduleSystem.Sub.selIff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [valueEqZero_1220] at hx
    exact ⟨⟨x, hx.1, rfl⟩, fun p hp => hx.2 (Fin.castAdd b p.1, p.2) hp⟩
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    refine ⟨x, valueEqZero_1220.2 ⟨hx, fun p hp => ?_⟩, rfl⟩
    have hpa : (p.1 : ℕ) < a := lt_of_lt_of_le hp hj
    have e : (Fin.castAdd b (⟨p.1, hpa⟩ : Fin a), p.2) = p := Prod.ext (Fin.ext rfl) rfl
    rw [← e]
    exact h0 (⟨p.1, hpa⟩, p.2) hp

theorem matrixIdentity_1236 {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) (i : ℕ) :
    (subInProof_134 G (a + i)).map (matrixInProof_771 κ a b) = subInProof_134 ((subInProof_134 G a).map (matrixInProof_771 κ a b)) i := by
  refine SubmoduleSystem.Sub.ext fun y => ?_
  rw [matrixInProof_771, SubmoduleSystem.Sub.selIff, valueEqZero_1220, SubmoduleSystem.Sub.selIff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [valueEqZero_1220] at hx
    refine ⟨⟨x, valueEqZero_1220.2 ⟨hx.1, fun p hp => hx.2 p (by omega)⟩, rfl⟩, fun p hp => ?_⟩
    exact hx.2 (Fin.natAdd a p.1, p.2) (show a + (p.1 : ℕ) < a + i by omega)
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    rw [valueEqZero_1220] at hx
    refine ⟨x, valueEqZero_1220.2 ⟨hx.1, fun p hp => ?_⟩, rfl⟩
    by_cases ha : (p.1 : ℕ) < a
    · exact hx.2 p ha
    · have hlt := p.1.isLt
      have hpb : (p.1 : ℕ) - a < b := by omega
      have e : (Fin.natAdd a (⟨(p.1 : ℕ) - a, hpb⟩ : Fin b), p.2) = p :=
        Prod.ext (Fin.ext (show a + ((p.1 : ℕ) - a) = p.1 by omega)) rfl
      rw [← e]
      exact h0 (⟨(p.1 : ℕ) - a, hpb⟩, p.2) (show (p.1 : ℕ) - a < i by omega)

theorem selLeCard {ι κ' : Type} [Fintype ι] [Fintype κ'] {S : A.M.Sub ι} (hS : A.IsStepGenerated S)
    {f : κ' → ι} (hf : Function.Injective f) : d.rationalMapDegreeDefect S (ArithmeticProofFramework.selImpl ℚ f) ≤ Fintype.card ι * Real.log 2 := by
  classical
  let e : κ' ⊕ {i // i ∉ Set.range f} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range f))
  have he : ∀ s k, e s = f k ↔ s = Sum.inl k := by
    intro s k
    rcases s with k' | ⟨c, hc⟩
    · have h : e (Sum.inl k') = f k' := rfl
      rw [h, hf.eq_iff]
      constructor
      · rintro rfl
        rfl
      · intro h'
        exact Sum.inl_injective h'
    · have h : e (Sum.inr ⟨c, hc⟩) = c := rfl
      rw [h]
      exact ⟨fun h' => (hc ⟨k, h'.symm⟩).elim, fun h' => nomatch h'⟩
  have hmat : (ArithmeticProofFramework.selImpl ℚ f).submatrix (Equiv.refl κ').symm e.symm.symm =
      intMatrixCast ℚ (projLeftMatrix κ' {i // i ∉ Set.range f}) := by
    ext k s
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply, ArithmeticProofFramework.selImpl,
      intMatrixCast, Matrix.map_apply, projLeftMatrix]
    by_cases h : s = Sum.inl k
    · have h' : e s = f k := (he s k).2 h
      subst h
      simp [h']
    · have h' : ¬ e s = f k := fun h' => h ((he s k).1 h')
      simp [h, h']
  have h1 := d.submatrixIdentity_6 e.symm (Equiv.refl κ') hS (ArithmeticProofFramework.selImpl ℚ f)
  rw [hmat, d.integralIdentityIdentity_4 (ArithmeticGaussianGeometry.subInProof_16 (reindexMatrix ℚ e.symm) hS)] at h1
  rw [← h1]
  have h2 := MatrixDegreeCalculus.integralIdentityLeCard d (ArithmeticGaussianGeometry.subInProof_16 (reindexMatrix ℚ e.symm) hS)
  rwa [Fintype.card_congr e] at h2

theorem matrixIdentity_1343 {a b : ℕ} {G : A.M.Sub (Fin (a + b) × κ)} (hG : A.IsStepGenerated G) :
    matrixInProof_477 d G = d.rationalMapDegreeDefect G (matrixInProof_886 κ a b) + matrixInProof_477 d (G.map (matrixInProof_886 κ a b)) +
      d.rationalMapDegreeDefect (subInProof_134 G a) (matrixInProof_771 κ a b) + matrixInProof_477 d ((subInProof_134 G a).map (matrixInProof_771 κ a b)) := by
  have hw := clogInProof hG
  have h1 : ∀ j : Fin a, d.rationalMapDegreeDefect (subInProof_134 G (Fin.castAdd b j : ℕ)) (matrixInProof_488 (κ := κ) (Fin.castAdd b j)) =
      d.rationalMapDegreeDefect (subInProof_134 G j) (matrixInProof_886 κ a b) - d.rationalMapDegreeDefect (subInProof_134 G ((j : ℕ) + 1)) (matrixInProof_886 κ a b) +
        d.rationalMapDegreeDefect (subInProof_134 (G.map (matrixInProof_886 κ a b)) j) (matrixInProof_488 (κ := κ) j) := by
    intro j
    have hm : matrixInProof_488 (κ := κ) (Fin.castAdd b j) = matrixInProof_488 (κ := κ) j * matrixInProof_886 κ a b := by
      rw [matrixInProof_708, matrixInProof_708, matrixInProof_886, ArithmeticProofFramework.selIdentity]
      rfl
    have hk := submoduleSystemSub_35 G (Fin.castAdd b j)
    simp only [Fin.val_castAdd] at hk ⊢
    have := d.submoduleSystemEqSub_2 (hw j) (matrixInProof_488 (κ := κ) j) (matrixInProof_886 κ a b)
    rw [← hm, hk, matrixIdentity_1119 G j.isLt.le] at this
    linarith
  have h2 : ∀ i : Fin b, d.rationalMapDegreeDefect (subInProof_134 G (Fin.natAdd a i : ℕ)) (matrixInProof_488 (κ := κ) (Fin.natAdd a i)) =
      d.rationalMapDegreeDefect (subInProof_134 G (a + i)) (matrixInProof_771 κ a b) - d.rationalMapDegreeDefect (subInProof_134 G (a + i + 1)) (matrixInProof_771 κ a b) +
        d.rationalMapDegreeDefect (subInProof_134 ((subInProof_134 G a).map (matrixInProof_771 κ a b)) i) (matrixInProof_488 (κ := κ) i) := by
    intro i
    have hm : matrixInProof_488 (κ := κ) (Fin.natAdd a i) = matrixInProof_488 (κ := κ) i * matrixInProof_771 κ a b := by
      rw [matrixInProof_708, matrixInProof_708, matrixInProof_771, ArithmeticProofFramework.selIdentity]
      rfl
    have hk := submoduleSystemSub_35 G (Fin.natAdd a i)
    simp only [Fin.val_natAdd] at hk ⊢
    have := d.submoduleSystemEqSub_2 (hw (a + i)) (matrixInProof_488 (κ := κ) i) (matrixInProof_771 κ a b)
    rw [← hm, hk, matrixIdentity_1236 G (i : ℕ)] at this
    linarith
  have t1 : ∑ j : Fin a, (d.rationalMapDegreeDefect (subInProof_134 G j) (matrixInProof_886 κ a b) -
      d.rationalMapDegreeDefect (subInProof_134 G ((j : ℕ) + 1)) (matrixInProof_886 κ a b)) = d.rationalMapDegreeDefect G (matrixInProof_886 κ a b) := by
    have hu : ∑ j : Fin a, (d.rationalMapDegreeDefect (subInProof_134 G j) (matrixInProof_886 κ a b) -
        d.rationalMapDegreeDefect (subInProof_134 G ((j : ℕ) + 1)) (matrixInProof_886 κ a b)) = ∑ j ∈ Finset.range a,
          (d.rationalMapDegreeDefect (subInProof_134 G j) (matrixInProof_886 κ a b) - d.rationalMapDegreeDefect (subInProof_134 G (j + 1)) (matrixInProof_886 κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun j => d.rationalMapDegreeDefect (subInProof_134 G j) (matrixInProof_886 κ a b) -
        d.rationalMapDegreeDefect (subInProof_134 G (j + 1)) (matrixInProof_886 κ a b)) a
    have h0 : d.rationalMapDegreeDefect (subInProof_134 G a) (matrixInProof_886 κ a b) = 0 :=
      d.valueEqZero_62 (hw a) (by rw [matrixIdentity_1119 G le_rfl, botIdentity_46])
    rw [hu, Finset.sum_range_sub', gIdentity_49, h0, sub_zero]
  have t2 : ∑ i : Fin b, (d.rationalMapDegreeDefect (subInProof_134 G (a + i)) (matrixInProof_771 κ a b) -
      d.rationalMapDegreeDefect (subInProof_134 G (a + i + 1)) (matrixInProof_771 κ a b)) = d.rationalMapDegreeDefect (subInProof_134 G a) (matrixInProof_771 κ a b) := by
    have hu : ∑ i : Fin b, (d.rationalMapDegreeDefect (subInProof_134 G (a + i)) (matrixInProof_771 κ a b) -
        d.rationalMapDegreeDefect (subInProof_134 G (a + i + 1)) (matrixInProof_771 κ a b)) = ∑ i ∈ Finset.range b,
          (d.rationalMapDegreeDefect (subInProof_134 G (a + i)) (matrixInProof_771 κ a b) - d.rationalMapDegreeDefect (subInProof_134 G (a + i + 1)) (matrixInProof_771 κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun i => d.rationalMapDegreeDefect (subInProof_134 G (a + i)) (matrixInProof_771 κ a b) -
        d.rationalMapDegreeDefect (subInProof_134 G (a + i + 1)) (matrixInProof_771 κ a b)) b
    have hs : ∑ i ∈ Finset.range b, (d.rationalMapDegreeDefect (subInProof_134 G (a + i)) (matrixInProof_771 κ a b) -
        d.rationalMapDegreeDefect (subInProof_134 G (a + i + 1)) (matrixInProof_771 κ a b)) =
          d.rationalMapDegreeDefect (subInProof_134 G a) (matrixInProof_771 κ a b) - d.rationalMapDegreeDefect (subInProof_134 G (a + b)) (matrixInProof_771 κ a b) :=
      Finset.sum_range_sub' (fun i => d.rationalMapDegreeDefect (subInProof_134 G (a + i)) (matrixInProof_771 κ a b)) b
    have h0 : d.rationalMapDegreeDefect (subInProof_134 G (a + b)) (matrixInProof_771 κ a b) = 0 := by
      rw [botIdentity_46]
      exact d.valueEqZero_62 ArithmeticGaussianGeometry.subInProof_21 (SubmoduleSystem.Sub.subEqBot_2 _)
    rw [hu, hs, h0, sub_zero]
  unfold matrixInProof_477
  rw [Fin.sum_univ_add]
  simp only [h1, h2, Finset.sum_add_distrib]
  linarith

theorem matrixLeLog_6 : ∀ (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.IsStepGenerated G →
    matrixInProof_477 d G ≤ 2 * Real.log 2 * m * Fintype.card κ * (Nat.clog 2 m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G hG
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp [matrixInProof_477]
    · have h := selLeCard d (clogInProof          hG ((0 : Fin 1) : ℕ)) (f := fun k : κ => ((0 : Fin 1), k))
        (fun k k' h => (Prod.ext_iff.1 h).2)
      have hc : (Fintype.card (Fin 1 × κ) : ℝ) = Fintype.card κ := by simp
      rw [hc, ← matrixInProof_708] at h
      simp only [matrixInProof_477, Fin.sum_univ_one, Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, zero_add,
        mul_one]
      nlinarith
  · obtain ⟨a, b, rfl, hba, ha, hb, hclImpl⟩ : ∃ a b, m = a + b ∧ b ≤ a ∧ a < m ∧ b < m ∧
        Nat.clog 2 m = Nat.clog 2 a + 1 :=
      ⟨(m + 1) / 2, m - (m + 1) / 2, by omega, by omega, by omega, by omega,
        by rw [Nat.clog_of_one_lt (by norm_num) (by omega)]; congr 2⟩
    have hcKImpl : ∀ n : ℕ, (Fintype.card (Fin n × κ) : ℝ) = n * Fintype.card κ := fun n => by
      simp [Fintype.card_prod]
    have hP : d.rationalMapDegreeDefect G (matrixInProof_886 κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := selLeCard d hG (f := fun p : Fin a × κ => (Fin.castAdd b p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [hcKImpl] at this
    have hQ : d.rationalMapDegreeDefect (subInProof_134 G a) (matrixInProof_771 κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := selLeCard d (clogInProof hG a) (f := fun p : Fin b × κ => (Fin.natAdd a p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [hcKImpl] at this
    have h1 := ih a ha (G.map (matrixInProof_886 κ a b)) (ArithmeticGaussianGeometry.subInProof_16 _ hG)
    have h2 := ih b hb ((subInProof_134 G a).map (matrixInProof_771 κ a b)) (ArithmeticGaussianGeometry.subInProof_16 _ (clogInProof hG a))
    have hClogEqClogMonoRight : (Nat.clog 2 b : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast Nat.clog_mono_right _ hba
    have hmono : 2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 b : ℝ) + 1) ≤
        2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 a : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) (Nat.cast_nonneg _)) hK)
    rw [matrixIdentity_1343 d hG, hclImpl]
    push_cast at hP hQ ⊢
    linarith

end ClogOfOneLtClogOneRightTheory_2

theorem matrixEqDeg {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.IsStepGenerated G) :
    matrixInProof_477 d G = d.deg G - ∑ j : Fin m, d.deg ((subInProof_134 G j).map (matrixInProof_488 (κ := κ) j) : A.M.Sub κ) +
      ∑ j : Fin m, tor d (subInProof_134 G j) (matrixInProof_488 (κ := κ) j) := by
  have hk : ∀ j : Fin m, tor d (subInProof_134 G j) (matrixInProof_488 (κ := κ) j) =
      d.rationalMapDegreeDefect (subInProof_134 G j) (matrixInProof_488 (κ := κ) j) - d.deg (subInProof_134 G j) +
        d.deg (subInProof_134 G ((j : ℕ) + 1)) + d.deg ((subInProof_134 G j).map (matrixInProof_488 (κ := κ) j) : A.M.Sub κ) := by
    intro j
    unfold tor
    rw [ClogOfOneLtClogOneRightTheory_2.submoduleSystemSub_35]
  have addLeMultiplicative : ∑ j : Fin m, (d.deg (subInProof_134 G j) - d.deg (subInProof_134 G ((j : ℕ) + 1))) = d.deg G := by
    have hu : ∑ j : Fin m, (d.deg (subInProof_134 G j) - d.deg (subInProof_134 G ((j : ℕ) + 1))) =
        ∑ j ∈ Finset.range m, (d.deg (subInProof_134 G j) - d.deg (subInProof_134 G (j + 1))) :=
      Fin.sum_univ_eq_sum_range (fun j => d.deg (subInProof_134 G j) - d.deg (subInProof_134 G (j + 1))) m
    rw [hu, Finset.sum_range_sub', ClogOfOneLtClogOneRightTheory_2.gIdentity_49, ClogOfOneLtClogOneRightTheory_2.botIdentity_46, d.degEqZero, sub_zero]
  simp only [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib] at addLeMultiplicative ⊢
  unfold matrixInProof_477
  linarith

theorem subLeCard_8 : ∃ C : ℝ, ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (κ : Type) [Fintype κ] [DecidableEq κ]
    (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.IsStepGenerated G →
      matrixInProof_477 d G ≤ C * m * Fintype.card κ * (Nat.clog 2 m + 1) :=
  ⟨2 * Real.log 2, fun _ d _ _ _ m G hG => ClogOfOneLtClogOneRightTheory_2.matrixLeLog_6 d m G hG⟩

end ArtinLSeries.NodeInterpolation
