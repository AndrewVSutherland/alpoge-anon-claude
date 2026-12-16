module
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

def submoduleInProof_330 (n' : ℕ) (ℓ : ℕ → MixedSampleSpace → ℤ) (j : ℕ) : MixedSampleSpace → (Fin (n' - j) → ℤ) := fun ω i => ℓ (j + i) ω

def zMod_199 (j m : ℕ) : (Fin j → ZMod m) × ZMod m ≃ (Fin (j + 1) → ZMod m) where
  toFun p := Fin.snoc (α := fun _ => ZMod m) p.1 p.2
  invFun g := (Fin.init g, g (Fin.last j))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv g := by simp [Fin.snoc_init_self]

theorem submoduleInProof_602 {n' : ℕ} {ℓ : ℕ → MixedSampleSpace → ℤ} {j : ℕ} (hj : j < n') :
    IsDeterminedBy (pairVariables (ℓ j) (submoduleInProof_330 n' ℓ (j + 1))) (submoduleInProof_330 n' ℓ j) := by
  intro ω ω' h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [submoduleInProof_330, Nat.add_zero] at h0
  refine Prod.ext h0 (funext fun i => ?_)
  have h3 := congrFun h ⟨(i : ℕ) + 1, by omega⟩
  simp only [submoduleInProof_330] at h3 ⊢
  rwa [show j + ((i : ℕ) + 1) = j + 1 + i by omega] at h3

theorem zModValInjective {Q : ℕ} [NeZero Q] (Y : MixedSampleSpace → ZMod Q) : IsDeterminedBy Y (lieLeNorm Y) := by
  intro ω ω' h
  simp only [lieLeNorm, Nat.cast_inj] at h
  exact ZMod.val_injective Q h

theorem zModBound_24 (n' m : ℕ) [NeZero m] (ℓ : ℕ → MixedSampleSpace → ℤ) (ε : ℕ → ℝ)
    (hY : ∀ j < n', ∃ (Q : ℕ) (_ : NeZero Q) (Y : MixedSampleSpace → ZMod Q), IsUniformLocal Y ∧ ℓ j = lieLeNorm Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n', Indep (ℓ j) (submoduleInProof_330 n' ℓ (j + 1))) :
    ∃ G : MixedSampleSpace → (Fin n' → ZMod m), IsUniformLocal G ∧ ∀ j : Fin n', eventProbability (fun ω => G ω j ≠ submoduleInProof_2 m (ℓ j) ω) ≤ ε j := by
  have hloc : ∀ j ≤ n', Loc (submoduleInProof_330 n' ℓ j) := by
    intro j hj
    exact Loc.productSubmodules fun i => (hI (j + i) (by omega)).1
  suffices h : ∀ j ≤ n', ∃ G : MixedSampleSpace → (Fin j → ZMod m), IsUniformLocal G ∧ Indep G (submoduleInProof_330 n' ℓ j) ∧
      ∀ i : Fin j, eventProbability (fun ω => G ω i ≠ submoduleInProof_2 m (ℓ i) ω) ≤ ε i by
    obtain ⟨G, hG, -, he⟩ := h n' le_rfl
    exact ⟨G, hG, he⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ i => i.elim0, ⟨AbsSubLeExpectEqSumDivCardTheory.locGtC _, fun c => ?_⟩, ?_, fun i => i.elim0⟩
    · rw [show Fintype.card (Fin 0 → ZMod m) = 1 by simp]
      rw [ExportDependsOnTheory.oneIdentity_10 fun ω => Subsingleton.elim _ _]
      norm_num
    · exact (AbsSubLeExpectEqSumDivCardTheory.indepGt (hloc 0 (Nat.zero_le _))).symm.mono (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ _ h => h)
  | succ j ih =>
    intro hj
    obtain ⟨G, hIdealIdentityNotMem, hLe_48, logSc⟩ := ih (by omega)
    obtain ⟨Q, hQ, Y, hYLePow, hℓ, hε⟩ := hY j (by omega)
    haveI := hQ
    have h1 : Indep G (pairVariables (ℓ j) (submoduleInProof_330 n' ℓ (j + 1))) :=
      hLe_48.mono (fun _ _ h => h) (submoduleInProof_602 (by omega))
    obtain ⟨h2, h3⟩ := Indep.elimInProof h1 (hI j (by omega))
    have hIndep_10 : IsDeterminedBy Y (ℓ j) := by rw [hℓ]; exact zModValInjective Y
    have h4 : Indep Y (pairVariables G (submoduleInProof_330 n' ℓ (j + 1))) := h3.mono hIndep_10 (fun _ _ h => h)
    obtain ⟨E, squarefreeInProof_10, hEi, hOneLeMul_5⟩ : ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧ Indep E (pairVariables G (submoduleInProof_330 n' ℓ (j + 1))) ∧
        eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (ℓ j) ω) ≤ ε j := by
      by_cases hMLeIntermediateField : m ≤ Q
      · obtain ⟨E, intermediateFieldInProof_8, hu, hi, hp⟩ := fEqCoeff hMLeIntermediateField hYLePow h4
        refine ⟨E, (indepIff.mp hu).1, hi.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h), ?_⟩
        refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hω => ?_) (le_trans hp hε)
        intro heq
        apply hω
        show E ω = ((ℓ j ω : ℤ) : ZMod m)
        rw [hℓ, heq]
        simp [lieLeNorm]
      · obtain ⟨E, squarefreeInProof_10, hEi⟩ := isRatLeSqrt (ZMod m) h4.2.1
        refine ⟨E, squarefreeInProof_10, hEi, le_trans (AbsSubLeExpectEqSumDivCardTheory.oneBound_8 _) ?_⟩
        have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
        have : (1 : ℝ) ≤ m / Q := by
          rw [le_div_iff₀ hQPos, one_mul]
          exact_mod_cast (le_of_lt (not_le.mp hMLeIntermediateField))
        linarith
    have hGE : Indep G E := (hEi.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)).symm
    refine ⟨fun ω => zMod_199 j m (G ω, E ω), ?_, ?_, ?_⟩
    · exact ExportDependsOnTheory.submoduleIndep (indepIff.mpr ⟨hIdealIdentityNotMem, squarefreeInProof_10, hGE⟩) (zMod_199 j m)
    · have h5 : Indep G (submoduleInProof_330 n' ℓ (j + 1)) := h2.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h)
      obtain ⟨h6Impl, -⟩ := Indep.elimInProof hEi h5
      refine h6Impl.mono (fun ω ω' h => ?_) (fun _ _ h => h)
      simp only [pairVariables, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [zMod_199, Fin.snoc_last] using hOneLeMul_5
      · simpa [zMod_199, Fin.snoc_castSucc] using logSc i
end ZeroFreeHalfPlane
