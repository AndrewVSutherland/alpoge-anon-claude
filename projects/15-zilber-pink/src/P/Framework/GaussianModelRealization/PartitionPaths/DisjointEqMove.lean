module
public import P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
import P.Framework.GaussianModelRealization.PartitionPaths.MulIdentity
import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.KerMkEqBijectiveOfFiniteTheory

theorem disjointEqMove (I : Finset MixedAlphabetIndex) : ∃ (I' : Finset MixedAlphabetIndex) (g : renamingGroup MixedAlphabetIndex), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (coordinatePartition I).move g.1 = coordinatePartition I' ∧ (outsidePartition I).move g.1 = outsidePartition I' := by
  obtain ⟨σ, hσ, -, hd, hfix⟩ := nIdentity_4 I I
  obtain ⟨g, hg, -, hm⟩ := renamingEqValuationBound σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  exact ⟨_, ⟨g, _, hg⟩, (hd.mono_right Finset.subset_union_left).symm, hg, hm I⟩

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N}

private theorem filterIdentity_3 {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (p : SampleSpace N → Prop) :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun a => p (g (extendByZero I a))) = ContinuousDifferentiableCondition.degreeOfEqMinpoly fun a => p (extendByZero I a) := by
  classical
  have key : ∀ a, g (extendByZero I a) = extendByZero I fun n => g (extendByZero I a) n := fun a => by
    funext n
    by_cases hn : n ∈ I
    · simp [extendByZero, hn]
    · rw [ElimCondition.iffElimCondition.1 (hg.1 _) n hn]; simp [extendByZero, hn]
  have inj : Function.Injective fun a (n : I) => g (extendByZero I a) n := fun a b e => by
    have e' := g.injective ((key a).trans ((congrArg (extendByZero I) e).trans (key b).symm))
    funext n; simpa [extendByZero, n.2] using congrFun e' n
  set e := Equiv.ofBijective _ inj.bijective_of_finite
  simp only [show ∀ a, g (extendByZero I a) = extendByZero I (e a) from key, ContinuousDifferentiableCondition.degreeOfEqMinpoly]
  congr 2
  exact Finset.card_equiv e (by simp)

private theorem mulIdentity_634 {α β : Type} (f : SampleSpace N → α) (f' : SampleSpace N → β)
    (h : partitionEntropy I (Setoid.ker f ⊓ Setoid.ker f') = partitionEntropy I (Setoid.ker f) + partitionEntropy I (Setoid.ker f')) (a : α) (b : β) :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun c => (f (extendByZero I c), f' (extendByZero I c)) = (a, b)) =
      ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun c => f (extendByZero I c) = a) * ContinuousDifferentiableCondition.degreeOfEqMinpoly fun c => f' (extendByZero I c) = b := by
  have hH : ∀ {γ : Type} (u : SampleSpace N → γ), partitionEntropy I (Setoid.ker u) = ContinuousDifferentiableCondition.H fun c => u (extendByZero I c) :=
    fun u => (sizeGtQuotient I _).trans (ContinuousDifferentiableCondition.leAntisymmUnfoldEq fun x y =>
      (Quotient.eq (r := Setoid.ker u)).symm)
  have hp := hH fun c => (f c, f' c)
  rw [show Setoid.ker (fun c => (f c, f' c)) = Setoid.ker f ⊓ Setoid.ker f' from
    Setoid.ext fun _ _ => Prod.ext_iff] at hp
  simpa only [Prod.mk.injEq] using ContinuousDifferentiableCondition.mulIdentity_311 (by rw [← hp, ← hH, ← hH, h]) a b

theorem renamingEqMove {Y Y' : SamplePartition N} (hY : Y.IsSupportedOn I) (hY' : Y'.IsSupportedOn I) {g : Equiv.Perm (SampleSpace N)}
    (hg : Renaming g I) (h : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y')
    (h' : partitionEntropy I (Y ⊓ Y'.move g) = partitionEntropy I Y + partitionEntropy I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  have mv : ∀ (S : SamplePartition N) (p : Equiv.Perm (SampleSpace N)),
      Setoid.ker (fun ω => Quotient.mk S (p.symm ω)) = S.move p := fun _ _ => Setoid.ext fun _ _ => Quotient.eq
  obtain ⟨k, hk, hf⟩ := algebraicNumbersEqConj I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound ((hg.moveIdentity_11 hY').1 e))) fun ⟨u, v⟩ => by
      have e1 := mulIdentity_634 (Quotient.mk Y) (Quotient.mk Y') (by rwa [Setoid.ker_mk_eq, Setoid.ker_mk_eq]) u v
      have e2 := mulIdentity_634 (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω)) (by rwa [Setoid.ker_mk_eq, mv]) u v
      have e3Impl := filterIdentity_3 (g := g.symm) hg.fderivIdentity fun ω => Quotient.mk Y' ω = v
      beta_reduce at e1 e2 e3Impl
      rw [← e3Impl, ← e2] at e1
      unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly at e1
      exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 e1
  have e := fun a => Prod.ext_iff.1 (hf (k.symm a))
  simp only [Equiv.apply_symm_apply] at e
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← mv, ← funext fun a => (e a).1, Setoid.ker_mk_eq]
  · rw [← mv, ← mv, ← funext fun a => (e a).2]

theorem disjointEqMove_2 {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (hY : Y.IsSupportedOn I) (hY' : Y'.IsSupportedOn I)
    (h : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    ∃ (k : renamingGroup MixedAlphabetIndex) (I' : Finset MixedAlphabetIndex), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).IsSupportedOn I' := by
  obtain ⟨I', g, hd, hg, hf, -⟩ := disjointEqMove I
  have sub := Finset.subset_union_left (s₁ := I) (s₂ := I')
  have hJImpl : ∀ {Z : SamplePartition MixedAlphabetIndex}, Z.IsSupportedOn I → Z.IsSupportedOn (I ∪ I') := fun hZImpl => (ElimCondition.valuationBoundBound sub).trans hZImpl
  have hMoveEqElimInr : (Y'.move g.1).IsSupportedOn I' := (hf ▸ (SamplePartition.moveIff g.1).2 hY' : coordinatePartition I' ≤ _)
  obtain ⟨k, hk, hKeyIdentity, hScIdentity_18⟩ := renamingEqMove (hJImpl hY) (hJImpl hY') hg
    (by rw [disjointSdiffLeTopEq sub (le_inf hY hY'), disjointSdiffLeTopEq sub hY, disjointSdiffLeTopEq sub hY', h])
    (by rw [unionEqAdd_2 hd hY hMoveEqElimInr, disjointSdiffLeTopEq sub hY,
      disjointSdiffLeTopEq Finset.subset_union_right hMoveEqElimInr])
  exact ⟨⟨k, _, hk⟩, I', hd, hKeyIdentity, hScIdentity_18 ▸ hMoveEqElimInr⟩

end ArithmeticProofFramework.KerMkEqBijectiveOfFiniteTheory
