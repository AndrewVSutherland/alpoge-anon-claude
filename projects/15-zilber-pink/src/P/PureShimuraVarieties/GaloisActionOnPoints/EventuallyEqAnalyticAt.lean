import P.PureShimuraVarieties.GaloisActionOnPoints.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.CoprimeSupportSupMatrixToEData
open Filter Topology
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : ι → E → E} {p : E} {F G : E → ℂ} {x : ι} {σ : ℂ ≃+* ℂ}

theorem foldrAppendFderivEq (u w : List ι) : jt V (u ++ w) F = jt V u (jt V w F) := List.foldr_append
theorem fderivMonoEq (h : F =ᶠ[𝓝 p] G) : natDegreeBound V x F =ᶠ[𝓝 p] natDegreeBound V x G := (h.fderiv (𝕜 := ℂ)).mono fun q e => by rw [natDegreeBound, natDegreeBound, e]
theorem nilConsEq_2 (h : F =ᶠ[𝓝 p] G) (w : List ι) : jt V w F =ᶠ[𝓝 p] jt V w G := by
  induction w with
  | nil => exact h
  | cons _ _ ih => exact fderivMonoEq ih
theorem valueEqZero_437 (a : ℂ) : natDegreeBound V x (fun _ => a) = 0 := funext fun q => by simp [natDegreeBound]
theorem matrixNegRight (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) : natDegreeBound V x (F + G) =ᶠ[𝓝 p] natDegreeBound V x F + natDegreeBound V x G :=
  (a.eventually_analyticAt.and b.eventually_analyticAt).mono fun q h => by
    rw [natDegreeBound, fderiv_add h.1.differentiableAt h.2.differentiableAt]; rfl
theorem mulEqEval (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) : natDegreeBound V x (F * G) =ᶠ[𝓝 p] F * natDegreeBound V x G + G * natDegreeBound V x F :=
  (a.eventually_analyticAt.and b.eventually_analyticAt).mono fun q h => by
    rw [natDegreeBound, fderiv_mul h.1.differentiableAt h.2.differentiableAt]; rfl
theorem analyticAtInProof_10 (v : AnalyticAt ℂ (V x) p) (a : AnalyticAt ℂ F p) : AnalyticAt ℂ (natDegreeBound V x F) p :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ a.fderiv v
theorem analyticAtInProof_11 (v : ∀ x, AnalyticAt ℂ (V x) p) (a : AnalyticAt ℂ F p) (w : List ι) : AnalyticAt ℂ (jt V w F) p := by
  induction w with
  | nil => exact a
  | cons _ _ ih => exact analyticAtInProof_10 (v _) ih

inductive submoduleAddSubmonoid (Γ : Set (E → ℂ)) (p : E) : ℕ → ℕ → (E → ℂ) → Prop
  | gen {g} : g ∈ Γ → submoduleAddSubmonoid Γ p 1 1 g
  | zero : submoduleAddSubmonoid Γ p 0 0 0
  | add {N N' d F G} : submoduleAddSubmonoid Γ p N d F → submoduleAddSubmonoid Γ p N' d G → submoduleAddSubmonoid Γ p (N + N') d (F + G)
  | mul {N N' d d' F G} : submoduleAddSubmonoid Γ p N d F → submoduleAddSubmonoid Γ p N' d' G → submoduleAddSubmonoid Γ p (N * N') (d + d') (F * G)
  | mono {N N' d d' F G} : submoduleAddSubmonoid Γ p N d F → N ≤ N' → d ≤ d' → F =ᶠ[𝓝 p] G → submoduleAddSubmonoid Γ p N' d' G
variable {Γ : Set (E → ℂ)} {N d M : ℕ}
theorem submoduleAddSubmonoid.analyticAtGtPolynomial (a : ∀ g ∈ Γ, AnalyticAt ℂ g p) (h : submoduleAddSubmonoid Γ p N d F) : AnalyticAt ℂ F p := by
  induction h with
  | gen m => exact a _ m
  | zero => exact analyticAt_const
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v
  | mono _ _ _ e u => exact u.congr e
theorem submoduleAddSubmonoid.zModIff {S : Subring ℂ} (a : ∀ g ∈ Γ, g p ∈ S) (h : submoduleAddSubmonoid Γ p N d F) : F p ∈ S := by
  induction h with
  | gen m => exact a _ m
  | zero => exact zero_mem S
  | add _ _ u v => exact add_mem u v
  | mul _ _ u v => exact mul_mem u v
  | mono _ _ _ e u => exact e.eq_of_nhds ▸ u
theorem submoduleAddSubmonoid.le {R : ℝ} (r : 1 ≤ R) (a : ∀ g ∈ Γ, ‖σ (g p)‖ ≤ R) (h : submoduleAddSubmonoid Γ p N d F) : ‖σ (F p)‖ ≤ N * R ^ d := by
  induction h with
  | gen m => simpa using a _ m
  | zero => simp
  | add _ _ u v => rw [Pi.add_apply, map_add, Nat.cast_add, add_mul]; exact norm_add_le_of_le u v
  | mul _ _ u v =>
    rw [Pi.mul_apply, map_mul, Nat.cast_mul, pow_add, mul_mul_mul_comm]; exact norm_mul_le_of_le u v
  | mono _ i j e u => exact e.eq_of_nhds ▸ u.trans (by gcongr)
theorem submoduleAddSubmonoid.natDegreeBound (a : ∀ g ∈ Γ, AnalyticAt ℂ g p) (b : ∀ g ∈ Γ, submoduleAddSubmonoid Γ p M M (natDegreeBound V x g)) (h : submoduleAddSubmonoid Γ p N d F) :
    submoduleAddSubmonoid Γ p (N * d * M) (d + M) (natDegreeBound V x F) := by
  induction h with
  | gen m => exact (b _ m).mono (by omega) (by omega) .rfl
  | zero => exact submoduleAddSubmonoid.zero.mono zero_le zero_le (valueEqZero_437 0).symm.eventuallyEq
  | add s t u v => exact (u.add v).mono (le_of_eq (by ring)) le_rfl (matrixNegRight (s.analyticAtGtPolynomial a) (t.analyticAtGtPolynomial a)).symm
  | mul s t u v =>
    exact ((s.mul v).add ((t.mul u).mono le_rfl (by omega) .rfl)).mono (le_of_eq (by ring)) (by omega)
      (mulEqEval (s.analyticAtGtPolynomial a) (t.analyticAtGtPolynomial a)).symm
  | mono _ i j e u => exact u.mono (by gcongr) (by omega) (fderivMonoEq e)

theorem summableGtExp : ElimValuationSubringCondition := by
  rintro E ι _ _ _ V v p F ⟨m, u, i₀, e, h⟩ s
  choose P hP using fun i => (h i).2
  let Γ := fun b : Finset ℂ => Set.range (fun i q => u q i) ∪ Function.const E '' b
  have k : ∀ Q : MvPolynomial (Fin m) ℂ, ∀ᶠ b in atTop, ∀ᶠ N in atTop, submoduleAddSubmonoid (Γ b) p N N fun q => MvPolynomial.eval (u q) Q := by
    have l : ∀ {b N d F G}, submoduleAddSubmonoid (Γ b) p N d F → F = G → ∀ᶠ N in atTop, submoduleAddSubmonoid (Γ b) p N N G := fun h e =>
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono fun _ c => h.mono c.1 c.2 e.eventuallyEq
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => exact (eventually_ge_atTop {a}).mono fun b c => l (.gen (.inr ⟨a, c (Finset.mem_singleton_self a), rfl⟩))
              (funext fun q => (MvPolynomial.eval_C a).symm)
    | add _ _ i j => exact (i.and j).mono fun b c => (c.1.and c.2).exists.elim fun _ c => l (c.1.add c.2)
                      (funext fun q => (map_add _ _ _).symm)
    | mul_X _ n i => exact i.mono fun b c => c.exists.elim fun _ c => l (c.mul (.gen (.inl ⟨n, rfl⟩)))
                      (funext fun q => by simp)
  obtain ⟨b, b1Impl, b2Impl⟩ := ((eventually_all.2 fun i => (eventually_all_finset s).2 fun x _ => k (P i x)).and
    (eventually_all.2 fun i => eventually_ge_atTop {u p i})).exists
  obtain ⟨M, hM⟩ := (eventually_all.2 fun i => (eventually_all_finset s).2 (b1Impl i)).exists
  have g : ∀ g ∈ Γ b, AnalyticAt ℂ g p ∧ g p ∈ b ∧ ∀ x ∈ s, submoduleAddSubmonoid (Γ b) p M M (natDegreeBound V x g) := by
    rintro _ (⟨i, rfl⟩ | ⟨a, m, rfl⟩)
    · exact ⟨(h i).1, b2Impl i (Finset.mem_singleton_self _), fun x c => (hM i x c).mono le_rfl le_rfl (hP i x).symm⟩
    · exact ⟨analyticAt_const, m, fun x _ => submoduleAddSubmonoid.zero.mono zero_le zero_le (valueEqZero_437 a).symm.eventuallyEq⟩
  have j : ∀ w : List ι, (∀ x ∈ w, x ∈ s) → submoduleAddSubmonoid (Γ b) p (((M + 1) ^ 2) ^ (w.length + 1) * w.length.factorial)
      ((M + 1) * (w.length + 1)) (jt V w F) := fun w c => by
    induction w with
    | nil => exact (submoduleAddSubmonoid.gen (.inl ⟨i₀, rfl⟩)).mono (Nat.succ_le_of_lt (by positivity)) (by simp) e.symm
    | cons x w ih =>
      refine ((ih fun y m => c y (.tail _ m)).natDegreeBound (fun a m => (g a m).1) fun a m => (g a m).2.2 x (c x (.head _))).mono
        ((Nat.mul_le_mul_left _ M.le_succ).trans_eq ?_) ?_ .rfl
      · rw [List.length_cons, Nat.factorial_succ, Nat.succ_eq_add_one]; ring
      · rw [List.length_cons, mul_add_one _ (w.length + 1)]; omega
  refine ⟨b, fun w c => (j w c).zModIff fun a m => Subring.subset_closure (g a m).2.1, fun R =>
    ⟨(M + 1) ^ 2 * max R 1 ^ (M + 1), fun σ r w c => ((j w c).le (le_max_right R 1) fun a m =>
      (r _ (g a m).2.1).trans (le_max_left _ _)).trans_eq ?_⟩⟩
  rw [mul_pow, pow_mul]; push_cast; ring

end PureShimura.GaloisActionOnPoints.CoprimeSupportSupMatrixToEData
