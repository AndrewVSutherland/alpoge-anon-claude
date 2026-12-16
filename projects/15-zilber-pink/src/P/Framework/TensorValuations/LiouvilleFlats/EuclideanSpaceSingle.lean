module

public import P.Framework.TensorValuations.LiouvilleFlats.DistNonneg
public import P.Framework.TensorValuations.LabelSpaceGeometry.DepthCondition
import P.Framework.TensorValuations.LiouvilleFlats.IooHasDerivAtCondition
import P.Framework.TensorValuations.LiouvilleFlats.DistBound

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

theorem MaxCondition_2.finsuppEqAdd {O : MemConstMaxMaxData} (h : MaxCondition_2 O) : FlatCondition_2 O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.comapSubmoduleIdentity_43 hF
  by_cases hn : ComputableIrreducibleCondition.IooHasDerivAtCondition_2 G
  · simp only [TensorValuation.comapSubmoduleIdentity_4] at hlt
    exact absurd (hn.distBound_43 (i 0) (i 1) (i 2) (i 3)) (not_le.2 hlt)
  · exact ComputableIrreducibleCondition.notForallNotLe hn hG

noncomputable def euclideanSpaceSingle (l : Fin 2 × Bool) : EuclideanPlane :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem injectiveInProof_36 : Function.Injective euclideanSpaceSingle := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [euclideanSpaceSingle]

private theorem oneLtNorm (l : Fin 2 × Bool) : 1 < ‖euclideanSpaceSingle l‖ ∧ ‖euclideanSpaceSingle l‖ ≤ 11 := by
  revert l
  simp only [Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  norm_num [euclideanSpaceSingle, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.lt_sqrt, Real.sqrt_le_left]

private theorem distIdentity_126 (b c : Bool) :
    dist (euclideanSpaceSingle (1, b)) (euclideanSpaceSingle (0, c)) ^ 2 = 128 := by
  cases b <;> cases c <;>
    norm_num [euclideanSpaceSingle, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sq_sqrt]

private theorem finCasesEq_11 (i : Fin 3) :
    euclideanSpaceSingle (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
      (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [euclideanSpaceSingle]

private theorem posBound_9 {Λ Q : Type} (pos : Λ → EuclideanPlane) (e : Fin 2 × Bool → Λ)
    (he : ∀ l, pos (e l) = euclideanSpaceSingle l) (G : IccMaxData Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (hMvPolynomialEqMul : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) →
      G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.distLeAdd O → F'.distLeAdd O) ∧ F'.IsPositivelyHomogeneous ∧ ∀ (x : LabelledTensor Λ) (N : ℝ), x.SupportBoxLogCardLE N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : e.Injective := fun l l' h =>
    injectiveInProof_36 (by simpa only [he] using congrArg pos h)
  have hsq : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← distIdentity_126 b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.valueNonneg_14 _ _) (hd _ _ fun i d h => ?_) 2
    cases hinj (Prod.mk.inj h).1
    cases hinj (Prod.mk.inj h).2
  rw [Fin.sum_univ_two, G.orCommEq (ι (e (0, true)))] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, hderImpl, aevalInProof_80⟩ := ComputableIrreducibleCondition.mulBoundInProof_90 G _ _ _ _ hδ hδ1
    (hsq true false) (hsq true true) (hsq false false) (hsq false true) hs
  obtain ⟨F', hHFInProof_15, hCone_19, hF'⟩ :=
    G.distNonneg _ _ _ r θ hr hθ hab hq hderImpl _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', hCone_19, hHFInProof_15, fun x N hN hx => ?_⟩
  choose l hAlgebraMapNeZero hl1Impl hlpImpl using fun v => ComputableIrreducibleCondition.distBound_50 (pos (x.y v)) (hx v)
  have hNeInProof : ∀ v i c, x.y v ≠ e (i, c) := fun v i c h => by
    have := hx v
    rw [h, he] at this
    linarith [(oneLtNorm (i, c)).1]
  refine (F'.logBoundAddLeAdd (x := { x with y := _ }) (r := 17 * δ) hN (pos ∘ x.y) (by linarith)
    fun v => ?_).trans
    ((add_le_add (hF' { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hAlgebraMapNeZero v, hl1Impl v⟩) fun v => ?_)
      le_rfl).trans_eq (by ring))
  · simp only [F'.d_eq_dist, Function.comp_apply, eq_sub_of_add_eq (hlpImpl v).symm, dist_sub_right]
    exact ComputableIrreducibleCondition.distBound_150 (hAlgebraMapNeZero v) (hl1Impl v) aevalInProof_80
  · refine (ComputableIrreducibleCondition.distLeMul_8 (hAlgebraMapNeZero v) (hl1Impl v) aevalInProof_80 (R := 1 + 11) (fun i => G.valueNonneg_14 _ _)
      (fun i => ?_) (fun i => ?_)).trans (by linarith)
    all_goals rw [hlpImpl v, ← finCasesEq_11 i, dist_add_right]
    · rw [← he]
      fin_cases i <;> exact hd _ _ fun j c h => hNeInProof v j c (Prod.mk.inj h).1
    · exact (dist_le_norm_add_norm _ _).trans (add_le_add (hx v) (oneLtNorm _).2)

theorem posBound (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlane)
    (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = euclideanSpaceSingle l) → ∀ (O : MemConstMaxMaxData) (G : TensorValuation Λ), G.distLeAdd O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.distLeAdd O ∧ F'.IsPositivelyHomogeneous ∧ ∀ (x : LabelledTensor Λ) (N : ℝ), x.SupportBoxLogCardLE N →
        (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, hValueNonneg, hδ1, hMulBound_30, hMvPolynomialEqMul⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨_, by positivity, min_le_left _ (min (κ / 34) ((κ / 2) ^ 2 / 816)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.comapSubmoduleIdentity_43 hG
  obtain ⟨F', hCone_19, hHFInProof_15, hF'⟩ := posBound_9 pos e he G' ι hValueNonneg hδ1 (by positivity : 0 ≤ κ / 2)
    (by linarith) (by simpa only [TensorValuation.comapSubmoduleIdentity_4] using hd) (by simpa only [TensorValuation.comapSubmoduleIdentity_4] using hs)
  refine ⟨F', hCone_19 O hG', hHFInProof_15, fun x N hN hx => (hF' x N hN hx).trans ?_⟩
  obtain ⟨A, -, hA⟩ := hN
  have inlInr : 0 ≤ N := (sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA
  change _ ≤ G'.val { x with y := ι ∘ x.y } + κ * N
  nlinarith [mul_le_mul_of_nonneg_right hMulBound_30 inlInr]

end ArithmeticProofFramework
