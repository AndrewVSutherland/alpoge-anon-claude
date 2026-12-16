import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.Derivation

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties
open Set SmoothHypersurfaces

theorem derivationCondition_14 : CramerGeneratesSolutionsGlobalData → IsAlgClosedDerivationCondition → DerivationCondition_8 → MatrixConditionCondition_7 → IsAlgClosedMatrixConditionCondition := by
  intro _ ofRealIdentity smImpl algebraMapIdentity_3 k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ hk σ J J' H _ _ _ κ _ u u' θ ϑ ν G G' P M a b B hp hs hB hf h0
  obtain ⟨L, _, _, j, δ', hb', hj, hd, top, nm, ga⟩ := ofRealIdentity k E p _ δ₀ hb
  let A' : Subalgebra ℂ L := Algebra.adjoin ℂ (range fun i => j (y i))
  have io : ∀ x ∈ A, j x ∈ A' := fun x hx => LiftAddHomApplyLiftAddHomApplyTheory.finrankBound_4 j hj (fun i => (y i : E)) x (hr.gen.le hx)
  let mvPolynomialInProof_56 : A →+* A' := (j.comp (A.val : A →+* E)).codRestrict A' fun x => io x x.2
  have mvPolynomialIff : ∀ c, ∀ x ∈ A', δ' c x ∈ A' := fun c => LiftAddHomApplyLiftAddHomApplyTheory.mvPolynomialIffMatrix (δ' c) (by
    rintro _ ⟨i, rfl⟩
    exact (hd c _).symm ▸ io _ (hr.keep c _ (y i).2))
  let derivationDerivation_2 : Fin p → Derivation ℂ A' A' := fun c => LiftAddHomApplyLiftAddHomApplyTheory.derivationInProof_58 A' (δ' c) (mvPolynomialIff c)
  have _i := hr.mvPolynomialEqEval
  have hr' : SignTypeCondition_2 (fun i => (mvPolynomialInProof_56 (τ i) : L)) δ' (fun i => (mvPolynomialInProof_56 (y i) : L)) A' :=
    ⟨rfl, LiftAddHomApplyLiftAddHomApplyTheory.mvPolynomialEqEval j A _ io top, by
      rintro _ ⟨i, rfl⟩
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      exact ⟨l, congrArg j hl⟩, mvPolynomialIff⟩
  let res : (A' →ₐ[ℂ] ℂ) → A →ₐ[k] ℂ := fun φ => ⟨(φ : A' →+* ℂ).comp mvPolynomialInProof_56, fun c =>
    (congrArg φ (Subtype.ext (hj c) : mvPolynomialInProof_56 (algebraMap k A c) = algebraMap ℂ A' (algebraMap k ℂ c))).trans (φ.commutes _)⟩
  obtain ⟨s1, s2, s3Impl⟩ := smImpl k ℂ A A' J J' σ p u u' θ ϑ ν mvPolynomialInProof_56 δ derivationDerivation_2 G G' P res (fun _ _ => rfl)
    (fun c x => Subtype.ext ((hd c x).trans (congrArg j (hδ c x).symm))) hs
  obtain ⟨h₀, hM, hu⟩ := h0
  obtain ⟨n, π', hπ, hO⟩ := algebraMapIdentity_3 L p m A' (fun i => mvPolynomialInProof_56 (τ i)) δ' derivationDerivation_2 (fun i => mvPolynomialInProof_56 (y i)) hb' hr' (fun _ _ => rfl) σ J J' H κ u u' θ ϑ ν
    (toAffinePoint mvPolynomialInProof_56 G) (toAffinePoint mvPolynomialInProof_56 G') (P.toAffinePoint mvPolynomialInProof_56) (fun h => (M h).map mvPolynomialInProof_56) (fun h => mvPolynomialInProof_56 ∘ a h) (fun h => mvPolynomialInProof_56 (b h)) B hp s1
    (fun φ => by rw [s2]; exact hB (res φ)) (fun h => s3Impl _ _ _ _ (hf h))
    ⟨h₀, by rw [hM]; exact Matrix.map_one _ (map_zero _) (map_one _), hu.map mvPolynomialInProof_56⟩
  have on : ∀ i, ((ackMembership (fun i => mvPolynomialInProof_56 (τ i)) i : A') : L) = j (ackMembership τ i : A) := fun i => by
    refine Fin.cases ?_ (fun _ => rfl) i
    exact (map_one j).symm
  have sp : ∀ I, π' I ∈ Submodule.span ℂ (range j) := fun I => nm _ fun O ho hs => by
    have b0Impl : (b h₀ : E) ≠ 0 := (hu.map (A.val : A →+* E)).ne_zero
    have h1 := hO O ho h₀ (fun β => hs ⟨_, rfl⟩) ((LiftAddHomApplyLiftAddHomApplyTheory.maximalIdealEqOne O).2
      ⟨(map_ne_zero j).2 b0Impl, hs ⟨_, rfl⟩, hs ⟨(b h₀ : E)⁻¹, map_inv₀ j _⟩⟩) 0 I
    have e : (fun (t : Fin n) c => (((M h₀).map mvPolynomialInProof_56 (I t) c : A') : L)) = fun t c => if I t = c then (1 : L) else 0 := by
      funext t c
      rw [hM, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_apply]
      split_ifs <;> rfl
    have h2 : (1 : L) * singleIdentity_2 π' (fun (t : Fin n) c => (((M h₀).map mvPolynomialInProof_56 (I t) c : A') : L)) ∈ O := h1
    rw [one_mul, e, singleIdentity_2, LiftAddHomApplyLiftAddHomApplyTheory.sumIdentity_281] at h2
    exact h2
  obtain ⟨q, c, x, hc, hx⟩ := LiftAddHomApplyLiftAddHomApplyTheory.powerSeriesExpand j hj π' sp
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra n
    refine hπ (funext fun I => (hx I).trans (Finset.sum_eq_zero fun l _ => ?_))
    rw [not_not.1 (not_exists.1 n l), Pi.zero_apply, map_zero, smul_zero]
  refine ⟨n, x l, hl, fun O ho h ha hvImpl i I => ?_⟩
  obtain ⟨O', ho', cm, valuationLtIsAlgebraic⟩ := ga O ho
  have up : ∀ z ∈ O, j z ∈ O' := fun z hz => ValuationSubring.mem_comap.1 (cm.symm ▸ hz)
  obtain ⟨v0, v1, v2⟩ := (LiftAddHomApplyLiftAddHomApplyTheory.maximalIdealEqOne O).1 hvImpl
  have h1 := hO O' ho' h (fun β => up _ (ha β)) ((LiftAddHomApplyLiftAddHomApplyTheory.maximalIdealEqOne O').2
    ⟨(map_ne_zero j).2 v0, up _ v1, (map_inv₀ j (b h : E)) ▸ up _ v2⟩) i I
  refine valuationLtIsAlgebraic q c (fun l => (ackMembership τ i : A) * singleIdentity_2 (x l) fun t c => (M h (I t) c : E)) hc ?_ l
  rw [on, show π' = _ from funext hx] at h1
  exact LiftAddHomApplyLiftAddHomApplyTheory.aevalIdentity_122 j c x (ackMembership τ i : A) (fun t c => (M h (I t) c : E)) ▸ h1

end ProjectiveVarieties
