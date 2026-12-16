import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.TorsionPoints
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}
theorem castMatrixIdentity (R : Type) [CommRing R] (γ δ : submoduleAddSubmonoid g) : castMatrix R (γ * δ) = castMatrix R γ * castMatrix R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem castMatrixEqOne (R : Type) [CommRing R] : castMatrix R (1 : submoduleAddSubmonoid g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
def matrixInProof_14 (R : Type) [Field R] (γ : submoduleAddSubmonoid g) : Module.End R (matrixSymplecticGroup g R) :=
  LinearMap.mulRight R (castMatrix R γ⁻¹) ∘ₗ LinearMap.mulLeft R (castMatrix R γ)
theorem mulIdentity_1255 (R : Type) [CommRing R] (γ δ : submoduleAddSubmonoid g) (b : matrixSymplecticGroup g R) : castMatrixMatrix R γ (castMatrixMatrix R δ b) = castMatrixMatrix R (γ * δ) b := by
  simp only [castMatrixMatrix, _root_.mul_inv_rev, castMatrixIdentity, Matrix.mul_assoc]
theorem xIdentity_13 (R : Type) [CommRing R] (b : matrixSymplecticGroup g R) : castMatrixMatrix R 1 b = b := by
  simp only [castMatrixMatrix, inv_one, castMatrixEqOne, Matrix.one_mul, Matrix.mul_one]
theorem mulIdentity_111 (R : Type) [CommRing R] (γ : submoduleAddSubmonoid g) (a b : matrixSymplecticGroup g R) : castMatrixMatrix R γ (a * b) = castMatrixMatrix R γ a * castMatrixMatrix R γ b := by
  simp only [castMatrixMatrix, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (castMatrix R γ⁻¹), ← castMatrixIdentity, inv_mul_cancel, castMatrixEqOne, Matrix.one_mul]
theorem castMatrixIdentity_9 (γ : submoduleAddSubmonoid g) : (castMatrix ℚ γ).map (Rat.castHom ℝ) = castMatrix ℝ γ := by
  ext i j
  simp [castMatrix]
theorem castHomIdentity_12 (γ : submoduleAddSubmonoid g) (b : matrixSymplecticGroup g ℚ) : (castMatrixMatrix ℚ γ b).map (Rat.castHom ℝ) = castMatrixMatrix ℝ γ (b.map (Rat.castHom ℝ)) := by
  simp only [castMatrixMatrix, Matrix.map_mul, castMatrixIdentity_9]

theorem hconnSingleIdentity : IdealConditionCondition_3 := by
  intro j1Impl hValuationSubringGtPowerSeries coreInProof_16 a3 valuationPrimesMulVecLin G d e _ _ h S Γ hcov hconn g X 𝔫 hn
  constructor
  · have hle : ∀ a ∈ singleIdentity_5 (𝔫 : Set (matrixSymplecticGroup g ℚ)), a ∈ 𝔫 := fun a ha => Submodule.span_le (p := 𝔫.toSubmodule) |>.2 (by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact 𝔫.lie_mem hx hy) ha
    let 𝔡 : Lie g := { singleIdentity_5 (𝔫 : Set (matrixSymplecticGroup g ℚ)) with
      lie_mem' := fun hx hy => Submodule.subset_span ⟨_, hle _ hx, _, hle _ hy, rfl⟩ }
    obtain ⟨p, hp⟩ := hconn.nonempty
    refine valuationPrimesMulVecLin G d e h S Γ hcov hconn g X 𝔫 hn p hp 𝔡 ((a3 g _ _ (j1Impl g _ (X.analyticAtGtPolynomial p hp).2).2.1 ((coreInProof_16 g 𝔫).2 hn.sp)
      (coreInProof_16 g 𝔫).1 (hn.normal _ ⟨p, hp, rfl⟩)).trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    show x * y - y * x ∈ submoduleInProof_81 (𝔡 : Set (matrixSymplecticGroup g ℚ))
    clear hp hn
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, rfl⟩ := hy
        refine Submodule.subset_span ⟨a * b - b * a, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, ?_⟩
        ext i j
        simp [Matrix.mul_apply]
      | zero => simp
      | add y z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
      | smul t y _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
    | zero => simp
    | add x z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
    | smul t x _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
  · intro γ
    let 𝔪 : Lie g := { 𝔫.toSubmodule.comap (matrixInProof_14 ℚ (X.π γ)) with
      lie_mem' := fun {x y} hx hy => by
        show matrixInProof_14 ℚ (X.π γ) (x * y - y * x) ∈ 𝔫
        rw [map_sub]
        show castMatrixMatrix ℚ _ _ - castMatrixMatrix ℚ _ _ ∈ 𝔫
        rw [mulIdentity_111, mulIdentity_111]
        exact 𝔫.lie_mem hx hy }
    refine hn.least 𝔪 ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have h1 := Submodule.span_le (p := (submoduleInProof_81 𝔪).comap (matrixInProof_14 ℝ (X.π γ)⁻¹)) |>.2 (by
      rintro _ ⟨a, ha, rfl⟩
      refine Submodule.subset_span ⟨castMatrixMatrix ℚ (X.π γ)⁻¹ a, ?_, castHomIdentity_12 _ a⟩
      show castMatrixMatrix ℚ _ _ ∈ 𝔫
      rwa [mulIdentity_1255, mul_inv_cancel, xIdentity_13])
      (hn.diff _ ⟨_, hcov.intermediateFieldAlgebraicNumbers γ.1 γ.2 p hp, rfl⟩ _ ⟨_, hcov.intermediateFieldAlgebraicNumbers γ.1 γ.2 q hq, rfl⟩)
    rw [Submodule.mem_comap, map_sub] at h1
    have h2 : ∀ p ∈ S, matrixInProof_14 ℝ (X.π γ)⁻¹ (castAddNatAdd (X.pr (submoduleInProof_13 γ.1 p.2.1))) = castAddNatAdd (X.pr p.2.1) := fun p hp => by
      show castMatrixMatrix ℝ _ _ = _
      rw [X.zMod_5 γ p hp, ((hValuationSubringGtPowerSeries g).2.2 _).2 _ (X.analyticAtGtPolynomial p hp).2, mulIdentity_1255, inv_mul_cancel, xIdentity_13]
    rw [← h2 p hp, ← h2 q hq]
    exact h1

theorem hconnHq : SubmoduleConditionMvPolynomial := by
  intro hvImpl ht k4 G d e _ _ h S Γ hcov hconn g X p _ _ R q hq q' hq'
  obtain ⟨R1Impl, h1, h1Impl⟩ := (hvImpl g).2
  obtain ⟨Z, hρ, hd⟩ := ((ht g p Unit R).1 R1Impl).1
  obtain ⟨Z', hLamBound_4, hd', -⟩ := (ht g _ (p ⊕ Unit) Z).2
  have hAddBound_18 : ∀ (K : Type) [CommRing K] (A B : Matrix (p ⊕ Unit) (p ⊕ Unit) K),
      (blockDiagonal fun _ : p ⊕ Unit => A) *ᵥ (fun x => B x.1 x.2) = fun x => (A * B) x.1 x.2 := by
    intro K _ A B
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let Λ : Submodule ℤ ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) :=
    Submodule.span ℤ (Set.range fun γ : Γ => fun x => Z.ρ (X.π γ) x.1 x.2)
  have hΛ : ∀ γ : Γ, ∀ b ∈ Λ, Z'.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    refine Submodule.span_le (p := Λ.comap (Z'.ρ (X.π γ)).mulVecLin) |>.2 ?_ hb
    rintro _ ⟨δ, rfl⟩
    refine Submodule.subset_span ⟨γ * δ, ?_⟩
    simp only [mulVecLin_apply, hLamBound_4, hAddBound_18, map_mul]
  have key := k4 G d e h S Γ hcov hconn g X _ Z' Λ hΛ q hq q' hq' _ (Submodule.subset_span ⟨1, rfl⟩)
  let Φ : ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) →ₗ[ℝ] Matrix p p ℝ :=
    { toFun := fun t => (of fun i j => t (.inl i, .inl j)) - t (.inr (), .inr ()) • 1
      map_add' := fun t t' => by ext i j; simp; ring
      map_smul' := fun c t => by ext i j; simp; ring }
  set A := Submodule.span ℝ (Set.range fun γ : Γ => cardIdentity_2 (R.ρ (X.π γ)) - 1) with hA
  let ι : ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) →ₗ[ℤ] ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) :=
    (Int.castAddHom ℝ).toIntLinearMap.compLeft _
  have h2 := Submodule.span_le (p := A.comap Φ) |>.2 (by
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.span_le (p := ((A.comap Φ).restrictScalars ℤ).comap ι) |>.2 ?_ hb
    rintro _ ⟨γ, rfl⟩
    refine Submodule.subset_span ⟨γ, ?_⟩
    ext i j
    simp [Φ, ι, hρ, h1, cardIdentity_2]) key
  have h3 : (fun x : (p ⊕ Unit) × (p ⊕ Unit) => ((Z.ρ (X.π 1) x.1 x.2 : ℤ) : ℝ)) =
      fun x => (1 : Matrix _ _ ℝ) x.1 x.2 := by
    funext x
    simp [one_apply]
  rw [Submodule.mem_comap, h3, hd', hAddBound_18, mul_one, hd, h1Impl] at h2
  convert h2 using 1
  ext i j
  simp [Φ]

theorem lieAlgebraIff_3 {Γ : Type} [Group Γ] (π : Γ →* submoduleAddSubmonoid g) (R : Type) [Field R] (a : matrixSymplecticGroup g R) : CastMatrixSubmoduleCondition π R a ↔
    (a, LieAlgebra.ad R _ a) ∈ Submodule.span R (Set.range fun γ => (castMatrix R (π γ), matrixInProof_14 R (π γ)) - 1) := by
  have h : ∀ (s : Finset Γ) (t : Γ → R), (a, LieAlgebra.ad R _ a) = ∑ γ ∈ s, t γ • ((castMatrix R (π γ), matrixInProof_14 R (π γ)) - 1) ↔
      a = ∑ γ ∈ s, t γ • (castMatrix R (π γ) - 1) ∧ ∀ b, a * b - b * a = ∑ γ ∈ s, t γ • (castMatrixMatrix R (π γ) b - b) := fun s t => by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, LinearMap.ext_iff]
    simp only [LinearMap.sum_apply]
    rfl
  refine ⟨fun ⟨s, t, h1⟩ => (h s t).2 h1 ▸ sum_mem fun γ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩),
    fun h1 => ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  exact ⟨c.support, c, (h _ _).1 hc.symm⟩

theorem sumBoundHconn : SubmoduleConditionTorsionPoints := by
  intro sumBound hvImpl ht coreInProof_32 sumBoundCore G d e _ _ h S Γ hcov hconn g X
  obtain ⟨R, hρ, hd⟩ := sumBound g
  obtain ⟨V, hV, hV', -⟩ := (hvImpl g).1
  obtain ⟨Z, hZImpl, hZ'⟩ := ((ht g _ _ V).1 R).1
  have hNormLeX : ∀ γ (x y : nonUnitalSubalgebra g × nonUnitalSubalgebra g), R.ρ γ x y = γ.1 x.1 y.1 * (γ⁻¹).1 y.2 x.2 := fun γ x y => by
    have := congrFun (hρ γ (single y.1 y.2 1)) x
    have h2 : (fun e : nonUnitalSubalgebra g × nonUnitalSubalgebra g => (single y.1 y.2 1 : matrixSymplecticGroup g ℤ) e.1 e.2) = Pi.single y 1 := by
      funext e
      simp only [single, of_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
    rw [h2, mulVec_single_one] at this
    rw [show R.ρ γ x y = _ from this, Matrix.mul_apply, Finset.sum_eq_single y.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  have hRStrictBound : ∀ γ (b : matrixSymplecticGroup g ℝ) i j, (cardIdentity_2 (R.ρ γ) *ᵥ fun e => b e.1 e.2) (i, j) = castMatrixMatrix ℝ γ b i j := fun γ b i j => by
    simp only [cardIdentity_2, mulVec, dotProduct, castMatrixMatrix, castMatrix, hNormLeX, Matrix.mul_apply, map_apply, Int.cast_mul, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h1 : ∀ q ∈ S, ∀ q' ∈ S, CastMatrixSubmoduleCondition X.π ℝ (castAddNatAdd (X.pr q.2.1) - castAddNatAdd (X.pr q'.2.1)) := fun q hq q' hq' => by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (sumBoundCore G d e h S Γ hcov hconn g X _ Z q hq q' hq')
    rw [hZ', hV', Finsupp.sum] at hc
    refine ⟨c.support, c, ?_, fun b => ?_⟩
    · ext i j
      have := congrFun (congrFun hc (.inl i)) (.inl j)
      simpa [Matrix.sum_apply, hZImpl, hV, cardIdentity_2, castMatrix, one_apply] using this.symm
    · have h2 : R.matrixInProof_114 (castAddNatAdd (X.pr q.2.1) - castAddNatAdd (X.pr q'.2.1)) = ∑ γ ∈ c.support, c γ • (cardIdentity_2 (R.ρ (X.π γ)) - 1) := by
        ext i j
        have := congrFun (congrFun hc (.inr i)) (.inr j)
        simpa [Matrix.sum_apply, hZImpl, cardIdentity_2, one_apply] using this.symm
      ext i j
      rw [← congrFun (hd _ b) (i, j), h2, sum_mulVec]
      simp only [Finset.sum_apply, Matrix.sum_apply, smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply, Pi.sub_apply,
        hRStrictBound, Matrix.smul_apply, Matrix.sub_apply]
  refine ⟨h1, fun 𝔫 hn a ha => (lieAlgebraIff_3 _ _ _).2 ?_⟩
  set I := Submodule.span ℚ (Set.range fun γ : Γ => (castMatrix ℚ (X.π γ), matrixInProof_14 ℚ (X.π γ)) - 1) with hI
  have hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := fun x hx y hy => by
    have := Submodule.mul_mem_mul hx hy
    rw [hI, Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩
    have h2 : (castMatrix ℚ (X.π (γ * δ)), matrixInProof_14 ℚ (X.π (γ * δ))) =
        (castMatrix ℚ (X.π γ), matrixInProof_14 ℚ (X.π γ)) * (castMatrix ℚ (X.π δ), matrixInProof_14 ℚ (X.π δ)) := by
      rw [map_mul]
      exact Prod.ext (castMatrixIdentity _ _ _) (LinearMap.ext fun b => (mulIdentity_1255 ℚ _ _ b).symm)
    have h3 := I.sub_mem (I.sub_mem (Submodule.subset_span ⟨γ * δ, rfl⟩) (Submodule.subset_span ⟨γ, rfl⟩))
      (Submodule.subset_span ⟨δ, rfl⟩)
    beta_reduce at h3 ⊢
    rw [h2] at h3
    have h4 : ∀ u w : matrixSymplecticGroup g ℚ × Module.End ℚ (matrixSymplecticGroup g ℚ), (u - 1) * (w - 1) = u * w - 1 - (u - 1) - (w - 1) :=
      fun u w => by noncomm_ring
    rw [h4]
    exact h3
  let 𝔪 : Lie g := { I.comap (LinearMap.id.prod (LieAlgebra.ad ℚ (matrixSymplecticGroup g ℚ)).toLinearMap) with
    lie_mem' := fun {x y} hx hy => by
      show (⁅x, y⁆, LieAlgebra.ad ℚ _ ⁅x, y⁆) ∈ I
      rw [LieHom.map_lie]
      exact I.sub_mem (hmul _ hx _ hy) (hmul _ hy _ hx) }
  refine hn.least 𝔪 ?_ ha
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  refine (coreInProof_32 g _ _).2 fun l => Submodule.subset_span ((lieAlgebraIff_3 _ _ (Matrix.map _ l)).1 ?_)
  obtain ⟨s, t, h2, h3⟩ := h1 q hq q' hq'
  have hl : ∀ (x : ℝ) (y : ℚ), l (x * y) = l x * y := fun x y => by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hs : ∀ F : Γ → matrixSymplecticGroup g ℚ, (∑ γ ∈ s, t γ • (F γ).map (Rat.castHom ℝ)).map l = ∑ γ ∈ s, l (t γ) • F γ := fun F => by
    ext i j
    simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, Rat.coe_castHom, hl]
  have hsub : ∀ A B : matrixSymplecticGroup g ℚ, (A - B).map (Rat.castHom ℝ) = A.map (Rat.castHom ℝ) - B.map (Rat.castHom ℝ) :=
    fun A B => by ext i j; simp
  beta_reduce
  generalize castAddNatAdd (X.pr q.2.1) - castAddNatAdd (X.pr q'.2.1) = a at h2 h3
  clear * - hl hs hsub h2 h3
  refine ⟨s, fun γ => l (t γ), ?_, fun b => ?_⟩
  · rw [← hs, h2]
    simp only [hsub, castMatrixIdentity_9, Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))]
  · rw [← hs]
    simp only [hsub, castHomIdentity_12]
    rw [← h3]
    ext i j
    simp only [map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, Rat.coe_castHom, mul_comm ((b i _ : ℚ) : ℝ),
      hl, mul_comm (b i _)]

end OptimalSubvarieties.UniformizingMaps
