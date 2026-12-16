import Mathlib
import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn
import P.InvariantKernelsAndNorms.FixedLocusForms.SubringMatrixCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix Complex
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2

abbrev connectedComponentInSubset_3 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) : Dt := ⟨D.n, D.L, y, connectedComponentIn_subset _ _ hy⟩

theorem connectedComponentInPtsEq (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) : (connectedComponentInSubset_3 D y hy).X = D.X := by
  show connectedComponentIn (pts D.L) y = connectedComponentIn (pts D.L) D.y₀
  exact (connectedComponentIn_eq hy).symm

theorem mulGt_108 (D : Dt) (f g : MatrixMvPolynomialCondition D.n ℝ → ℂ) (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) :
    D.OpensDifferentiableAtToMulData (fun x => f x * g x) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  obtain ⟨ψ, hψ, hZModIdentity_11⟩ := hg
  exact ⟨fun z => φ z * ψ z, hφ.mul hψ, fun y hy => by simp only [hfφ y hy, hZModIdentity_11 y hy]⟩

theorem powGt_70 (D : Dt) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (hf : D.OpensDifferentiableAtToMulData f) (k : ℕ) : D.OpensDifferentiableAtToMulData (fun x => f x ^ k) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  exact ⟨fun z => φ z ^ k, hφ.pow k, fun y hy => by simp only [hfφ y hy]⟩

theorem matrixIdentity_553 {n : ℕ} (A B : FlipCondition n ℚ) : matrixInProof_6 (A * B) = matrixInProof_6 A * matrixInProof_6 B := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa [matrixInProof_6] using h

theorem castInProof_77 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (B : Matrix (Fin b) (Fin c) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa using h

theorem castInProof_48 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (x : MatrixMvPolynomialCondition b ℚ) :
    isAdicCompleteIdeal (A *ᵥ x) = A.map (Rat.cast : ℚ → ℝ) *ᵥ isAdicCompleteIdeal x := by
  ext i
  simp [isAdicCompleteIdeal, Matrix.mulVec, dotProduct]

theorem matrixIdentity_1026 (D : Dt) (ω : FlipCondition D.n ℚ) (hω : ω ∈ TrdegOverCondition_2 D) (x : MatrixMvPolynomialCondition D.n ℝ) :
    matrixInProof_6 ω * ad D.L ℝ x = ad D.L ℝ x * matrixInProof_6 ω := by
  have key : ∀ i, matrixInProof_6 ω * (D.L.c i).map (Int.cast : ℤ → ℝ) = (D.L.c i).map (Int.cast : ℤ → ℝ) * matrixInProof_6 ω := by
    intro i
    have h := hω (Pi.single i 1)
    have hs : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
      simp [ad, Pi.single_apply]
    rw [hs] at h
    have h2 := congrArg (fun M : FlipCondition D.n ℚ => M.map (Rat.cast : ℚ → ℝ)) h
    simp only [castInProof_77, Matrix.map_map] at h2
    have hc : ((Rat.cast : ℚ → ℝ) ∘ (Int.cast : ℤ → ℚ)) = (Int.cast : ℤ → ℝ) := by
      funext z; simp
    rw [hc] at h2
    exact h2
  simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, key]

theorem mulIdentity_836 (D : Dt) (P : FlipCondition D.n ℝ) (hP : P ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D)) (x : MatrixMvPolynomialCondition D.n ℝ) :
    P * ad D.L ℝ x = ad D.L ℝ x * P := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact matrixIdentity_1026 D ω hω x
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem mulIdentity_877 (D : Dt) (T : FlipCondition D.n ℝ) (hT : ∀ ω ∈ TrdegOverCondition_2 D, matrixInProof_6 ω * T = T * matrixInProof_6 ω) (Q : FlipCondition D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D)) : Q * T = T * Q := by
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hT ω hω
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem mulIdentity_1266 (D D' : Dt) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (hg : ∀ ω ∈ TrdegOverCondition_2 D', ∃ ω' ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), g * matrixInProof_6 ω = ω' * g) (P : FlipCondition D'.n ℝ)
    (hP : P ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D')) : ∃ Q ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), g * P = Q * g := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hg ω hω
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨naturalInProof_63, hQa, singleIdentity⟩ := ha
    obtain ⟨AlgebraicNumbersImpl, hQb, evalIdentity⟩ := hb
    exact ⟨naturalInProof_63 + AlgebraicNumbersImpl, Submodule.add_mem _ hQa hQb, by rw [Matrix.mul_add, singleIdentity, evalIdentity, Matrix.add_mul]⟩
  | smul r a _ ha =>
    obtain ⟨naturalInProof_63, hQa, singleIdentity⟩ := ha
    exact ⟨r • naturalInProof_63, Submodule.smul_mem _ r hQa, by rw [Matrix.mul_smul, singleIdentity, Matrix.smul_mul]⟩

theorem aEqB_102 {m p q : ℕ} (g : Matrix (Fin m) (Fin p) ℝ) (hg : g.rank = m) (A B : Matrix (Fin q) (Fin m) ℝ)
    (h : A * g = B * g) : A = B := by
  have htop : LinearMap.range g.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hg
  have hvImpl : ∀ y, A *ᵥ y = B *ᵥ y := by
    intro y
    have hy : y ∈ LinearMap.range g.mulVecLin := by rw [htop]; exact Submodule.mem_top
    obtain ⟨x, rfl⟩ := hy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]
  ext i k
  have := congrFun (hvImpl (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem existsDenLeRefl {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : ∃ B, DenMatrixCondition B α := by
  refine ⟨∏ i, ∏ j, (α i j).den, ∏ i, ∏ j, (α i j).den, ?_, le_refl _, ?_⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _
  · intro i j
    exact (Finset.dvd_prod_of_mem (fun j => (α i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (α i j).den) (Finset.mem_univ i))

theorem matrixIdentity_1156 (D₀ D D' : Dt) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ)
    (t₀ : FlipCondition D₀.n ℚ) (t : FlipCondition D.n ℚ) (t' : FlipCondition D'.n ℚ) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (ht : t * ι = ι * t₀) (htc : ∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω)
    (ht' : t' * ι' = ι' * t₀) (hMulIdentity_119 : ∀ ω ∈ TrdegOverCondition_2 D', ω * t' = t' * ω)
    (castInProof_97 : g * ι'.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ))
    (hg : ∀ ω ∈ TrdegOverCondition_2 D', ∃ ω' ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), g * matrixInProof_6 ω = ω' * g)
    (hspImpl : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : FlipCondition D'.n ℚ) (x : MatrixMvPolynomialCondition D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x}) : g * matrixInProof_6 t' = matrixInProof_6 t * g := by
  have isPreconnectedInProof_12 : ∀ Q ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), Q * matrixInProof_6 t = matrixInProof_6 t * Q := by
    intro Q hQ
    exact mulIdentity_877 D (matrixInProof_6 t) (fun ω hω => by rw [← matrixIdentity_553, ← matrixIdentity_553, htc ω hω]) Q hQ
  have hι : matrixInProof_6 t * ι.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ) * matrixInProof_6 t₀ := by
    simp only [matrixInProof_6]; rw [← castInProof_77, ← castInProof_77, ht]
  have hι' : matrixInProof_6 t' * ι'.map (Rat.cast : ℚ → ℝ) = ι'.map (Rat.cast : ℚ → ℝ) * matrixInProof_6 t₀ := by
    simp only [matrixInProof_6]; rw [← castInProof_77, ← castInProof_77, ht']
  have hgen : ∀ v : MatrixMvPolynomialCondition D'.n ℚ, g *ᵥ (matrixInProof_6 t' *ᵥ isAdicCompleteIdeal v) = matrixInProof_6 t *ᵥ (g *ᵥ isAdicCompleteIdeal v) := by
    intro v
    have hvImpl : v ∈ Submodule.span ℚ {v | ∃ (ω : FlipCondition D'.n ℚ) (x : MatrixMvPolynomialCondition D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x} := hspImpl Submodule.mem_top
    induction hvImpl using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ω, x, hω, rfl⟩ := hy
      obtain ⟨ω', hScIdentity_4, e⟩ := hg ω hω
      have h1 : isAdicCompleteIdeal (ω *ᵥ ι' *ᵥ x) = matrixInProof_6 ω *ᵥ (ι'.map (Rat.cast : ℚ → ℝ) *ᵥ isAdicCompleteIdeal x) := by
        rw [castInProof_48, castInProof_48] <;> rfl
      have hc : matrixInProof_6 t' * matrixInProof_6 ω = matrixInProof_6 ω * matrixInProof_6 t' := by rw [← matrixIdentity_553, ← matrixIdentity_553, hMulIdentity_119 ω hω]
      have key : g * (matrixInProof_6 t' * (matrixInProof_6 ω * ι'.map (Rat.cast : ℚ → ℝ))) =
          matrixInProof_6 t * (g * (matrixInProof_6 ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
        calc g * (matrixInProof_6 t' * (matrixInProof_6 ω * ι'.map (Rat.cast : ℚ → ℝ)))
            = g * (matrixInProof_6 ω * (matrixInProof_6 t' * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← Matrix.mul_assoc (matrixInProof_6 t'), hc, Matrix.mul_assoc]
          _ = ω' * (g * ι'.map (Rat.cast : ℚ → ℝ) * matrixInProof_6 t₀) := by
              rw [hι', ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = ω' * (matrixInProof_6 t * ι.map (Rat.cast : ℚ → ℝ)) := by rw [castInProof_97, ← hι]
          _ = matrixInProof_6 t * (ω' * ι.map (Rat.cast : ℚ → ℝ)) := by
              rw [← Matrix.mul_assoc, isPreconnectedInProof_12 ω' hScIdentity_4, Matrix.mul_assoc]
          _ = matrixInProof_6 t * (g * (matrixInProof_6 ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← castInProof_97, ← Matrix.mul_assoc ω', ← e, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.mulVec_mulVec]
      rw [key]
    | zero =>
      have hcqImpl : isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D'.n ℚ) = 0 := by ext i; simp [isAdicCompleteIdeal]
      simp [hcqImpl]
    | add a b _ _ ha hb =>
      have hcqImpl : isAdicCompleteIdeal (a + b) = isAdicCompleteIdeal a + isAdicCompleteIdeal b := by ext i; simp [isAdicCompleteIdeal]
      simp only [hcqImpl, Matrix.mulVec_add, ha, hb]
    | smul r a _ ha =>
      have hcqImpl : isAdicCompleteIdeal (r • a) = (r : ℝ) • isAdicCompleteIdeal a := by ext i; simp [isAdicCompleteIdeal]
      simp only [hcqImpl, Matrix.mulVec_smul, ha]
  ext a b
  have h := congrFun (hgen (Pi.single b 1)) a
  have hs : isAdicCompleteIdeal (Pi.single b (1 : ℚ)) = Pi.single b (1 : ℝ) := by
    ext i; by_cases h : i = b <;> simp [isAdicCompleteIdeal, Pi.single_apply, h]
  rw [hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single_one] using h


theorem matrixIdentity_970 (D : Dt) (α : FlipCondition D.n ℚ) (hα : D.subsemiringDep D α) (hdetImpl : IsUnit α.det) (Q : FlipCondition D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D)) : ∃ Q' ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), Q' * matrixInProof_6 α = matrixInProof_6 α * Q := by
  have hinv : α * α⁻¹ = 1 := Matrix.mul_nonsing_inv α hdetImpl
  have hinv' : α⁻¹ * α = 1 := Matrix.nonsing_inv_mul α hdetImpl
  have hMulIdentity_139 : ∀ x, α * ad D.L ℚ x = ad D.L ℚ (α *ᵥ x) * α := hα.2.2.1
  have h1 : ∀ z, α * ad D.L ℚ (α⁻¹ *ᵥ z) = ad D.L ℚ z * α := by
    intro z
    have := hMulIdentity_139 (α⁻¹ *ᵥ z)
    rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at this
  have hk : ∀ z, α⁻¹ * ad D.L ℚ z = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by
    intro z
    calc α⁻¹ * ad D.L ℚ z = α⁻¹ * ad D.L ℚ z * (α * α⁻¹) := by rw [hinv, mul_one]
      _ = α⁻¹ * (ad D.L ℚ z * α) * α⁻¹ := by simp only [mul_assoc]
      _ = α⁻¹ * (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * α⁻¹ := by rw [h1]
      _ = (α⁻¹ * α) * ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by simp only [mul_assoc]
      _ = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by rw [hinv', one_mul]
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq, rfl⟩ := hy
    refine ⟨matrixInProof_6 (α * q * α⁻¹), ⟨α * q * α⁻¹, ?_, rfl⟩ |> Submodule.subset_span, ?_⟩
    · intro z
      calc α * q * α⁻¹ * ad D.L ℚ z = α * (q * (α⁻¹ * ad D.L ℚ z)) := by simp only [mul_assoc]
        _ = α * (q * (ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹)) := by rw [hk z]
        _ = α * (ad D.L ℚ (α⁻¹ *ᵥ z) * q * α⁻¹) := by rw [← mul_assoc q, hq]
        _ = (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * (q * α⁻¹) := by simp only [mul_assoc]
        _ = (ad D.L ℚ z * α) * (q * α⁻¹) := by rw [h1]
        _ = ad D.L ℚ z * (α * q * α⁻¹) := by simp only [mul_assoc]
    · rw [← matrixIdentity_553, ← matrixIdentity_553]
      congr 1
      simp only [mul_assoc, hinv', mul_one]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨naturalInProof_63, hQa, singleIdentity⟩ := ha
    obtain ⟨AlgebraicNumbersImpl, hQb, evalIdentity⟩ := hb
    exact ⟨naturalInProof_63 + AlgebraicNumbersImpl, Submodule.add_mem _ hQa hQb, by rw [add_mul, mul_add, singleIdentity, evalIdentity]⟩
  | smul r a _ ha =>
    obtain ⟨naturalInProof_63, hQa, singleIdentity⟩ := ha
    exact ⟨r • naturalInProof_63, Submodule.smul_mem _ r hQa, by rw [smul_mul_assoc, mul_smul_comm, singleIdentity]⟩

theorem isUnitDet_21 (D : Dt) (α : FlipCondition D.n ℚ) (hu : IsUnit (matrixInProof_6 α).det) : IsUnit α.det := by
  have h : (matrixInProof_6 α).det = ((α.det : ℚ) : ℝ) := by
    have h := RingHom.map_det (Rat.castHom ℝ) α
    simpa [matrixInProof_6, RingHom.mapMatrix_apply] using h.symm
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h, h0, Rat.cast_zero] at hu
  exact not_isUnit_zero hu

theorem pushNegMulNonposOfNonnegOfNonpos (D : Dt) (Z Z' : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) (h : SecNilIsNilpotentSecData D Z y) (hZImpl : Z ≤ Z') : SecNilIsNilpotentSecData D Z' y := by
  refine ⟨h.1, fun a ha => ?_⟩
  have h1 := h.2 a ha
  have hq : 0 ≤ isAdicCompleteIdeal (zeroLocusGt a) ⬝ᵥ D.summableGtExp y *ᵥ isAdicCompleteIdeal (zeroLocusGt a) := by
    by_contra hneg
    push_neg at hneg
    have : (Z : ℝ) * (isAdicCompleteIdeal (zeroLocusGt a) ⬝ᵥ D.summableGtExp y *ᵥ isAdicCompleteIdeal (zeroLocusGt a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
    linarith
  calc (1 : ℝ) ≤ Z * (isAdicCompleteIdeal (zeroLocusGt a) ⬝ᵥ D.summableGtExp y *ᵥ isAdicCompleteIdeal (zeroLocusGt a)) := h1
    _ ≤ Z' * (isAdicCompleteIdeal (zeroLocusGt a) ⬝ᵥ D.summableGtExp y *ᵥ isAdicCompleteIdeal (zeroLocusGt a)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hZImpl) hq

def MatrixCondition_45 (c : ℕ) (D : Dt) (X : ℕ) (t : Fin 2 → FlipCondition D.n ℚ) (i : Fin 2) : Prop :=
  ∀ B (Z k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ), 0 < k → D.OpensDifferentiableAtToMulData f → ∀ l, KInProof D B (t i) l → ∀ x ∈ subgroupRingAut D (matrixInProof_6 l),
    (∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D k f y ≤ 1) → SecNilIsNilpotentSecData D Z x →
      ∃ y ∈ subgroupRingAut D (matrixInProof_6 l), SecNilIsNilpotentSecData D ((X + 2) ^ c) y ∧ idealEqLog D k f x ≤ (X + Z + 2) ^ (c * k) * idealEqLog D k f y

theorem matrixCondition_75 (c c' : ℕ) (hc : c ≤ c') (D : Dt) (X : ℕ) (t : Fin 2 → FlipCondition D.n ℚ) (i : Fin 2)
    (h : MatrixCondition_45 c D X t i) : MatrixCondition_45 c' D X t i := by
  intro B Z k f hk hf l hl x hx hbdImpl intermediateFieldAdjoin_53
  obtain ⟨y, hy, hHbc_2, hinImpl⟩ := h B Z k f hk hf l hl x hx hbdImpl intermediateFieldAdjoin_53
  refine ⟨y, hy, pushNegMulNonposOfNonnegOfNonpos D _ _ y hHbc_2 (Nat.pow_le_pow_right (by omega) hc), hinImpl.trans ?_⟩
  have h0 : 0 ≤ idealEqLog D k f y := by unfold idealEqLog; positivity
  apply mul_le_mul_of_nonneg_right _ h0
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hZImpl : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right k hc)

theorem existsMatrixMatrixCondition (hTR : FlipClosedCondition) (hMulDistinct_2 : ModelClosedConditionCondition) (hFI : SubmoduleMatrixAlgebraicCondition_2) (transcendentalZMod : PolynomialEvalCondition)
    (D₀ : Dt) (t₀ : Fin 2 → FlipCondition D₀.n ℚ) (hCardIdentity_4 : IsStarProjectionCondition D₀)
    (D' : Dt) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → FlipCondition D'.n ℚ) (hS' : IsStarProjectionCondition D')
    (hbc' : PrimeMatrixCondition D₀ D' ι' X' X') (hex' : matrixInProof_7 D' ι' t₀ t') (i : Fin 2) (y' : MatrixMvPolynomialCondition D'.n ℝ) (hy' : y' ∈ D'.X)
    (hRA : StarCastGtCondition D' (matrixInProof_6 (t' i))) (httImpl : t' i * t' i = 1) (intermediateFieldAdjoin_54 : aevalIff_2 (t' i) y' = y')
    (P : FlipCondition D'.n ℝ) (hPs : P ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D')) (hP0 : P ≠ 0) (logHeightInProof_11 : P * P = P)
    (hW : ∀ W : Submodule ℝ (MatrixMvPolynomialCondition D'.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ isKillingDistinct D'.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D'.pp y', aevalIff_2 (t' i) v = v → ad D'.L ℝ v *ᵥ x ∈ W) → W = ⊥) :
    ∃ c, ∀ D ι X t, IsStarProjectionCondition D → D'.n = D.n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → MatrixCondition_45 c D X t i := by
  have hX₁ : (connectedComponentInSubset_3 D' y' hy').X = D'.X := connectedComponentInPtsEq D' y' hy'
  have hHyIdentity_5 : StarCastGtCondition (connectedComponentInSubset_3 D' y' hy') (matrixInProof_6 (t' i)) := ⟨hRA.1, by rw [hX₁]; exact hRA.2⟩
  have hMatrixIdentity_221 : matrixInProof_6 (t' i) * matrixInProof_6 (t' i) = 1 := by
    rw [← matrixIdentity_553, httImpl]
    ext a b
    by_cases h : a = b <;> simp [matrixInProof_6, Matrix.one_apply, h]
  obtain ⟨c, hc⟩ := transcendentalZMod (connectedComponentInSubset_3 D' y' hy') (matrixInProof_6 (t' i)) P hHyIdentity_5 hMatrixIdentity_221 intermediateFieldAdjoin_54 hW hP0 logHeightInProof_11
    (fun x => mulIdentity_836 D' P hPs x)
  refine ⟨c, fun D ι X t hS hdim hbc hex => ?_⟩
  intro B Z k f hk hf l hl x hx hbdImpl intermediateFieldAdjoin_53
  obtain ⟨g, hHSHbc_2, castInProof_97, hHSHbc⟩ := hFI D₀ D' ι' D ι X' X' X X hCardIdentity_4 hS' hS hbc' hbc hdim
  obtain ⟨hHbc_4, -⟩ := hTR D' D g hHSHbc_2
  obtain ⟨hgr, hgn, hHbc, -⟩ := hHSHbc_2
  obtain ⟨α, ⟨hCardEqBy_37, hHbc_3, -⟩, hLogHeightIdentity_7⟩ := hl
  have hMatrixEqConnectedComponentInSubset : StarCastGtCondition D (matrixInProof_6 α) := connectedComponentIn_subset {g : FlipCondition D.n ℝ | StarCastGtCondition D g} 1 hHbc_3
  have hIsUnitEqMatrix_2 : IsUnit (matrixInProof_6 α) := (Matrix.isUnit_iff_isUnit_det _).2 hMatrixEqConnectedComponentInSubset.1.1
  have hconj : g * matrixInProof_6 (t' i) = matrixInProof_6 (t i) * g :=
    matrixIdentity_1156 D₀ D D' ι ι' (t₀ i) (t i) (t' i) g (hex i).1 (hex i).2 (hex' i).1 (hex' i).2 castInProof_97 hHSHbc
      hbc'.2.2.2.2.2
  have hMatrixIdentity_232 : matrixInProof_6 l * matrixInProof_6 α = matrixInProof_6 α * matrixInProof_6 (t i) := by rw [← matrixIdentity_553, ← matrixIdentity_553, hLogHeightIdentity_7]
  have coreInProof_95 : (matrixInProof_6 α * g) * matrixInProof_6 (t' i) = matrixInProof_6 l * (matrixInProof_6 α * g) := by
    rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, ← hMatrixIdentity_232, Matrix.mul_assoc]
  have hRI' : idealMvPolynomial_8 (connectedComponentInSubset_3 D' y' hy') D (matrixInProof_6 α * g) := by
    refine ⟨?_, hgn, ?_, ?_⟩
    · rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hMatrixEqConnectedComponentInSubset.1.1]
      exact hgr
    · intro z
      show matrixInProof_6 α * g * ad D'.L ℝ z = ad D.L ℝ ((matrixInProof_6 α * g) *ᵥ z) * (matrixInProof_6 α * g)
      rw [Matrix.mul_assoc, hHbc z, ← Matrix.mul_assoc, hMatrixEqConnectedComponentInSubset.1.2, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · show (matrixInProof_6 α * g) *ᵥ y' ∈ D.X
      rw [← Matrix.mulVec_mulVec]
      exact hMatrixEqConnectedComponentInSubset.2 _ (hHbc_4.1 hy')
  obtain ⟨hbij, -, -, reflInProof_11, j, hjm, hHyMatrix, hOrderEqBy, -⟩ := hTR (connectedComponentInSubset_3 D' y' hy') D (matrixInProof_6 α * g) hRI'
  have transvectionInProof_6 : ∀ z ∈ (connectedComponentInSubset_3 D' y' hy').X, cardEqT (connectedComponentInSubset_3 D' y' hy') z ≠ 0 := by
    intro z hz
    have h := ((hMulDistinct_2 (connectedComponentInSubset_3 D' y' hy') z hz).2.2.1 z hz).2.1
    exact norm_ne_zero_iff.2 h
  set f₁ : MatrixMvPolynomialCondition D'.n ℝ → ℂ := fun z => f ((matrixInProof_6 α * g) *ᵥ z) * (j z)⁻¹ ^ k with hf₁
  have sqrtLog_7 : ∀ z ∈ (connectedComponentInSubset_3 D' y' hy').X, idealEqLog (connectedComponentInSubset_3 D' y' hy') k f₁ z = idealEqLog D k f ((matrixInProof_6 α * g) *ᵥ z) := by
    intro z hz
    have iooCarrier_5 := (hOrderEqBy z hz).1
    have hj0 : j z ≠ 0 := by
      intro h0
      apply transvectionInProof_6 z hz
      rw [← iooCarrier_5, h0]
      simp
    have ha : 0 < ‖j z‖ := norm_pos_iff.2 hj0
    have hG : 0 ≤ cardEqT D ((matrixInProof_6 α * g) *ᵥ z) := norm_nonneg _
    simp only [idealEqLog, hf₁]
    rw [← iooCarrier_5, show (‖j z‖ ^ 2 * cardEqT D ((matrixInProof_6 α * g) *ᵥ z)) ^ k = (‖j z‖ ^ k) ^ 2 * cardEqT D ((matrixInProof_6 α * g) *ᵥ z) ^ k by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), norm_mul, norm_pow, norm_inv, inv_pow]
    field_simp
  have hHyIdentity_6 : (connectedComponentInSubset_3 D' y' hy').OpensDifferentiableAtToMulData f₁ :=
    mulGt_108 _ _ _ ((reflInProof_11 f).1 hf) (powGt_70 _ _ hHyMatrix.1 k)
  have hmapImpl : ∀ z ∈ subgroupRingAut (connectedComponentInSubset_3 D' y' hy') (matrixInProof_6 (t' i)), (matrixInProof_6 α * g) *ᵥ z ∈ subgroupRingAut D (matrixInProof_6 l) := by
    intro z hz
    refine ⟨hbij.1 hz.1, ?_⟩
    rw [Matrix.mulVec_mulVec, ← coreInProof_95, ← Matrix.mulVec_mulVec, hz.2]
  have hDNeTop : ∀ z ∈ subgroupRingAut (connectedComponentInSubset_3 D' y' hy') (matrixInProof_6 (t' i)), idealEqLog (connectedComponentInSubset_3 D' y' hy') k f₁ z ≤ 1 := by
    intro z hz
    rw [sqrtLog_7 z hz.1]
    exact hbdImpl _ (hmapImpl z hz)
  have hcen : ∀ ω : FlipCondition D.n ℝ, ω * (matrixInProof_6 α * g) = (matrixInProof_6 α * g) * P → ω ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D) := by
    intro ω hω
    obtain ⟨Q, hQ, hgPImpl⟩ := mulIdentity_1266 D D' g hHSHbc P hPs
    obtain ⟨Q', hQ', hAlgebraMapIdentity_58⟩ := matrixIdentity_970 D α hCardEqBy_37 (isUnitDet_21 D α hMatrixEqConnectedComponentInSubset.1.1) Q hQ
    have e1 : (ω * matrixInProof_6 α) * g = (Q' * matrixInProof_6 α) * g := by
      calc (ω * matrixInProof_6 α) * g = ω * (matrixInProof_6 α * g) := Matrix.mul_assoc _ _ _
        _ = matrixInProof_6 α * g * P := hω
        _ = matrixInProof_6 α * (g * P) := Matrix.mul_assoc _ _ _
        _ = matrixInProof_6 α * (Q * g) := by rw [hgPImpl]
        _ = (matrixInProof_6 α * Q) * g := (Matrix.mul_assoc _ _ _).symm
        _ = (Q' * matrixInProof_6 α) * g := by rw [hAlgebraMapIdentity_58]
    have e2 := aEqB_102 g (hgr.trans hgn) _ _ e1
    have hRootsEqMultiset : (matrixInProof_6 α).rank = D.n := by
      rw [Matrix.rank_of_isUnit _ hIsUnitEqMatrix_2, Fintype.card_fin]
    have e3Impl := aEqB_102 (matrixInProof_6 α) hRootsEqMultiset _ _ e2
    rw [e3Impl]
    exact hQ'
  obtain ⟨x₁, hx₁, hgx⟩ := hbij.2.2 hx.1
  have hgx' : (matrixInProof_6 α * g) *ᵥ x₁ = x := hgx
  have hHyEqBy : x₁ ∈ subgroupRingAut (connectedComponentInSubset_3 D' y' hy') (matrixInProof_6 (t' i)) := by
    refine ⟨hx₁, ?_⟩
    apply hbij.2.1 (hHyIdentity_5.2 x₁ hx₁) hx₁
    show (matrixInProof_6 α * g) *ᵥ (matrixInProof_6 (t' i) *ᵥ x₁) = (matrixInProof_6 α * g) *ᵥ x₁
    rw [Matrix.mulVec_mulVec, coreInProof_95, ← Matrix.mulVec_mulVec, hgx', hx.2]
  obtain ⟨y₁, hy₁, hHbc_2, hinImpl⟩ := hc D (matrixInProof_6 α * g) X Z k f₁ hS hRI' hcen hbc.2.2.2.2.1 hk hHyIdentity_6 hDNeTop x₁ hHyEqBy
    ((congrArg (SecNilIsNilpotentSecData D Z) hgx').mpr intermediateFieldAdjoin_53)
  refine ⟨(matrixInProof_6 α * g) *ᵥ y₁, hmapImpl y₁ hy₁, hHbc_2, ?_⟩
  have e1 := sqrtLog_7 x₁ hx₁
  have e2 := sqrtLog_7 y₁ hy₁.1
  rw [hgx'] at e1
  rw [← e1]
  exact le_of_le_of_eq hinImpl (congrArg _ e2)

theorem hbcInProof (hTR : FlipClosedCondition) (hMulDistinct_2 : ModelClosedConditionCondition) (hFI : SubmoduleMatrixAlgebraicCondition_2) (transcendentalZMod : PolynomialEvalCondition) (hBC : ContainsSpecialLinearAevalIff) (hHK : SubsemiringDepMatrixCondition_3) : ForAllDataMatrixCondition_3 := by
  intro D₀ y₀ t₀ hCutEqMin n
  obtain ⟨cBImpl, τB, -, hB⟩ := hBC D₀ y₀ t₀ hCutEqMin n
  obtain ⟨cH, hH⟩ := hHK n
  have hCardIdentity_4 : IsStarProjectionCondition D₀ := hCutEqMin.existsMvPolynomialIdeal.1
  have hy₀ : y₀ ∈ D₀.X := hCutEqMin.existsMvPolynomialIdeal.2.2.2
  have hallImpl : ∀ (m : ℕ) (i : Fin 2), ∃ c, ∀ D ι X t, IsStarProjectionCondition D → D.n ≤ n → D.n = m → PrimeMatrixCondition D₀ D ι X X →
      matrixInProof_7 D ι t₀ t → MatrixCondition_45 c D X t i := by
    intro m i
    by_cases hm : ∃ (D' : Dt) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → FlipCondition D'.n ℚ),
        IsStarProjectionCondition D' ∧ D'.n ≤ n ∧ D'.n = m ∧ PrimeMatrixCondition D₀ D' ι' X' X' ∧ matrixInProof_7 D' ι' t₀ t'
    · obtain ⟨D', ι', X', t', hS', hn', hm', hbc', hex'⟩ := hm
      obtain ⟨-, -, -, hBi⟩ := hB D' ι' X' t' hS' hn' hbc' hex'
      obtain ⟨hIso, httImpl, intermediateFieldAdjoin_54, ⟨P, hPs, hP0, logHeightInProof_11, hW⟩, -⟩ := hBi i
      have hy' : aevalIff_2 ι' y₀ ∈ D'.X := hbc'.2.2.2.1 y₀ hy₀
      obtain ⟨B₀, hB₀⟩ := existsDenLeRefl (t' i)
      have hRA : StarCastGtCondition D' (matrixInProof_6 (t' i)) :=
        (hH D' X' hn' hS' hbc'.2.2.2.2.1 B₀ (t' i) (aevalIff_2 ι' y₀) 0 hIso hB₀).1
      obtain ⟨c, hc⟩ := existsMatrixMatrixCondition hTR hMulDistinct_2 hFI transcendentalZMod D₀ t₀ hCardIdentity_4 D' ι' X' t' hS' hbc' hex' i (aevalIff_2 ι' y₀) hy' hRA httImpl intermediateFieldAdjoin_54
        P hPs hP0 logHeightInProof_11 hW
      exact ⟨c, fun D ι X t hS _ hD hbc hex => hc D ι X t hS (hm'.trans hD.symm) hbc hex⟩
    · exact ⟨0, fun D ι X t hS hn hD hbc hex => absurd ⟨D, ι, X, t, hS, hn, hD, hbc, hex⟩ hm⟩
  choose cf hcf using hallImpl
  refine ⟨∑ m ∈ Finset.range (n + 1), ∑ j, cf m j, (), trivial, fun D ι X t hS hn hbc hex => ?_⟩
  intro B Z k f hk hf i l hl x hx hbdImpl intermediateFieldAdjoin_53
  have hle : cf D.n i ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j := by
    calc cf D.n i ≤ ∑ j, cf D.n j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j :=
        Finset.single_le_sum (f := fun m => ∑ j, cf m j) (fun m _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  exact matrixCondition_75 _ _ hle D X t i (hcf D.n i D ι X t hS hn rfl hbc hex) B Z k f hk hf l hl x hx hbdImpl intermediateFieldAdjoin_53

end PureShimura.FixedLocusForms
