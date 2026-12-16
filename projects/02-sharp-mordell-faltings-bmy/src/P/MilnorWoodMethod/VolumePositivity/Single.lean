import Mathlib

namespace Arithmetic.MilnorWood.VolumePositivity.NormSingleSingleZeroTheory

private lemma normIdentity_81 (i : Fin 3) (t : ℝ) : ‖(Pi.single i t : Fin 3 → ℝ)‖ = |t| := by
  rw [← Real.norm_eq_abs]
  exact Pi.norm_single (G := fun _ : Fin 3 => ℝ) t

private lemma singleLeNorm_3 (z : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    ‖z + Pi.single i t‖ ≤ ‖z‖ + |t| := by
  rw [← normIdentity_81 i t]
  exact norm_add_le z _

private lemma singleLeNorm_2 (z : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    ‖z - Pi.single i t‖ ≤ ‖z‖ + |t| := by
  rw [← normIdentity_81 i t]
  exact norm_sub_le z _

private lemma singleIdentity_170 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem singleInProof_22 {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {D : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {δ r l : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r) (hl : 1 ≤ l) (hOneLeMin : 1 ≤ min r 1 / 2 * l * δ)
    (hrlImpl : 2 * (1 + c) ≤ r * l)
    (hE : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    {y : Fin 3 → ℝ} (hy : ‖y - l • x‖ ≤ 1) {h h' b' : ℝ} {b : Fin 3 → ℝ}
    (h1 : v (y - Pi.single 0 l⁻¹) ≤ h') (h2 : ∀ t, h' + t * b' ≤ v (y + Pi.single 0 t))
    (h3 : h' + c * b' ≤ h) (h4 : ∀ i t, h + t * b i ≤ v (y + Pi.single 0 (c : ℝ) + Pi.single i t)) :
    l ^ n * (c * D (Pi.single 0 1) - (1 + c) * (‖D‖ + 4) * δ) ≤
        h - l ^ (n + 1) * v x - l ^ n * D (y - l • x) ∧
      h - l ^ (n + 1) * v x - l ^ n * D (y - l • x) ≤ l ^ n * (c * D (Pi.single 0 1) + (1 + c) * δ) ∧
      ∀ i, |b i - l ^ n * D (Pi.single i 1)| ≤ l ^ n * ((2 + c + (1 + c) * (‖D‖ + 4)) * δ) := by
  set τ := min r 1 / 2 with matrixInProof_982
  set e := y - l • x with hedef
  set G := ‖D‖ with hGdef
  set L := l ^ n with hLdef
  set P := l ^ (n + 1) with hPdef
  set V := v x with hVdef
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hL0Impl : 0 < L := pow_pos hAlgebraMapNeZero n
  have hG0Impl : 0 ≤ G := norm_nonneg D
  have inlInProof_57 : 0 < τ := by
    have : 0 < min r 1 := lt_min hr one_pos
    linarith
  have hAevalEqAlgebraMap_5 : τ ≤ r / 2 := by
    have : min r 1 ≤ r := min_le_left r 1
    linarith
  have hτ1 : τ ≤ 1 / 2 := by
    have : min r 1 ≤ 1 := min_le_right r 1
    linarith
  set u := τ * l with hudef
  have hu0 : 0 < u := mul_pos inlInProof_57 hAlgebraMapNeZero
  have hSubmoduleDepEqPowBound : 1 ≤ u * δ := by rw [hudef]; linarith
  have hu1 : 1 ≤ u := by nlinarith
  have hMulEqCastNonneg_2 : 2 ≤ r * l := by nlinarith
  have valueNeZero_14 : u ≤ r * l / 2 := by
    rw [hudef]
    have := mul_le_mul_of_nonneg_right hAevalEqAlgebraMap_5 hAlgebraMapNeZero.le
    linarith
  have hInvPosIdentity_7 : 0 < l⁻¹ := inv_pos.mpr hAlgebraMapNeZero
  have hInvLeOneOfOneLeIdentity_4 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have hByIdentity_648 : l⁻¹ ≤ δ := by
    have h' : l⁻¹ ≤ τ * δ := by
      rw [inv_le_iff_one_le_mul₀ hAlgebraMapNeZero]
      nlinarith
    nlinarith
  have hbound : ∀ z, |D z| ≤ G * ‖z‖ := fun z => by
    simpa [Real.norm_eq_abs] using D.le_opNorm z
  have hgi : ∀ i, |D (Pi.single i 1)| ≤ G := fun i => by
    have := hbound (Pi.single i 1)
    rwa [normIdentity_81, abs_one, mul_one] at this
  have hgeImpl : |D e| ≤ G := by
    have := hbound e
    nlinarith [norm_nonneg e]
  have hlowImpl : ∀ z, ‖z‖ ≤ r * l → P * V + L * D z - δ * L * ‖z‖ ≤ v (l • x + z) := fun z hz => by
    have := (abs_le.mp (hE z hz)).1
    linarith
  have complexInProof_26 : ∀ z, ‖z‖ ≤ r * l → v (l • x + z) ≤ P * V + L * D z + δ * L * ‖z‖ := fun z hz => by
    have := (abs_le.mp (hE z hz)).2
    linarith
  have hy' : y = l • x + e := by rw [hedef]; abel
  set g0Impl := D (Pi.single 0 1) with singleInProof_54
  have hv1 : P * V + L * D e - L * (l⁻¹ * g0Impl) - 2 * δ * L ≤ v (y - Pi.single 0 l⁻¹) := by
    have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
      have := singleLeNorm_2 e 0 l⁻¹
      rw [abs_of_pos hInvPosIdentity_7] at this
      linarith
    have := hlowImpl (e - Pi.single 0 l⁻¹) (by linarith)
    rw [map_sub, singleIdentity_170] at this
    have hptImpl : l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ := by rw [hy']; abel
    rw [hptImpl] at this
    have : δ * L * ‖e - Pi.single 0 l⁻¹‖ ≤ δ * L * 2 :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  have hv2Impl : v (y + Pi.single 0 (-u)) ≤ P * V + L * D e - L * (u * g0Impl) + δ * L * (1 + u) := by
    have hz : ‖e + Pi.single 0 (-u)‖ ≤ 1 + u := by
      have := singleLeNorm_3 e 0 (-u)
      rw [abs_neg, abs_of_pos hu0] at this
      linarith
    have := complexInProof_26 (e + Pi.single 0 (-u)) (by linarith)
    rw [map_add, singleIdentity_170] at this
    have hptImpl : l • x + (e + Pi.single 0 (-u)) = y + Pi.single 0 (-u) := by rw [hy']; abel
    rw [hptImpl] at this
    have : δ * L * ‖e + Pi.single 0 (-u)‖ ≤ δ * L * (1 + u) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    nlinarith
  have hb' : L * (g0Impl - (G + 4) * δ) ≤ b' := by
    have h2' := h2 (-u)
    have key : u * (L * (g0Impl - (G + 4) * δ)) ≤ u * b' := by
      have hg0 : l⁻¹ * g0Impl ≤ G := by
        have h' : l⁻¹ * g0Impl ≤ l⁻¹ * |g0Impl| := mul_le_mul_of_nonneg_left (le_abs_self g0Impl) hInvPosIdentity_7.le
        have h'' : l⁻¹ * |g0Impl| ≤ 1 * G := mul_le_mul hInvLeOneOfOneLeIdentity_4 (hgi 0) (abs_nonneg _) zero_le_one
        linarith
      have hmainImpl : L * (u * g0Impl) - L * (l⁻¹ * g0Impl) - δ * L * (3 + u) ≤ u * b' := by linarith
      have hG3 : L * (G + 3) ≤ L * ((G + 3) * (u * δ)) := by
        apply mul_le_mul_of_nonneg_left _ hL0Impl.le
        exact le_mul_of_one_le_right (by linarith) hSubmoduleDepEqPowBound
      have hAddLeL : L * (l⁻¹ * g0Impl) ≤ L * G := mul_le_mul_of_nonneg_left hg0 hL0Impl.le
      have hMvPolynomialIdentity_30 : δ * L ≤ 1 * L := mul_le_mul_of_nonneg_right hδ1 hL0Impl.le
      linarith
    exact le_of_mul_le_mul_left key hu0
  have hCoeffIdentity : L * (c * g0Impl - (1 + c) * (G + 4) * δ) ≤ h - P * V - L * D e := by
    have hg0 : l⁻¹ * g0Impl ≤ G * δ := by
      have := hgi 0
      have : l⁻¹ * g0Impl ≤ l⁻¹ * |g0Impl| := mul_le_mul_of_nonneg_left (le_abs_self g0Impl) hInvPosIdentity_7.le
      have : l⁻¹ * |g0Impl| ≤ δ * G := mul_le_mul hByIdentity_648 (hgi 0) (abs_nonneg _) hδ.le
      linarith
    have hcb : c * (L * (g0Impl - (G + 4) * δ)) ≤ c * b' := mul_le_mul_of_nonneg_left hb' hc0
    have : L * (l⁻¹ * g0Impl) ≤ L * (G * δ) := mul_le_mul_of_nonneg_left hg0 hL0Impl.le
    have : 0 ≤ δ * L := by positivity
    linarith
  refine ⟨hCoeffIdentity, ?_, ?_⟩
  ·
    have hOrderBound := h4 0 0
    rw [Pi.single_zero, add_zero, zero_mul, add_zero] at hOrderBound
    have hz : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
      have := singleLeNorm_3 e 0 (c : ℝ)
      rw [abs_of_nonneg hc0] at this
      linarith
    have := complexInProof_26 (e + Pi.single 0 (c : ℝ)) (by linarith)
    rw [map_add, singleIdentity_170] at this
    have hptImpl : l • x + (e + Pi.single 0 (c : ℝ)) = y + Pi.single 0 (c : ℝ) := by rw [hy']; abel
    rw [hptImpl] at this
    have : δ * L * ‖e + Pi.single 0 (c : ℝ)‖ ≤ δ * L * (1 + c) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  ·
    intro i
    set gi := D (Pi.single i 1) with singleInProof_51
    set C1 := (1 + c) * (G + 4) with hcomapImpl
    have hcomapImpl : 0 ≤ C1 := by positivity
    have hCardBound_12 : ∀ s : ℝ, |s| = u →
        v (y + Pi.single 0 (c : ℝ) + Pi.single i s) ≤ P * V + L * D e + L * (c * g0Impl) + L * (s * gi)
          + δ * L * (1 + c + u) := by
      intro s hs
      have hz : ‖e + Pi.single 0 (c : ℝ) + Pi.single i s‖ ≤ 1 + c + u := by
        have h1Impl := singleLeNorm_3 (e + Pi.single 0 (c : ℝ)) i s
        have h2' := singleLeNorm_3 e 0 (c : ℝ)
        rw [abs_of_nonneg hc0] at h2'
        rw [hs] at h1Impl
        linarith
      have := complexInProof_26 (e + Pi.single 0 (c : ℝ) + Pi.single i s) (by linarith)
      rw [map_add, map_add, singleIdentity_170 D 0, singleIdentity_170 D i] at this
      have hptImpl : l • x + (e + Pi.single 0 (c : ℝ) + Pi.single i s) =
          y + Pi.single 0 (c : ℝ) + Pi.single i s := by rw [hy']; abel
      rw [hptImpl] at this
      have : δ * L * ‖e + Pi.single 0 (c : ℝ) + Pi.single i s‖ ≤ δ * L * (1 + c + u) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      linarith
    have hMatrixNonneg_4 := hCardBound_12 u (abs_of_pos hu0)
    have hAbsNegIdentity := hCardBound_12 (-u) (by rw [abs_neg, abs_of_pos hu0])
    have hSingle_3 := h4 i u
    have hAddEqMulLeMulRight := h4 i (-u)
    have hupImpl : u * (b i - L * gi) ≤ L * δ * (1 + c + C1 + u) := by linarith
    have hdn : -(L * δ * (1 + c + C1 + u)) ≤ u * (b i - L * gi) := by linarith
    have hfin : L * δ * (1 + c + C1 + u) ≤ u * (L * ((2 + c + C1) * δ)) := by
      have h' : (1 + c + C1) * 1 ≤ (1 + c + C1) * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
      have hLocEqBy_13 : 0 ≤ L * δ := by positivity
      have := mul_le_mul_of_nonneg_left h' hLocEqBy_13
      linarith
    rw [abs_le]
    constructor
    · have : u * (-(L * ((2 + c + C1) * δ))) ≤ u * (b i - L * gi) := by linarith
      exact le_of_mul_le_mul_left this hu0
    · exact le_of_mul_le_mul_left (by linarith) hu0

end Arithmetic.MilnorWood.VolumePositivity.NormSingleSingleZeroTheory
